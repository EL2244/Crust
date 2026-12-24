import Refine.GyreHelped.Proof.SignRounds
import GyreHelped.Witness.Opens
import GyreHelped.Proof.Forward
import Common.LowBits.Proof.AttemptLaw
/-! # Sums of honest messages -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

attribute [-simp] List.ofFn_succ

variable {O : Oracles} {P : Setting}

/-- The pads of the signers sum to zero if pair keys agree. -/
theorem pad_sum {S : List (Fin P.N)} {key : Fin P.N → HolderKey P} (me : ∀ j ∈ S, (key j).me = j)
    (agree : ∀ j ∈ S, ∀ i ∈ S, (key j).holder i = (key i).holder j ∨ i = j) (d : Bytes) (c : ℕ) :
    ∑ j ∈ S.toFinset, (key j).pad O S d c = 0 := by
  let f (j i : Fin P.N) : Fq := (if j < i then 1 else -1) *
    O.values (label "pad") [(key j).holder i, le 4 (min j i : Fin P.N), le 4 (max j i : Fin P.N), d] c
  have e : ∑ j ∈ S.toFinset, (key j).pad O S d c = ∑ j ∈ S.toFinset, ∑ i ∈ S.toFinset.erase j, f j i :=
    sum_congr rfl fun j hj => by rw [HolderKey.pad, me j (List.mem_toFinset.1 hj)]
  have flip : ∑ j ∈ S.toFinset, ∑ i ∈ S.toFinset.erase j, f j i = -∑ j ∈ S.toFinset, ∑ i ∈ S.toFinset.erase j, f j i := by
    conv_lhs => rw [sum_comm' (t' := S.toFinset) (s' := fun i => S.toFinset.erase i) (by simp only [mem_erase]; tauto)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨ne, hj⟩ := mem_erase.1 hj
    have := (agree j (List.mem_toFinset.1 hj) i (List.mem_toFinset.1 hi)).resolve_right ne.symm
    simp only [f, this, min_comm i j, max_comm i j]
    rcases lt_or_gt_of_ne ne with t | t <;> simp [t, not_lt_of_gt t]
  rw [e]
  have two : (2 : Fq) ≠ 0 := by decide
  exact (mul_eq_zero.1 (by linear_combination flip)).resolve_left two

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} {g : α → β} : ∀ {S : List α}, (∀ j ∈ S, f j = .ok (g j)) → S.mapM f = .ok (S.map g)
  | [], _ => rfl
  | a :: S, h => by
    rw [List.mapM_cons, h a List.mem_cons_self, mapM_ok fun j hj => h j (List.mem_cons_of_mem _ hj)]; rfl

/-- The coordinator's sum of `T` messages of `n` values. -/
theorem sum_wire {S : List (Fin P.N)} (nd : S.Nodup) (hT : S.length = P.T) {n : ℕ} (hn : n < 2 ^ 32) {l : Fin P.N → List Fq}
    (hl : ∀ j, (l j).length = n) : P.sum n (S.map fun j => wire (l j)) = .ok fun c => ∑ j ∈ S.toFinset, (l j).getD c 0 := by
  choose v hv using fun j => exists_ofFn (hl j)
  have dec (j) : read (fun v : Fin n → Fq => wire (ofFn v)) (wire (l j)) = some (v j) := by
    rw [← hv j]
    exact read_enc (enc := fun v : Fin n → Fq => wire (ofFn v)) fun y t => List.ofFn_injective
      (wire_append_inj (a := []) (b := []) (by simpa [Small] using hn) (by simpa [Small] using hn) (by simpa using t)).1
  have all : ∀ T : List (Fin P.N), (T.map fun j => wire (l j)).mapM (read fun v : Fin n → Fq => wire (ofFn v)) = some (T.map v) := by
    intro T
    induction T with
    | nil => rfl
    | cons a T ih => rw [List.map_cons, List.mapM_cons, dec, ih]; rfl
  simp only [Setting.sum, all, List.length_map, hT, if_true, List.map_map, Function.comp_def, hv]
  congr 1; funext c
  rw [List.sum_toFinset _ nd]

/-! ## A signer's three rounds on true requests -/
variable {s : Signer P} {n : Name} {a : Attempt P} {st : Stage}

theorem held_id (h : s.held[s.place n]? = some (a, st)) : a.id = n := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  have := of_decide_eq_true (List.findIdx_getElem (p := fun b : Attempt P × Stage => decide (b.1.id = n)) (xs := s.held) (w := lt))
  change s.held[s.place n].1.id = n at this
  rwa [e] at this
theorem held_set (h : s.held[s.place n]? = some (a, st)) (st' : Stage) :
    let s' : Signer P := { s with held := s.held.set (s.place n) (a, st') }
    s'.held[s'.place n]? = some (a, st') := by
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 h
  have : Signer.place { s with held := s.held.set (s.place n) (a, st') } n = s.place n := by
    refine (List.findIdx_eq (by simpa using lt)).2 ⟨by simpa using held_id h, fun j hj => ?_⟩
    rw [List.getElem_set_ne (by omega)]
    exact List.not_of_lt_findIdx hj
  simp only [this]
  exact List.getElem?_set_self lt

theorem round1_eq (h : s.held[s.place n]? = some (a, .held)) (msg : Bytes) : s.round1 O msg (request1 (n, msg)) =
    (.ok (wire (ofFn (send1 a.share fun c => s.key.pad O a.S (firstLink O n msg) c))),
      { s with held := s.held.set (s.place n) (a, .first msg) }) := by
  simp only [Signer.round1, read_enc (enc := request1) (x := (n, msg)) fun _ => request1_inj, ne_eq, not_true_eq_false, if_false, h]
theorem round2_eq {msg} (h : s.held[s.place n]? = some (a, .first msg)) (e : Fin 308 → Fq) : s.round2 O (request2 (n, e)) =
    let pad := s.key.pad O a.S (nextLink O (firstLink O n msg) (ofFn e))
    let out := send2 a.S.toFinset s.key.me a.share s.key.share P.a.2 (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e))
      (fun i => pad i, fun i => pad (1280 + i))
    (.ok (wire (ofFn out.1 ++ ofFn out.2)), { s with held := s.held.set (s.place n) (a, .second msg e) }) := by
  simp only [Signer.round2, read_enc (enc := request2) (x := (n, e)) fun _ => request2_inj, h]
theorem round3_eq {msg e} (h : s.held[s.place n]? = some (a, .second msg e)) (v : Vec 5 Fq × Vec 6 Fq)
    (ok : Passes a.d P.t (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) (Layer.highOfPacked a.d e, v)) :
    (s.round3 O (request3 (n, v))).1 =
    let d := nextLink O (nextLink O (firstLink O n msg) (ofFn e)) (ofFn v.1 ++ ofFn v.2)
    .ok (wire (Third.flat a.S (send3 a.S.toFinset s.key.me a.share s.key.share s.key.K (s.key.seed O d)
      (unlocking O d s.key.me (s.key.seed O d)) (Wrapped.chal H (P.mu msg) (Layer.highOfPacked a.d e)) P.t (pack (e, v))
      (.of a.S (s.key.pad O a.S d))))) := by
  obtain ⟨psi, psi'⟩ := v
  simp only [Signer.round3, read_enc (enc := request3) (x := (n, psi, psi')) fun _ => request3_inj, h, if_pos ok]

/-! ## Lists of shares -/
variable {N : ℕ} {S : List (Fin N)}

theorem flatF_at {y : Fin N → F11} {i} (hi : i ∈ S) (b : Fin 11) : (flatF S y).getD (11 * S.idxOf i + b) 0 = coords (y i) b := by
  have := flatF_get S y ⟨S.idxOf i, List.idxOf_lt_length_of_mem hi⟩ b
  simpa only [Fin.getElem_fin, List.getElem_idxOf] using this
theorem flat_inj {x y : Share N} (h : x.flat S = y.flat S) : x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.1 = y.2.2.2.1 ∧
    ∀ i ∈ S, x.2.2.2.2 i = y.2.2.2.2 i := by
  unfold Share.flat at h
  obtain ⟨h, h5⟩ := List.append_inj h (by simp)
  obtain ⟨h, h4⟩ := List.append_inj h (by simp)
  obtain ⟨h, h3⟩ := List.append_inj h (by simp)
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  refine ⟨List.ofFn_injective h1, List.ofFn_injective h2, List.ofFn_injective h3, List.ofFn_injective h4, fun i hi => ?_⟩
  rw [← elem_coords (x.2.2.2.2 i), ← elem_coords (y.2.2.2.2 i)]
  exact congrArg elem (funext fun b => by rw [← flatF_at hi, ← flatF_at hi, h5])
theorem elem_sum {ι : Type} (T : Finset ι) (c : ι → Fin 11 → Fq) : (elem fun b => ∑ j ∈ T, c j b) = ∑ j ∈ T, elem (c j) := by
  simp only [elem, sum_smul]; exact sum_comm
theorem third_of_sum {ι : Type} (T : Finset ι) (f : ι → ℕ → Fq) :
    Third.of S (fun c => ∑ j ∈ T, f j c) = ∑ j ∈ T, Third.of S (f j) := by
  refine Prod.ext (funext fun c => ?_) (funext fun i => ?_)
  · simp only [Third.of, Prod.fst_sum, Finset.sum_apply]
  · simp only [Third.of, Prod.snd_sum, Finset.sum_apply, elemsAt]
    split_ifs
    · exact elem_sum T _
    · exact sum_const_zero.symm
theorem third_of_zero : Third.of S (fun _ => 0) = 0 := by
  simpa using third_of_sum (S := S) (∅ : Finset Unit) fun _ _ => 0
theorem third_of_flat (w : Third N) : (Third.of S fun c => (w.flat S).getD c 0).1 = w.1 ∧
    ∀ i ∈ S, (Third.of S fun c => (w.flat S).getD c 0).2 i = w.2 i := by
  refine ⟨funext fun c => by simp [Third.of, Third.flat, List.getElem?_append_left], fun i hi => ?_⟩
  simp only [Third.of, elemsAt, if_pos hi]
  refine (congrArg elem (funext fun b => ?_)).trans (elem_coords _)
  have l : (ofFn w.1).length = 640 := List.length_ofFn
  rw [← flatF_at hi, Third.flat, List.getD_append_right _ _ _ _ (by omega), l]
  exact congrArg ((flatF S w.2).getD · 0) (by omega)
theorem third_length (w : Third N) : (w.flat S).length = 640 + 11 * S.length := by
  rw [Third.flat, List.length_append, List.length_ofFn, flatF_length]
theorem two_left {m n : ℕ} (a : Fin m → Fq) (b : Fin n → Fq) (i : Fin m) : (ofFn a ++ ofFn b).getD i 0 = a i := by
  simp [List.getElem?_append_left]
theorem two_right {m n : ℕ} (a : Fin m → Fq) (b : Fin n → Fq) (i : Fin n) : (ofFn a ++ ofFn b).getD (m + i) 0 = b i := by
  simp [List.getElem?_append_right]

/-! ## The mask and the signature -/
theorem unpack_pack (m : Vec 5 ℤ) (hm : ∀ i, -292 ≤ m i ∧ m i ≤ 283) : unpackMask (packMask (modq m)) = modq m := by
  funext ⟨i, hi⟩
  have h0 := hm ⟨2 * (i / 2), by omega⟩
  have h1 := hm ⟨2 * (i / 2) + 1, by omega⟩
  obtain ⟨x, hx⟩ := Int.eq_ofNat_of_zero_le (a := m ⟨2 * (i / 2), by omega⟩ + 292) (by omega)
  obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (a := m ⟨2 * (i / 2) + 1, by omega⟩ + 292) (by omega)
  have ex : ((m ⟨2 * (i / 2), by omega⟩ : ℤ) : Fq) = (x : Fq) - 292 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast congrArg (Int.cast : ℤ → Fq) hx
  have ey : ((m ⟨2 * (i / 2) + 1, by omega⟩ : ℤ) : Fq) = (y : Fq) - 292 := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast congrArg (Int.cast : ℤ → Fq) hy
  have u : (packMask (modq m) ⟨i / 2, by omega⟩ + (292 + 1024 * 292)).val = x + 1024 * y := by
    have : packMask (modq m) ⟨i / 2, by omega⟩ + (292 + 1024 * 292) = ((x + 1024 * y : ℕ) : Fq) := by
      simp only [Layer.packMask, modq, ex, ey]; push_cast; ring
    rw [this, ZMod.val_cast_of_lt (by unfold q; omega)]
  simp only [unpackMask, u, modq]
  split_ifs with c
  · rw [show (x + 1024 * y) % 1024 = x by omega, ← ex]
    exact congrArg (fun j => ((m j : ℤ) : Fq)) (Fin.ext (show 2 * (i / 2) = i by omega))
  · rw [show (x + 1024 * y) / 1024 = y by omega, ← ey]
    exact congrArg (fun j => ((m j : ℤ) : Fq)) (Fin.ext (show 2 * (i / 2) + 1 = i by omega))

theorem signature_ok {s e : Pair} {xi D u} {ct : Bytes} (ht : P.t = image P.a.2 s) (hs : Gyre.Online.Short s) (hm : InRange e)
    (ok : Passes D P.t (sampleInBall (H ct)) (viewOf P.a.2 s (image P.a.2 e) D xi u (sampleInBall (H ct)))) :
    let v := viewOf P.a.2 s (image P.a.2 e) D xi u (sampleInBall (H ct))
    let σ := Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v e.1
    P.signature ct v (modq e.1) = .ok (Fips204.sigEncode Fips204.ml65 ct (rows (centred σ.z)) (rows σ.h)) := by
  intro v σ
  have cm : centred (modq e.1) = e.1 := funext fun i => by
    have := hm.1 i
    exact Common.Regularity.centred_of rfl (by omega) (by omega)
  have hb := Gyre.Online.bounds (H ct) hs P.t
  have F := facts hb hm ok
  have eσ : σ = _ := F.signature_eq (ht ▸ Gyre.Online.rest_eq) ct
  simp only [Setting.signature, cm]
  have e0 : Gyre.Online.signature P.a.2 P.t ct (sampleInBall (H ct)) v e.1 = σ := rfl
  rw [e0]
  refine if_pos ⟨by rw [eσ]; exact F.short, fun k => ?_, by rw [eσ]; dsimp only; exact F.weight_le⟩
  rw [eσ, Gyre.Online.rounded_key]
  dsimp only
  rw [show P.a.2.app _ - scale _ P.t = _ from ht ▸ Gyre.Online.rest_eq, Common.Regularity.makeHint_apply, ← F.high]
  simp only [Pi.neg_apply, Pi.add_apply, Gyre.Online.scale_modq_apply]
  refine Common.LowBits.useHint_hint ?_ (hb.low k)
  have := (size_lt_iff (by norm_num)).1 F.small k
  rw [Common.Regularity.lowBits_apply] at this
  rw [abs_lt]; omega
end Refine.GyreHelped
