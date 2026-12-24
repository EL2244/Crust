import Refine.GyreHelped.Proof.SignParts
import Refine.GyreHelped.Proof.Test
import Refine.GyreHelped.Proof.Pin
/-! # Requests, places and locks at a signer -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP ControlFlow
attribute [-simp] List.ofFn_succ

theorem clone_words (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem to_vec_words (s : Slice U32) : alloc.slice.Slice.to_vec core.clone.CloneU32 s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := s) fun _ _ => rfl)
  simp [alloc.slice.Slice.to_vec, e, ← h]
theorem branch_ok {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok x : core.result.Result T E) = ok (.Continue x) := rfl
theorem branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
theorem residual {T : Type} (e : Abort) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame Abort) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-! ## The requests are injective -/
theorem request1_inj {x y : Name × Bytes} (h : request1 y = request1 x) : y = x := by
  obtain ⟨e1, e2⟩ := Name.bytes_append_inj (by simpa only [request1, List.append_assoc] using h)
  exact Prod.ext e1 (List.append_inj e2 (by simp)).2
theorem small_vals {n : ℕ} (v : Fin n → Fq) (h : n < 2 ^ 32 := by norm_num) : Small (ofFn v) := by simpa [Small] using h
theorem request2_inj {x y : Name × (Fin 308 → Fq)} (h : request2 y = request2 x) : y = x := by
  obtain ⟨e1, e2⟩ := Name.bytes_append_inj h
  have := wire_append_inj (a := []) (b := []) (small_vals y.2) (small_vals x.2) (by simpa using e2)
  exact Prod.ext e1 (List.ofFn_injective this.1)
theorem request3_inj {x y : Name × Vec 5 Fq × Vec 6 Fq} (h : request3 y = request3 x) : y = x := by
  obtain ⟨e1, e2⟩ := Name.bytes_append_inj (by simpa only [request3, List.append_assoc] using h)
  obtain ⟨e3, e4⟩ := wire_append_inj (small_vals y.2.1) (small_vals x.2.1) e2
  have := wire_append_inj (a := []) (b := []) (small_vals y.2.2) (small_vals x.2.2) (by simpa using e4)
  exact Prod.ext e1 (Prod.ext (List.ofFn_injective e3) (List.ofFn_injective this.1))
theorem exists_ofFn {n : ℕ} {l : List Fq} (h : l.length = n) : ∃ v : Fin n → Fq, ofFn v = l := by
  subst h; exact ⟨_, List.ofFn_getElem⟩

variable {O : Oracles} {P : Setting}

/-- The crate's search and the specification's find one place. -/
theorem place_eq {x : sign.Signer} {s : Signer P} (h : IsSigner O x s) {l g t n} (hn : IsName l g t n) :
    (x.attempts.val.findIdx fun a => a.share.label = l ∧ a.share.group = g ∧ a.share.lane = t) = s.place n := by
  unfold Signer.place
  have := h.held
  generalize x.attempts.val = u at this
  generalize s.held = v at this
  induction this with
  | nil => rfl
  | @cons a b u v hab _ ih =>
    have : (a.share.label = l ∧ a.share.group = g ∧ a.share.lane = t) ↔ b.1.id = n := by
      obtain ⟨h1, h2, h3⟩ := hab.share.id
      obtain ⟨k1, k2, k3⟩ := hn
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact Prod.ext (List.ofFn_injective (h1 ▸ k1)) (Prod.ext (Fin.ext (h2 ▸ k2)) (Fin.ext (h3 ▸ k3)))
      · rintro rfl
        exact ⟨Aeneas.Std.Array.ext _ _ (bytes_injective (h1.trans k1.symm)), UScalar.eq_of_val_eq (h2.trans k2.symm),
          UScalar.eq_of_val_eq (h3.trans k3.symm)⟩
    simp only [List.findIdx_cons, this, ih]

/-- The stage that the crate stores. -/
def Stage.tag : Stage → sign.Stage | .held => .Held | .first _ => .First | .second .. => .Second
theorem IsAttempt.tag {me} {a b} (h : IsAttempt (P := P) O me a b) : a.stage = b.2.tag := by
  have := h.stage
  rcases b with ⟨b, _ | _ | _⟩
  exacts [this, this.1, this.1]

theorem at_stage_signer {x : sign.Signer} {s : Signer P} (h : IsSigner O x s) {l g t n} (hn : IsName l g t n) (st) :
    x.at_stage l g t st ⦃ r => match r with
    | .Ok j => j.val = s.place n ∧ ∃ (hj : j.val < x.attempts.val.length) (b : Attempt P × Stage), s.held[s.place n]? = some b ∧
        b.1.id = n ∧ b.2.tag = st ∧ IsAttempt O s.key.me x.attempts.val[j.val] b
    | .Err e => e = .Step ∧ ∀ b ∈ s.held[s.place n]?, b.2.tag ≠ st ⦄ := by
  refine spec_mono (at_stage_spec x l g t st) ?_
  simp only [place_eq h hn]
  have len := h.held.length_eq
  rintro (j | e)
  · rintro ⟨e, lt, hs⟩
    have lt' : s.place n < s.held.length := len ▸ lt
    have hb := (List.forall₂_iff_get.1 h.held).2 _ lt lt'
    refine ⟨e, e ▸ lt, _, List.getElem?_eq_getElem lt', ?_, hb.tag.symm.trans hs, by simp only [e]; exact hb⟩
    exact of_decide_eq_true <| List.findIdx_getElem (p := fun b : Attempt P × Stage => decide (b.1.id = n)) (xs := s.held) (w := lt')
  · rintro ⟨e, hs⟩
    refine ⟨e, fun b hb => ?_⟩
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 hb
    have lt := len ▸ lt'
    exact fun t => hs lt (((List.forall₂_iff_get.1 h.held).2 _ lt lt').tag.trans t)

theorem forall₂_set {α β : Type} {R : α → β → Prop} {u v} (h : List.Forall₂ R u v) (i : ℕ) {a b} (r : R a b) :
    List.Forall₂ R (u.set i a) (v.set i b) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i with
    | zero => exact .cons r t
    | succ i => exact .cons h (ih i)
theorem forall₂_eraseIdx {α β : Type} {R : α → β → Prop} {u v} (h : List.Forall₂ R u v) (i : ℕ) :
    List.Forall₂ R (u.eraseIdx i) (v.eraseIdx i) := by
  induction h generalizing i with
  | nil => exact .nil
  | cons h t ih => cases i with
    | zero => exact t
    | succ i => exact .cons h (ih i)

/-! ## Parts of a share -/
variable {N : ℕ}
theorem range_map_ofFn {α : Type} (n : ℕ) (f : ℕ → α) : (List.range n).map f = ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp
theorem flat_e (S : List (Fin N)) (s : Share N) : ((s.flat S).drop 2816).take 308 = ofFn s.2.2.1 := by
  simp only [Share.flat, List.append_assoc]
  rw [show 2816 = (ofFn s.1).length + (ofFn s.2.1).length by simp, List.drop_length_add_append, List.drop_left, List.take_left' (by simp)]
theorem flat_m (S : List (Fin N)) (s : Share N) : ((s.flat S).drop 3124).take 640 = ofFn s.2.2.2.1 := by
  simp only [Share.flat, List.append_assoc]
  rw [show 3124 = (ofFn s.1).length + ((ofFn s.2.1).length + (ofFn s.2.2.1).length) by simp, List.drop_length_add_append,
    List.drop_length_add_append, List.drop_left, List.take_left' (by simp)]
theorem flat_tag (S : List (Fin N)) (s : Share N) (p : Fin S.length) :
    (elem fun b => (s.flat S).getD (3764 + 11 * p + b) 0) = s.2.2.2.2 S[p] := by
  refine (congrArg elem (funext fun b => ?_)).trans (elem_coords _)
  have l : (ofFn s.1 ++ ofFn s.2.1 ++ ofFn s.2.2.1 ++ ofFn s.2.2.2.1).length = 3764 := by simp
  rw [← flatF_get, Share.flat, List.getD_append_right _ _ _ _ (by omega), l, show 3764 + 11 * p.val + b.val - 3764 = 11 * p.val + b.val by omega]
theorem Holds.upto_ofFn {n : ℕ} {l} {v : Fin n → Fq} (h : Holds l (ofFn v)) : Upto l n fun j => (ofFn v).getD j 0 := by
  simpa using h.upto

theorem add_two {m n : ℕ} (a : Fin m → Fq) (b : Fin n → Fq) (f : ℕ → Fq) :
    ((List.range (ofFn a ++ ofFn b).length).map fun c => (ofFn a ++ ofFn b).getD c 0 + f c) =
      ofFn (a + fun i : Fin m => f i) ++ ofFn (b + fun i : Fin n => f (m + i)) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have h1 : i < m + n := by simpa using h1
  by_cases c : i < m
  · simp [List.getElem_append, List.getElem?_append, c]
  · simp [List.getElem_append, List.getElem?_append, c, show i - m < n by omega, show m + (i - m) = i by omega]
theorem flat_third_congr {S : List (Fin N)} {x y : Third N} (h1 : x.1 = y.1) (h2 : ∀ i ∈ S, x.2 i = y.2 i) :
    Third.flat S x = Third.flat S y := by
  rw [Third.flat, Third.flat, h1, flatF, flatF, List.flatMap_congr fun i hi => by rw [h2 i hi]]
theorem add_third {S : List (Fin N)} (nd : S.Nodup) (a : Fin 640 → Fq) (y : Fin N → F11) (f : ℕ → Fq) :
    ((List.range (ofFn a ++ flatF S y).length).map fun c => (ofFn a ++ flatF S y).getD c 0 + f c) =
      Third.flat S ((a, y) + Third.of S f) := by
  have e : ∀ u v : Third N, Third.flat S (u + v) = List.zipWith (· + ·) (Third.flat S u) (Third.flat S v) := fun u v => by
    rw [Third.flat, Third.flat, Third.flat, List.zipWith_append (by simp)]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · apply List.ext_getElem <;> simp
    · clear nd
      induction S with
      | nil => rfl
      | cons i S ih =>
        simp only [flatF, List.flatMap_cons] at ih ⊢
        rw [List.zipWith_append (by simp), ← ih]
        refine congrArg₂ (· ++ ·) ?_ rfl
        apply List.ext_getElem <;> simp [coords_add]
  rw [e, Third.flat_of nd]
  apply List.ext_getElem (by simp [Third.flat, flatF_length])
  intro i h1 h2
  have h1 : i < (ofFn a ++ flatF S y).length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_zipWith, Third.flat, List.getD_eq_getElem _ _ h1]
/-- A hand-off gives few attempts, all of this holder. -/
theorem accept_facts (O : Oracles) (key : HolderKey P) (nonces : List Bytes) (b : Bytes) :
    ∀ l, (accept O key nonces b).1 = .ok l → l.length ≤ 1024 * 1024 ∧ ∀ a ∈ l, key.me ∈ a.S := by
  unfold accept
  split
  · simp
  rename_i r rid shown given fits _
  split_ifs with c
  swap
  · simp
  split
  · simp
  dsimp only
  split_ifs
  any_goals simp
  refine ⟨?_, fun a p s _ e => e ▸ c.2⟩
  refine (List.sum_le_card_nsmul _ 1024 ?_).trans (by have : r.groups.length ≤ 1024 := fits.1.1; simp; omega)
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ p - rfl
  exact (List.length_filter_le _ _).trans (by have := P.helpers; simp; omega)
theorem sizes : key.N1.val = 1280 ∧ key.N2.val = 1536 ∧ key.E_VALUES.val = 308 ∧ key.M_VALUES.val = 640 := by
  simp [key.N1, key.N2, key.E_VALUES, key.M_VALUES]
theorem at_e : sign.AT_E ⦃ r => r.val = 2816 ⦄ := by
  have := sizes; have := usize_big
  unfold sign.AT_E; step*
theorem at_m : sign.AT_M ⦃ r => r.val = 3124 ⦄ := by
  have := sizes; have := usize_big
  unfold sign.AT_M; step*
theorem at_tags : sign.AT_TAGS ⦃ r => r.val = 3764 ⦄ := by
  have := sizes; have := usize_big
  unfold sign.AT_TAGS key.OUTPUTS; step*

theorem round3_loop1_spec {A B : Fin 284 → F11} (n : Usize) (u v : alloc.vec.Vec (extension.Ext 11#usize)) (hn : n.val = 284)
    (hu : HoldsF u.val (ofFn A)) (hv : HoldsF v.val (ofFn B)) :
    sign.Signer.round3_loop1 ⟨0#usize, n⟩ u v ⦃ r => HoldsF r.val (ofFn (A - B)) ⦄ := by
  unfold sign.Signer.round3_loop1
  have lv : v.val.length = 284 := by simpa using hv.length_eq
  refine index_loop _ (fun k x => HoldsF x.val (ofFn fun i : Fin 284 => if i.val < k then A i - B i else A i)) _ _ _ _ (by simp)
    (by simpa using hu) ?_ ?_
  · intro i it it' x hi e h
    have lx : x.val.length = 284 := by simpa using h.length_eq
    simp only [sign.Signer.round3_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have h1 := h.ofFn_get ⟨i.val, by omega⟩
    have h2 := hv.ofFn_get ⟨i.val, by omega⟩
    rw [getElem!_pos _ _ (by omega)] at h1 h2
    step with minus_spec (a := a) (b := b) (ha ▸ h1) (hb ▸ h2) as ⟨c, hc⟩
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, holdsF_iff.2 ⟨by simp [hback, lx], fun j hj => ?_⟩⟩
    have hj : j < 284 := by simpa using hj
    have h3 := h.ofFn_get ⟨j, hj⟩
    simp only [hback, alloc.vec.Vec.set_val_eq, List.getElem_ofFn]
    by_cases c' : j = i.val
    · subst c'; rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; simpa using hc
    · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (Ne.symm c'), ← getElem!_pos]
      simpa only [show j < i.val + 1 ↔ j < i.val by omega] using h3
  · intro it it' x e h
    simp only [sign.Signer.round3_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert h using 3 with i
    simp [hn]

theorem round3_loop2_spec [Wide] {y : HolderKey P} {a : Attempt P} {c w} {op : F11} {m : List Fq} (x : sign.Signer) (sh : hand_off.Share)
    (ch) (n at' : Usize) (v : alloc.vec.Vec U32) (o l) (hk : IsHolderKey x.key y) (hs : IsShare sh a) (hc : IsHat ch c)
    (hn : n.val = a.S.length) (hat : at'.val = a.S.idxOf y.me) (hv : Holds v.val m) (hm : m.length = 640) (ho : IsF o op) (hl : Is l w) :
    sign.Signer.round3_loop2 ⟨0#usize, n⟩ x.key.me x.key.kid x.key.s1 x.key.sigma x.key.k x.key.holders x.key.helpers x.key.pin x.nonces x.issued x.attempts
      sh.values ch sh.signers at' v o l ⦃ r => Holds r.val (m ++ flatF a.S fun i =>
        a.share.2.2.2.2 i + w • (∑ k, c k • y.share.2 i k) + if i = y.me then op else 0) ⦄ := by
  unfold sign.Signer.round3_loop2
  obtain ⟨hl', hg⟩ := signers_get hs.S
  obtain ⟨nd, hT, -⟩ := hs.formed
  have hN := P.signers
  have wide := Wide.max
  set f : Fin P.N → F11 := fun i => a.share.2.2.2.2 i + w • (∑ k, c k • y.share.2 i k) + if i = y.me then op else 0 with hf
  refine index_loop _ (fun k u => Holds u.val (m ++ flatF (a.S.take k) f)) _ _ _ _ (by simp) (by simpa [flatF] using hv) ?_ ?_
  · intro k it it' u hk' e h
    have hk' : k.val < a.S.length := by omega
    simp only [sign.Signer.round3_loop2.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    have tags : sign.AT_TAGS ⦃ r => r.val = 3764 ⦄ := by
      exact at_tags
    step with tags as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with at_spec sh.values.deref i3 (by simpa using hs.share) (by rw [Share.flat_length]; omega) as ⟨t, ht⟩
    rw [show i3.val = 3764 + 11 * (⟨k.val, hk'⟩ : Fin a.S.length).val by simp; omega, flat_tag] at ht
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    have ej : j'.val = a.S[k.val].val := by rw [← hg _ hk', hj', hj, getElem!_pos _ _ (by omega)]; scalar_tac
    step with sigma_term_spec x j' a.S[k.val] ch hk ej hc as ⟨s1, hs1⟩
    step with scale_spec hs1 hl as ⟨s2, hs2⟩
    step with plus_spec ht hs2 as ⟨s3, hs3⟩
    have iff : k = at' ↔ a.S[k.val] = y.me := by
      rw [UScalar.eq_equiv, hat]
      exact ⟨fun t => by simp only [t]; exact List.getElem_idxOf _, fun t => by rw [← t, nd.idxOf_getElem]⟩
    have : (if k = at' then s3.plus o else ok s3) ⦃ r => IsF r (f a.S[k.val]) ⦄ := by
      split_ifs with t
      · simp only [hf, if_pos (iff.1 t)]; exact plus_spec hs3 ho
      · simp only [hf, if_neg (mt iff.2 t), add_zero, spec_ok]; exact hs3
    step with this as ⟨s4, hs4⟩
    have := h.length
    step with push_to_spec s4 u (by rw [this, List.length_append, flatF_length, List.length_take]; omega) as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [hr, List.take_add_one, List.getElem?_eq_getElem hk', flatF, List.flatMap_append, ← List.append_assoc]
    rw [Option.toList_some, List.flatMap_singleton]
    exact h.append hs4
  · intro it it' u e h
    simp only [sign.Signer.round3_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn] using h⟩
end Refine.GyreHelped
