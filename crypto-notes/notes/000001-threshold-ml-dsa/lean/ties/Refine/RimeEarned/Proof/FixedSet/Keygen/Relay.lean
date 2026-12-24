import Refine.RimeEarned.Proof.FixedSet.Keygen.Close
import Refine.RimeEarned.Proof.FixedSet.Group
/-! # The relay -/
noncomputable section
namespace Refine.RimeEarned.FixedSet.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns}
variable {x : keygen.Relay} {t : Board}

/-- The lengths of the parts of the message of party j. -/
def lensOf (t : Board) (j : ℕ) : List ℕ := t.listedLen j :: List.replicate (if t.round = 3 then t.d.ρ.T - j else 0) 1568
def deep (v : List (alloc.vec.Vec (alloc.vec.Vec U8))) : List (List Bytes) := v.map (owned ·.val)
theorem new_relay (C : Computes φ) (b : Slice U8) :
    keygen.Relay.new b ⦃ (Gives (fun x t => IsBoard φ x.run t) · (Board.start φ <$> describe φ (bytes b.val))) ⦄ := by
  unfold keygen.Relay.new
  refine spec_bind (read_spec C b) fun r hr => ?_
  rw [map_eq_pure_bind]
  exact try_then hr (fun _ => residual_err _) fun u d _ h => spec_bind (new_spec h) fun y hy => (spec_ok _).2 hy
theorem resize_spec (v : alloc.vec.Vec Usize) (n : Usize) {k : ℕ} (hn : n.val = v.val.length + k) :
    alloc.vec.Vec.resize core.clone.CloneUsize v n ext.KEM ⦃ r => nats r.val = nats v.val ++ List.replicate k 1568 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, hn]; simp [nats, List.resize, kem_val]
theorem relay_read_spec (h : IsBoard φ x.run t) (j : U16) (hj : j.val ≤ t.d.ρ.T) (b : Slice U8) :
    keygen.Relay.read x j b ⦃ (Gives (owned ·.val = ·) · (must .malformed (split (lensOf t j.val) (bytes b.val)))) ⦄ := by
  unfold keygen.Relay.read
  have := usize_big; have hT := h.T; have := listedLen_le h.d.row.sizes j.val
  refine spec_bind (listed_len_spec h j hj) fun i hi => ?_
  step as ⟨v, hv⟩
  refine spec_bind (Pₘ := fun r : Usize => r.val = if t.round = 3 then t.d.ρ.T - j.val else 0) ?_ fun r hr => ?_
  · split
    · next c =>
      rw [if_pos (by rw [← h.round.1, c]; rfl)]
      refine spec_bind (t_spec h.d) fun i1 e1 => ?_
      step as ⟨i2, e2⟩
      simp; omega
    · next c => rw [if_neg fun e : t.round = 3 => c (UScalar.eq_of_val_eq (h.round.1.trans e))]; exact (spec_ok _).2 rfl
  have : r.val ≤ 17 := by rw [hr]; split <;> omega
  step as ⟨n, hn⟩
  refine spec_bind (resize_spec v n (k := r.val) (by simp [hv, hn])) fun l hl => ?_
  have e : nats l.deref.val = lensOf t j.val := by rw [deref_val, hl, hv, lensOf, ← hr, ← hi]; simp [nats]
  have := split_spec b l.deref (by rw [e, lensOf, ← hr]; simp; omega)
  rwa [e] at this
theorem read_all_spec (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) (hv : v.length = t.d.ρ.T) :
    keygen.Relay.read_all x v ⦃ w o => let parts j := split (lensOf t j) (owned v.val)[j - 1]!
      Names w t.d.ρ.T (fun j => (parts j).isSome) ∧ ((∀ j, 1 ≤ j → j ≤ t.d.ρ.T → (parts j).isSome) →
        deep o.val = (List.range' 1 t.d.ρ.T).map fun j => (parts j).getD []) ⦄ := by
  unfold keygen.Relay.read_all keygen.Relay.read_all_loop
  have := usize_big; have hT := h.T
  have n : v.len.val = t.d.ρ.T := by simpa using hv
  refine index_loop _ (fun k (y : U16 × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U8))) =>
    let parts j := split (lensOf t j) (owned v.val)[j - 1]!
    y.2.val.length ≤ k ∧ Names y.1 k (fun j => (parts j).isSome) ∧ ((∀ j, 1 ≤ j → j ≤ k → (parts j).isSome) →
      deep y.2.val = (List.range' 1 k).map fun j => (parts j).getD [])) _ _ _ _ (by simp) ⟨by simp, names_zero _, fun _ => rfl⟩ ?_ ?_
  · rintro a it it' ⟨w, o⟩ ha en ⟨h1, h2, h3⟩
    unfold nextOf at en
    simp only [keygen.Relay.read_all_loop.body, en, bind_tc_ok, lift]
    dsimp only at h1 h2 h3
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (owned_spec rfl a (by
      rw [owned_length]; have : v.val.length = t.d.ρ.T := hv; omega)) fun u hu => ?_
    refine spec_bind (relay_read_spec h j (by omega) _) fun r hr => ?_
    rw [deref_bytes hu, hj] at hr
    cases e : split (lensOf t (a.val + 1)) (owned v.val)[a.val]! <;> rw [e] at hr <;> rcases r with p | w
    · exact hr.elim
    · refine spec_bind (party_spec a (by omega)) fun j' hj' => ?_
      refine spec_bind (first_spec h2 hj' (by simp [e, -List.getElem!_eq_getElem?_getD])) fun w' hw' => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, hw', fun c => ?_⟩
      have := c (a.val + 1) (by omega) le_rfl
      simp [e, -List.getElem!_eq_getElem?_getD] at this
    · dsimp only
      step as ⟨o', ho'⟩
      refine ⟨_, rfl, by simp [ho', h1], names_pass h2 (by simp [e, -List.getElem!_eq_getElem?_getD]), fun c => ?_⟩
      rw [List.range'_concat, List.map_append, ← h3 fun j j1 j2 => c j j1 (by omega), ho']
      simp [deep, Nat.add_comm 1, e, show owned p.val = _ from hr, -List.getElem!_eq_getElem?_getD]
    · exact hr.elim
  · rintro it it' ⟨w, o⟩ en ⟨-, h2, h3⟩
    unfold nextOf at en
    simp only [keygen.Relay.read_all_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ⟨h2, h3⟩⟩
variable {f : ℕ → List Bytes} {T : ℕ} {p : Slice (alloc.vec.Vec (alloc.vec.Vec U8))}
theorem deep_spec (hp : deep p.val = (List.range' 1 T).map f) (a : Usize) (ha : a.val < T) :
    Slice.index_usize p a ⦃ y => owned y.val = f (a.val + 1) ⦄ := by
  have l : p.val.length = T := by simpa [deep] using congrArg List.length hp
  step as ⟨y, hy⟩
  rw [← map_at f ha, ← hp, hy, getElem!_pos _ _ (by simp [deep]; omega)]; simp [deep]
theorem owned_vec {v : alloc.vec.Vec (alloc.vec.Vec U8)} {L : List Bytes} (h : owned v.val = L) (a : Usize) (ha : a.val < L.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) v a ⦃ y => bytes y.val = L[a.val]! ⦄ := by
  subst h
  have := owned_length v.val
  step as ⟨y, hy⟩
  rw [hy, owned_get]
theorem reply_to_spec (hp : deep p.val = (List.range' 1 T).map f) (hT : T ≤ 17) {all : Slice U8} {A : Bytes} (hA : bytes all.val = A)
    (lA : A.length ≤ 2 ^ 20) (a : Usize) (ha : a.val ≤ T)
    (hf : ∀ j, 1 ≤ j → j ≤ a.val → a.val + 1 - j < (f j).length ∧ ((f j)[a.val + 1 - j]!).length ≤ 1568) :
    keygen.reply_to all p a ⦃ r => bytes r.val = A ++ (List.range' 1 a.val).flatMap fun j => (f j)[a.val + 1 - j]! ⦄ := by
  unfold keygen.reply_to keygen.reply_to_loop
  refine spec_bind (vec_bytes hA) fun o ho => ?_
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = A ++ (List.range' 1 k).flatMap fun j => (f j)[a.val + 1 - j]!)
    _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · intro m it it' o hm en ho
    unfold nextOf at en
    simp only [keygen.reply_to_loop.body, en, bind_tc_ok]
    refine spec_bind (deep_spec hp m (by omega)) fun v hv => ?_
    step as ⟨i, hi⟩
    have l := hf (m.val + 1) (by omega) (by omega)
    have hi : i.val = a.val + 1 - (m.val + 1) := by omega
    refine spec_bind (owned_vec hv i (hi ▸ l.1)) fun u hu => ?_
    have : ((List.range' 1 m.val).flatMap fun j => (f j)[a.val + 1 - j]!).length ≤ 1568 * m.val :=
      flat_le fun j j1 j2 => (hf j j1 (by omega)).2
    refine spec_bind (extend_bytes ho (deref_bytes hu) (by rw [hi, List.length_append]; omega)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [ho', hi, List.range'_concat, List.flatMap_append]; simp [Nat.add_comm 1]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.reply_to_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem replies_spec (hp : deep p.val = (List.range' 1 T).map f) (hT : T ≤ 17) {all : Slice U8} {A : Bytes} (hA : bytes all.val = A)
    (lA : A.length ≤ 2 ^ 20) (k : Usize) {c : Prop} [Decidable c] (hk : k.val = if c then 1 else 0)
    (hf : c → ∀ i j, 1 ≤ j → j < i → i ≤ T → i - j < (f j).length ∧ ((f j)[i - j]!).length ≤ 1568) :
    keygen.replies all p k ⦃ r => owned r.val = (List.range' 1 T).map fun i =>
      A ++ if c then (List.range' 1 (i - 1)).flatMap fun j => (f j)[i - j]! else [] ⦄ := by
  unfold keygen.replies keygen.replies_loop
  have := usize_big
  have n : p.len.val = T := by simpa [deep] using congrArg List.length hp
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map fun i =>
    A ++ if c then (List.range' 1 (i - 1)).flatMap fun j => (f j)[i - j]! else []) _ _ _ _ (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [keygen.replies_loop.body, en, bind_tc_ok]
    have e : a.val * k.val = if c then a.val else 0 := by rw [hk]; split <;> simp
    have : a.val * k.val ≤ a.val := by rw [e]; split <;> omega
    step as ⟨i, hi⟩
    rw [e] at hi
    refine spec_bind (reply_to_spec hp hT hA lA i (by omega) fun j j1 j2 => ?_) fun v hv => ?_
    · by_cases hc : c
      · rw [if_pos hc] at hi; exact hf hc _ j j1 (by omega) (by omega)
      · rw [if_neg hc] at hi; omega
    have : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← ho, ho']
    by_cases hc : c <;> simp [hc] at hi <;> simp [owned, hv, hi, hc, Nat.add_comm 1]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.replies_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem heads_spec (hp : deep p.val = (List.range' 1 T).map f) (hT : T ≤ 17) (hf : ∀ j, 1 ≤ j → j ≤ T → 0 < (f j).length) :
    keygen.heads p ⦃ r => owned r.val = (List.range' 1 T).map fun j => (f j)[0]! ⦄ := by
  unfold keygen.heads keygen.heads_loop
  have := usize_big
  have n : p.len.val = T := by simpa [deep] using congrArg List.length hp
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = (List.range' 1 k).map fun j => (f j)[0]!)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro a it it' o ha en ho
    unfold nextOf at en
    simp only [keygen.heads_loop.body, en, bind_tc_ok, vec_clone]
    refine spec_bind (deep_spec hp a (by omega)) fun v hv => ?_
    refine spec_bind (owned_vec hv 0#usize (hf _ (by omega) (by omega))) fun u hu => ?_
    have : o.val.length = a.val := by simpa [owned] using congrArg List.length ho
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range'_concat, List.map_append, ← ho, ho']; simp [owned, hu, Nat.add_comm 1]
  · intro it it' o en ho
    unfold nextOf at en
    simp only [keygen.heads_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, n ▸ ho⟩
theorem length_at {L : List Bytes} {lens : List ℕ} (h : L.map List.length = lens) {a : ℕ} (ha : a < lens.length) :
    a < L.length ∧ (L[a]!).length = lens[a] := by
  subst h
  have : a < L.length := by simpa using ha
  exact ⟨this, by rw [getElem!_pos L a this]; simp⟩
theorem round_spec (C : Computes φ) (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) : keygen.Relay.round x v ⦃ r x' =>
    Gives (fun out z => owned out.val = z.1 ∧ IsBoard φ x'.run z.2) r (t.relay φ (owned v.val)) ∧ ∀ e, r = .Err e → IsBoard φ x'.run t ⦄ := by
  unfold keygen.Relay.round Board.relay
  have hT := h.T; have e1 := h.d.row.t; have e2 := h.round.1
  dsimp only
  split
  · next c =>
    rw [need_neg (by rw [owned_length]; scalar_tac)]; exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  next c1 =>
  have n : v.val.length = t.d.ρ.T := by scalar_tac
  split
  · next c => rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  next c2 =>
  have h4 : t.round ≤ 4 := by scalar_tac
  have fold j : t.listedLen j :: List.replicate (if t.round = 3 then t.d.ρ.T - j else 0) 1568 = lensOf t j := rfl
  simp only [fold]
  rw [need_pos ⟨by rw [owned_length, n], h4⟩, ok_bind]
  refine spec_bind (read_all_spec h v n) fun ⟨w, o⟩ ⟨hw, ho⟩ => spec_bind (nobody_spec hw) fun r hr => ?_
  dsimp only at hr ho
  rcases cases_of hr with ⟨_, _, rfl, ez, -⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨rfl, fun _ _ => h⟩
  simp only [branch_ok, bind_tc_ok, lift, ok_bind]
  have some := quiet_ok ez
  have ho : deep o.deref.val = _ := (deref_val o).symm ▸ ho some
  have len j (j1 : 1 ≤ j) (j2 : j ≤ t.d.ρ.T) : ((split (lensOf t j) (owned v.val)[j - 1]!).getD []).map List.length = lensOf t j := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (some j j1 j2)
    rw [hz]; exact split_lengths hz
  have head j j1 j2 := length_at (len j j1 j2) (a := 0) (by simp [lensOf])
  refine spec_bind (heads_spec ho hT.2 fun j j1 j2 => (head j j1 j2).1) fun pub hp => ?_
  have lA : ((List.range' 1 t.d.ρ.T).map fun j => ((split (lensOf t j) (owned v.val)[j - 1]!).getD [])[0]!).flatten.length ≤ 2 ^ 20 := by
    rw [← List.flatMap_def]
    exact (flat_le (m := 13000) fun j j1 j2 => by rw [(head j j1 (by omega)).2]; exact listedLen_le h.d.row.sizes j).trans (by omega)
  have hp' : owned pub.deref.val = _ := (deref_val pub).symm ▸ hp
  refine spec_bind (concat_spec _ (by rw [hp']; omega)) fun all hA => ?_
  rw [hp'] at hA
  refine spec_bind (replies_spec (c := t.round = 3) ho hT.2 (deref_bytes hA) lA _ ?_ fun c i j j1 j2 j3 => ?_) fun out hout => ?_
  · by_cases c : t.round = 3
    · rw [if_pos c, decide_eq_true (UScalar.eq_of_val_eq (j := 3#u16) (e2.trans c))]; rfl
    · rw [if_neg c, decide_eq_false fun e => c (by rw [← e2, e]; rfl)]; rfl
  · have := length_at (len j j1 (by omega)) (a := i - j) (by simp [lensOf, c]; omega)
    refine ⟨this.1, this.2.trans_le ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, i - j = m + 1 := ⟨i - j - 1, by omega⟩
    simp only [lensOf, hm, List.getElem_cons_succ, List.getElem_replicate, le_refl]
  have hb j (j1 : 1 ≤ j) (j2 : j ≤ t.d.ρ.T) : (((List.range' 1 t.d.ρ.T).map fun j =>
      ((split (lensOf t j) (owned v.val)[j - 1]!).getD [])[0]!)[j - 1]!).length = t.listedLen j := by
    rw [map_at _ (by omega), Nat.sub_add_cancel j1]; exact (head j j1 j2).2
  refine spec_bind (all_listed_spec h _ hp' (by simp) hb) fun l hl => spec_bind (close_spec C h h4 l hl hb) fun ⟨r, y⟩ ⟨hr, hy⟩ => ?_
  rcases cases_of hr with ⟨_, _, rfl, ez, hz⟩ | ⟨w, rfl, ez⟩ <;> rw [ez]
  · exact then_ok ((spec_ok _).2 ⟨⟨hout, hz.1⟩, fun _ c => by cases c⟩)
  · exact then_err (then_leave ((spec_ok _).2 ⟨rfl, fun _ _ => hy _ rfl ▸ h⟩))
theorem certifies_spec (C : Computes φ) (h : IsBoard φ x.run t) (gid) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) {c : Slice U8} {b : Bytes}
    (hc : bytes c.val = b) : keygen.Relay.certifies x gid j c ⦃ r => (r = true ↔ b.length = boxLen t.d.ρ.T + 4627 ∧
      t.d.Signed φ j.val "certify" (certified φ (bytes gid.val) j.val (b.take (boxLen t.d.ρ.T))) (b.drop (boxLen t.d.ρ.T))) ⦄ := by
  unfold keygen.Relay.certifies
  have := usize_big; have hT := h.T; have e1 := h.d.row.t; have := signature_val; have l := length_of hc
  refine spec_bind (box_len_spec _ (by omega)) fun n hn => ?_
  rw [e1] at hn
  have : n.val ≤ 1000 := by rw [hn, boxLen]; omega
  step as ⟨i, hi⟩
  split
  · next e =>
    have e : b.length = boxLen t.d.ρ.T + 4627 := by scalar_tac
    simp only [lift, bind_tc_ok]
    refine spec_bind (key_spec h.d j hj) fun k hk => spec_bind (slice_to hc n (by omega)) fun u hu => ?_
    refine spec_bind (certified_spec C gid j u (by have := length_of hu; simp at this; simp only [Slice.length]; omega)) fun a ha => ?_
    refine spec_bind (slice_from hc n (by omega)) fun u' hu' => ?_
    refine spec_mono (identity_verify_spec C _ _ "certify" ⟨by decide, by decide⟩ _ _) fun r hr => ?_
    rw [hr, hk, arr_bytes ha, hu, hu', hn]; exact (and_iff_right e).symm
  · next e => exact (spec_ok _).2 (iff_of_false (by simp) fun c => e (by scalar_tac))
theorem pub_le (h : IsBoard φ x.run t) : t.pub.length ≤ 2 ^ 17 := by
  have hT := h.T
  have : 32 * t.d.ρ.T * (t.d.ρ.T + 1) ≤ 32 * 17 * 18 := Nat.mul_le_mul (by omega) (by omega)
  have : imageLen t.d.ρ * t.d.ρ.T ≤ 5888 * 17 := Nat.mul_le_mul (imageLen_range h.d.row.sizes).2.1 hT.2
  rw [h.pub.2]; split
  · rw [publicLen]; omega
  · omega
theorem gid_spec (C : Computes φ) (h : IsBoard φ x.run t) :
    keygen.Relay.gid x ⦃ g => bytes g.val = keyName φ (t.d.pid φ) t.view t.pub ⦄ := by
  unfold keygen.Relay.gid
  have := pub_le h
  have hp := deref_bytes h.pub.1
  refine spec_bind (view_spec h) fun a ha => ?_
  refine spec_mono (key_name_spec C _ a _ (by have := length_of hp; simp only [Slice.length]; omega)) fun gid hg => ?_
  rw [hg, h.d.pid, ha, hp]
theorem fits_spec (C : Computes φ) (h : IsBoard φ x.run t) (h4 : t.round ≤ 4) (j : U16) (hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T) {y : Slice U8}
    {b : Bytes} (hy : bytes y.val = b) (hb : b.length = t.listedLen j.val) : transcript.Transcript.fits x.run j y
    ⦃ r => r = true ↔ t.Fits φ j.val (b.take (t.entryLen j.val)) (b.drop (t.entryLen j.val)) ⦄ := by
  unfold transcript.Transcript.fits Board.Fits
  have hT := h.T; have hr := h.round.1; have := lenAt_le h.d.row.sizes t.round j.val
  have le : (b.take (t.entryLen j.val)).length = lenAt t.d.ρ t.round j.val := by
    rw [List.length_take, hb, Board.listedLen, entryLen_eq]; omega
  refine spec_bind (listed_spec h hy hb) fun z hz => ?_
  split
  · next c =>
    have c : t.round = 1 := by rw [← hr, c]; rfl
    refine spec_bind (t_spec h.d) fun i hi => ?_
    step as ⟨i1, e1⟩
    simp only [c]
    exact empty_deals_spec C h j i1 hj.2 (by omega) (deref_bytes hz.1) (by rw [le, c]; rfl)
  · next c =>
    have c : t.round = 2 := by rw [← hr, c]; rfl
    have := is_signed_spec C h j hj z hz (by omega)
    simpa only [c] using this
  · next c =>
    have c : t.round = 3 := by rw [← hr, c]; rfl
    simp only [c]
    exact (spec_ok _).2 (by simp)
  · next c1 c2 c3 =>
    have c : t.round = 4 := by
      have := h.round.2.1
      have := mt (fun e : x.run.round.val = 1 => UScalar.eq_of_val_eq (j := 1#u16) e) c1
      have := mt (fun e : x.run.round.val = 2 => UScalar.eq_of_val_eq (j := 2#u16) e) c2
      have := mt (fun e : x.run.round.val = 3 => UScalar.eq_of_val_eq (j := 3#u16) e) c3
      omega
    simp only [c]
    unfold transcript.Transcript.opens_image
    have lo := opened_length (e := fun _ => b.take (t.entryLen j.val)) h c.ge hj
    refine spec_bind (opened_spec (e := fun _ => b.take (t.entryLen j.val)) C h c.ge j hj (deref_bytes hz.1) (by omega))
      fun o ho => spec_bind (zeros_spec (deref_bytes ho) (by omega)) fun w hw => ?_
    split
    · next cw =>
      refine spec_bind (k2_spec h.d.row) fun k hk => ?_
      refine spec_mono (narrow_spec (deref_bytes ho) k (by have := h.d.row.sizes.k; omega) (hk ▸ lo)) fun r hr => ?_
      rw [hr, hk]; exact (and_iff_right (hw.1 cw)).symm
    · next cw => exact (spec_ok _).2 (iff_of_false (by simp) fun q => cw (hw.2 q.1))
theorem takes_spec (C : Computes φ) (h : IsBoard φ x.run t) (j : U16) (b : Slice U8) :
    keygen.Relay.takes x j b ⦃ r => r = true ↔ t.Takes φ j.val (bytes b.val) ⦄ := by
  unfold keygen.Relay.takes Board.Takes
  have e2 := h.round.1
  split
  · next c => exact (spec_ok _).2 (iff_of_false (by simp) fun q => by have := q.1; scalar_tac)
  next c1 =>
  refine spec_bind (t_spec h.d) fun T hT => ?_
  split
  · next c => exact (spec_ok _).2 (iff_of_false (by simp) fun q => by have := q.2.1; scalar_tac)
  next c2 =>
  have hj : 1 ≤ j.val ∧ j.val ≤ t.d.ρ.T := by constructor <;> scalar_tac
  simp only [hj.1, hj.2, true_and]
  split
  · next c =>
    rw [if_neg (by scalar_tac)]
    have := usize_big; have := h.T; have e1 := h.d.row.t; have := signature_val
    refine spec_bind (box_len_spec _ (by omega)) fun n hn => ?_
    rw [e1] at hn
    have : n.val ≤ 1000 := by rw [hn, boxLen]; omega
    step as ⟨i, hi⟩
    split
    · exact spec_bind (gid_spec C h) fun g hg => spec_mono (certifies_spec C h g j hj rfl) fun r hr => by rw [hr, hg]; rfl
    · next e => exact (spec_ok _).2 (iff_of_false (by simp) fun q => e (by have := q.1; rw [bytes_length] at this; scalar_tac))
  next c3 =>
  have h4 : t.round ≤ 4 := by scalar_tac
  rw [if_pos h4]
  have sum : (lensOf t j.val).sum = t.listedLen j.val + 1568 * (if t.round = 3 then t.d.ρ.T - j.val else 0) := by
    simp [lensOf, Nat.mul_comm]
  refine spec_bind (relay_read_spec h j hj.2 b) fun r hr => ?_
  cases e : split (lensOf t j.val) (bytes b.val) <;> rw [e] at hr <;> rcases r with p | w
  · exact hr.elim
  · refine (spec_ok _).2 (iff_of_false (by simp) fun q => ?_)
    have := split_some (lensOf t j.val) (bytes b.val) (by rw [sum, q.1])
    rw [e] at this; cases this
  · next L =>
    have hp : owned p.val = L := hr
    have l := length_at (split_lengths e) (a := 0) (by simp [lensOf])
    have f := split_flat e
    have l0 : (L[0]!).length = t.listedLen j.val := l.2
    have e0 : L[0]! = (bytes b.val).take (t.listedLen j.val) := by
      obtain _ | ⟨u, L⟩ := L
      · exact absurd l.1 (by simp)
      · rw [← f, List.flatten_cons, List.take_left' (show u.length = _ from l0)]; rfl
    dsimp only
    refine spec_bind (owned_vec hp 0#usize l.1) fun u hu => spec_mono (fits_spec C h h4 j hj (deref_bytes hu) l0) fun r hr => ?_
    rw [hr, show L[(0#usize : Usize).val]! = _ from e0, List.take_take, min_eq_left (by rw [Board.listedLen]; omega)]
    exact (and_iff_right (by rw [← sum, ← split_lengths e, ← List.length_flatten, f])).symm
  · exact hr.elim
theorem finish_relay (C : Computes φ) (h : IsBoard φ x.run t) (v : Slice (alloc.vec.Vec U8)) :
    keygen.Relay.finish x v ⦃ (Gives Same · (t.finish φ (owned v.val))) ⦄ := by
  unfold keygen.Relay.finish Board.finish Board.Certifies
  have hT := h.T; have e1 := h.d.row.t; have e2 := h.round.1
  dsimp only
  split
  · next c => rw [need_neg (by rw [owned_length]; scalar_tac)]; exact (spec_ok _).2 rfl
  next c1 =>
  have n : v.val.length = t.d.ρ.T := by scalar_tac
  split
  · next c => rw [need_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
  next c2 =>
  have h5 : t.round = 5 := by scalar_tac
  rw [need_pos ⟨by rw [owned_length, n], h5⟩, ok_bind]
  have lp := pub_le h
  have hp := deref_bytes h.pub.1
  refine spec_bind (gid_spec C h) fun gid hg => ?_
  rw [← hg]
  refine spec_bind (Pₘ := (Names · t.d.ρ.T fun j => ((owned v.val)[j - 1]!).length = boxLen t.d.ρ.T + 4627 ∧ t.d.Signed φ j "certify"
    (certified φ (bytes gid.val) j (((owned v.val)[j - 1]!).take (boxLen t.d.ρ.T))) (((owned v.val)[j - 1]!).drop (boxLen t.d.ρ.T)))) ?_
    fun w hw => spec_bind (nobody_spec hw) fun r hr => try_then hr (fun _ => residual_err _) fun _ _ ez _ => ?_
  · unfold keygen.Relay.uncertified keygen.Relay.uncertified_loop
    have n' : v.len.val = t.d.ρ.T := by simpa using n
    rw [← n']
    refine names_loop _ _ _ (fun a it it' w ha en hw => ?_) fun it it' w en => ?_ <;> unfold nextOf at en <;>
      simp only [keygen.Relay.uncertified_loop.body, en, bind_tc_ok, lift]
    swap; · rfl
    refine spec_bind (party_spec a (by omega)) fun j hj => spec_bind (party_spec a (by omega)) fun j' hj' => ?_
    refine spec_bind (owned_spec rfl a (by rw [owned_length]; omega)) fun u hu => ?_
    refine spec_bind (certifies_spec C h gid j' (by omega) (deref_bytes hu)) fun b hb => ?_
    exact spec_bind (first_spec hw hj (by rw [hb, hj', n']; rfl)) fun w' hw' => (spec_ok _).2 ⟨_, rfl, hw'⟩
  have ld := h.d.short
  have lb : x.run.d.bytes.val.length = t.d.bytes.length := length_of h.d.bytes'
  have lv : (owned v.val).flatten.length ≤ 2 ^ 20 := by
    have e : owned v.val = (List.range' 1 t.d.ρ.T).map fun j => (owned v.val)[j - 1]! := by
      refine List.ext_getElem (by simp [owned, n]) fun a h1 _ => ?_
      simp [List.getElem?_eq_getElem h1]
    rw [e, ← List.flatMap_def]
    exact (flat_le (m := 6000) fun j j1 j2 => by rw [(quiet_ok ez j j1 (by omega)).1, boxLen]; omega).trans (by omega)
  simp only [lift, bind_tc_ok]
  have e4 : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x.run.d.bytes.len)).val = le 4 t.d.bytes.length := by
    rw [u32_to_le]; congr 1; scalar_tac
  refine spec_bind (join_bytes (arr_bytes e4) (deref_bytes h.d.bytes') (by simp; omega)) fun d0 h0 => ?_
  refine spec_bind (view_spec h) fun a' ha' => ?_
  have la : t.view.length = 64 := arr_length ha'
  refine spec_bind (extend_bytes h0 (arr_bytes ha') (by simp; omega)) fun d1 h1 => ?_
  refine spec_bind (extend_bytes h1 hp (by simp; omega)) fun d2 h2 => ?_
  refine spec_bind (concat_spec v (by omega)) fun all hA => ?_
  exact spec_bind (extend_bytes h2 (deref_bytes hA) (by simp only [List.length_append, le_length]; omega)) fun d3 h3 => (spec_ok _).2 h3
end Refine.RimeEarned.FixedSet.Keygen
