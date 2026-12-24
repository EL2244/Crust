import Refine.Nunatak.Statement.Batch
import Refine.Nunatak.Proof.Dealer.Model
import Nunatak.Engine.Proof.Delivers.Top
/-! # Each part that the dealer of the model sends has bytes -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open Refine.Nunatak.Engine Refine.Nunatak.Batch
open _root_.Nunatak.Adder (Slot)

theorem the_holds {α : Type} {P : α → Prop} (h : ∃ a, P a) : ∃ a, the P = some a ∧ P a := ⟨_, dif_pos h, h.choose_spec⟩
theorem the_eq' {α : Type} {P : α → Prop} {a : α} (h : P a) (u : ∀ b, P b → b = a) : the P = some a := by
  obtain ⟨b, e, hb⟩ := the_holds ⟨a, h⟩
  rw [e, u b hb]
/-- Blocks of one size, read at block j. -/
theorem drop_blocks {w : ℕ} (f : ℕ → Bytes) (hf : ∀ j, (f j).length = w) (y : Bytes) {n j : ℕ} (h : j < n) :
    ∃ z, ((List.range n).flatMap f ++ y).drop (w * j) = f j ++ z := by
  induction n generalizing f j with
  | zero => cases h
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    cases j with
    | zero => exact ⟨_, rfl⟩
    | succ j =>
      rw [show w * (j + 1) = w + w * j by ring, ← List.drop_drop, List.drop_left' (hf 0)]
      exact ih (fun x => f (x + 1)) (fun _ => hf _) (by omega)
theorem length_blocks {w : ℕ} (f : ℕ → Bytes) (hf : ∀ j, (f j).length = w) (n : ℕ) : ((List.range n).flatMap f).length = w * n := by
  simp [List.length_flatMap, hf, Nat.mul_comm]
def wordBytes (t : TagWords) : Bytes := (List.range 9).flatMap fun r => bitBytes (n := 3) (t (.ofNat 9 r))
theorem wordBytes_length (t : TagWords) : (wordBytes t).length = 27 := length_blocks _ (fun _ => bitBytes_length (m := 3) _) 9
theorem wordsAt_drop (x : Bytes) (a b : ℕ) : wordsAt (x.drop b) a = wordsAt x (b + a) :=
  funext fun r => (bitsFrom_drop b).trans (by rw [← Nat.add_assoc]; rfl)
theorem wordsAt_wordBytes (t : TagWords) (y : Bytes) : wordsAt (wordBytes t ++ y) 0 = t := by
  funext r
  obtain ⟨z, e⟩ := drop_blocks (fun r => bitBytes (n := 3) (t (.ofNat 9 r))) (fun _ => bitBytes_length (m := 3) _) y r.isLt
  have := bitsFrom_drop (n := 24) (x := wordBytes t ++ y) (a := 0) (3 * r.val)
  rw [wordBytes, e, bitsFrom_append_left (by rw [bitBytes_length (m := 3)])] at this
  refine (show _ = bitsFrom 24 _ (3 * r.val + 0) by rw [Nat.add_zero]; simp only [wordsAt, Nat.zero_add]; rfl).trans (this.symm.trans ?_)
  exact (bits_bitBytes (m := 3) _).trans (by rw [Fin.ofNat_val_eq_self])
theorem tags_onto {n : ℕ} (v : (Fin 256 → TagWords) × (Fin cap → AttemptWords etaMac))
    (hv : ∀ a : Fin cap, ¬ a.val < n → v.2 a = 0) : ∃ y : Bytes, y.length = 6912 + 86 * n ∧ tagsOf n y 0 = v := by
  let f (k : ℕ) : Bytes := wordBytes (v.1 (.ofNat 256 k))
  let η (t : ℕ) : GF := (v.2 (toCap t)).2.2
  let g (t : ℕ) : Bytes := fieldBytes (η t) ++ (wordBytes (v.2 (toCap t)).1 ++ wordBytes (v.2 (toCap t)).2.1)
  have lf (k) : (f k).length = 27 := wordBytes_length _
  have lg (t) : (g t).length = 86 := by simp only [g, List.length_append, fieldBytes_length, wordBytes_length]
  have l := length_blocks f lf 256
  refine ⟨(List.range 256).flatMap f ++ ((List.range n).flatMap g ++ []), by
    rw [List.length_append, l, List.append_nil, length_blocks g lg], Prod.ext (funext fun k => ?_) (funext fun t => ?_)⟩
  · obtain ⟨z, e⟩ := drop_blocks f lf ((List.range n).flatMap g ++ []) k.isLt
    have := wordsAt_drop ((List.range 256).flatMap f ++ ((List.range n).flatMap g ++ [])) 0 (27 * k.val)
    rw [e, wordsAt_wordBytes, Fin.ofNat_val_eq_self] at this
    simpa only [tagsOf, Nat.zero_add, Nat.add_zero] using this.symm
  · by_cases ht : t.val < n
    swap
    · exact (if_neg ht).trans (hv t ht).symm
    obtain ⟨z, e⟩ := drop_blocks g lg [] ht
    have d (a : ℕ) : ((List.range 256).flatMap f ++ ((List.range n).flatMap g ++ [])).drop (0 + 6912 + 86 * t.val + a) =
        (g t ++ z).drop a := by
      rw [← e, List.drop_drop, Nat.zero_add, Nat.add_assoc, ← List.drop_drop, List.drop_left' l]
    have c : toCap t.val = t := Delivery.toCap_fin t
    refine (if_pos ht).trans (Prod.ext ?_ (Prod.ext ?_ ?_))
    · refine ((wordsAt_drop _ 0 _).symm.trans ?_)
      rw [d, List.append_assoc, List.drop_left' (fieldBytes_length _), List.append_assoc, wordsAt_wordBytes, c]
    · refine ((wordsAt_drop _ 0 _).symm.trans ?_)
      rw [d, List.append_assoc, show 59 = 32 + 27 from rfl, ← List.drop_drop, List.drop_left' (fieldBytes_length _),
        List.append_assoc, List.drop_left' (wordBytes_length _), wordsAt_wordBytes, c]
    · refine ((fieldAt_drop (a := 0) (0 + 6912 + 86 * t.val + 0)).symm.trans ?_)
      rw [d, List.drop_zero, List.append_assoc, fieldAt_fieldBytes]
      simp only [η, c]
      rfl
theorem dealtPlane_inj {s : Side} {l l' : Slot s.n} {P : ℕ} (h : dealtPlane s l = some P) (h' : dealtPlane s l' = some P) :
    l = l' := by
  have e := h.trans h'.symm
  cases s <;> rcases l with i | i | i | i <;> rcases l' with j | j | j | j <;>
    simp only [dealtPlane, Side.n, Side.b] at e h h' ⊢ <;> (try split_ifs at e h h') <;>
    simp only [Option.some.injEq, reduceCtorEq] at e h h' <;>
    first | (congr 1; apply Fin.ext; omega) | (have := i.isLt; have := j.isLt; simp only [Side.n] at *; omega)
theorem side_onto (s : Side) (n : ℕ) (h : Halves s)
    (hv : ∀ k c l, ¬ (k.val < n ∧ Adder.Dealt s.shape l) → h k c l = 0) :
    ∃ y : Bytes, y.length = sideLen s n ∧ sideOf s n y 0 = h := by
  let at' (i : ℕ) (x : Fin cap × Fin s.coords × Slot s.n) : Prop :=
    x.1.val < n ∧ ∃ P, dealtPlane s x.2.2 = some P ∧ i = (P * n + x.1.val) * s.coords + x.2.1.val
  refine ⟨bitBytes (n := sideLen s n) fun i => (the (at' i.val)).elim 0 fun x => h x.1 x.2.1 x.2.2, bitBytes_length _, ?_⟩
  funext k c l
  by_cases hk : k.val < n
  swap
  · exact (if_neg hk).trans (hv k c l fun x => hk x.1).symm
  refine (if_pos hk).trans ?_
  cases hP : dealtPlane s l with
  | none => exact (hv k c l fun x => by have := (dealtPlane_dealt s l).2 x.2; rw [hP] at this; cases this).symm
  | some P =>
    have lt : (P * n + k.val) * s.coords + c.val < 8 * sideLen s n := by
      rw [sideLen_eq]
      have h1 : P * n + k.val + 1 ≤ (s.n + s.b) * n :=
        le_trans (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right n (dealtPlane_lt hP))
      have h2 := Nat.mul_le_mul_right s.coords h1
      rw [Nat.add_mul _ 1, Nat.one_mul] at h2
      have := c.isLt; omega
    have := bitIn_bitBytes (m := sideLen s n) (fun i => (the (at' i.val)).elim 0 fun x => h x.1 x.2.1 x.2.2) ⟨_, lt⟩
    simp only [Option.elim, Nat.mul_zero, Nat.zero_add]
    refine this.trans ?_
    rw [the_eq' (a := (k, c, l)) ⟨hk, P, hP, rfl⟩]
    · rfl
    rintro ⟨k', c', l'⟩ ⟨hk', P', hP', e⟩
    dsimp only at hk' hP' e
    have pos : 0 < s.coords := c.pos
    have e1 := congrArg (· % s.coords) e
    have e2 := congrArg (· / s.coords) e
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt c'.isLt] at e1
    simp only [Nat.add_comm _ c.val, Nat.add_comm _ c'.val, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt c.isLt,
      Nat.div_eq_of_lt c'.isLt, Nat.zero_add] at e2
    have e3 := congrArg (· % n) e2
    have e4 := congrArg (· / n) e2
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at e3
    simp only [Nat.add_comm _ k.val, Nat.add_comm _ k'.val, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hk),
      Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hk', Nat.zero_add] at e4
    subst e4
    rw [Fin.ext e3.symm, Fin.ext e1.symm, dealtPlane_inj hP' hP]
theorem tail_length (u v : GF) (t : Fin 5 → GF) : (fieldBytes u ++ fieldBytes v ++ (List.ofFn t).flatMap fieldBytes).length = 224 := by
  simp [fieldBytes_length, List.length_flatMap]
variable {rq : Request}
theorem oneBytes_spec (v : PartOne gfField etaMac) :
    (oneBytes rq.plan (v.restrict rq)).length = oneLen rq.plan ∧ oneOf rq.plan (oneBytes rq.plan (v.restrict rq)) = v.restrict rq := by
  obtain ⟨y, l, e⟩ := tags_onto (n := rq.plan.attempts.length) (v.restrict rq).2.2.2 fun a ha => if_neg ha
  obtain ⟨x, hx, h⟩ := the_holds (P := fun y => y.length = oneLen rq.plan ∧ oneOf rq.plan y = v.restrict rq)
    ⟨_, by
      have := tail_length v.2.1.1 v.2.1.2 v.2.2.1
      rw [List.length_append, List.length_append, digests_length, l, List.length_ofFn, oneLen]; omega,
      (oneOf_parts _ (List.ofFn v.1) (by simp) v.2.1.1 v.2.1.2 v.2.2.1 y).trans (by
        rw [e]; exact Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl)⟩
  rw [oneBytes, hx]; exact h
theorem twoBytes_spec (v : PartTwo gfField etaMac) :
    (twoBytes rq.plan (v.restrict rq)).length = twoLen rq.plan ∧ twoOf rq.plan (twoBytes rq.plan (v.restrict rq)) = v.restrict rq := by
  obtain ⟨y, l, e⟩ := tags_onto (n := rq.plan.attempts.length) (v.restrict rq).2.2.2.2 fun a ha => if_neg ha
  obtain ⟨a, la, ea⟩ := side_onto .nonce rq.plan.fresh (v.restrict rq).1.1 fun k c l h => if_neg h
  obtain ⟨b, lb, eb⟩ := side_onto .commit rq.plan.attempts.length (v.restrict rq).1.2 fun k c l h => if_neg h
  have d : dealtOf rq.plan (a ++ b) = (v.restrict rq).1 := Prod.ext
    ((Agree.side (.left (by omega))).trans ea) ((Agree.side (.right la _)).trans eb)
  have lab : (a ++ b).length = dealtLen rq.plan := by rw [List.length_append, la, lb]; rfl
  obtain ⟨x, hx, h⟩ := the_holds (P := fun y => y.length = twoLen rq.plan ∧ twoOf rq.plan y = v.restrict rq)
    ⟨_, by
      have := tail_length v.2.2.1.1 v.2.2.1.2 v.2.2.2.1
      rw [List.length_append, List.length_append, lab, List.length_append, levelsBytes_length, offset_five, l, twoLen, levelsLen]
      omega,
      (twoOf_parts _ (a ++ b) lab (fun i => (v.restrict rq).2.1 (.ofNat 5 i)) (fun i hi j hj => if_neg (by
        rw [planShape_sum, Fin.val_ofNat, Nat.mod_eq_of_lt hi]; omega)) v.2.2.1.1 v.2.2.1.2 v.2.2.2.1 y).trans (by
        rw [e, d]; exact Prod.ext rfl (Prod.ext (funext fun i => congrArg (v.restrict rq).2.1 (Fin.ofNat_val_eq_self i)) rfl))⟩
  rw [twoBytes, hx]; exact h

end Refine.Nunatak.Whole
