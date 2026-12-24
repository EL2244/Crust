import Aggregate.Circuit.Proof.Fidelity.Tie
import Aggregate.Circuit.Proof.Fidelity.TieTabSteps

namespace Aggregate.Iop.Fidelity.Tie

open Aggregate.Iop.Fields Finset

theorem eqv_split {a n r : ℕ} (h : a ≤ n) (hr : r < 2 ^ a) (p : ℕ → E4) (R : ℕ) :
    eqv n p (2 ^ a * R + r) = eqv a p r * eqv (n - a) (drop a p) R := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [eqv, prod_range_add, Nat.add_sub_cancel_left]
  congr 1
  · exact prod_congr rfl fun b hb => by rw [Nat.testBit_two_pow_mul_add _ hr, if_pos (mem_range.1 hb)]
  · refine prod_congr rfl fun b _ => ?_
    have : (2 ^ a * R + r).testBit (a + b) = R.testBit b := by
      rw [Nat.testBit_two_pow_mul_add _ hr, if_neg (by omega), Nat.add_sub_cancel_left]
    rw [this]; rfl

theorem sum_flat {α : Type} (l : List α) (f : α → List E4) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_places (l : List (Entry E4)) (f : ℕ → ℕ → ℕ → E4) {X Y : ℕ}
    (h : ∀ e ∈ l, e.sel < 4 ∧ e.row < X ∧ e.col < Y) :
    ∑ j : Fin 4, ∑ x ∈ range X, ∑ y ∈ range Y, f j x y *
      (l.map fun e => if e.sel = j.val ∧ e.row = x ∧ e.col = y then e.e else 0).sum =
      (l.map fun e => f e.sel e.row e.col * e.e).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨h1, h2, h3⟩ := h e List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha), add_left_inj,
      sum_eq_single (⟨e.sel, h1⟩ : Fin 4), sum_eq_single e.row, sum_eq_single e.col]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hy; exact absurd (mem_range.2 h3) hy
    · intro x _ hx; simp [hx.symm]
    · intro hx; exact absurd (mem_range.2 h2) hx
    · intro j _ hj
      have : e.sel ≠ j.val := fun e' => hj (Fin.ext e'.symm)
      simp [this]
    · simp

theorem sum_types (l : List Term) (g : ℕ → Term → E4) {n : ℕ} (h : ∀ t ∈ l, t.ty < n) :
    ∑ ty ∈ range n, ((l.filter fun t => t.ty = ty).map (g ty)).sum = (l.map fun t => g t.ty t).sum := by
  simp only [Tie.sum_filter, decide_eq_true_eq]
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib]
    rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha), add_left_inj, sum_eq_single t.ty]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hy; exact absurd (mem_range.2 (h t List.mem_cons_self)) hy

theorem many_size {α : Type} (f : Rd α) (n : ℕ) (a : Array α) (l : List ℕ) (r : Array α × List ℕ)
    (h : many f n a l = some r) : r.1.size = a.size + n := by
  induction n generalizing a l with
  | zero => cases h; rfl
  | succ n ih =>
    unfold many at h
    split at h
    · cases h
    · rw [ih _ _ h, Array.size_push]; omega

theorem read_dims {bytes : List UInt8} {L : Terms} (h : read bytes = some L) :
    L.dims.size = 2 ^ L.stack.2.2 := by
  unfold read at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split_ifs at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, hd, _, _, _, _, _, _, h⟩ := h
    split_ifs at h
    obtain rfl := Option.some.inj h
    simpa using many_size _ _ _ _ _ hd
  · cases h

theorem listing_eq : ListingStmt := by
  intro bytes L S P h hM hs
  have hin := inside bytes L
  have hf := read_formed h
  simp only [Terms.formed, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at hf
  obtain ⟨⟨⟨_, hd⟩, hp⟩, ht⟩ := hf
  have facts : ∀ t ∈ L.terms, t.ty < 2 ^ S.lty ∧ (L.template t).1 ≤ S.M ∧ 6 ≤ S.MU ∧
      ∀ x ∈ (L.template t).2, x.1 / 64 % 64 < 2 ^ (L.template t).1 := fun t htm => by
    have h1 := ht t htm
    split at h1
    · rename_i d p ed ep
      have e : L.template t = p := by simp [Terms.template, Array.getD_eq_getD_getElem?, ep]
      have h3 := hd d (Array.mem_of_getElem? ed)
      have h4 := read_dims h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [hs] at h3 h4
      rw [e]
      refine ⟨h4 ▸ (Array.getElem?_eq_some_iff.1 ed).1, ?_, h3.1.1.1.trans h3.1.1.2,
        fun x hx => (hp p (Array.mem_of_getElem? ep) x hx).1.2⟩
      rw [h1.1.1.1]; exact h3.1.2.trans h3.2
    · cases h1
  let w (ty j x y : ℕ) : E4 := eqv S.lty (drop (S.MU + S.M + 2) P) ty * eqv 2 (drop (S.MU + S.M) P) j *
    eqv S.M (drop S.MU P) x * eqv S.MU P y
  have step : ∀ ty, ∑ j : Fin 4, ∑ x ∈ range (2 ^ S.M), ∑ y ∈ range (2 ^ S.MU), w ty j x y * S.Ms ty j x y =
      ((L.entries val4 ty).map fun e => w ty e.sel e.row e.col * e.e).sum := fun ty => by
    rw [← sum_places _ (w ty) (X := 2 ^ S.M) (Y := 2 ^ S.MU) fun e he => ?_]
    · simp only [hM, mats, Tie.sum_filter, decide_eq_true_eq]
    · obtain ⟨d, _, a, b, c, m1, m2⟩ := hin ty h e he
      rw [hs] at m1 m2
      exact ⟨a, b.trans_le (Nat.pow_le_pow_right two_pos m1), c.trans_le (Nat.pow_le_pow_right two_pos m2)⟩
  rw [Sys.tab, sum_congr rfl fun ty _ => step ty]
  simp only [Terms.entries, List.map_flatMap, sum_flat]
  rw [sum_types _ _ fun t htm => (facts t htm).1, listing, hs]
  refine congrArg List.sum (List.map_congr_left fun t htm => ?_)
  obtain ⟨_, f1, f2, f3⟩ := facts t htm
  simp only [tv, hs]
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right, Terms.block, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  have c := eqv_split f2 (Nat.mod_lt x.1 (by norm_num : 0 < 2 ^ 6)) P (t.c0 + t.sc * i)
  have d : drop (L.template t).1 (drop S.MU P) = drop (S.MU + (L.template t).1) P := by
    funext k; simp only [drop, add_assoc]
  simp only [Function.comp, Terms.moved, w]
  rw [eqv_split f1 (f3 x hx), d, show 64 = 2 ^ 6 from rfl, c]
  ring

end Aggregate.Iop.Fidelity.Tie
