import Refine.PingoHelped.Proof.Dealt.DealsWedge
/-! # Runs, and one side of a deal -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt

theorem choose_le (k : ℕ) : Nat.choose 11 k ≤ 2 ^ 9 := by
  have : ∀ k < 12, Nat.choose 11 k ≤ 2 ^ 9 := by decide +kernel
  by_cases c : k < 12
  · exact this k c
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
theorem firstOn_le (c : ℕ → ℕ) (a n : ℕ) : firstOn c a n ≤ n + 1 := by
  have := Nat.div_le_self n (Nat.choose 11 (a - 1))
  unfold firstOn; dsimp only; split_ifs <;> omega
theorem firstOn_zero (c : ℕ → ℕ) (a : ℕ) : firstOn c a 0 = 0 := by simp [firstOn]
theorem cost_zero (a : ℕ) : cost a 0 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => simp [cost, firstOn_zero, ih]
theorem cost_le (a n : ℕ) : cost a n ≤ a * ((n + 1) * 2 ^ 9) := by
  induction a generalizing n with
  | zero => simp [cost]
  | succ a ih =>
    rw [cost, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ((ih _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))) (Nat.mul_le_mul (firstOn_le ..) (choose_le _))
theorem runs_zero (a : ℕ) : runs a 0 = [] := by
  induction a with
  | zero => rfl
  | succ a ih => simp [runs, firstOn_zero, ih]
theorem runs_length (a n : ℕ) : (runs a n).length ≤ a * (n + 1) := by
  induction a generalizing n with
  | zero => simp [runs]
  | succ a ih =>
    rw [runs, Nat.succ_mul, Nat.add_comm, List.length_append, List.length_replicate, Nat.add_comm]
    exact Nat.add_le_add ((ih _).trans (Nat.mul_le_mul_left _ (by omega))) (firstOn_le ..)
theorem runs_mem (a n : ℕ) : ∀ k ∈ runs a n, 1 ≤ k ∧ k ≤ a := by
  induction a generalizing n with
  | zero => simp [runs]
  | succ a ih =>
    intro k hk
    rcases List.mem_append.1 hk with h | h
    · rw [List.eq_of_mem_replicate h]; omega
    · have := ih _ k h; omega
theorem sum_le (l : List ℕ) (f : ℕ → ℕ) : (l.map fun k => Nat.choose 11 (f k)).sum ≤ l.length * 2 ^ 9 := by
  induction l with
  | nil => simp
  | cons a l ih => have := choose_le (f a); simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem sat_sub (a b : Usize) : (core.num.Usize.saturating_sub a b).val = a.val - b.val := by
  have := a.hBounds
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

section
variable (hw : Words64)
include hw
theorem first_of (a : Usize) (h1 : 1 ≤ a.val) (h6 : a.val ≤ 6)
    (ih : ∀ n b : Usize, b.val = a.val - 1 → 1 ≤ b.val → n.val < 2 ^ 25 → deal.cost n 11#usize b ⦃ r => r.val = cost b.val n.val ⦄)
    (n : Usize) (hn : n.val < 2 ^ 25) : deal.first n 11#usize a ⦃ r => r.val = firstOn (cost (a.val - 1)) a.val n.val ⦄ := by
  have m := hw.max
  unfold deal.first firstOn
  split
  · rename_i c; subst c; simp
  · rename_i c
    have c : a.val ≠ 1 := fun e => c (UScalar.eq_of_val_eq e)
    rw [if_neg (show ¬ a > 11#usize by scalar_tac)]
    simp only [if_neg c]
    step as ⟨i, hi⟩
    step with choose_is 11#usize i (by simp) (by omega) as ⟨w, hw'⟩
    have pos : 0 < w.val := hw' ▸ Nat.choose_pos (show i.val ≤ 11 by omega)
    step as ⟨q, hq⟩
    step as ⟨r, hr⟩
    have := Nat.mod_le n.val w.val
    have := Nat.div_le_self n.val w.val
    rw [← hi, show Nat.choose 11 i.val = w.val from hw'.symm, ← hq, ← hr]
    split
    · rename_i c1
      have c1 : 0 < r.val := c1
      step with choose_is 11#usize a (by simp) (by omega) as ⟨x, hx⟩
      step as ⟨j, hj⟩
      step with ih r j hj (by omega) (by omega) as ⟨y, hy⟩
      rw [show Nat.choose 11 a.val = x.val from hx.symm, hi, ← hj, ← hy]
      split
      · rename_i c2
        rw [if_pos ⟨c1, c2⟩]; step*
      · rename_i c2
        rw [if_neg fun z => c2 z.2]; exact (spec_ok _).2 rfl
    · rename_i c1
      rw [if_neg fun z => c1 z.1]; exact (spec_ok _).2 rfl
theorem cost_is (k : ℕ) : ∀ n a : Usize, a.val = k → k ≤ 6 → (k = 0 → n.val = 0) → n.val < 2 ^ 25 → deal.cost n 11#usize a ⦃ r => r.val = cost k n.val ⦄ := by
  have m := hw.max
  induction k with
  | zero =>
    intro n a _ _ h _
    unfold deal.cost
    rw [if_pos (UScalar.eq_of_val_eq (h rfl))]; exact (spec_ok _).2 rfl
  | succ k ih =>
    intro n a ha h6 _ hn
    unfold deal.cost
    split
    · rename_i c; subst c; exact (spec_ok _).2 (cost_zero _).symm
    rw [if_neg (show ¬ a > 11#usize by scalar_tac)]
    step with first_of hw a (by omega) (by omega) (fun n b e h1 h2 => by
      have : b.val = k := by omega
      exact this ▸ ih n b this (by omega) (by omega) h2) n hn as ⟨x, hx⟩
    rw [ha, Nat.add_sub_cancel] at hx
    have := firstOn_le (cost k) (k + 1) n.val
    step with choose_is 11#usize a (by simp) (by omega) as ⟨c, hc⟩
    have b1 : x.val * c.val ≤ 2 ^ 25 * 2 ^ 9 := Nat.mul_le_mul (by omega) (hc ▸ choose_le _)
    step as ⟨y, hy⟩
    step as ⟨j, hj⟩
    step with choose_is 11#usize j (by simp) (by omega) as ⟨c', hc'⟩
    have b2 : x.val * c'.val ≤ 2 ^ 25 * 2 ^ 9 := Nat.mul_le_mul (by omega) (hc' ▸ choose_le _)
    step as ⟨z, hz⟩
    simp only [lift, bind_tc_ok]
    step as ⟨j', hj'⟩
    have s := sat_sub n z
    have vj : j.val = k := by omega
    rw [hz, hc', vj] at s
    step with ih (core.num.Usize.saturating_sub n z) j' (by omega) (by omega) (fun e => by subst e; rw [s, hx]; simp [firstOn]) (by omega) as ⟨u, hu⟩
    have b3 := cost_le k (core.num.Usize.saturating_sub n z).val
    have : k * (((core.num.Usize.saturating_sub n z).val + 1) * 2 ^ 9) ≤ 6 * (2 ^ 25 * 2 ^ 9) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    step as ⟨r, hr⟩
    rw [hr, hy, hu, s, hc, ha, hx]; rfl
theorem first_is (a n : Usize) (h1 : 1 ≤ a.val) (h6 : a.val ≤ 6) (hn : n.val < 2 ^ 25) :
    deal.first n 11#usize a ⦃ r => r.val = firstOn (cost (a.val - 1)) a.val n.val ⦄ :=
  first_of hw a h1 h6 (fun n b _ _ h => cost_is hw _ n b rfl (by omega) (by omega) h) n hn
theorem runs_is (a n : Usize) (h6 : a.val ≤ 6) (hn : n.val < 2 ^ 25) : deal.runs n 11#usize a ⦃ r =>
    (r.val.flatMap fun x => List.replicate x.2.val x.1.val) = runs a.val n.val ∧ r.length ≤ 6 ∧ (∀ x ∈ r.val, 1 ≤ x.1.val ∧ x.1.val ≤ 6) ∧
      (n.val = 0 → r.val = []) ⦄ := by
  have m := hw.max
  unfold deal.runs deal.runs_loop
  step as ⟨b, hb⟩
  rw [rev_eq, bind_tc_ok]
  refine Nm.falling_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize) × Usize) =>
    (s.1.val.flatMap fun x => List.replicate x.2.val x.1.val) ++ runs (k - 1) s.2.val = runs a.val n.val ∧ s.1.length + k ≤ 7 ∧
    (∀ x ∈ s.1.val, 1 ≤ x.1.val ∧ x.1.val ≤ 6) ∧ (n.val = 0 → s.1.val = []) ∧ s.2.val ≤ n.val) _ _ _ _ (by simp; omega)
    ⟨by simp [hb], by simp; omega, by simp, by simp, le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨o, l⟩ h1 h2 e ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    have h1 : 1 ≤ i.val := h1
    obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
    rw [Nat.add_sub_cancel, hk, runs] at g1
    simp only [deal.runs_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (Pₘ := fun x => x.val = firstOn (cost k) (k + 1) l.val) ?_ fun x hx => ?_
    · split
      · exact spec_mono (first_is hw i l h1 (by omega) (by omega)) fun r hr => by rw [hr, hk]; rfl
      · rename_i c
        have : l.val = 0 := by have : ¬ 0 < l.val := c; omega
        exact (spec_ok _).2 (by rw [this, firstOn_zero]; rfl)
    have := firstOn_le (cost k) (k + 1) l.val
    rw [← hx] at g1
    split
    · rename_i c
      have c : 0 < x.val := c
      step as ⟨o', ho⟩
      step as ⟨j, hj⟩
      step with choose_is 11#usize j (by simp) (by omega) as ⟨y, hy⟩
      have b2 : x.val * y.val ≤ 2 ^ 25 * 2 ^ 9 := Nat.mul_le_mul (by omega) (hy ▸ choose_le _)
      step as ⟨z, hz⟩
      refine ⟨_, rfl, ?_, by simp [ho]; scalar_tac, ?_, fun z => ?_, by dsimp only; rw [sat_sub]; omega⟩
      · dsimp only
        rw [← g1, ho, List.flatMap_append, List.flatMap_singleton, sat_sub, hz, hy, hk, show j.val = k by omega, List.append_assoc]; rfl
      · simpa [ho, or_imp, forall_and, h1, show i.val ≤ 6 by omega] using g3
      · rw [show l.val = 0 by omega, firstOn_zero] at hx; omega
    · rename_i c
      have c : x.val = 0 := by have : ¬ 0 < x.val := c; omega
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, g3, g4, g5⟩
      rw [← g1, c, hk]; simp
  · rintro it it' ⟨o, l⟩ e ⟨g1, g2, g3, g4, -⟩
    simp only [deal.runs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [runs] using g1, Nat.le_of_lt_succ (by simpa using g2), g3, g4⟩
end

/-! ## What a member reads, run by run -/

def inRun (n i : ℕ) (before : List ℕ) (k : ℕ) : List (ℕ × ℕ × Bool) :=
  let (u, v) := ((before.map fun l => Nat.choose 11 (l - 1)).sum, (before.map (Nat.choose 11)).sum)
  (readsOf k i).filterMap fun x => if u + x.1 < n then some (u + x.1, v + x.2.1, x.2.2) else none
def upToRun (n i : ℕ) (L : List ℕ) : List (ℕ × ℕ × Bool) := (L.mapIdx fun r k => inRun n i (L.take r) k).flatten
theorem reads_eq (a n i : ℕ) : reads a n i = upToRun n i (runs a n) := by
  unfold reads upToRun
  refine congrArg List.flatten (congrArg (fun f => List.mapIdx f (runs a n)) (funext fun r => funext fun k => ?_))
  simp only [inRun, readsOf, List.filterMap_filterMap]
  refine List.filterMap_congr fun J _ => ?_
  by_cases c : J.1.testBit i
  · simp [c]
  · simp only [c, Bool.false_eq_true, false_or, if_false, Option.bind_some, ← Nat.not_lt, ite_not]
theorem upToRun_snoc (n i : ℕ) (L : List ℕ) (k : ℕ) : upToRun n i (L ++ [k]) = upToRun n i L ++ inRun n i L k := by
  unfold upToRun
  rw [List.mapIdx_concat, List.flatten_append, List.take_left', List.flatten_singleton]
  · refine congrArg (fun l => List.flatten l ++ _) (List.ext_getElem (by simp) fun r h _ => ?_)
    simp only [List.getElem_mapIdx]
    rw [List.take_append_of_le_length (by simpa using (Nat.le_of_lt (by simpa using h)))]
  · rfl
theorem readsOf_facts {k i : ℕ} (h : 1 ≤ k ∧ k ≤ 6) (hi : i < 11) : (readsOf k i).length ≤ Nat.choose 11 (k - 1) ∧
    ∀ x ∈ readsOf k i, x.1 < Nat.choose 11 (k - 1) ∧ x.2.1 < Nat.choose 11 k := by
  refine ⟨(List.length_filterMap_le _ _).trans (by simp [coordinates_length (show k - 1 < 7 by omega)]), fun x hx => ?_⟩
  obtain ⟨J, hJ, e⟩ := List.mem_filterMap.1 hx
  have c : ¬ J.1.testBit i = true := fun c => by rw [if_pos c] at e; cases e
  rw [if_neg c, Option.some.injEq] at e
  rw [← e]
  dsimp only
  obtain ⟨-, h1, h2⟩ := List.mem_zipIdx hJ
  obtain ⟨z1, z2⟩ := mem_coordinates.1 (h2 ▸ List.getElem_mem _ : J.1 ∈ coordinates (k - 1))
  rw [← coordinates_length (show k - 1 < 7 by omega), ← coordinates_length (show k < 7 by omega)]
  exact ⟨by simpa using h1, List.idxOf_lt_length_of_mem (mem_coordinates.2 ⟨Nat.or_lt_two_pow z1 (Nat.pow_lt_pow_right (by norm_num) hi),
    by rw [size_or (by omega) (by simpa using c), z2]; omega⟩)⟩
theorem upToRun_facts (n : ℕ) {i : ℕ} (hi : i < 11) (L : List ℕ) (hL : ∀ k ∈ L, 1 ≤ k ∧ k ≤ 6) :
    (upToRun n i L).length ≤ (L.map fun l => Nat.choose 11 (l - 1)).sum ∧ ∀ x ∈ upToRun n i L, x.1 < n ∧ x.2.1 < (L.map (Nat.choose 11)).sum := by
  induction L using List.reverseRecOn with
  | nil => simp [upToRun]
  | append_singleton L k ih =>
    obtain ⟨i1, i2⟩ := ih fun k hk => hL k (by simp [hk])
    obtain ⟨f1, f2⟩ := readsOf_facts (hL k (by simp)) hi
    rw [upToRun_snoc]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append]
    refine ⟨Nat.add_le_add i1 ((List.length_filterMap_le _ _).trans f1), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with h | h
    · have := i2 x h; omega
    · obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 h
      have := f2 y hy
      split at e <;> cases e
      exact ⟨‹_›, by dsimp only; omega⟩
theorem listed_lt {a n : ℕ} (ha : a ≤ 6) (hn : n < 2 ^ 24) : (runs a n).length < 2 ^ 27 ∧ listed a n < 2 ^ 36 := by
  have h1 := runs_length a n
  have h2 := sum_le (runs a n) id
  have : a * (n + 1) ≤ 6 * 2 ^ 24 := Nat.mul_le_mul ha hn
  exact ⟨by omega, lt_of_le_of_lt h2 (by omega)⟩
theorem reads_facts {a n i : ℕ} (ha : a ≤ 6) (hn : n < 2 ^ 24) (hi : i < 11) :
    (reads a n i).length < 2 ^ 36 ∧ ∀ x ∈ reads a n i, x.1 < n ∧ x.2.1 < listed a n := by
  obtain ⟨h1, h2⟩ := upToRun_facts n hi (runs a n) fun k hk => by have := runs_mem a n k hk; omega
  have := sum_le (runs a n) (· - 1)
  have := (listed_lt ha hn).1
  rw [reads_eq]
  exact ⟨by omega, h2⟩

variable {C S R U : Type} {I : wedge.Cell C S R U} {G : S → Prop}
def sizesOf (l : List (wedge.Wedge C S R U × Usize)) : List ℕ := l.flatMap fun r => List.replicate r.2.val r.1.a.val
/-- One side of a deal of the dealer d, for n sharings on sets of up to a. -/
def IsSide (s : deal.Side C S R U) (d a n : ℕ) : Prop := s.count.val = n ∧
  nats s.readers.val = (if 0 < n then (List.range 11).map fun i => (d + 1 + i) % 25 else []) ∧
  (∀ r ∈ s.runs.val, IsWedge r.1 d r.1.a.val ∧ 1 ≤ r.1.a.val ∧ r.1.a.val ≤ 6) ∧ sizesOf s.runs.val = runs a n ∧ a ≤ 6 ∧ n < 2 ^ 24
theorem sizesOf_take (l : List (wedge.Wedge C S R U × Usize)) (j : ℕ) (h : j < l.length) :
    sizesOf (l.take (j + 1)) = sizesOf (l.take j) ++ List.replicate l[j].2.val l[j].1.a.val ∧ (sizesOf (l.take (j + 1))).length ≤ (sizesOf l).length := by
  refine ⟨by rw [List.take_succ_eq_append_getElem h, sizesOf, List.flatMap_append, List.flatMap_singleton]; rfl, ?_⟩
  conv_rhs => rw [← List.take_append_drop (j + 1) l, sizesOf, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

variable (hw : Words64)
include hw
theorem side_new (h : Closed I G) (d a n : Usize) (label : Slice U8) (field) (hd : d.val < 25) (ha : a.val ≤ 6) (hn : n.val < 2 ^ 24)
    (hl : label.length < 2 ^ 10) : deal.Side.new I 25#usize d 12#usize a n label field ⦃ (IsSide · d.val a.val n.val) ⦄ := by
  have m := hw.max
  unfold deal.Side.new
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  rw [show s = 11#usize from UScalar.eq_of_val_eq (by scalar_tac)]
  step as ⟨v, hv⟩
  refine spec_bind (Pₘ := fun k : Usize => k.val = if 0 < n.val then 11 else 0) ?_ fun k hk => ?_
  · split
    · rename_i c; exact (spec_ok _).2 (by rw [if_pos (show 0 < n.val from c)]; rfl)
    · rename_i c; exact (spec_ok _).2 (by rw [if_neg (show ¬ 0 < n.val from c)]; rfl)
  have k11 : k.val ≤ 11 := by split at hk <;> omega
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize => nats r.val = (List.range k.val).map fun i => (d.val + 1 + i) % 25) ?_ fun u hu => ?_
  · unfold deal.Side.new_loop0
    refine index_loop _ (fun j (r : alloc.vec.Vec Usize) => nats r.val = (List.range j).map fun i => (d.val + 1 + i) % 25) _ _ _ _ (by simp)
      (by simp [nats]) ?_ ?_
    · intro j it it' r hj e hr
      have : r.val.length = j.val := by simpa using congrArg List.length hr
      simp only [deal.Side.new_loop0.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨r', hr'⟩
      exact ⟨r', rfl, by rw [hr', nats_append, hr, List.range_succ, List.map_append]; simp [nats, hz, hy, hx]⟩
    · intro it it' r e hr
      simpa [deal.Side.new_loop0.body, e] using hr
  have lv : v.val.length = label.val.length := by rw [hv]
  step as ⟨v1, h1⟩
  have : v1.val.length = label.val.length + 1 := by simp [h1, lv]
  simp only [lift, bind_tc_ok]
  step as ⟨v2, h2⟩
  step with runs_is hw a n ha (by omega) as ⟨z, z1, z2, z3, z4⟩
  refine spec_bind (Pₘ := fun r => (∀ x ∈ r.val, IsWedge x.1 d.val x.1.a.val ∧ 1 ≤ x.1.a.val ∧ x.1.a.val ≤ 6) ∧ sizesOf r.val = runs a.val n.val) ?_
    fun r hr => (spec_ok _).2 ⟨rfl, by rw [hu, hk]; split <;> rfl, hr.1, hr.2, ha, hn⟩
  unfold deal.Side.new_loop1
  refine index_loop _ (fun j (r : alloc.vec.Vec (wedge.Wedge C S R U × Usize)) => r.length = j ∧
    (∀ x ∈ r.val, IsWedge x.1 d.val x.1.a.val ∧ 1 ≤ x.1.a.val ∧ x.1.a.val ≤ 6) ∧
    sizesOf r.val = (z.val.take j).flatMap fun x => List.replicate x.2.val x.1.val) _ _ _ _ (by simp) ⟨rfl, by simp, by simp [sizesOf]⟩ ?_ ?_
  · intro j it it' r hj e ⟨r1, r2, r3⟩
    have hj : j.val < z.val.length := by simpa using hj
    have pos : 0 < n.val := Nat.pos_of_ne_zero fun c => by rw [z4 c] at hj; cases hj
    rw [if_pos pos] at hk
    simp only [deal.Side.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x1, x2, hx⟩
    have b := z3 _ (hx ▸ List.getElem_mem hj)
    refine spec_bind (wedge_new h hw d x1 _ hd b (by rw [deref_val, hu, hk])) fun w iw => ?_
    step as ⟨y1, y2, hy⟩
    step as ⟨r', hr⟩
    have ea : w.a.val = x1.val := iw.2.1
    refine ⟨r', rfl, by simp [hr]; exact r1, ?_, ?_⟩
    · intro x hx'
      rw [hr] at hx'
      rcases List.mem_append.1 hx' with c | c
      · exact r2 x c
      · rw [List.mem_singleton.1 c, ea]; exact ⟨iw, b⟩
    · rw [hr, List.take_succ_eq_append_getElem hj, List.flatMap_append, ← r3, sizesOf, List.flatMap_append, List.flatMap_singleton,
        List.flatMap_singleton, ea, show x1 = (z.val[j.val]).1 by rw [← hx], show y2 = (z.val[j.val]).2 by rw [← hy]]; rfl
  · intro it it' r e ⟨_, r2, r3⟩
    simp only [deal.Side.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, r2, by rw [r3, ← z1]; simp⟩

variable {s : deal.Side C S R U} {d a n : ℕ} (hs : IsSide s d a n)
include hs
theorem side_listed : deal.Side.listed I s ⦃ r => r.val = listed a n ∧ r.val < 2 ^ 36 ⦄ := by
  have m := hw.max
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hs
  obtain ⟨b1, b2⟩ := listed_lt h5 h6
  unfold deal.Side.listed deal.Side.listed_loop
  refine index_loop _ (fun j (r : Usize) => r.val = ((sizesOf (s.runs.val.take j)).map (Nat.choose 11)).sum) _ _ _ _ (by simp) (by simp [sizesOf]) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < s.runs.val.length := by simpa using hj
    obtain ⟨t1, t2⟩ := sizesOf_take s.runs.val j.val hj
    have t3 := sum_le (sizesOf (s.runs.val.take (j.val + 1))) id
    simp only [deal.Side.listed_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨x1, x2, hx⟩
    step as ⟨y1, y2, hy⟩
    obtain ⟨w1, w2⟩ := h3 _ (hy ▸ List.getElem_mem hj)
    step with wedge_listed (I := I) w1 w2 as ⟨c, hc⟩
    have t4 : ((sizesOf (s.runs.val.take (j.val + 1))).map (Nat.choose 11)).sum = r.val + x2.val * c.val := by
      rw [t1, List.map_append, List.sum_append, ← hr, List.map_replicate, List.sum_replicate, hc, show x2 = (s.runs.val[j.val]).2 by rw [← hx],
        show y1 = (s.runs.val[j.val]).1 by rw [← hy]]; rfl
    simp only [id] at t3
    rw [h4] at t2
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    exact ⟨q, rfl, by rw [t4, hq, hp]⟩
  · intro it it' r e hr
    simp only [deal.Side.listed_loop.body, e, bind_tc_ok]
    have : r.val = listed a n := by rw [hr, listed, ← h4]; simp
    exact (spec_ok _).2 ⟨r, rfl, this, this ▸ b2⟩
theorem side_reads (q : Usize) (i : ℕ) (hi : i < 11) (hq : q.val = (d + 1 + i) % 25) : deal.Side.reads I s q ⦃ r => r.val.map trip = reads a n i ⦄ := by
  have m := hw.max
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := hs
  obtain ⟨b1, b2⟩ := listed_lt h5 h6
  let At (L : List ℕ) (x : alloc.vec.Vec (Usize × Usize × Bool) × Usize × Usize) : Prop := x.1.val.map trip = upToRun n i L ∧
    x.2.1.val = (L.map fun l => Nat.choose 11 (l - 1)).sum ∧ x.2.2.val = (L.map (Nat.choose 11)).sum ∧ x.1.length ≤ x.2.1.val
  unfold deal.Side.reads deal.Side.reads_loop0
  refine index_loop _ (fun j x => At (sizesOf (s.runs.val.take j)) x) _ _ _ _ (by simp) ⟨by simp [sizesOf, upToRun], by simp [sizesOf], by simp [sizesOf], by simp⟩ ?_ ?_
  · rintro j it it' ⟨o, u, v⟩ hj e hx0
    have hj : j.val < s.runs.val.length := by simpa using hj
    obtain ⟨t1, t2⟩ := sizesOf_take s.runs.val j.val hj
    simp only [deal.Side.reads_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, _, hx⟩
    step as ⟨w', _, hy⟩
    obtain ⟨w1, w2⟩ := h3 _ (List.getElem_mem hj)
    have e1 : w = (s.runs.val[j.val]).1 := by rw [← hx]
    have e2 : w' = (s.runs.val[j.val]).1 := by rw [← hy]
    rw [e1, e2]
    step with wedge_reads (I := I) w1 w2 hw q i hi hq as ⟨rd, hrd⟩
    step as ⟨_, c, hz⟩
    have e3 : (s.runs.val[j.val]).2 = c := by rw [← hz]
    rw [t1, e3] at t2
    rw [t1, e3]
    generalize (s.runs.val[j.val]).1 = W at w1 w2 hrd t2
    generalize W.a.val = k at w1 w2 hrd t2
    generalize sizesOf (s.runs.val.take j.val) = L at hx0 t2
    rw [h4, List.length_append, List.length_replicate] at t2
    obtain ⟨f1, f2⟩ := readsOf_facts w2 hi
    have c1 := choose_le (k - 1)
    have c2 := choose_le k
    refine spec_bind (Pₘ := At (L ++ List.replicate c.val k)) ?_ fun x hx => (spec_ok _).2 ⟨x, rfl, hx⟩
    unfold deal.Side.reads_loop0_loop0
    refine index_loop _ (fun t x => At (L ++ List.replicate t k) x) _ _ _ _ (by simp) (by simpa using hx0) ?_ ?_
    · rintro t it it' ⟨o, u, v⟩ ht e ⟨g1, g2, g3, g4⟩
      dsimp only at g1 g2 g3 g4
      rw [List.replicate_succ', ← List.append_assoc]
      have s1 := sum_le (L ++ List.replicate t.val k) (· - 1)
      have s2 := sum_le (L ++ List.replicate t.val k) id
      simp only [id] at s2
      rw [← g2] at s1
      rw [show (fun k => Nat.choose 11 k) = Nat.choose 11 from rfl, ← g3] at s2
      rw [List.length_append, List.length_replicate] at s1 s2
      generalize L ++ List.replicate t.val k = M at g1 g2 g3
      simp only [deal.Side.reads_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      have lr : rd.val.length = (readsOf k i).length := by rw [← hrd, List.length_map]
      refine spec_bind (Pₘ := fun r => r.val.map trip = upToRun n i M ++ inRun n i M k ∧ r.length ≤ o.length + rd.length) ?_ fun o' ⟨o1, o2⟩ => ?_
      · unfold deal.Side.reads_loop0_loop0_loop0 inRun
        rw [← g1, ← g2, ← g3, ← hrd]
        dsimp only
        refine index_loop _ (fun y (r : alloc.vec.Vec (Usize × Usize × Bool)) => r.val.map trip = o.val.map trip ++ ((rd.val.take y).map trip).filterMap
          (fun x => if u.val + x.1 < n then some (u.val + x.1, v.val + x.2.1, x.2.2) else none) ∧ r.length ≤ o.length + y) _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro y it it' r hy e ⟨r1, r2⟩
          have hy : y.val < rd.val.length := by simpa using hy
          have fy := f2 _ (hrd ▸ List.mem_map_of_mem (List.getElem_mem hy))
          rw [List.take_succ_eq_append_getElem hy, List.map_append, List.filterMap_append, ← List.append_assoc, ← r1]
          obtain ⟨⟨p1, p2, p3⟩, ep⟩ : ∃ p, rd.val[y.val] = p := ⟨_, rfl⟩
          have ix : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × Usize × Bool)) rd y = ok (p1, p2, p3) := by
            obtain ⟨z, ez, hz⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec rd y hy)
            rw [alloc.vec.Vec.index_slice_index, ez, hz, ← ep]
          rw [ep] at fy ⊢
          simp only [trip] at fy
          simp only [deal.Side.reads_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ix]
          step as ⟨z, hz⟩
          split
          · rename_i c
            have c : u.val + p1.val < n := by rw [← hz, ← h1]; exact c
            step as ⟨z1, hz1⟩
            step as ⟨z2, hz2⟩
            step as ⟨r', hr⟩
            exact ⟨r', rfl, by simp [hr, trip, c, hz1, hz2], by simp [hr]; scalar_tac⟩
          · rename_i c
            have c : ¬ u.val + p1.val < n := by rw [← hz, ← h1]; exact c
            exact (spec_ok _).2 ⟨r, rfl, by simp [trip, c], by omega⟩
        · intro it it' r e hr
          simp only [deal.Side.reads_loop0_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨r, rfl, by simpa using hr⟩
      · step with wedge_sharings (I := I) w1 w2 as ⟨x, hx⟩
        step as ⟨u', hu⟩
        step with wedge_listed (I := I) w1 w2 as ⟨y, hy⟩
        step as ⟨v', hv⟩
        exact ⟨_, rfl, by rw [upToRun_snoc]; exact o1, by simp [hu, hx, g2], by simp [hv, hy, g3], by dsimp only; scalar_tac⟩
    · rintro it it' ⟨o, u, v⟩ e hx
      simp only [deal.Side.reads_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  · rintro it it' ⟨o, u, v⟩ e hx
    simp only [deal.Side.reads_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [reads_eq, ← h4]; simpa using hx.1

end Refine.PingoHelped.Dealt
