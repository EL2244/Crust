import Gyre.Engine.Proof.Pass
/-! # The values that the check opens, as a function of its masks -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup}

def withPair (X : ℕ → Ext Fq) (a : Ext Fq) : ℕ → Ext Fq := fun j => if j = 0 then X 0 else a
/-- The openings of the last fold and the two ends, in the places of the masks that hide them. -/
def lastTrace (B X Y : ℕ → Ext Fq) : View p → ℕ → Ext Fq
  | .sums _ :: .coin r :: _ => fun b => if r = 0 then B b else
      if b = 182 then foldAt 2 (withPair X (B 182)) r 0 else if b = 183 then foldAt 2 (withPair Y (B 183)) r 0 else
      if b = 180 ∨ b = 181 then foldVal 2 1 (withPair X (B 182)) (withPair Y (B 183)) (.of ((b - 180 + 1 : ℕ) : Fq)) - B b else B b
  | _ => B
def trace (B : ℕ → Ext Fq) : ℕ → ℕ → (ℕ → Ext Fq) → (ℕ → Ext Fq) → View p → ℕ → Ext Fq
  | 0, _, X, Y, V => lastTrace B X Y V
  | i + 1, m, X, Y, V => if m ≤ 1 then lastTrace B X Y V else match V with
    | .sums _ :: .coin r :: V => fun b => if b < 30 * (5 - i) + 30 then
        foldVal 16 ((m + 15) / 16) X Y (.of ((b - 30 * (5 - i) + 1 : ℕ) : Fq)) - B b
      else trace B i ((m + 15) / 16) (foldAt 16 X r) (foldAt 16 Y r) V b
    | _ => B

theorem ev_foldAt_two (X : ℕ → Ext Fq) (a r : Ext Fq) :
    (foldAt 2 (withPair X a) r 0).ev = (1 - r.ev) * (X 0).ev + r.ev * a.ev := by
  have h0 : (range 2).erase 0 = {1} := by decide
  have h1 : (range 2).erase 1 = {0} := by decide
  simp only [foldAt, interpolate, sum_range_succ, range_zero, sum_empty, Ext.ev_add, Ext.ev_act, Ext.ev_zero, ev_lagrange, h0, h1,
    prod_singleton, withPair]
  have : (-1 : K)⁻¹ = -1 := inv_neg_one
  simp [this]

theorem lastTrace_inj (B B' X Y : ℕ → Ext Fq) (V : View p) (lo : ℕ) (hlo : lo ≤ 180)
    (h : ∀ b, lo ≤ b → b < 184 → lastTrace B X Y V b = lastTrace B' X Y V b) : ∀ b, lo ≤ b → b < 184 → B b = B' b := by
  unfold lastTrace at h
  split at h
  · rename_i r _
    by_cases hr : r = 0
    · simpa [hr] using h
    simp only [hr, if_false] at h
    have hr' := Ext.ev_ne_zero hr
    have h2 : B 182 = B' 182 := by
      have := congrArg Ext.ev (h 182 (by omega) (by omega))
      simp only [if_true, ev_foldAt_two] at this
      exact Ext.ev_injective (mul_left_cancel₀ hr' (add_left_cancel this))
    have h3 : B 183 = B' 183 := by
      have := congrArg Ext.ev (h 183 (by omega) (by omega))
      simp only [show ¬ (183 = 182) by omega, if_true, if_false, ev_foldAt_two] at this
      exact Ext.ev_injective (mul_left_cancel₀ hr' (add_left_cancel this))
    intro b hb hb'
    have := h b hb hb'
    by_cases e2 : b = 182
    · rw [e2, h2]
    by_cases e3 : b = 183
    · rw [e3, h3]
    rw [if_neg e2, if_neg e3, if_neg e2, if_neg e3, h2, h3] at this
    split at this
    · exact sub_right_injective this
    · exact this
  · exact h

theorem trace_inj (B B' : ℕ → Ext Fq) (i : ℕ) (hi : i ≤ 6) (m : ℕ) (X Y : ℕ → Ext Fq) (V : View p)
    (h : ∀ b, 30 * (6 - i) ≤ b → b < 184 → trace B i m X Y V b = trace B' i m X Y V b) :
    ∀ b, 30 * (6 - i) ≤ b → b < 184 → B b = B' b := by
  induction i generalizing m X Y V with
  | zero => exact lastTrace_inj B B' X Y V _ (by omega) h
  | succ i ih =>
    unfold trace at h
    split at h
    · exact lastTrace_inj B B' X Y V _ (by omega) h
    split at h
    · rename_i r V'
      intro b hb hb'
      by_cases hlt : b < 30 * (5 - i) + 30
      · have := h b hb hb'
        rw [if_pos hlt, if_pos hlt] at this
        exact sub_right_injective this
      · refine ih (by omega) ((m + 15) / 16) (foldAt 16 X r) (foldAt 16 Y r) V' (fun b hb hb' => ?_) b (by omega) hb'
        have := h b (by omega) hb'
        rwa [if_neg (by omega), if_neg (by omega)] at this
    · exact h

/-- The claim that a fold starts from. -/
def Holds (m : ℕ) (w X Y : ℕ → Ext Fq) (Z : Ext Fq) : Prop :=
  w 0 = .of 1 ∧ (∀ s, m ≤ s → X s = 0) ∧ ∑ s ∈ range m, (w (s % 16)).ev * (X s).ev * (Y s).ev = Z.ev

theorem foldAt_node {n j : ℕ} (hn : n ≤ 16) (hj : j < n) (W : ℕ → Ext Fq) (s : ℕ) : foldAt n W (.of (j : Fq)) s = W (j + n * s) :=
  interpolate_node (by unfold q; omega) hj _
theorem sum_range_blocks {β : Type} [AddCommMonoid β] (f : ℕ → β) (n m : ℕ) :
    ∑ x ∈ range (n * m), f x = ∑ j ∈ range n, ∑ s ∈ range m, f (j + n * s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [sum_range_succ (n := m), sum_add_distrib, add_comm (n * m)]

theorem Holds.first {m : ℕ} {w X Y : ℕ → Ext Fq} {Z : Ext Fq} (h : Holds m w X Y Z) :
    Z - ∑ j ∈ range (16 - 1), (w (j + 1)).act (foldVal 16 ((m + 15) / 16) X Y (.of ((j + 1 : ℕ) : Fq))) =
      foldVal 16 ((m + 15) / 16) X Y (.of ((0 : ℕ) : Fq)) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hv (j : ℕ) (hj : j < 16) : (foldVal 16 ((m + 15) / 16) X Y (.of (j : Fq))).ev =
      ∑ s ∈ range ((m + 15) / 16), (X (j + 16 * s)).ev * (Y (j + 16 * s)).ev := by
    simp only [foldVal, Ext.ev_sum, Ext.ev_mul, foldAt_node le_rfl hj]
  have h3 : Z.ev = ∑ j ∈ range 16, (w j).ev * (foldVal 16 ((m + 15) / 16) X Y (.of (j : Fq))).ev := by
    rw [← h2, sum_subset (range_mono (show m ≤ 16 * ((m + 15) / 16) by omega))
      (fun s _ hs => by rw [h1 s (by simpa using hs)]; simp), sum_range_blocks]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [hv j hj, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [show (j + 16 * s) % 16 = j by omega, mul_assoc]
  apply Ext.ev_injective
  rw [Ext.ev_sub, h3, sum_range_succ', h0]
  simp only [Ext.ev_sum, Ext.ev_act, Ext.ev_of, map_one, one_mul, add_sub_cancel_left]

theorem Holds.next {m : ℕ} {w X Y : ℕ → Ext Fq} {Z : Ext Fq} (h : Holds m w X Y Z) (r : Ext Fq) :
    Holds ((m + 15) / 16) (fun _ => .of 1) (foldAt 16 X r) (foldAt 16 Y r) (foldVal 16 ((m + 15) / 16) X Y r) := by
  refine ⟨rfl, fun s hs => ?_, ?_⟩
  · apply Ext.ev_injective
    simp only [foldAt, interpolate, Ext.ev_sum, Ext.ev_act, Ext.ev_zero]
    exact sum_eq_zero fun j _ => by rw [h.2.1 _ (by omega)]; simp
  · simp only [foldVal, Ext.ev_sum, Ext.ev_mul, Ext.ev_of, map_one, one_mul]

/-- The masks, sixteen values at a time. -/
def blocks (τ : ℕ → Fq) (b : ℕ) : Ext Fq := .read τ (16 * b)
theorem read_three (a b c : Ext Fq) :
    let o := List.ofFn a ++ List.ofFn b ++ List.ofFn c
    Ext.read (o.getD · 0) 0 = a ∧ Ext.read (o.getD · 0) 16 = b ∧ Ext.read (o.getD · 0) 32 = c := by
  have h := getD_flatMap16 (fun u => if u = 0 then a else if u = 1 then b else c) 3
  have e : (List.range 3).flatMap (fun u => List.ofFn (if u = 0 then a else if u = 1 then b else c)) =
      List.ofFn a ++ List.ofFn b ++ List.ofFn c := by
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
  rw [e] at h
  exact ⟨funext fun k => h 0 (by omega) k, funext fun k => h 1 (by omega) k, funext fun k => h 2 (by omega) k⟩
theorem pass_endsOf (k : Plan Fq) (r : Ext Fq) (F G : ℕ → Ext Fq) (Z : Ext Fq) (V : View p) :
    (ends k r F G Z).Pass V ↔ r ≠ 0 ∧ V = [.echoed, .shown (List.ofFn (F 0) ++ List.ofFn (G 0) ++ List.ofFn Z)] ∧
      (F 0).mul (G 0) = Z := by
  unfold ends
  by_cases hr : r = 0
  · simp [hr, Plan.not_pass_stop]
  obtain ⟨h1, h2, h3⟩ := read_three (F 0) (G 0) Z
  rw [if_neg hr, pass_echo _ (by rfl)]
  simp only [pass_ends, endsMeet, h1, h2, h3]
  constructor
  · rintro ⟨V', rfl, rfl, h⟩; exact ⟨hr, rfl, h⟩
  · rintro ⟨-, rfl, h⟩; exact ⟨_, rfl, rfl, h⟩
theorem ends_open (k : Plan Fq) (r F G Z) : (ends k r F G Z).Open := by unfold ends; split <;> rfl
theorem folds_open (τ : ℕ → Fq) (k : Plan Fq) (i m w X Y Z) : (folds τ k i m w X Y Z).Open := by
  by_cases h : i = 0 ∨ m ≤ 1
  · rw [folds_last _ _ _ _ h]; rfl
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [folds_succ]; rfl
theorem foldSums_congr {n m : ℕ} {l X Y l' X' Y' : ℕ → Ext Fq} (h : ∀ u < 2 * n - 2,
    foldVal n m X Y (.of ((u + 1 : ℕ) : Fq)) - l u = foldVal n m X' Y' (.of ((u + 1 : ℕ) : Fq)) - l' u) :
    foldSums n m l X Y = foldSums n m l' X' Y' :=
  List.flatMap_congr fun u hu => by rw [h u (List.mem_range.1 hu)]

theorem lastFold_eq (τ : ℕ → Fq) (k : Plan Fq) (X Y Z) : lastFold τ k X Y Z =
    fold 2 1 0 (fun u => blocks τ (180 + u)) (withPair X (blocks τ 182)) (withPair Y (blocks τ 183)) Z (ends k) := by
  unfold lastFold blocks
  congr 1; funext u; congr 1; omega

theorem lastFold_pass {τ τ' : ℕ → Fq} {k k' : Plan Fq} {X Y X' Y' : ℕ → Ext Fq} {Z Z' : Ext Fq} {V : View p}
    (hZ : (X 0).mul (Y 0) = Z) (h : ∀ b, 180 ≤ b → b < 184 → lastTrace (blocks τ) X Y V b = lastTrace (blocks τ') X' Y' V b)
    (hp : (lastFold τ' k' X' Y' Z').Pass V) : (lastFold τ k X Y Z).Pass V := by
  rw [lastFold_eq, pass_fold _ _ (by omega) (by omega) _ _ _ _ _ _ (ends_open _)] at hp ⊢
  obtain ⟨r, V', rfl, hp⟩ := hp
  rw [pass_endsOf] at hp
  obtain ⟨hr, rfl, hE⟩ := hp
  simp only [lastTrace, hr, if_false] at h
  have hF := h 182 (by omega) (by omega)
  have hG := h 183 (by omega) (by omega)
  simp only [if_true, show ¬ (183 = 182) by omega, if_false] at hF hG
  have hE' : interpolate (2 * 2 - 1) (fun u => if u = 0 then Z - ∑ j ∈ range (2 - 1), ((0 : ℕ → Ext Fq) (j + 1)).act
      (foldVal 2 1 (withPair X (blocks τ 182)) (withPair Y (blocks τ 183)) (.of ((j + 1 : ℕ) : Fq))) else
      foldVal 2 1 (withPair X (blocks τ 182)) (withPair Y (blocks τ 183)) (.of (u : Fq))) r =
      (foldAt 2 (withPair X (blocks τ 182)) r 0).mul (foldAt 2 (withPair Y (blocks τ 183)) r 0) := by
    rw [interpolate_foldVal 2 1 (by omega) (by omega) (withPair X (blocks τ 182)) (withPair Y (blocks τ 183)) r]
    · simp only [foldVal, sum_range_one]
    · intro u _
      by_cases h0 : u = 0
      · rw [if_pos h0, h0]
        apply Ext.ev_injective
        simp only [foldVal, sum_range_one, foldAt_node (n := 2) (j := 0) (by omega) (by omega), ← hZ, Ext.ev_sub, Ext.ev_sum,
          Ext.ev_act, Pi.zero_apply, Ext.ev_zero, zero_mul, sum_const_zero, sub_zero]
        rfl
      · rw [if_neg h0]
  refine ⟨r, _, ?_, (pass_endsOf ..).2 ⟨hr, rfl, hE'.symm⟩⟩
  rw [hE', hF, hG, hE, foldSums_congr (l := fun u => blocks τ (180 + u)) (X := withPair X (blocks τ 182))
    (Y := withPair Y (blocks τ 183)) (l' := fun u => blocks τ' (180 + u)) (X' := withPair X' (blocks τ' 182))
    (Y' := withPair Y' (blocks τ' 183))]
  intro u hu
  have := h (180 + u) (by omega) (by omega)
  rwa [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left] at this

theorem Holds.last {m : ℕ} {w X Y : ℕ → Ext Fq} {Z : Ext Fq} (h : Holds m w X Y Z) (hm : m ≤ 1) : (X 0).mul (Y 0) = Z := by
  apply Ext.ev_injective
  obtain ⟨h0, h1, h2⟩ := h
  rw [← h2, Ext.ev_mul]
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · simp [h1 0 le_rfl]
  · simp [h0]

theorem folds_pass {τ τ' : ℕ → Fq} {k k' : Plan Fq} (i : ℕ) (hi : i ≤ 6) (m : ℕ) (hm : m ≤ 16 ^ i) {w w' X Y X' Y' : ℕ → Ext Fq}
    {Z Z' : Ext Fq} {V : View p} (hZ : Holds m w X Y Z)
    (h : ∀ b, 30 * (6 - i) ≤ b → b < 184 → trace (blocks τ) i m X Y V b = trace (blocks τ') i m X' Y' V b)
    (hp : (folds τ' k' i m w' X' Y' Z').Pass V) : (folds τ k i m w X Y Z).Pass V := by
  induction i generalizing m w w' X Y X' Y' Z Z' V with
  | zero =>
    rw [folds_last _ _ _ _ (.inl rfl)] at hp ⊢
    exact lastFold_pass (hZ.last (by simpa using hm)) (fun b hb hb' => h b (by omega) hb') hp
  | succ i ih =>
    by_cases hm1 : m ≤ 1
    · rw [folds_last _ _ _ _ (.inr hm1)] at hp ⊢
      refine lastFold_pass (hZ.last hm1) (fun b hb hb' => ?_) hp
      have := h b (by omega) hb'
      unfold trace at this
      rwa [if_pos hm1, if_pos hm1] at this
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    rw [folds_succ, pass_fold _ _ (by omega) (by omega) _ _ _ _ _ _ (fun _ => folds_open _ _ _ _ _)] at hp ⊢
    obtain ⟨r, V', rfl, hp⟩ := hp
    simp only [trace, hm1, if_false] at h
    have e : m + 2 + 15 = m + 17 := rfl
    refine ⟨r, V', ?_, ?_⟩
    · rw [foldSums_congr (X := X) (Y := Y) (l := fun u => Ext.read τ (16 * (30 * (5 - i) + u))) (l' := fun u => Ext.read τ' (16 * (30 * (5 - i) + u))) (X' := X') (Y' := Y')]
      intro u hu
      have := h (30 * (5 - i) + u) (by omega) (by omega)
      rwa [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this
    · rw [interpolate_foldVal 16 ((m + 17) / 16) (by omega) (by omega) X Y r]
      · refine ih (by omega) _ (by rw [pow_succ] at hm; omega) (hZ.next r) (fun b hb hb' => ?_) hp
        have := h b (by omega) hb'
        rwa [if_neg (by omega), if_neg (by omega)] at this
      · intro u _
        by_cases h0 : u = 0
        · rw [if_pos h0, h0]; exact hZ.first
        · rw [if_neg h0]
end Gyre.Engine
