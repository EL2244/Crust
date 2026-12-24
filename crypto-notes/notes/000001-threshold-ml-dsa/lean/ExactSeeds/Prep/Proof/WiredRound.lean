import ExactSeeds.Prep.Proof.WiredAdd
/-! # The written rounding -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ m : ℕ}
/-- The wires of the first two steps hold their bits. -/
structure Halfway (W : World V A) (τ m : ℕ) (y : Mid V A) (x : W.Ω → Lines.Mid) : Prop where
  H0 : Holds W τ (2 * m + 1) y.H0 fun ω => (x ω).H0
  eq : Holds W τ 1 y.eq fun ω => (x ω).eq
  σ : Holds W τ (2 * m + 1) y.σ fun ω => (x ω).σ
  t0 : Holds W τ 1 y.t0 fun ω => (x ω).t0
  β : Holds W τ 2 y.β fun ω => (x ω).β
  l : ∀ i < 13, Holds W τ (2 * m + 2) (y.l i) fun ω => (x ω).l i

/-- The borrows of step 4. -/
theorem borrows_ok {l : Row V A} {z : Wire V A} {x : W.Ω → Lines.Mid} {f : W.Ω → Bit} (n : ℕ)
    (hl : ∀ i < n, Holds W τ m (l i) fun ω => (x ω).l i) (hz : Holds W τ 1 z f) (le : 1 ≤ W.cap ∧ m ≤ W.cap := by omega) :
    Builds W (borrows l z n) fun r => ∀ i ≤ n, Holds W (τ + i) 1 (r i) fun ω => (x ω).borrow (f ω) i := by
  induction n with
  | zero => exact .pure fun i hi => by obtain rfl := Nat.le_zero.1 hi; exact hz
  | succ n ih =>
    refine (ih fun i hi => hl i (by omega)).bind fun r hr =>
      ((hr n le_rfl).mul (hl n n.lt_succ_self).one_add (τ + (n + 1))).bind fun g hg => .pure fun i hi => ?_
    rcases Nat.of_le_succ hi with hi | rfl
    · rw [update_of_ne (by omega)]
      exact hr i hi
    · rw [update_self]
      exact hg
theorem borrows_cost (l : Row V A) (z : Wire V A) (n : ℕ) : Costs (borrows l z n) (n, n) := by
  induction n with
  | zero => exact .pure
  | succ n ih => exact ih.bind fun _ => Costs.mul.last

/-- Steps 3 and 4. -/
theorem lastSteps_ok {y : Mid V A} {x : W.Ω → Lines.Mid} (h : Halfway W τ m y x) (le : 2 * m + 3 ≤ W.cap := by omega) :
    Builds W (lastSteps y) fun r => Holds W (τ + 2) 1 r.flag (fun ω => (x ω).flag) ∧
      (∀ i < 4, Holds W (τ + 7) (2 * m + 3) (r.w1 i) fun ω => (x ω).w1 (x ω).z i) ∧
      Flat W (τ + 7) (2 * m + 3) r.pay fun ω => (x ω).pay (x ω).z := by
  refine (h.σ.mul (h.H0.add h.β) (τ + 1)).bind fun j hj => ?_
  refine (h.H0.two h.β h.t0 (h.H0.one_add.add h.β) (τ + 1)).bind fun g hg => ?_
  have g' : Holds W (τ + 1) (2 * m + 3) (1 + y.H0 + g + j) fun ω => (x ω).g :=
    ((h.H0.one_add.add hg).add hj).le.congr fun ω => by simp only [Mid.g]; ring
  refine (h.eq.mul g' (τ + 2)).bind fun flag hf => (hf.mul hj (τ + 3)).bind fun z hz => ?_
  refine (borrows_ok (τ := τ + 3) (m := 2 * m + 2) (f := fun ω => (x ω).z) 4 (fun i hi => (h.l i (by omega)).le) hz).bind
    fun b hb => .pure ⟨hf, fun i hi => ((h.l i (by omega)).add (hb i hi.le)).le, fun i => ?_⟩
  exact .cond (fun hi => (h.l (4 + i) (by omega)).le) fun _ => .cond (fun _ => (hb 4 le_rfl).le) fun _ =>
    .cond (fun _ => (h.σ.add hj).le) fun _ => .zero
theorem lastSteps_cost (y : Mid V A) : Costs (lastSteps y) (8, 9) :=
  (Costs.mul.bind fun _ => Costs.gate.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ => (borrows_cost _ _ 4).last).mono
    (by decide : ((1, 1) + ((1, 2) + ((1, 1) + ((1, 1) + (4, 4)))) : ℕ × ℕ) ≤ (8, 9))

/-- Steps 1 and 2. -/
theorem firstSteps_ok {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {t : Row V A} {s : W.Ω → ℕ → Bit} (ht : Skew W τ m t s)
    (le : 4 * m + 11 ≤ W.cap := by omega) :
    Builds W (firstSteps k t) (Halfway W (τ + 37 + k) m · fun ω => Lines.firstSteps k (s ω)) := by
  let H (ω : W.Ω) := Lines.add (fun i => s ω (13 + i)) (fun i => s ω (23 + i)) 0
  let ς (ω : W.Ω) := carry (fun i => s ω (13 + i)) (fun i => s ω (23 + i)) 0 k
  let u (ω : W.Ω) (i : ℕ) := s ω (13 + k + i)
  let Q (ω : W.Ω) (i : ℕ) := if i < k then 1 + s ω (23 + i) else 1
  refine (carries_ok (τ := τ + 23) (m := m) (m' := m) (mc := 0) (u := fun ω i => s ω (13 + i)) (v := fun ω i => s ω (23 + i)) k
    (fun i _ => (ht _).le) (fun i _ => (ht _).le) .zero).bind fun c ⟨hc, _⟩ => ?_
  have hH (i) (hi : i ≤ k) : Holds W (τ + 23 + k) (2 * m + 1) (t (13 + i) + t (23 + i) + c i) (H · i) :=
    (((ht _).add (ht _)).add (hc i hi)).le
  have hς : Holds W (τ + 23 + k) 1 (c k) ς := hc k le_rfl
  have hu (i) (hi : i ≤ 9 - k) : Holds W (τ + 22) m (t (13 + k + i)) (u · i) := (ht _).le
  refine (product_ok (τ := τ + 14 + k) (m := m) (u := u) (9 - k + 1) fun i _ => (ht _).le).bind fun all hall => ?_
  rw [if_neg (by omega)] at hall
  refine (hς.mul hall (τ + 24 + k)).bind fun t0 ht0 => ?_
  have hQ (i) : Holds W (τ + 24 + k + i) m (if i < k then 1 + t (23 + i) else 1) (Q · i) :=
    .cond (fun _ => (ht _).one_add.le) fun _ => .one
  refine (carries_ok (τ := τ + 24 + k) (m := m) (u := s) (v := Q) 13 (fun i _ => (ht i).le) (fun i _ => hQ i) ht0.one_add).bind
    fun c' ⟨hc', _⟩ => ?_
  refine (agrees_ok (τ := τ + 22) (m := m) (u := u) 1 (8 - k) fun i _ => (hu _ (by omega)).le).bind fun a ha => ?_
  rw [if_neg (by omega), show 1 + (8 - k) = 9 - k by omega] at ha
  refine (agrees_ok (τ := τ + 23 + k) (m := 2 * m + 1) (u := H) 1 (k - 2) fun i _ => (hH _ (by omega)).le).bind fun b hb => ?_
  rw [show 1 + (k - 2) = k - 1 by omega] at hb
  replace hb := hb.le (τ' := τ + 28 + k) (m' := 4 * m + 2) (by split_ifs <;> omega)
  have u0 := hu 0 (by omega)
  have uj := hu (9 - k) le_rfl
  have σ := hH (k - 1) (by omega)
  refine (u0.mul hς (τ + 24 + k)).bind fun p hp => ?_
  refine ((uj.one_add.add u0).two (u0.one_add.add hς) σ (((hς.one_add.add uj).add u0).add hp) (τ + 25 + k)).bind fun d hd => ?_
  refine (ha.mul hb (τ + 29 + k)).bind fun ab hab => (hab.mul hd (τ + 30 + k)).bind fun e he => .pure ?_
  exact ⟨(hH 0 (by omega)).le, he.le, σ.le, ht0.le, (hc' 13 le_rfl).one_add.le, fun i hi =>
    (((ht i).add (hQ i)).add (hc' i hi.le)).le⟩
theorem firstSteps_cost {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) (t : Row V A) : Costs (firstSteps k t) (32, 33) := by
  refine Costs.mono (c := (k, k) + ((9 - k + 1 - 1, 9 - k + 1 - 1) + ((1, 1) + ((13, 13) + ((8 - k - 1, 8 - k - 1) +
    ((k - 2 - 1, k - 2 - 1) + ((1, 1) + ((1, 2) + ((1, 1) + (1, 1)))))))))) ?_ ?_
  · refine .bind (carries_cost k) fun _ => .bind (product_cost _) fun _ => .bind .mul fun _ => .bind (carries_cost 13) fun _ => ?_
    refine .bind (agrees_cost _ _) fun _ => .bind (agrees_cost _ _) fun _ => .bind .mul fun _ => .bind .gate fun _ => ?_
    exact .bind .mul fun _ => .last .mul
  · simp only [Prod.mk_add_mk, Prod.mk_le_mk]
    omega

theorem rounding_ok {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {t : Row V A} {s : W.Ω → ℕ → Bit} (ht : Skew W τ m t s)
    (le : 4 * m + 11 ≤ W.cap := by omega) : Builds W (rounding k t) fun r =>
      Holds W (τ + 39 + k) 1 r.flag (fun ω => (Lines.firstSteps k (s ω)).flag) ∧
      (∀ i < 4, Holds W (τ + 44 + k) (2 * m + 3) (r.w1 i) fun ω => (Lines.firstSteps k (s ω)).w1 (Lines.firstSteps k (s ω)).z i) ∧
      Flat W (τ + 44 + k) (2 * m + 3) r.pay fun ω => (Lines.firstSteps k (s ω)).pay (Lines.firstSteps k (s ω)).z :=
  (firstSteps_ok h2 h6 ht).bind fun _ h => (lastSteps_ok h).imp fun _ ⟨a, b, c⟩ => ⟨a.le, fun i hi => (b i hi).le, c.le⟩
theorem rounding_cost {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) (t : Row V A) : Costs (rounding k t) (40, 42) :=
  (firstSteps_cost h2 h6 t).bind fun y => lastSteps_cost y
end ExactSeeds.Prep.Wiring
