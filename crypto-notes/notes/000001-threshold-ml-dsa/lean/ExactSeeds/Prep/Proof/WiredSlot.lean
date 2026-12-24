import ExactSeeds.Prep.Proof.WiredChain
import ExactSeeds.Prep.Proof.WiredRows
/-! # The written mask, trim and tables of a slot -/
noncomputable section
namespace ExactSeeds.Prep.Wiring
open Classical Finset Function Lines
open scoped BigOperators

variable {V A : Type} {W : World V A} {τ m u : ℕ}
/-- The fold of the mask line with the payload. -/
theorem masked_ok {x y : Row V A} {c : Wire V A} {s : W.Ω → ℕ} {g : W.Ω → ℕ → Bit} {k : W.Ω → Bit}
    (hx : Skew W τ m x fun ω => bit (s ω)) (hs : ∀ ω, (s ω + 1024) / 2 ^ 10 ≤ 19) (hy : ∀ i < 11, Holds W τ 1 (y i) (g · i))
    (hc : Holds W τ 1 c k) (le : 3 * m + 11 ≤ W.cap) :
    Builds W (masked x y c) (Skew W (τ + 10) (3 * m + 11) · fun ω => bit (fold 10 3 (s ω + payNumber (g ω) + (k ω).val))) := by
  have hp : Skew W τ 1 (below 10 fun i => if i < 9 then y i else 1 + y 10) fun ω => bit (payNumber (g ω)) := fun i =>
    (Skew.below (u := fun ω i => if i < 9 then g ω i else 1 + g ω 10) 10 (fun i _ =>
      .cond (fun _ => (hy i (by omega)).le) fun _ => (hy 10 (by omega)).one_add.le) i).congr fun ω => congrFun (Proof.bit_num ..) i
  have lt (ω) : s ω + payNumber (g ω) + (k ω).val < 20480 := by
    have := hs ω
    have : payNumber (g ω) < 2 ^ 10 := Proof.num_lt ..
    have := Proof.val_le_one (k ω)
    omega
  exact (adder_ok 14 hx hp hc fun ω => (lt ω).trans (by decide)).bind fun z hz =>
    (foldSmall_ok hz fun ω => by have := lt ω; omega).imp fun _ h => h.le
theorem masked_cost (x y : Row V A) (c : Wire V A) : Costs (masked x y c) (29, 29) := (adder_cost 14).bind fun _ => foldSmall_cost _

/-- The trim. -/
theorem trim_ok {y : Row V A} {ok ν : Wire V A} {g : W.Ω → ℕ → Bit} {a n : W.Ω → Bit} (hy : ∀ i < 11, Holds W τ 1 (y i) (g · i))
    (hok : Holds W τ u ok a) (hν : Holds W τ u ν n) (le : 1 ≤ W.cap ∧ u ≤ W.cap) : Builds W (trim ok ν y) fun z =>
      Holds W (τ + 10) (u + 2) z.1 (fun ω => (Sorter.trim (a ω) (n ω) (g ω)).1) ∧
        Holds W (τ + 10) 1 z.2 fun ω => (Sorter.trim (a ω) (n ω) (g ω)).2 := by
  refine (product_ok (τ := τ) (m := 1) (u := fun ω i => 1 + g ω (2 + i)) 7 fun i hi => (hy (2 + i) (by omega)).one_add.le).bind
    fun p hp => ?_
  replace hp : Holds W (τ + 6) 1 p fun ω => ∏ i ∈ Ico 2 9, (1 + g ω i) := Holds.congr hp fun ω => by rw [prod_Ico_eq_prod_range]
  refine (hok.mul hp (τ + 7)).bind fun Z hZ => (hZ.mul (hy 9 (by omega)) (τ + 8)).bind fun l₁ h₁ =>
    (h₁.mul (hy 0 (by omega)).one_add (τ + 9)).bind fun l₂ h₂ => (h₂.mul (hy 1 (by omega)).one_add (τ + 10)).bind fun l hl =>
    (hZ.mul (hy 10 (by omega)) (τ + 8)).bind fun s₁ k₁ => ((hy 0 (by omega)).mul (hy 1 (by omega)) (τ + 1)).bind fun s₂ k₂ =>
    (k₁.mul k₂.one_add (τ + 9)).bind fun s hs => .pure ⟨((hν.add hl).add hs).le, hl⟩
theorem trim_cost (ok ν : Wire V A) (y : Row V A) : Costs (trim ok ν y) (13, 13) :=
  ((product_cost 7).bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.bind fun _ =>
    Costs.mul.bind fun _ => Costs.mul.bind fun _ => Costs.mul.last).mono (by decide)

variable {η : Row V A} {ν : Wire V A} {e : W.Ω → ℕ → Bit} {n : W.Ω → Bit}
/-- The one-hot vector of `b` digits times a bit. -/
theorem hots_ok (hν : Holds W τ u ν n) (b : ℕ) (hη : ∀ i < b, Holds W (τ + i) m (η i) (e · i)) (le : u + b ≤ W.cap ∧ m ≤ W.cap) :
    Builds W (hots η ν b) (Flat W (τ + b) (u + b) · fun ω k => n ω * Lines.hot b (e ω) k) := by
  induction b with
  | zero => exact .pure fun k => hν.congr fun ω => by simp [Lines.hot]
  | succ b ih =>
    refine (ih (fun i hi => hη i (by omega)) (by omega)).bind fun h hh => (Builds.upTo (2 ^ b) fun k _ =>
      (hh k).mul (hη b b.lt_succ_self) (τ + (b + 1))).bind fun g hg => .pure fun k => ?_
    refine ((Holds.cond (p := bit k b = 0) (fun _ => hh k) fun _ => .zero).add
      (hg (k % 2 ^ b) (Nat.mod_lt _ (by positivity)))).le.congr fun ω => ?_
    have : Lines.hot b (e ω) (k % 2 ^ b) = Lines.hot b (e ω) k :=
      prod_congr rfl fun i hi => by rw [Proof.bit_mod_of_lt _ (mem_range.1 hi)]
    dsimp only
    rw [this, Lines.hot, prod_range_succ, ← Lines.hot]
    exact (by decide : ∀ a h x c : Bit, a * (h * (1 + x + c)) = (if c = 0 then a * h else 0) + a * h * x) _ _ _ _
theorem hots_cost (b : ℕ) : Costs (hots η ν b) (2 ^ b - 1, 2 ^ b - 1) := by
  induction b with
  | zero => exact .pure
  | succ b ih =>
    refine (ih.bind fun _ => (Costs.upTo (2 ^ b) fun _ => Costs.mul).last).mono ?_
    have : 0 < 2 ^ b := by positivity
    simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pow_succ]
    omega
/-- The two tables. -/
theorem tables_ok (hη : Skew W τ m η e) (hν : Holds W τ u ν n) (le : u + 5 ≤ W.cap ∧ m ≤ W.cap) : Builds W (tables η ν) fun t =>
    (Flat W (τ + 12) (u + 7) t.1 fun ω => tableA (n ω) (e ω)) ∧ Flat W (τ + 12) 5 t.2 fun ω => tableB (e ω) := by
  refine (hots_ok (u := 0) .one 5 (fun i _ => hη i) (by omega)).bind fun low hl =>
    (hots_ok (τ := τ + 5) (e := fun ω i => e ω (5 + i)) hν.le 5 (fun i _ => (hη (5 + i)).le) le).bind fun hi hh =>
    (hν.mul (hη 10) (τ + 11)).bind fun x hx => (hx.mul (hη 5) (τ + 12)).bind fun y hy =>
    .pure ⟨fun h => ?_, fun l => (hl l).le.congr fun ω => (one_mul _).symm⟩
  simp only [tableA]
  exact .cond (fun _ => (((hh 0).add hx).add hy).le) fun _ => .cond (fun _ => ((hh 1).add hy).le) fun _ =>
    .cond (fun _ => (hh h).le) fun _ => .cond (fun _ => (hx.add hy).le) fun _ => hy.le
theorem tables_cost (η : Row V A) (ν : Wire V A) : Costs (tables η ν) (64, 64) :=
  ((hots_cost 5).bind fun _ => (hots_cost 5).bind fun _ => Costs.mul.bind fun _ => Costs.mul.last).mono (by decide)
end ExactSeeds.Prep.Wiring
