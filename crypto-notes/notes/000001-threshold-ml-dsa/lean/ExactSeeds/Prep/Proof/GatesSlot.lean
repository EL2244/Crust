import ExactSeeds.Prep.Proof.GatesChain
import ExactSeeds.Statement.Sorting
import ExactSeeds.Statement.Circuits
/-! # Gates for the mask, the trim and the tables of a slot -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Lines
open scoped BigOperators

variable {W : World} {S : Finset (Gate W)} {τ : ℕ}

/-- The fold of the mask line with the payload. -/
theorem masked {x : W.Ω → ℕ} {y : W.Ω → ℕ → Bit} {c : W.Ω → Bit} (hx : Skew S τ fun ω => bit (x ω))
    (le : ∀ ω, (x ω + 1024) / 2 ^ 10 ≤ 19) (hy : ∀ i < 11, Known S τ (y · i)) (hc : Known S τ c) :
    Builds S (29, 29) (Skew · (τ + 10) fun ω => bit (fold 10 3 (x ω + payNumber (y ω) + (c ω).val))) := by
  have hp : Flat S τ fun ω => bit (payNumber (y ω)) := fun i =>
    (Known.cond (p := i < 10) (fun h => .cond (p := i < 9) (fun _ => hy i (by omega)) fun _ => (hy 10 (by omega)).one_add)
      fun _ => .zero).congr fun ω => congrFun (Proof.bit_num ..) i
  have lt (ω) : x ω + payNumber (y ω) + (c ω).val < 20480 := by
    have := le ω
    have : payNumber (y ω) < 2 ^ 10 := Proof.num_lt ..
    have := Proof.val_le_one (c ω)
    omega
  exact (adder 14 hx hp.skew hc fun ω => (lt ω).trans (by decide)).bind fun T _ h => foldSmall h fun ω => by
    have := lt ω
    omega
/-- The trim. -/
theorem trimmed {y : W.Ω → ℕ → Bit} {ok ν : W.Ω → Bit} (hy : ∀ i < 11, Known S τ (y · i)) (hok : Known S τ ok)
    (hν : Known S τ ν) : Builds S (13, 13) fun T =>
      Known T (τ + 10) (fun ω => (Sorter.trim (ok ω) (ν ω) (y ω)).1) ∧ Known T (τ + 10) fun ω => (Sorter.trim (ok ω) (ν ω) (y ω)).2 := by
  have at' {T} (s : S ⊆ T) (i) (hi : i < 11) (n) : Known T (τ + n) (y · i) := ((hy i hi).up s).mono (Nat.le_add_right ..)
  have hZ : Makes S (τ + 7) (7, 7) fun ω => ok ω * ∏ i ∈ Ico 2 9, (1 + y ω i) :=
    ((chain 7 (f := fun ω i => 1 + y ω (2 + i)) fun i hi => (at' Subset.rfl (2 + i) (by omega) _).one_add).mul_known
      (hok.mono (Nat.le_add_right ..))).congr fun ω => by rw [mul_comm, prod_Ico_eq_prod_range]
  refine hZ.bind (c' := (6, 6)) fun T s Z => ?_
  have lone := ((Z.mul (at' s 9 (by omega) 7)).mul_known (at' s 0 (by omega) 8).one_add).mul_known (at' s 1 (by omega) 9).one_add
  have side := (Z.mul (at' s 10 (by omega) 7)).mul (Makes.known_add .one ((at' s 0 (by omega) 7).mul (at' s 1 (by omega) 7)))
  exact (lone.and side).imp fun U s' h =>
    ⟨((((hν.up (s.trans s')).mono (Nat.le_add_right ..)).add h.1).add (h.2.mono (by omega))), h.1⟩
/-- The one-hot vector of `n` digits times a bit, digit by digit. -/
theorem hots {η : W.Ω → ℕ → Bit} {ν : W.Ω → Bit} (hν : Known S τ ν) (n : ℕ) (hη : ∀ b < n, Known S (τ + b) (η · b)) :
    Builds S (2 ^ n - 1, 2 ^ n - 1) (Flat · (τ + n) fun ω k => ν ω * hot n (η ω) k) := by
  induction n with
  | zero => exact .pure fun T s k => (hν.up s).congr fun ω => by simp [hot]
  | succ n ih =>
    refine (((ih fun b hb => hη b (by omega)).seq fun T s h => .each (2 ^ n) fun k _ =>
      (h k).mul ((hη n n.lt_succ_self).up s)).mono ?_).imp fun T _ h k => ?_
    · have : 0 < 2 ^ n := by positivity
      simp only [Prod.le_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, pow_succ]
      omega
    · refine ((((h.1 k).mono (Nat.le_succ _)).mul_const (1 + bit k n)).add
        (h.2 (k % 2 ^ n) (Nat.mod_lt _ (by positivity)))).congr fun ω => ?_
      have : hot n (η ω) (k % 2 ^ n) = hot n (η ω) k :=
        prod_congr rfl fun i hi => by rw [Proof.bit_mod_of_lt _ (mem_range.1 hi)]
      dsimp only
      rw [this, hot, prod_range_succ, hot]
      ring
/-- The two tables. -/
theorem tabled {η : W.Ω → ℕ → Bit} {ν : W.Ω → Bit} (hη : Skew S τ η) (hν : Known S τ ν) : Builds S (64, 64) fun T =>
    (Flat T (τ + 12) fun ω => tableA (ν ω) (η ω)) ∧ Flat T (τ + 12) fun ω => tableB (η ω) := by
  have low := hots .one 5 fun b _ => hη b
  have high := hots (τ := τ + 5) (η := fun ω i => η ω (5 + i)) (hν.mono (Nat.le_add_right ..)) 5 fun b _ =>
    (hη (5 + b)).mono (by omega)
  have two := ((hν.mono (Nat.le_add_right _ 10)).mul (hη 10)).seq fun T s h => h.mul (((hη 5).up s).mono (by omega))
  refine ((low.and high).and two).imp fun T _ ⟨⟨b, a⟩, x, y⟩ => ⟨fun h => ?_, fun l => ((b l).mono (by omega)).congr fun ω => ?_⟩
  · have a (k) := (a k).mono (show τ + 5 + 5 ≤ τ + 12 by omega)
    have x := x.mono (show τ + 10 + 1 ≤ τ + 12 by omega)
    simp only [tableA]
    exact .cond (fun _ => ((a 0).add x).add y) fun _ => .cond (fun _ => (a 1).add y) fun _ => .cond (fun _ => a h) fun _ =>
      .cond (fun _ => x.add y) fun _ => y
  · exact (one_mul _).symm

/-- The wires of a slot, from its mask line `x`, its payload `y`, the further bit `c`, and the bits `ok` and `ν`. -/
theorem slotWires {x : W.Ω → ℕ} {y : W.Ω → ℕ → Bit} {c ok ν : W.Ω → Bit} (hx : Skew S τ fun ω => bit (x ω))
    (le : ∀ ω, (x ω + 1024) / 2 ^ 10 ≤ 19) (hy : ∀ i < 11, Known S τ (y · i)) (hc : Known S τ c) (hok : Known S τ ok)
    (hν : Known S τ ν) : Builds S (106, 106) fun T =>
      let η (ω : W.Ω) := bit (fold 10 3 (x ω + payNumber (y ω) + (c ω).val))
      (Flat T (τ + 22) fun ω => tableA (Sorter.trim (ok ω) (ν ω) (y ω)).1 (η ω)) ∧ (Flat T (τ + 22) fun ω => tableB (η ω)) ∧
        Known T (τ + 22) fun ω => (Sorter.trim (ok ω) (ν ω) (y ω)).2 :=
  (((masked hx le hy hc).and (trimmed hy hok hν)).seq fun _ _ h => tabled h.1 h.2.1).imp fun _ _ h =>
    ⟨h.2.1, h.2.2, h.1.2.2.mono (by omega)⟩
end ExactSeeds.Prep.Gates
