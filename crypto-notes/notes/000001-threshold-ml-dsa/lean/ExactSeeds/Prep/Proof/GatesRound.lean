import ExactSeeds.Prep.Proof.Gates
import ExactSeeds.Statement.Circuits
/-! # Gates for the rounding -/
noncomputable section
namespace ExactSeeds.Prep.Gates
open Classical Finset Lines
open scoped BigOperators

variable {W : World} {S : Finset (Gate W)} {τ : ℕ}

/-- The bits of the first two steps are known. -/
structure Halfway (S : Finset (Gate W)) (τ : ℕ) (x : W.Ω → Mid) : Prop where
  H0 : Known S τ fun ω => (x ω).H0
  eq : Known S τ fun ω => (x ω).eq
  σ : Known S τ fun ω => (x ω).σ
  t0 : Known S τ fun ω => (x ω).t0
  β : Known S τ fun ω => (x ω).β
  l : ∀ i < 13, Known S τ fun ω => (x ω).l i

/-- The borrows of step 4, one gate each. -/
theorem borrows {x : W.Ω → Mid} {z : W.Ω → Bit} (n : ℕ) (hl : ∀ i < n, Known S τ fun ω => (x ω).l i) (hz : Known S τ z) :
    Builds S (n, n) fun T => ∀ i ≤ n, Known T (τ + i) fun ω => (x ω).borrow (z ω) i := by
  induction n with
  | zero => exact .pure fun T s i hi => Nat.le_zero.1 hi ▸ hz.up s
  | succ n ih =>
    refine ((ih fun i hi => hl i (by omega)).seq fun T s h =>
      (h n le_rfl).mul (((hl n n.lt_succ_self).up s).mono (Nat.le_add_right τ n)).one_add).imp ?_
    intro T _ ⟨h, k⟩ i hi
    rcases Nat.of_le_succ hi with hi | rfl
    exacts [h i hi, k]

/-- Steps 3 and 4. -/
theorem lastSteps {x : W.Ω → Mid} (h : Halfway S τ x) : Builds S (8, 9) fun T => Known T (τ + 2) (fun ω => (x ω).flag) ∧
    (∀ i < 4, Known T (τ + 7) fun ω => (x ω).w1 (x ω).z i) ∧ Flat T (τ + 7) fun ω => (x ω).pay (x ω).z := by
  have j : Makes S (τ + 1) (1, 1) fun ω => (x ω).j := h.σ.mul (h.H0.add h.β)
  have g : Makes S (τ + 1) (1, 2) fun ω => (x ω).H0 * (x ω).β + (x ω).t0 * (1 + (x ω).H0 + (x ω).β) :=
    (dot (univ : Finset Bool) (f := fun ω b => if b then (x ω).H0 else (x ω).t0)
      (g := fun ω b => if b then (x ω).β else 1 + (x ω).H0 + (x ω).β)
      (fun b _ => .cond (fun _ => h.H0) fun _ => h.t0) fun b _ => .cond (fun _ => h.β) fun _ => h.H0.one_add.add h.β).congr
      fun ω => by simp
  refine ((j.and g).bind fun T s ⟨j, g⟩ => ?_ : Builds S ((1, 1) + (1, 2) + ((1, 1) + ((1, 1) + (4, 4)))) _)
  have g' : Known T (τ + 1) fun ω => (x ω).g := ((((h.H0.up s).mono (Nat.le_succ τ)).one_add.add g).add j).congr fun ω => by
    simp only [Mid.g, Mid.j]; ring
  refine (((h.eq.up s).mono (Nat.le_succ τ)).mul g').bind fun T' s' flag => ?_
  refine (flag.mul ((j.up s').mono (Nat.le_succ _))).bind fun U s'' z => ?_
  have l (i) (hi : i < 13) : Known U τ fun ω => (x ω).l i := (h.l i hi).up (s.trans (s'.trans s''))
  refine (borrows (τ := τ + 3) (z := fun ω => (x ω).z) 4 (fun i hi => (l i (by omega)).mono (by omega)) z).imp fun U' t b => ?_
  refine ⟨flag.up (s''.trans t), fun i hi => (((l i (by omega)).up t).mono (by omega)).add ((b i hi.le).mono (by omega)),
    fun i => .cond (fun hi => ((l (4 + i) (by omega)).up t).mono (by omega)) fun _ => .cond (fun _ => b 4 le_rfl) fun _ =>
      .cond (fun _ => ?_) fun _ => .zero⟩
  exact ((h.σ.up (s.trans (s'.trans (s''.trans t)))).mono (by omega)).add ((j.up (s'.trans (s''.trans t))).mono (by omega))

/-- Steps 1 and 2. -/
theorem firstTwo {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {t : W.Ω → ℕ → Bit} (ht : Skew S τ t) :
    Builds S (32, 33) (Halfway · (τ + 37 + k) fun ω => firstSteps k (t ω)) := by
  let H (ω : W.Ω) := add (fun i => t ω (13 + i)) (fun i => t ω (23 + i)) 0
  let ς (ω : W.Ω) := carry (fun i => t ω (13 + i)) (fun i => t ω (23 + i)) 0 k
  let u (ω : W.Ω) (i : ℕ) := t ω (13 + k + i)
  have one := ripple (τ := τ + 23) (x := fun ω i => t ω (13 + i)) (y := fun ω i => t ω (23 + i)) k
    (fun i _ => (ht _).mono (by omega)) (fun i _ => (ht _).mono (by omega)) (.zero (S := S))
  refine (one.bind fun T s c => ?_ : Builds S (_ + ((9 - k, 9 - k) + (1, 1) + ((13, 13) +
    ((7 - k, 7 - k) + (k - 3, k - 3) + (1, 1) + ((1, 1) + (1, 2)) + (1, 1))))) _).mono ?_
  swap
  · simp only [Prod.mk_add_mk, Prod.mk_le_mk]
    omega
  replace ht := ht.up s
  have hH (i) (hi : i ≤ k) : Known T (τ + 23 + k) (H · i) :=
    (((ht _).mono (by omega)).add ((ht _).mono (by omega))).add ((c i hi).mono (by omega))
  have hς : Known T (τ + 23 + k) ς := c k le_rfl
  have hu (i) (hi : i ≤ 9 - k) : Known T (τ + 22) (u · i) := (ht _).mono (by omega)
  have t0 : Makes T (τ + 23 + k + 1) ((9 - k, 9 - k) + (1, 1)) fun ω => (firstSteps k (t ω)).t0 :=
    (((chain (τ := τ + 14 + k) (f := u) (9 - k + 1) fun i _ => (ht _).mono (by omega)).later (by omega)).mul_known hς).congr
      fun ω => mul_comm ..
  refine t0.bind fun T' s' t0 => ?_
  let Q (ω : W.Ω) (i : ℕ) := if i < k then 1 + t ω (23 + i) else 1
  have hQ (i) : Known T' (τ + 23 + k + 1 + i) (Q · i) :=
    .cond (fun _ => (((ht _).up s').mono (by omega)).one_add) fun _ => .one
  have two := ripple (x := t) (y := Q) 13 (fun i _ => ((ht i).up s').mono (by omega)) (fun i _ => hQ i) t0.one_add
  have a : Makes T' (τ + 28 + k) (7 - k, 7 - k) fun ω => agree (u ω) 1 (9 - k) :=
    (((agrees (τ := τ + 22) (x := u) 1 (8 - k) fun i _ => ((hu _ (by omega)).up s').mono (by omega)).later (by omega)).congr
      fun ω => by rw [show 1 + (8 - k) = 9 - k by omega]).mono (by rw [show 8 - k - 1 = 7 - k by omega])
  have b : Makes T' (τ + 28 + k) (k - 3, k - 3) fun ω => agree (H ω) 1 (k - 1) :=
    (((agrees (τ := τ + 23 + k) (x := H) 1 (k - 2) fun i _ => ((hH _ (by omega)).up s').mono (by omega)).later (by omega)).congr
      fun ω => by rw [show 1 + (k - 2) = k - 1 by omega]).mono (by rw [show k - 2 - 1 = k - 3 by omega])
  have hu' (i) (hi : i ≤ 9 - k) : Known T' (τ + 23 + k) (u · i) := ((hu i hi).up s').mono (by omega)
  have d : Makes T' (τ + 23 + k + 1 + 1) ((1, 1) + (1, 2)) fun ω => (1 + u ω (9 - k) + u ω 0) * (1 + u ω 0 + ς ω) +
      H ω (k - 1) * (1 + ς ω + u ω (9 - k) + u ω 0 + u ω 0 * ς ω) :=
    ((hu' 0 (by omega)).mul (hς.up s')).bind fun U r p => by
      have up {a} (h : Known T' (τ + 23 + k) a) : Known U (τ + 23 + k + 1) a := (h.up r).mono (Nat.le_succ _)
      have u0 := up (hu' 0 (by omega))
      have uj := up (hu' (9 - k) le_rfl)
      have ς' := up (hς.up s')
      exact (dot (univ : Finset Bool) (f := fun ω b => if b then 1 + u ω (9 - k) + u ω 0 else H ω (k - 1))
        (g := fun ω b => if b then 1 + u ω 0 + ς ω else 1 + ς ω + u ω (9 - k) + u ω 0 + u ω 0 * ς ω)
        (fun b _ => .cond (fun _ => uj.one_add.add u0) fun _ => up ((hH _ (by omega)).up s'))
        fun b _ => .cond (fun _ => u0.one_add.add ς') fun _ => ((ς'.one_add.add uj).add u0).add p).congr fun ω => by simp
  refine (two.and ((a.mul b).mul (d.later (by omega)))).imp fun U r ⟨c', e⟩ => ?_
  have s'' := s'.trans r
  exact ⟨((hH 0 (by omega)).up s'').mono (by omega), e.mono (by omega), ((hH (k - 1) (by omega)).up s'').mono (by omega),
    (t0.up r).mono (by omega), ((c' 13 le_rfl).mono (by omega)).one_add, fun i hi =>
      ((((ht i).up s'').mono (by omega)).add (((hQ i).up r).mono (by omega))).add ((c' i hi.le).mono (by omega))⟩

/-- The four steps of the rounding. -/
theorem rounding {k : ℕ} (h2 : 2 ≤ k) (h6 : k ≤ 6) {t : W.Ω → ℕ → Bit} (ht : Skew S τ t) : Builds S (40, 42) fun T =>
    Known T (τ + 39 + k) (fun ω => (firstSteps k (t ω)).flag) ∧
    (∀ i < 4, Known T (τ + 44 + k) fun ω => (firstSteps k (t ω)).w1 (firstSteps k (t ω)).z i) ∧
    Flat T (τ + 44 + k) fun ω => (firstSteps k (t ω)).pay (firstSteps k (t ω)).z :=
  ((firstTwo h2 h6 ht).bind fun _ _ h => lastSteps h).imp fun _ _ ⟨a, b, c⟩ =>
    ⟨a.mono (by omega), fun i hi => (b i hi).mono (by omega), c.mono (by omega)⟩
end ExactSeeds.Prep.Gates
