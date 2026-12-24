import Seed.Proof.TimelockTools
import Common.Tools.Calls
/-! # Values of programs under hosts with a state, and uniform averages -/
noncomputable section
namespace Seed.Epoch
open Classical Common Finset
open scoped ENNReal
variable {Q Q' α β St St' Ω T T' X : Type} {R : Q → Type} {R' : Q' → Type}

/-- The mean pay of a program under the host h from the state s. -/
def val (h : (x : Q) → St → R x × St) (g : α → ℝ≥0∞) : Prog Q R α → St → ℝ≥0∞
  | .ret a, _ => g a
  | .draw p k, s => ∑' b, p b * val h g (k b) s
  | .ask x k, s => val h g (k (h x s).1) (h x s).2
def avg (T : Type) [Fintype T] (f : T → ℝ≥0∞) : ℝ≥0∞ := (∑ t, f t) / Fintype.card T
def ind (p : Prop) : ℝ≥0∞ := if p then 1 else 0

theorem law_val (h : (x : Q) → St → R x × St) (E : α → Prop) (p : Prog Q R α) (s : St) :
    ((lawWith (fun x s => .pure (h x s)) p s).map fun r => E r.1) True = val h (fun a => ind (E a)) p s := by
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, val, PMF.pure_map, PMF.pure_apply, ind]
    by_cases hE : E a <;> simp [hE]
  | draw q k ih => simp only [lawWith, val, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih => simp only [lawWith, val, PMF.pure_bind, ih]
theorem chance_val [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St) (s : St) (p : Prog Q R α)
    (E : α → Ω → Prop) : chance h s p (fun a ω _ => E a ω) = (avg Ω fun ω => val (h ω) (fun a => ind (E a ω)) p
        s).toReal := by
  unfold chance avg
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply, law_val (h ω) (E · ω)]
theorem val_bind (h : (x : Q) → St → R x × St) (g : β → ℝ≥0∞) (a : α) (f : α → Prog Q R β) (s : St) :
    val h g ((pure a : Prog Q R α) >>= f) s = val h g (f a) s := rfl
theorem val_call (h : (x : Q) → St → R x × St) (g : β → ℝ≥0∞) (x : Q) (f : R x → Prog Q R β) (s : St) :
    val h g (call x >>= f) s = val h g (f (h x s).1) (h x s).2 := rfl
/-- Hosts that answer alike along a relation give one value. -/
theorem val_rel {h : (x : Q) → St → R x × St} {h' : (x : Q) → St' → R x × St'} (Rel : St → St' → Prop)
    (hr : ∀ x s s', Rel s s' → (h x s).1 = (h' x s').1 ∧ Rel (h x s).2 (h' x s').2) (g : α → ℝ≥0∞) (p : Prog Q R α)
    {s s'} (r : Rel s s') : val h g p s = val h' g p s' := by
  induction p generalizing s s' with
  | ret a => rfl
  | draw q k ih => simp only [val, ih _ r]
  | ask x k ih => rw [val, val, (hr x s s' r).1]; exact ih _ (hr x s s' r).2
/-- A program served by hd under the host H. -/
theorem val_serve (H : (y : Q') → T → R' y × T) (hd : (x : Q) → St → Prog Q' R' (R x × St))
    (h : (x : Q) → St' → R x × St') (Rel : St → T → St' → Prop)
    (hr : ∀ x s t s', Rel s t s' → ∃ s₁ t₁, Rel s₁ t₁ (h x s').2 ∧ ∀ (g : α → ℝ≥0∞) (κ : R x × St → Prog Q' R' α),
      val H g (hd x s >>= κ) t = val H g (κ ((h x s').1, s₁)) t₁) (g : α → ℝ≥0∞) (p : Prog Q R α) {s t s'}
    (r : Rel s t s') : val H g (Prod.fst <$> p.serve hd s) t = val h g p s' := by
  induction p generalizing s t s' with
  | ret a => rfl
  | draw q k ih => exact congrArg tsum (funext fun b => congrArg _ (ih b r))
  | ask x k ih =>
    obtain ⟨s₁, t₁, r₁, e⟩ := hr x s t s' r
    rw [val, ← ih _ r₁, ← e g fun y => Prod.fst <$> (k y.1).serve hd y.2]
    change val H g (Prod.fst <$> (hd x s >>= fun r => (k r.1).serve hd r.2)) t = _
    rw [map_bind]

variable [Fintype T] [Fintype T']
theorem avg_congr {f g : T → ℝ≥0∞} (h : ∀ t, f t = g t) : avg T f = avg T g := by rw [funext h]
theorem avg_inst (i j : Fintype Ω) (f : Ω → ℝ≥0∞) : @avg Ω i f = @avg Ω j f := by rw [Subsingleton.elim i j]
theorem avg_const [Nonempty T] (c : ℝ≥0∞) : avg T (fun _ => c) = c := by
  rw [avg, sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_assoc,
    ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
theorem avg_prod {i : Fintype (T × T')} (f : T × T' → ℝ≥0∞) :
    @avg (T × T') i f = avg T fun a => avg T' fun b => f (a, b) := by
  obtain rfl : i = instFintypeProd T T' := Subsingleton.elim _ _
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv, ← sum_mul]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_assoc, mul_comm (_)⁻¹]
theorem avg_comm (f : T → T' → ℝ≥0∞) : (avg T fun a => avg T' fun b => f a b) = avg T' fun b => avg T fun a => f a
    b := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]
theorem avg_equiv (e : T ≃ T') (f : T' → ℝ≥0∞) : avg T (fun t => f (e t)) = avg T' f := by
  rw [avg, avg, e.sum_comp, Fintype.card_congr e]
theorem avg_draw (p : PMF β) (f : T → β → ℝ≥0∞) :
    avg T (fun t => ∑' b, p b * f t b) = ∑' b, p b * avg T fun t => f t b := by
  simp only [avg, Tree.sum_draw, div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
theorem val_unif [Nonempty T] (h : (x : Q) → St → R x × St) (g : α → ℝ≥0∞) (f : T → Prog Q R α) (s : St) :
    val h g (sample (unif T) >>= f) s = avg T fun t => val h g (f t) s := by
  change ∑' t, unif T t * val h g (f t) s = _
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, avg, ← mul_sum, div_eq_mul_inv, mul_comm]
theorem avg_fibre [Fintype X] (φ : T → X) (g : X → ℝ≥0∞) :
    avg T (fun t => g (φ t)) = ∑ x, g x * ENNReal.ofReal (share fun t => φ t = x) := by
  have : ∀ x, ENNReal.ofReal (share fun t => φ t = x) = (∑ t, ind (φ t = x)) / Fintype.card T := fun x => by
    rcases isEmpty_or_nonempty T with _ | _
    · simp [share]
    · rw [share, ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
      simp only [ind, sum_boole]
  simp only [this, avg, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_sum]
  rw [sum_comm]
  simp [ind]
/-- Maps with one law give one mean. -/
theorem avg_law [Finite X] {φ : T → X} {φ' : T' → X}
    (h : ∀ D : X → Prop, share (fun t => D (φ t)) = share fun t => D (φ' t)) (g : X → ℝ≥0∞) :
    avg T (fun t => g (φ t)) = avg T' fun t => g (φ' t) := by
  have := Fintype.ofFinite X
  rw [avg_fibre, avg_fibre]
  exact sum_congr rfl fun x _ => by rw [h (· = x)]
/-- An involution on pairs carries one mean to another. -/
theorem avg_swap [Nonempty T] [Nonempty T'] (e : T × T' → T × T') (he : e.Involutive) {f : T → ℝ≥0∞} {g : T' → ℝ≥0∞}
    (h : ∀ y, f (e y).1 = g y.2) : avg T f = avg T' g := by
  have a := avg_equiv he.toPerm fun y => f y.1
  rw [avg_prod fun y : T × T' => f y.1] at a
  simp only [avg_const, Function.Involutive.coe_toPerm, h] at a
  rw [← a, avg_prod fun y : T × T' => g y.2]
  exact avg_const (T := T) (avg T' g)
theorem avg_invol [Nonempty T'] (e : T × T' → T × T') (he : e.Involutive) (f : T → ℝ≥0∞) :
    avg T f = avg T fun t => avg T' fun c => f (e (t, c)).1 := by
  rw [← avg_prod fun y : T × T' => f (e y).1]
  exact ((avg_equiv he.toPerm fun y => f y.1).trans ((avg_prod fun y : T × T' => f y.1).trans
    (avg_congr fun b => avg_const (f b)))).symm
/-- A place of the draws, drawn again. -/
theorem avg_put [Nonempty T'] (get : T → T') (put : T → T' → T) (h1 : ∀ t c, get (put t c) = c)
    (h2 : ∀ t c, put (put t c) (get t) = t) (f : T → ℝ≥0∞) : (avg T fun t => avg T' fun c => f (put t c)) = avg T f :=
        by
  have he : Function.Involutive fun y : T × T' => (put y.1 y.2, get y.1) := fun y => by simp [h1, h2]
  rw [← avg_prod fun y : T × T' => f (put y.1 y.2)]
  exact (avg_equiv he.toPerm fun y => f y.1).trans ((avg_prod fun y : T × T' => f y.1).trans
    (avg_congr fun b => avg_const (f b)))
/-- Late sampling: while no call reads the draws t or t', their means wait. Pre marks these states. -/
theorem avg_late [Nonempty T] [Nonempty T'] {h : T → (x : Q) → St → R x × St} {h' : T' → (x : Q) → St → R x × St}
    (g : α → ℝ≥0∞) (Pre : St → Prop)
    (hs : ∀ x s, Pre s → (∃ r, Pre r.2 ∧ (∀ t, h t x s = r) ∧ ∀ t, h' t x s = r) ∨ ∀ k : R x → Prog Q R α,
      (avg T fun t => val (h t) g (k (h t x s).1) (h t x s).2) =
        avg T' fun t => val (h' t) g (k (h' t x s).1) (h' t x s).2)
    (p : Prog Q R α) {s} (hp : Pre s) : (avg T fun t => val (h t) g p s) = avg T' fun t => val (h' t) g p s := by
  induction p generalizing s with
  | ret a => simp only [val, avg_const]
  | draw q k ih => simp only [val, avg_draw, ih _ hp]
  | ask x k ih =>
    rcases hs x s hp with ⟨r, a, b, c⟩ | a
    · simp only [val, b, c]; exact ih _ a
    · exact a k
end Seed.Epoch
