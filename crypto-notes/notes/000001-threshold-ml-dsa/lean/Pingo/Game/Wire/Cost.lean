import Pingo.Statement.Claim
import Common.Tools.Calls

/-! # Pingo: weights of calls with a potential

`worst w p φ` is the largest sum, over the paths of `p`, of the weights of the calls and the value of `φ` at the result.
`Ends` bounds it for a program, and `Pays` for a program with a state, against a potential on the state. -/
noncomputable section
namespace Pingo.Game.Cost
open Classical Finset Function
open Common
open scoped ENNReal
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}

/-- The largest cost of a path. -/
def worst (w : Q → ℕ) : Prog Q R α → (α → ℝ≥0∞) → ℝ≥0∞
  | .ret a, φ => φ a
  | .draw p k, φ => ⨆ b ∈ p.support, worst w (k b) φ
  | .ask x k, φ => w x + ⨆ r, worst w (k r) φ
variable {w : Q → ℕ} {w' : Q' → ℕ}

theorem worst_bind (p : Prog Q R α) (f : α → Prog Q R β) (φ : β → ℝ≥0∞) :
    worst w (p >>= f) φ = worst w p fun a => worst w (f a) φ := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact iSup_congr fun b => iSup_congr fun _ => ih b
  | ask x k ih => exact congrArg (_ + ·) (iSup_congr ih)
theorem worst_map (p : Prog Q R α) (f : α → β) (φ : β → ℝ≥0∞) : worst w (f <$> p) φ = worst w p fun a => φ (f a) :=
  worst_bind p _ φ
theorem worst_mono (p : Prog Q R α) {φ ψ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ ψ a) : worst w p φ ≤ worst w p ψ := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact iSup₂_mono fun b _ => ih b
  | ask x k ih => exact add_le_add le_rfl (iSup_mono ih)
theorem worst_add (p : Prog Q R α) (c : ℝ≥0∞) (φ : α → ℝ≥0∞) : worst w p (fun a => c + φ a) ≤ c + worst w p φ := by
  induction p with
  | ret a => exact le_rfl
  | draw q k ih => exact iSup₂_le fun b hb => (ih b).trans (add_le_add le_rfl (le_iSup₂ (f := fun b _ => worst w (k b) φ) b hb))
  | ask x k ih =>
    refine (add_le_add le_rfl (iSup_le fun r => (ih r).trans (add_le_add le_rfl (le_iSup (fun r => worst w (k r) φ) r)))).trans ?_
    exact (add_left_comm ..).le
theorem worst_le (p : Prog Q R α) {φ ψ : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, φ a ≤ c + ψ a) : worst w p φ ≤ c + worst w p ψ :=
  (worst_mono p h).trans (worst_add p c ψ)
theorem weighs_iff (p : Prog Q R α) (n : ℕ) : Weighs w p n ↔ worst w p (fun _ => 0) ≤ n := by
  induction p generalizing n with
  | ret a => exact iff_of_true trivial zero_le
  | draw q k ih => exact (forall₂_congr fun b _ => ih b n).trans iSup₂_le_iff.symm
  | ask x k ih =>
    simp only [Weighs, worst, ih, ← iSup_le_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact (add_le_add le_rfl h').trans (by rw [← Nat.cast_add, Nat.add_sub_cancel' h])
    · intro h
      have h1 : w x ≤ n := by exact_mod_cast le_self_add.trans h
      refine ⟨h1, (ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top (w x))).1 (h.trans ?_)⟩
      rw [← Nat.cast_add, Nat.add_sub_cancel' h1]
theorem calls_iff (o : Q → Bool) (p : Prog Q R α) (n : ℕ) : Law.Calls o p n ↔ Weighs (fun x => (o x).toNat) p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw q k ih => exact forall₂_congr fun b _ => ih b n
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r _
/-- A weight below a sum of multiples of other weights. -/
theorem worst_sum (I : Finset ι) (c : ι → ℕ) (v : ι → Q → ℕ) (h : ∀ x, w x ≤ ∑ i ∈ I, c i * v i x) (p : Prog Q R α) :
    worst w p (fun _ => 0) ≤ ∑ i ∈ I, c i * worst (v i) p fun _ => 0 := by
  induction p with
  | ret a => exact zero_le
  | draw q k ih =>
    exact iSup₂_le fun b hb => (ih b).trans (sum_le_sum fun i _ =>
      mul_le_mul_right (le_iSup₂ (f := fun b _ => worst (v i) (k b) fun _ => 0) b hb) _)
  | ask x k ih =>
    simp only [worst, mul_add, sum_add_distrib]
    refine add_le_add (by exact_mod_cast h x) (iSup_le fun r => (ih r).trans (sum_le_sum fun i _ => ?_))
    exact mul_le_mul_right (le_iSup (fun r => worst (v i) (k r) fun _ => 0) r) _
/-- **A host with a potential.** -/
theorem worst_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Φ : σ → ℝ≥0∞}
    (hh : ∀ x s, worst w' (h x s) (fun r => Φ r.2) ≤ w x + Φ s) (p : Prog Q R α) (φ : α → ℝ≥0∞) (s : σ) :
    worst w' (p.serve h s) (fun r => φ r.1 + Φ r.2) ≤ worst w p φ + Φ s := by
  induction p generalizing s with
  | ret a => exact le_rfl
  | draw q k ih =>
    exact iSup₂_le fun b hb => (ih b s).trans (add_le_add (le_iSup₂ (f := fun b _ => worst w (k b) φ) b hb) le_rfl)
  | ask x k ih =>
    refine (worst_bind (h x s) _ _).le.trans ((worst_le (c := ⨆ r, worst w (k r) φ) (ψ := fun r : R x × σ => Φ r.2) _ fun r =>
      (ih r.1 r.2).trans (add_le_add (le_iSup (fun r => worst w (k r) φ) _) le_rfl)).trans ?_)
    exact (add_le_add le_rfl (hh x s)).trans (by simp only [worst]; exact le_of_eq (by ring))

theorem sum_below {n : ℕ} (B : Fin n) (a : ℕ) : ∑ i : Fin n, (if i < B then a else 0) = B * a := by
  rw [← sum_filter, sum_const, smul_eq_mul, ← Fin.card_Iio]; congr 2; ext; simp

/-! ## Programs -/
/-- On each path the weights of the calls and the value of `φ` at the result sum to at most `c`. -/
def Ends (w : Q → ℕ) (φ : α → ℕ) (p : Prog Q R α) (c : ℕ) : Prop := worst w p (fun a => φ a) ≤ c
abbrev Costs (w : Q → ℕ) (p : Prog Q R α) (c : ℕ) : Prop := Ends w (fun _ => 0) p c
theorem costs_iff (p : Prog Q R α) (n : ℕ) : Costs w p n ↔ Weighs w p n := by
  rw [weighs_iff]; simp only [Ends, Nat.cast_zero]
namespace Ends
variable {φ : α → ℕ} {ψ : β → ℕ} {a b c : ℕ}
theorem mono {p : Prog Q R α} (h : Ends w φ p a) (l : a ≤ c) : Ends w φ p c := h.trans (by exact_mod_cast l)
theorem pure {x : α} (h : φ x ≤ c) : Ends w φ (Pure.pure x : Prog Q R α) c := by
  show ((φ x : ℕ) : ℝ≥0∞) ≤ c; exact_mod_cast h
theorem zero {x : α} : Costs w (Pure.pure x : Prog Q R α) c := pure (Nat.zero_le _)
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs w p a) (hf : ∀ x, Ends w ψ (f x) b) :
    Ends w ψ (p >>= f) (a + b) := by
  unfold Ends; rw [worst_bind]
  refine (worst_le (c := b) (ψ := fun _ => (0 : ℕ)) p fun x => by simpa [Ends] using hf x).trans ?_
  exact (add_le_add le_rfl hp).trans (by push_cast; exact (add_comm ..).le)
/-- The form for a goal whose bound is given. -/
theorem seq {p : Prog Q R α} {f : α → Prog Q R β} (hp : Costs w p a) (l : a ≤ c) (hf : ∀ x, Ends w ψ (f x) (c - a)) :
    Ends w ψ (p >>= f) c := (hp.bind hf).mono (by omega)
theorem map {p : Prog Q R α} {f : α → β} (hp : Ends w (fun x => ψ (f x)) p c) : Ends w ψ (f <$> p) c := by
  unfold Ends; rw [worst_map]; exact hp
theorem cmap {p : Prog Q R α} {f : α → β} (hp : Costs w p c) : Costs w (f <$> p) c := map hp
/-- A bound on the value at the result. -/
theorem top {p : Prog Q R α} (hp : Costs w p a) (h : ∀ x, φ x ≤ b) : Ends w φ p (a + b) := by
  simpa using hp.bind (ψ := φ) fun x => pure (h x)
theorem weaken {φ' : α → ℕ} {p : Prog Q R α} (hp : Ends w φ' p a) (h : ∀ x, φ x ≤ b + φ' x) : Ends w φ p (b + a) :=
  (worst_le p (c := b) (ψ := fun x => φ' x) fun x => by exact_mod_cast h x).trans (by push_cast; exact add_le_add le_rfl hp)
theorem call (x : Q) (h : w x ≤ c) : Costs w (Common.call x : Prog Q R _) c := by
  show ((w x : ℕ) : ℝ≥0∞) + ⨆ _ : R x, ((0 : ℕ) : ℝ≥0∞) ≤ c
  simpa using h
theorem sample (p : PMF α) : Costs w (Common.sample p : Prog Q R _) c := iSup₂_le fun _ _ => zero (w := w) (R := R) (x := ())
theorem ite {e : Prop} [Decidable e] {p p' : Prog Q R α} (h : e → Ends w φ p c) (h' : ¬ e → Ends w φ p' c) :
    Ends w φ (if e then p else p') c := by split <;> [exact h ‹_›; exact h' ‹_›]
theorem dite {e : Prop} [Decidable e] {p : e → Prog Q R α} {p' : ¬ e → Prog Q R α} (h : ∀ y, Ends w φ (p y) c)
    (h' : ∀ y, Ends w φ (p' y) c) : Ends w φ (if y : e then p y else p' y) c := by split <;> [exact h ‹_›; exact h' ‹_›]
theorem elim {o : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Ends w φ p c) (h' : ∀ x, Ends w φ (f x) c) :
    Ends w φ (o.elim p f) c := by cases o; exacts [h, h' _]
theorem each_sum {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ} (h : ∀ i, Costs w (f i) (a i)) :
    Costs w (Common.each n f) (∑ i, a i) := by
  induction n with
  | zero => exact zero
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind (b := 0) fun _ => zero
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Costs w (f i) a) : Costs w (Common.each n f) (n * a) := by
  simpa using each_sum h
theorem every_sum [Fintype ι] {f : ι → Prog Q R α} {a : ι → ℕ} (h : ∀ i, Costs w (f i) (a i)) :
    Costs w (Pingo.every f) (∑ i, a i) :=
  cmap ((each_sum fun n => h _).mono ((Fintype.equivFin ι).symm.sum_comp a).le)
theorem every [Fintype ι] {f : ι → Prog Q R α} {n : ℕ} (l : Fintype.card ι ≤ n) (h : ∀ i, Costs w (f i) a) :
    Costs w (Pingo.every f) (n * a) :=
  (every_sum h).mono (by simpa using Nat.mul_le_mul_right a l)
theorem below {n : Serial} {z : α} {f : Serial → Prog Q R α} (h : ∀ i, Costs w (f i) a) : Costs w (Pingo.below n z f) (n * a) :=
  cmap (each fun _ => h _)
theorem via {g : (x : Q) → Prog Q' R' (R x)} (hg : ∀ x, Costs w' (g x) (w x)) {p : Prog Q R α} (hp : Ends w φ p c) :
    Ends w' φ (p.via g) c := by
  have := worst_serve (w := w) (w' := w') (h := fun x (s : Unit) => (·, s) <$> g x) (Φ := fun _ => 0)
    (fun x _ => by rw [worst_map]; simpa [Ends] using hg x) p (fun a => φ a) ()
  rw [serve_still, worst_map] at this
  exact le_trans (by simpa using this) hp
theorem of_calls {o : Q → Bool} {p : Prog Q R α} (h : p.Calls o c) : Costs (fun x => (o x).toNat) p c :=
  (costs_iff ..).2 ((calls_iff ..).1 h.law)
theorem scale {v : Q → ℕ} {p : Prog Q R α} (hp : Costs v p a) (h : ∀ x, w x ≤ c * v x) : Costs w p (a * c) := by
  have := worst_sum (w := w) {()} (fun _ => c) (fun _ => v) (by simpa using h) p
  simp only [Ends, sum_singleton, Nat.cast_zero] at *
  exact this.trans ((mul_le_mul_right hp _).trans (by push_cast; exact (mul_comm ..).le))
/-- A program with at most `a` calls, each of weight at most `c`. -/
theorem all {p : Prog Q R α} (hp : p.Calls (fun _ => true) a) (h : ∀ x, w x ≤ c) : Costs w p (a * c) :=
  (of_calls hp).scale (by simpa using h)
end Ends

/-! ## Programs with a state -/
/-- The weights of the calls and the rise of the potential sum to at most `c`. -/
def Pays (w : Q → ℕ) (Φ : σ → ℝ≥0∞) (x : StateT σ (Prog Q R) α) (c : ℕ) : Prop :=
  ∀ s, worst w (x s) (fun r => Φ r.2) ≤ c + Φ s
namespace Pays
variable {Φ : σ → ℝ≥0∞} {a b c : ℕ} {x y : StateT σ (Prog Q R) α}
theorem mono (h : Pays w Φ x a) (l : a ≤ c) : Pays w Φ x c := fun s => (h s).trans (add_le_add (by exact_mod_cast l) le_rfl)
theorem pure {v : α} : Pays w Φ (Pure.pure v : StateT σ (Prog Q R) α) c := fun _ => le_add_self
theorem bind {f : α → StateT σ (Prog Q R) β} (hx : Pays w Φ x a) (hf : ∀ v, Pays w Φ (f v) b) : Pays w Φ (x >>= f) (a + b) := fun s => by
  refine (worst_bind (x s) _ _).le.trans ((worst_le (c := b) (ψ := fun r : α × σ => Φ r.2) _ fun r => hf r.1 r.2).trans ?_)
  exact (add_le_add le_rfl (hx s)).trans (by push_cast; exact le_of_eq (by ring))
theorem seq {f : α → StateT σ (Prog Q R) β} (hx : Pays w Φ x a) (l : a ≤ c) (hf : ∀ v, Pays w Φ (f v) (c - a)) :
    Pays w Φ (x >>= f) c := (hx.bind hf).mono (by omega)
/-- A first part that costs nothing. -/
theorem free {f : α → StateT σ (Prog Q R) β} (hx : Pays w Φ x 0) (hf : ∀ v, Pays w Φ (f v) c) : Pays w Φ (x >>= f) c :=
  (hx.bind hf).mono (by omega)
theorem map {f : α → β} (hx : Pays w Φ x c) : Pays w Φ (f <$> x) c := by
  rw [map_eq_pure_bind]; exact hx.bind (b := 0) fun _ => pure
theorem get : Pays w Φ (MonadState.get : StateT σ (Prog Q R) σ) c := fun _ => le_add_self
theorem modify {f : σ → σ} (h : ∀ s, Φ (f s) ≤ Φ s) : Pays w Φ (_root_.modify f : StateT σ (Prog Q R) Unit) c :=
  fun s => (h s).trans le_add_self
theorem lift {p : Prog Q R α} (h : Costs w p c) : Pays w Φ (liftM p : StateT σ (Prog Q R) α) c := fun s => by
  refine (worst_bind p _ _).le.trans ((worst_le (c := Φ s) (ψ := fun _ => (0 : ℕ)) p fun v => ?_).trans ?_)
  · exact le_self_add
  · exact (add_le_add le_rfl h).trans (add_comm ..).le
theorem ite {e : Prop} [Decidable e] (h : e → Pays w Φ x c) (h' : ¬ e → Pays w Φ y c) : Pays w Φ (if e then x else y) c := by
  split <;> [exact h ‹_›; exact h' ‹_›]
theorem dite {e : Prop} [Decidable e] {x : e → StateT σ (Prog Q R) α} {y : ¬ e → StateT σ (Prog Q R) α}
    (h : ∀ v, Pays w Φ (x v) c) (h' : ∀ v, Pays w Φ (y v) c) : Pays w Φ (if v : e then x v else y v) c := by
  split <;> [exact h ‹_›; exact h' ‹_›]
theorem elim {o : Option β} {f : β → StateT σ (Prog Q R) α} (h : Pays w Φ x c) (h' : ∀ v, Pays w Φ (f v) c) :
    Pays w Φ (o.elim x f) c := by cases o; exacts [h, h' _]
theorem forM_sum {f : ι → StateT σ (Prog Q R) Unit} {a : ι → ℕ} (h : ∀ i, Pays w Φ (f i) (a i)) (l : List ι) :
    Pays w Φ (l.forM f) (l.map a).sum := by
  induction l with
  | nil => exact pure
  | cons i l ih => exact (h i).bind fun _ => ih
theorem forM {f : ι → StateT σ (Prog Q R) Unit} (h : ∀ i, Pays w Φ (f i) a) (l : List ι) : Pays w Φ (l.forM f) (l.length * a) := by
  simpa using forM_sum h l
theorem mapM {f : ι → StateT σ (Prog Q R) α} (h : ∀ i, Pays w Φ (f i) a) (l : List ι) : Pays w Φ (l.mapM f) (l.length * a) := by
  induction l with
  | nil => exact pure
  | cons i l ih =>
    rw [List.mapM_cons]
    exact ((h i).bind fun _ => ih.bind (b := 0) fun _ => pure).mono (by simp [Nat.succ_mul, add_comm])
theorem foldlM {f : α → ι → StateT σ (Prog Q R) α} (h : ∀ r i, Pays w Φ (f r i) a) (l : List ι) (r : α) :
    Pays w Φ (l.foldlM f r) (l.length * a) := by
  induction l generalizing r with
  | nil => exact pure
  | cons i l ih =>
    rw [List.foldlM_cons]
    exact ((h r i).bind ih).mono (by simp [Nat.succ_mul, add_comm])
/-- Loops over the numbers below `n`, with the bound `k` on `n`. -/
theorem forRange {n k : ℕ} (l : n ≤ k) {f : Fin n → StateT σ (Prog Q R) Unit} (h : ∀ i, Pays w Φ (f i) a) :
    Pays w Φ ((List.finRange n).forM f) (k * a) := (forM h _).mono (by simpa using Nat.mul_le_mul_right a l)
theorem mapRange {n k : ℕ} (l : n ≤ k) {f : Fin n → StateT σ (Prog Q R) α} (h : ∀ i, Pays w Φ (f i) a) :
    Pays w Φ ((List.finRange n).mapM f) (k * a) := (mapM h _).mono (by simpa using Nat.mul_le_mul_right a l)
theorem forFree {f : ι → StateT σ (Prog Q R) Unit} (h : ∀ i, Pays w Φ (f i) 0) (l : List ι) : Pays w Φ (l.forM f) c :=
  (forM h l).mono (by simp)
/-- A loop over all blocks and attempts that acts on those of a pool alone. -/
theorem forPool {n : ℕ} {B S : Fin n} {f : Fin n → Fin n → StateT σ (Prog Q R) Unit} (h : ∀ i k, Pays w Φ (f i k) a) :
    Pays w Φ ((List.finRange _).forM fun i => (List.finRange _).forM fun k => if i < B ∧ k < S then f i k else Pure.pure ())
      (B * S * a) := by
  refine (forM_sum (fun i => forM_sum (a := fun k => if i < B ∧ k < S then a else 0) (fun k => ?_) _) _).mono ?_
  · split <;> [exact h i k; exact pure]
  · simp only [← Fin.sum_univ_def, ite_and, sum_ite_irrel, sum_const_zero, sum_below, mul_assoc, le_refl]
end Pays
theorem Ends.out {φ : α → ℕ} {p : Prog Q R α} {c : ℕ} (h : Ends w φ p c) : worst w p (fun a => φ a) ≤ c := h
theorem Ends.intro {φ : α → ℕ} {p : Prog Q R α} {c : ℕ} (h : worst w p (fun a => φ a) ≤ c) : Ends w φ p c := h
theorem Pays.out {Φ : σ → ℝ≥0∞} {x : StateT σ (Prog Q R) α} {c : ℕ} (h : Pays w Φ x c) (s : σ) :
    worst w (x s) (fun r => Φ r.2) ≤ c + Φ s := h s
theorem Pays.intro {Φ : σ → ℝ≥0∞} {x : StateT σ (Prog Q R) α} {c : ℕ} (h : ∀ s, worst w (x s) (fun r => Φ r.2) ≤ c + Φ s) :
    Pays w Φ x c := h
attribute [irreducible] Ends Pays
end Pingo.Game.Cost
