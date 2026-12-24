import Quantum.Proof.RangePlan
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.WholeTop
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Programs whose calls are answered by programs on oracles, as means under hosts -/
noncomputable section
namespace Quantum.Range
open Classical Common
open scoped ENNReal
variable {Q Z α β : Type} {R : Q → Type} {V : Z → Type} {S : Regs}

/-- D with each call x answered by the program g x. -/
def through (g : (x : Q) → Prog Z V (R x)) : Prog Q R α → Prog Z V α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => through g (k b)
  | .ask x k => (g x).bind fun r => through g (k r)
theorem pbind_assoc {γ : Type} (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_through (g : (x : Q) → Prog Z V (R x)) (D : Prog Q R α) :
    Prod.fst <$> D.serve (fun x (_ : Unit) => (·, ()) <$> g x) () = through g D := by
  induction D with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (((g x).bind _).bind _).bind _ = (g x).bind _
    rw [pbind_assoc, pbind_assoc]
    exact congrArg _ (funext ih)
/-- The host whose state is the table of the oracles below. -/
def lazyHost (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Z V (R x)) (x : Q) (T : Tab V) : PMF (R x × Tab V) :=
  lazyT ν (g x) T
theorem lawWith_lazyHost (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Z V (R x)) (D : Prog Q R α) (T : Tab V) :
    lawWith (lazyHost ν g) D T = lazyT ν (through g D) T := by
  induction D generalizing T with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b T)
  | ask x k ih =>
    refine Eq.trans ?_ (lazyT_bind (ν := ν) (g x) (fun r => through g (k r)) T).symm
    simp only [lawWith, ih, lazyHost]
theorem tsum_map (p : PMF α) (f : α → β) (φ : β → ℝ≥0∞) : ∑' b, p.map f b * φ b = ∑' a, p a * φ (f a) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a) fun b hb => by simp [hb]]
  simp
theorem mean_lazyHost (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Z V (R x)) (D : Prog Q R α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lazyHost ν g) D T (fun y => φ y.1) = ∑' a, lazy ν (through g D) T a * φ a := by
  rw [mean, lawWith_lazyHost, lazy_eq_map, tsum_map]
theorem tsum_bit (p : PMF Bool) : ∑' a, p a * (if a = true then 1 else 0) = p true := by
  rw [tsum_eq_single true fun b hb => by simp [hb]]; simp
theorem mean_le_one {σ : Type} (h : (x : Q) → σ → PMF (R x × σ)) (D : Prog Q R α) (s : σ) (φ : α × σ → ℝ≥0∞)
    (hφ : ∀ y, φ y ≤ 1) : mean h D s φ ≤ 1 :=
  (ENNReal.tsum_le_tsum fun a => mul_le_of_le_one_right' (hφ a)).trans (lawWith h D s).tsum_coe.le
/-- On fixed oracles below, the program meets the host of fixed answers. -/
theorem fixed_through (v : (z : Z) → V z) (g : (x : Q) → Prog Z V (R x)) (g' : (x : Q) → R x)
    (h : ∀ x, fixed v (g x) = .pure (g' x)) (D : Prog Q R α) :
    fixed v (through g D) = (lawWith (table g') D ()).map Prod.fst := by
  induction D with
  | ret a => simp [through, fixed, lawWith, PMF.pure_map]
  | draw p k ih => simp only [through, fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    rw [through, fixed_bind', h]
    simp only [lawWith, table, PMF.pure_bind, ih]
theorem table_congr {F : Finset Q} {g g' : (x : Q) → R x} (h : ∀ x ∈ F, g x = g' x) {D : Prog Q R α}
    (hD : Within (fun _ => Set.univ) F D) : lawWith (table g) D () = lawWith (table g') D () := by
  induction D with
  | ret a => rfl
  | draw p k ih => exact bind_congr_on fun b hb => ih b (hD.2 b hb)
  | ask x k ih =>
    simp only [lawWith, table, PMF.pure_bind, h x hD.1]
    exact ih _ (hD.2 _ trivial)

/-! ## Calls inside a finite set -/
theorem within_bind {L : (x : Q) → Set (R x)} {F : Finset Q} {p : Prog Q R α} {f : α → Prog Q R β}
    (hp : Within L F p) (hf : ∀ a, Within L F (f a)) : Within L F (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact ⟨hp.1, fun b hb => ih b (hp.2 b hb)⟩
  | ask x k ih => exact ⟨hp.1, fun r hr => ih r (hp.2 r hr)⟩
theorem within_each {L : (x : Q) → Set (R x)} {F : Finset Q} (n : ℕ) (f : Fin n → Prog Q R β)
    (h : ∀ i, Within L F (f i)) : Within L F (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact within_bind (h 0) fun _ => within_bind (ih _ fun i => h _) fun _ => trivial
theorem within_shadow {L : (x : Q) → Set (R x)} {F : Finset Q} {t : Tree S Q R α} (h : t.Within L F) (ψ : S.Basis → ℂ) :
    Within L F (t.shadow ψ) := by
  induction t generalizing ψ with
  | ret a => trivial
  | draw p k ih => exact ⟨h.1, fun b hb => ih b (h.2 b hb) ψ⟩
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr) ψ⟩
  | act m op k ih => exact ⟨Set.toFinite _, fun o _ => ih o (h o) _⟩
  | layer l f k ih =>
    exact within_bind (within_bind (within_each _ _ fun i => h.1 _) fun _ => trivial) fun v => ih h.2 _
theorem within_through {F : Finset Q} {F' : Finset Z} {g : (x : Q) → Prog Z V (R x)}
    (hg : ∀ x ∈ F, Within (fun _ => Set.univ) F' (g x)) {D : Prog Q R α} (hD : Within (fun _ => Set.univ) F D) :
    Within (fun _ => Set.univ) F' (through g D) := by
  induction D with
  | ret a => trivial
  | draw p k ih => exact ⟨hD.1, fun b hb => ih b (hD.2 b hb)⟩
  | ask x k ih => exact within_bind (hg x hD.1) fun r => ih r (hD.2 r trivial)
end Quantum.Range
