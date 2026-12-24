import Hiding.Draws
import CompressedOracle.TrueRuns
/-! Lemma 15.  Definitions used: Pic, hat, Reads, weight, nf; exch, act, ten, aside, unif, apart, Rare and Small. -/
open Finset Classical Matrix QueryPcd
noncomputable section
namespace QueryPcdResults
variable {F Cu Y C Pt ι Ω M M' : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype Ω] [Fintype M] [Fintype M'] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {a : ι} {out : M → Finset ι} {n : ℕ} {u : Ix C cl Y M → ℂ}
  {X : Ω → M → Finset ι} {s : Ω → M → DB cl Y → ℂ} {η : ℝ}
/-- Sw exchanges the cells of X ω with their spare registers, and Sw' only those that are not tied. -/
def Sw (X : M → Finset ι) : (Ix C cl Y (M × DB cl Y) → ℂ) → Ix C cl Y (M × DB cl Y) → ℂ := act fun _ m => exch (X m)
def Sw' (π : Pic F Cu Y C Pt) (X : M → Finset ι) : (Ix C cl Y (M × DB cl Y) → ℂ) → Ix C cl Y (M × DB cl Y) → ℂ :=
  act fun c m => exch (X m ∩ apart cl (π.B c))
/-- (a): the draw ω has amplitude am ω, and the spare registers are uniform. -/
theorem reprogram_fresh (hu : Small π a out n u) (am : Ω → M → ℂ) (xa : ∀ ω m, a ∉ X ω m)
    (h : Rare X (fun ω m (z : DB cl Y) => am ω m * unif z) η) (η0 : 0 ≤ η) :
    nf (fun ω => Sw (X ω) (ten u fun m z => am ω m * unif z) - ten u fun m z => am ω m * unif z) ≤ 2 * √(n * η) * nr u :=
  prog_fresh hu am xa h η0
/-- (b): a run of calls ends with the history hist m f, and the history h asked the points J m h and S m h, of weight at most k. -/
theorem reprogram_calls {H : Type} [Fintype H] (hu : Small π a out n u) (hist : M → F → H) (J : M → H → Finset Pt) (S : M → H → Finset Cu)
    (inv : ∀ m f g, g ∈ π.van (J m (hist m f)) → (∀ p ∈ S m (hist m f), π.r g p = 0) → hist m (f + g) = hist m f) {k : ℕ}
    (wt : ∀ m h, π.weight cl {a} (J m h) (S m h) ≤ k) (room : n + k ≤ π.n0) (xa : ∀ ω m, a ∉ X ω m) (h : Rare X s η) (η0 : 0 ≤ η) :
    let call := fun h : H => π.hat (cl := cl) (aside (DB cl Y) (Pic.dg fun m f => hist m f = h))
    nf (fun x : Ω × H => Sw (X x.1) (call x.2 *ᵥ ten u (s x.1)) - call x.2 *ᵥ Sw (X x.1) (ten u (s x.1))) ≤ 2 * √((n + k : ℕ) * η) * nr u := by
  simpa only [inter_univ, Sw, Sw'] using prog_calls hist J S inv hu.tied wt room (fun ω m => acts_exch (X ω m)) xa h η0
/-- (c): Sw against Sw', and Sw' against a step of weight k that keeps X and the spare registers. -/
theorem reprogram_step (hu : Small π a out n u) (xa : ∀ ω m, a ∉ X ω m) (h : Rare X s η) (η0 : 0 ≤ η) :
    nf (fun ω => Sw (X ω) (ten u (s ω)) - Sw' π (X ω) (ten u (s ω))) ≤ 2 * √(n * η) * nr u ∧
    ∀ {G : F → Matrix M' M ℂ} {J S J' S' k} {X' : Ω → M' → Finset ι} {s' : Ω → M' → DB cl Y → ℂ}, π.Reads G J S J' S' →
      (∀ f, (G f)ᴴ * G f = 1) → (∀ m, π.weight cl {a} (J m) (S m) ≤ k) → n + k ≤ π.n0 → (∀ ω m, a ∉ X' ω m) →
      (∀ ω f m' m, G f m' m ≠ 0 → X' ω m' = X ω m ∧ s' ω m' = s ω m) → Rare X' s' η →
      nf (fun ω => Sw' π (X' ω) (π.hat (aside _ G) *ᵥ ten u (s ω)) - π.hat (aside _ G) *ᵥ Sw' π (X ω) (ten u (s ω))) ≤ 4 * √(k * η) * nr u :=
  ⟨by simpa only [inter_univ, Sw, Sw'] using prog_untied (fun x z => (hu.tied x z).2) (fun ω m => acts_exch (X ω m)) xa h η0,
    fun {G J S J' S' k X' s'} rd iso wt room xa' kp h' => prog_step (X := X) (X' := X') (σ := fun ω m T => exch (X ω m ∩ T))
      (σ' := fun ω m T => exch (X' ω m ∩ T)) rd iso (fun x z => (hu.tied x z).1) wt room (fun ω m => acts_exch (X ω m))
      (fun ω m => acts_exch _) xa xa' (fun ω f m' m g => ⟨by simp only [(kp ω f m' m g).1], (kp ω f m' m g).2⟩) h h' η0⟩
/-- A step of weight k keeps a state small, with k more entries. -/
theorem small_step (hu : Small π a (fun _ => {a}) n u) {G : F → Matrix M' M ℂ} {J S J' S' k} (rd : π.Reads G J S J' S')
    (wt : ∀ m, π.weight cl {a} (J m) (S m) ≤ k) (room : n + k ≤ π.n0) : Small π a (fun _ => {a}) (n + k) (π.hat G *ᵥ u) := Sm.hat hu rd wt room
end QueryPcdResults
#print axioms QueryPcdResults.reprogram_fresh
#print axioms QueryPcdResults.reprogram_calls
#print axioms QueryPcdResults.reprogram_step
#print axioms QueryPcdResults.small_step
