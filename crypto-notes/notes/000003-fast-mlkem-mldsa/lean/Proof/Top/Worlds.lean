import Proof.Top.Sound
import Spec.Real
import Proof.Twin.Fips202
/-! # One trace function for all round functions -/
namespace PQ.Top
open NistP.Edge
open Spec.Keccak (real)

/-- A round function, and external functions that satisfy the contracts for it. -/
structure World (R : Perm → String → Meaning → Prop) where
  π : Perm
  X : Outside
  Λ : Leak
  ok : ∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ

/-- The leakage with its view of the round function. -/
def sight (μ : Perm → Meaning) (π : Perm) (s : List Bytes) : List Bytes × View := (s, (μ π).view s)

/-- `Blind`, for one function. -/
def Hides (P : Program) (R : Perm → String → Meaning → Prop) (f : String) (μ : Perm → Meaning) : Prop :=
  ∀ g, Like (μ real).sig g → ∃ shown : Nat → List Val → List Bytes × View → List Event,
    ∀ w : World R, ServesWith P w.X w.Λ f { μ w.π with sig := g } fun n a s l => l = shown n a (sight μ w.π s)

/-- The premise of `whole_blind`. -/
def Settles (M : Perm → List Nat → Meaning) (t : Tree) (μ : Perm → Meaning) (g : Sig) : Prop :=
  ∃ ω : List Bytes × View → Nat → Obs, ∀ (π : Perm) i, i.map (·.length) = g.inSizes → (μ π).pre i →
    Calm (M π) (some (ω (sight μ π (Meaning.seen { μ π with sig := g } i)))) t i 0 fun c o _ => if c = 0 then (μ π).post i o else (μ π).fails i

variable {P : Program} {R R' api : Perm → String → Meaning → Prop}

theorem Settles.like {M t μ g g'} (h : Settles M t μ g) (e : g'.params = g.params) : Settles M t μ g' :=
  let ⟨ω, h⟩ := h; ⟨ω, fun π i l p => by
    simpa only [Meaning.seen, Sig.inPublic, e] using h π i (by simpa only [Sig.inSizes, e] using l) p⟩

theorem Hides.of {E : Env} {M : Perm → List Nat → Meaning} {fs f F} {μ : Perm → Meaning}
    (hE : E.All P (World.X (R := R)) World.Λ (fun w => M w.π) True) (hfs : ∀ e ∈ fs, P.funcs.lookup e.1 = some e.2)
    (hf : P.funcs.lookup f = some F) (s : ∀ g, Like (μ real).sig g → Settles M (whole E fs (μ real).sig F) μ g) : Hides P R f μ :=
  fun g like => let ⟨ω, s⟩ := s g like
    whole_blind (μ := fun w : World R => μ w.π) hE hfs hf like (fun w => sight μ w.π) ω fun w => s w.π

theorem blind_of {ι : Type} (ok : ι → Prop) (name : ι → String) (μ : ι → Perm → Meaning) (sig : ∀ i π, (μ i π).sig = (μ i real).sig)
    (one : ∀ i j g, ok i → ok j → name i = name j → Like (μ i real).sig g → Like (μ j real).sig g → μ i = μ j)
    (all : ∀ π f ν, api π f ν → ∃ i, ok i ∧ f = name i ∧ ν = μ i π) (h : ∀ i, ok i → Hides P R (name i) (μ i)) : Blind P R api := by
  classical
  have : ∀ f g, ∃ shown : Nat → List Val → List Bytes × View → List Event, ∀ i, ok i → f = name i → Like (μ i real).sig g →
      ∀ w : World R, ServesWith P w.X w.Λ f { μ i w.π with sig := g } fun n a s l => l = shown n a (sight (μ i) w.π s) := fun f g => by
    by_cases e : ∃ i, ok i ∧ f = name i ∧ Like (μ i real).sig g
    · obtain ⟨i, a, rfl, c⟩ := e
      obtain ⟨shown, k⟩ := h i a g c
      exact ⟨shown, fun j a' b' c' => one i j g a a' b' c c' ▸ k⟩
    · exact ⟨fun _ _ _ => [], fun i a b c => absurd ⟨i, a, b, c⟩ e⟩
  obtain ⟨shown, k⟩ := Classical.skolem.1 fun f => Classical.skolem.1 (this f)
  refine ⟨fun f g n a s v => shown f g n a (s, v), fun π X Λ o f ν a g like => ?_⟩
  obtain ⟨i, b, rfl, rfl⟩ := all π f ν a
  exact k _ g i b rfl (sig i π ▸ like) ⟨π, X, Λ, o⟩

theorem _root_.PQ.Blind.mono (h : Blind P R api) (k : ∀ π X Λ, (∀ f μ, R' π f μ → Obeys X f μ ∧ Shows Λ f μ) → ∀ f μ, R π f μ → Obeys X f μ ∧ Shows Λ f μ) :
    Blind P R' api := let ⟨s, h⟩ := h; ⟨s, fun π X Λ o => h π X Λ (k π X Λ o)⟩

end PQ.Top
