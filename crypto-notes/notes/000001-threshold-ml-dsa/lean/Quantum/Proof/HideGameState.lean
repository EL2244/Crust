import Quantum.Proof.HideGameBase
import Common.Oracle
import Common.Prog
/-! # GameHide from Core, Names, Tables and Formed

At each start state and fixed tables, Formed turns each mean into the form of Core, and Names bounds the two weights
by the means of naming programs. Tables turns the chances of the game into integrals over fixed tables, where the
naming programs' integrals are chances of naming a point of the set, each at most μ. -/
noncomputable section
namespace Quantum.Hiding.Game
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q X Z α β : Type} {R : Q → Type} {Y : X → Type} {V : Z → Type} {S : Regs}

/-- The point of a classical call. -/
def nameOf : Hide.Call Q X → Option X | .send _ => none | .ask p => some p | .look p => some p
/-- A classical call is bad if its point lies in the set. -/
def badOf (C : Hide.Host R Y V) (g : (z : Z) → V z) (s : C.σ) : Hide.Call Q X → Prop
  | .send _ => False | .ask p => fixed g (C.hit s p) = .pure true | .look p => fixed g (C.hit s p) = .pure true
theorem H_look (C : Hide.Host R Y V) (g : (z : Z) → V z) (ok : C.Ok) (b : Bool) (s : C.σ) (p : X) :
    H C g b (.look p) s = .pure (rd C g ok b s p, s) := by
  simp only [H, Hide.Host.answer, fixed_map', fixed_ev g _ (ok.1 b s p), PMF.pure_map, rd]
theorem H_same (C : Hide.Host R Y V) (g : (z : Z) → V z) (ok : C.Ok) (s : C.σ) (x : Hide.Call Q X) (hx : ¬ badOf C g s x) :
    H C g true x s = H C g false x s := by
  cases x with
  | send y => rfl
  | ask p =>
    have hp : fixed g (C.hit s p) = .pure false := (hit_bool C g ok s p).resolve_left hx
    rw [H_ask C g ok, H_ask C g ok, rd_eq C g ok s p hp]
  | look p =>
    have hp : fixed g (C.hit s p) = .pure false := (hit_bool C g ok s p).resolve_left hx
    rw [H_look C g ok, H_look C g ok, rd_eq C g ok s p hp]

/-- The bound at one start state and fixed tables. -/
theorem perState (hc : Core) (hn : Names) (hf : Formed) (C : Hide.Host R Y V) (ok : C.Ok) (g : (z : Z) → V z)
    (stem : X → X) (hstem : ∀ s p, C.hit s (stem p) = C.hit s p)
    (t : Tree S (Hide.Call Q X) (Hide.Call.Reply R Y) α) (ψ : S.Basis → ℂ) (hψ : mass ψ = 1) {J q d N : ℕ}
    (hcap : t.Caps (fun c => !c matches .send _) (Few stem · [] J) q d N) (φ : α × C.σ → ℝ≥0∞) (hφ : ∀ y, φ y ≤ 1)
    (s : C.σ) (lam : ℝ) (hlam : 0 < lam) (b : Bool) :
    mean (H C g b) (t.shadow ψ) s φ ≤ .ofReal (1 + lam) * (mean (H C g !b) (t.shadow ψ) s φ +
      ∑ c ∈ Finset.range N, mean (H C g false) (atCall (fun c => !c matches .send _) nameOf t ψ c) s (score C g)) +
      .ofReal (1 + 1 / lam) * (4 * d * ∑ c ∈ Finset.range q, ∑ i ∈ Finset.range J,
        mean (H C g false) (atSlot (fun f => pick stem f [] i) t ψ c) s (score C g)) := by
  let val : Bool → C.σ → Hide.Player R Y S.V → S.V := fun b' s f => rv C g ok b' s 0 f
  have hv : ∀ b' (f : Hide.Player R Y S.V) s, Few stem f [] J → lawWith (H C g b') f s = .pure (val b' s f, s) :=
    fun b' f s h => lawWith_few C g ok stem b' 0 f [] J s h
  have e : ∀ b', mean (H C g b') (t.shadow ψ) s φ = t.form (H C g b') (val b') φ ψ s := fun b' => by
    have := hf _ _ _ _ S t _ _ q d N (H C g b') (val b') φ ψ s hcap (fun f s h => hv b' f s h)
    rwa [hψ, ENNReal.ofReal_one, mul_one] at this
  have core := hc _ _ _ _ S t _ _ q d N (fun b' => H C g b') val (badOf C g) (fun s f => val true s f ≠ val false s f)
    φ ψ s lam b hcap hlam hφ (fun s x hx => H_same C g ok s x hx) (fun s f _ h => not_not.1 h)
  have nm := hn _ _ _ _ _ S t _ _ q d N (H C g false) (val false) (score C g) ψ s hcap (fun f s h => hv false f s h)
  have h1 := nm.1 (fun s f => val true s f ≠ val false s f) J (fun i f => pick stem f [] i) (fun s f hf hh => by
    obtain ⟨i, hi, hm⟩ := pick_hits C g ok stem hstem 0 f [] J s hf (fun _ h => absurd h (List.not_mem_nil)) hh
    exact hm.trans (Finset.single_le_sum (f := fun i => mean (H C g false) (pick stem f [] i) s (score C g))
      (fun _ _ => bot_le) (Finset.mem_range.2 hi)))
  have h2 := nm.2 (badOf C g) nameOf (fun s x hx => by
    cases x with
    | send y => exact False.elim hx
    | ask p =>
      refine ⟨rfl, ?_⟩
      show 1 ≤ fixed g (C.hit s p) true
      rw [show fixed g (C.hit s p) = .pure true from hx]; simp
    | look p =>
      refine ⟨rfl, ?_⟩
      show 1 ≤ fixed g (C.hit s p) true
      rw [show fixed g (C.hit s p) = .pure true from hx]; simp)
  rw [hψ, ENNReal.ofReal_one] at h1 h2
  simp only [mul_one] at h1 h2
  rw [e b, e (!b)]
  refine core.trans ?_
  gcongr
end Quantum.Hiding.Game
