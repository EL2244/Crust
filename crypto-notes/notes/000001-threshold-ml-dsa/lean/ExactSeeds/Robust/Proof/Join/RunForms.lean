import ExactSeeds.Robust.Proof.Join.RunDefs
/-! # The forms and rows of one attempt under other names -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Runs.Forms
open Classical Finset Function Common Engine
open Shares (Rg Seat Place Product Wire)
open Robust.Proof.Setup.Congr (Gated)

variable {Γ : Profile} {G : Engine Γ} {A : Mat} {s s' : G.Seen} {c : Rg}

section Fields
variable (h : nameless s' = nameless s)
include h
theorem same_tag : s'.tag = s.tag := (congrArg Seen.tag h :)
theorem same_lay : s'.lay = s.lay := (congrArg Seen.lay h :)
theorem same_got : s'.got = s.got := (congrArg Seen.got h :)
theorem same_wt : s'.wt = s.wt := (congrArg Seen.wt h :)
theorem same_z : s'.z = s.z := (congrArg Seen.z h :)
end Fields

variable (φ : ℕ → ℕ)
/-- What a party holds on an attempt, under other numbers and with another gate. -/
def renamed (s : G.Seen) (g : Name) : G.Seen :=
  { s with name := onName φ s.name, kept := onName φ s.kept, fresh := onName φ s.fresh, gate := g }
/-- A hand read under other numbers. -/
def pullHand (v : G.Hand) : G.Hand := ⟨fun c w => v.wire c (onWire φ c w), v.mask⟩
variable {φ}
theorem eq_renamed (h : nameless s' = nameless s) (n : s'.name = onName φ s.name) (k : s'.kept = onName φ s.kept)
    (f : s'.fresh = onName φ s.fresh) : s' = renamed φ s s'.gate := by
  cases s; cases s'
  cases h; cases n; cases k; cases f
  rfl

namespace Renaming
variable {g : Name} (v : G.Hand) (p : G.Store)
theorem owner (P : Part) : (renamed φ s g).owner P = onName φ (s.owner P) := by cases P <;> rfl
theorem shifts : (renamed φ s g).shifts v = s.shifts (pullHand φ v) := by funext P; cases P <;> rfl
theorem markPair (x i) : (renamed φ s g).markPair v x i = s.markPair (pullHand φ v) x i := by
  simp only [Seen.markPair, owner]; rfl
theorem pair : ∀ c x n, (renamed φ s g).pair v c x n = s.pair (pullHand φ v) c x n
  | .two, .top .., _ => rfl
  | .two, .mark x, n => markPair v x n
  | .short, .fetch x i, n => by simp only [Seen.pair, shifts, owner]; rfl
  | .short, .shift x, n => by simp only [Seen.pair, owner]; rfl
  | .long, _, _ => rfl
theorem cross (c) : (renamed φ s g).cross v c = s.cross (pullHand φ v) c := by
  funext x; simp only [Seen.cross, pair]
theorem products (e c x) : (renamed φ s g).products v e c x = s.products (pullHand φ v) e c x := by
  simp only [Seen.products, pair, cross]
theorem masked : ∀ c x, v.masked c x = (pullHand φ v).masked c x
  | .two, _ => rfl
  | .short, .fetch .. => rfl
  | .short, .shift _ => rfl
  | .long, _ => rfl
theorem line : ∀ c x, (Gated c x → g = onName φ s.gate) → (renamed φ s g).line A v c x = s.line A (pullHand φ v) c x
  | .two, .top .., _ => rfl
  | .two, .mark x, _ => by simp only [Seen.line, owner]; rfl
  | .short, .fetch .., _ => rfl
  | .short, .shift x, _ => by simp only [Seen.line, owner]; rfl
  | .long, .low k, e => by rw [e trivial]; rfl
  | .long, .band k, e => by rw [e trivial]; rfl
  | .long, .release i, _ => rfl
theorem known : ∀ c x, (renamed φ s g).known c x = s.known c x
  | .two, _ => rfl
  | .short, _ => rfl
  | .long, x => by cases x <;> rfl
theorem home : ∀ c x, (renamed φ s g).home c x = s.home c x
  | .two, x | .short, x => by cases x <;> rfl
  | .long, _ => rfl
theorem apart (c w) : (renamed φ s g).apart c (onWire φ c w) = s.apart c w := by rcases c with _ | _ | _ <;> cases w <;> rfl
theorem only (c x t) : pullHand φ ((renamed φ s g).only p c x t) = s.only (pulled φ p) c x t := by
  simp only [pullHand, Seen.only, apart, home, pulled]
theorem hand (t) : pullHand φ (p.hand (renamed φ s g) t) = (pulled φ p).hand s t := rfl
variable {x : Place Γ.σ c} (k : Gated c x → g = onName φ s.gate)
include k
theorem less (e t) : (renamed φ s g).less A p c x e t = s.less A (pulled φ p) c x e t := by
  simp only [Seen.less, line _ c x k, only, home, known, masked (φ := φ) (p.hand _ t), hand]
theorem part (e t) : (renamed φ s g).part A p e c x t = s.part A (pulled φ p) e c x t := by
  simp only [Seen.part, products, less p k, home, hand]
theorem rest (t) : (renamed φ s g).rest A p c x t = s.rest A (pulled φ p) c x t := less p k ..
theorem row (t) : (renamed φ s g).row A p c x t = s.row A (pulled φ p) c x t := by
  simp only [Seen.row, cross, rest p k, home, hand]
omit k
theorem factors {y y' : G.Test} {i} (e : y'.seen i = renamed φ (y.seen i) g) (w : (y'.seen 0).wt = (y.seen 0).wt) (t) :
    ∀ c q, y'.factors p t i c q = y.factors (pulled φ p) t i c q
  | .two, (x, n) => by simp only [Test.factors, e, w, markPair, hand]
  | .short, .inl ⟨pt, n⟩ => by simp only [Test.factors, e, w, shifts, owner, hand]; rfl
  | .short, .inr ⟨x, n⟩ => by simp only [Test.factors, e, w, owner]; rfl
end Renaming
end ExactSeeds.Robust.Join.Proof.Runs.Forms
