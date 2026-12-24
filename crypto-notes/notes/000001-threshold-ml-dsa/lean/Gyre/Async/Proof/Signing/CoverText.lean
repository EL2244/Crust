import Gyre.Async.Proof.Signing.CoverVals
import Gyre.Async.Statement.Game.Calls
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Base.Cover
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical Filter
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T}
variable {τ τ' : T → Place (V L) → V L}

structure CircReads (l : Filter T) (t₀ : T) (z : T → Circ Fq (V L) ℕ) : Prop where
  forms : ∀ s η m vals st, Loc l t₀ fun t => (z t).forms s η m vals st
  prods : ∀ s η vals k, Loc l t₀ fun t => (z t).prods s η vals k
  runs : ∀ s η vals st, Loc l t₀ fun t => (z t).runs s η vals st
  live : ∀ s η vals r, Loc l t₀ fun t => (z t).live s η vals r
  accepts : ∀ s η vals r, Loc l t₀ fun t => (z t).accepts s η vals r
  result : ∀ s η m vals r, Loc l t₀ fun t => (z t).result s η m vals r
  rows : ∀ s prev, Loc l t₀ fun t => (z t).rows s prev

def still (p : Setup L) (B : Com) (z : Circ Fq (V L) ℕ) (pad : ℕ → V L × V L) : Ctx Fq (V L) ℕ :=
  p.bare 0 B z pad 0
def textStrm (p : Setup L) (τ : Place (V L) → V L) (s : Sid ℕ (V L)) (b i l : ℕ) (key : V L) (u : Use) : V L :=
  τ (.stream s b i l (if p.pair s i l then key + diag (τ (.offset s b i l) 0) else key) u)
theorem textStrm_loc (p : Setup L) (hτ : ∀ x, Loc l t₀ fun t => τ t x) (s b i j key u) :
    Loc l t₀ fun t => textStrm p (τ t) s b i j key u :=
  Loc.app (fun t (a : V L) => τ t (.stream s b i j (if p.pair s i j then key + diag (a 0) else key) u))
    (hτ (.offset s b i j)) (hτ _)

theorem keys_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (s b i) : Loc l t₀ fun t => keys (τ t) s b i :=
  Loc.map fun j => (hτ (.key s b i j)).comp fun a => (List.range (s.f + 1)).map fun x => diag (nth a x)
theorem resolve_loc (hτ : ∀ x, Loc l t₀ fun t => τ t x) (o σ a) : Loc l t₀ fun t => resolve (τ t) o σ a := by
  unfold resolve
  split
  case h_2 pid s b _ N =>
    exact Loc.ite (Loc.omap (.const _) fun y => (keys_loc hτ s b y.1).comp fun ks => Act.loc pid (.deal (.deal s b ks N)))
      (.const _)
  all_goals exact .const _

theorem bared_loc (p : Setup L) (hτ : ∀ x, Loc l t₀ fun t => τ t x) (σ) : Loc l t₀ fun t => p.bared (τ t) σ := by
  refine Loc.flatMap fun y => ?_
  split
  · exact Loc.map fun _ => hτ _
  · exact .const _

def ownStrm (p : Setup L) (τ τ' : Place (V L) → V L) (s : Sid ℕ (V L)) (b i l : ℕ) (key : V L) (u : Use) : V L :=
  if p.pair s i l then τ' (.stream s b i l 0 u) else τ (.stream s b i l key u)
end Gyre.Async.Base.Cover
