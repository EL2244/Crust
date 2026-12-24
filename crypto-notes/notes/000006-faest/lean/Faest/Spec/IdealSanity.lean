import Faest.Spec.IdealForgery
import Faest.Spec.IdealGuessing
/-! # Statements that fix the oracles, the budgets and the games of the ideal-cipher model -/
namespace Faest
open Prog hiding pure bind

/-- A call in one direction, then a call in the other direction on the answer. -/
def roundTrip {κ n : Nat} (c : CipherQ κ n) : Prog (Sig.empty.cipher κ n) Bool :=
  .query (.inr c) fun y => .query (.inr ⟨!c.fwd, c.key, y⟩) fun (x : BitVec n) => .pure (x == c.blk)

/-- The two directions invert each other, and each call counts once. -/
def CipherCalls : Prop := ∀ κ n (c : CipherQ κ n),
  icm (fun E => ((roundTrip c).given E).prob) = 1 ∧ ∀ p, (roundTrip c).Calls p ↔ 2 ≤ p

/-- Guessing `p` keys, by inverse calls, has advantage about `p / 2^λ` in the PRP game. -/
def PrpGuessing : Prop := ForSets fun _ C => ∀ p ≤ 2 ^ C.P.lam, ∃ B : C.Adv PrpSig Bool, B.Calls p ∧
  p / 2 ^ C.P.lam * (1 - p / 2 ^ 128) ≤
    icm (fun E => (C.withE E).prpReal (B.given E)) - icm fun E => prpIdeal (B.given E)

/-- Every forger of `ForAll` is a forger of `ForIdeal` without cipher calls, in the same two games. -/
def IdealForgers : Prop := ForSets fun _ C => ∀ (F : C.WForger) Q qs, C.WBounded F (fun _ => Q) qs →
  ∃ A, C.IBounded A Q qs 0 ∧ (∀ E pk, (A pk).given E = F pk) ∧ ∀ det,
    C.advIdeal det false A = icm (fun E => (C.withE E).advEUFWire det F) ∧
    C.advIdeal det true A = icm fun E => (C.withE E).advSUFWire det F

/-- On average over the cipher, the reductions of `EufCma` and `SufCma` obey the values that `Concrete` assumes for A2* and,
at more calls than it charges, for A3 and A4, for every forger. A reduction that searched the keys of the cipher would not. -/
def ReductionsIdeal : Prop := ForIdeal fun _ C det strong A _ qs t =>
  let F (E : C.Ciph) := (C.withE E).adapt det fun pk => (A pk).given E
  let B (E : C.Ciph) := if strong then (C.withE E).sufTreeAdv (F E) else (C.withE E).treeAdv (F E)
  icm (fun E => probROM ((B E).lift (C.withE E).treeReal)) -
    (1 + 1 / 2 ^ 10) * icm (fun E => probROM ((B E).lift (C.withE E).treeIdeal)) ≤ C.ideal.tree t qs ∧
  (C.P.em = true → icm (fun E => (C.withE E).advInj
    (if strong then (C.withE E).sufInjAdv (F E) else (C.withE E).injAdv (F E))) ≤ C.ideal.inj (C.work t (qs + 1))) ∧
  icm (fun E => (C.withE E).advSPR ((C.withE E).sprAdv (F E))) ≤ C.ideal.spr (C.work t (3 * qs + 3)) qs

/-- A call for A2 with at most `n` pairs in each set has at most `τ n` pairs in all. -/
def AllowedIsShort : Prop := ∀ (C : Ctx) n q, C.badNew n q = false → C.longNew (C.P.tau * n) q = false

/-- The game with free IVs and tweaks is at least as easy as A3. -/
def InjFreeCovers : Prop := ForSets fun _ C => C.P.em = true →
  ∀ (B : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com))) p, B.Calls p →
    ∃ B', B'.Calls p ∧ icm (fun E => (C.withE E).advInj (B.given E)) ≤ C.injFree B'

/-- Nothing lies outside the subtree of the root, and all of `c₁` outside that of a node beyond the tree. -/
def SubtreeEnds : Prop := ForSets fun _ C => ∀ E r iv, (C.withE E).corrOutside 0 r iv = 0 ∧
  ∀ α ≥ 2 * C.P.L - 1, (C.withE E).corrOutside α r iv = (C.withE E).firstCorr r iv

end Faest
