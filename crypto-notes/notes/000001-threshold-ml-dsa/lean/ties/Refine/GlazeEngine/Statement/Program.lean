import Refine.MoulinUnaided.Statement.Met
import Refine.Glaze.Statement.Game
import Glaze.Game.Statement.Engine
import Rust.GlazeEngine.Funs
/-! # The layout and the program of a pool

Both are the model's: the pairs, the opened squares and the rounds of Glaze.Game.OnEngine. The claims say that the code's placement is
that layout, and that its stages open the same forms in the same order, refuse the same replies and keep the model's coins, on any values
that the coordinator returns. They cover chains of up to 23 bits, and the model's games take 22. -/
noncomputable section
namespace Refine.GlazeEngine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_engine
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire hiding Request
open _root_.Glaze.Game.OnEngine (Request Kind signs coinAt)
open _root_.Moulin.Engine (Var Cell Setup)

/-! ## Places -/
variable (r : Request)
def cts : ℕ := r.span Kind.all
/-- The pool lies within the engine's caps. -/
def Fits : Prop := 0 < r.A ∧ 3 ≤ r.n ∧ cts r ≤ 176 ∧ r.pairs.length ≤ 192
/-- The code numbers the slots of all ciphertexts, and then those of all pairs. -/
def placeOf : Var → ℕ
  | .inl x => 16384 * x.1.val + x.2.val
  | .inr x => 16384 * (cts r + x.1.val) + x.2.val
def Inside : Var → Prop
  | .inl x => x.1.val < cts r
  | .inr x => x.1.val < r.pairs.length
/-- The slots of pairs that the engine opens, rising: the squares of the sources of signs. -/
def shownSlots : List (Fin 192 × Cell) :=
  ((List.finRange 192).product (List.finRange 16384)).filter fun x => ∃ k < r.A, ∃ s ∈ signs r.n, x = r.square k s
structure LaidOut (L : layout.Layout) : Prop where
  ciphertexts : L.ciphertexts.val = cts r
  pairs : L.pairs.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = r.pairs
  shown : (L.shown.val.flatMap fun x => List.range' x.start.val (x.end.val - x.start.val)) = (shownSlots r).map fun x => placeOf r (.inr x)
  tosses : L.tosses.val = 3

/-! ## The program at one holder -/
/-- A party's shares of fresh values and of products with the flag of the least party, or none at the coordinator. -/
abbrev Mine := Option (List Fp × List Fp × Bool)
/-- The shares of the coin of each attempt. -/
abbrev Kept := ℕ → Glaze.Game.Coin
abbrev Run (ω : Type) := Mine → List Fp → Steps (Kept × ω)
def holder : Mine → Holder
  | some (a, b, least) => .party (fun v => if Inside r v then (a ++ b).getD (placeOf r v) 0 else 0) least
  | none => .coordinator
/-- The opened squares, by slot, and as the first opened forms. -/
def cells (o : List Fp) (p : Fin 192) (c : Cell) : Fp := o.getD ((shownSlots r).idxOf (p, c)) 0
def first (cells : Fin 192 → Cell → Fp) : List (Moulin.Engine.Form × Fp) :=
  (shownSlots r).map fun x => (Moulin.Engine.one (.inr x), cells x.1 x.2)
/-- The model's program. It keeps the coins in the shares of the outputs. -/
def run (G : Setup) {ω : Type} (read : List (Moulin.Engine.Form × Fp) → ω) : Run ω := fun mine o => let h := holder r mine
  Runs.walk read h (fun _ => .OpenedValue) (fun out => coinAt (out.held.map h.share)) (r.program (G := G) (cells r o)) [first r (cells r o)]

/-! ## The claims -/
/-- The code's coins are the first n coins of x, in words below P. -/
def CoinsAre (v : List glaze.session.Coin) (n : ℕ) (x : Kept) : Prop :=
  v.map Glaze.coinOf = (List.range n).map (Glaze.Play.coin ∘ x) ∧ ∀ c ∈ v, Glaze.CoinWords c
variable [glaze_engine.Ext]
/-- The final check's combination of all that was opened, under the weights of any stream: the weight of each slot, and the
weighted sum of the values less the constant part. It may follow calls that wipe the shares. -/
def Weighs (p : program.Program) (seen : List (Moulin.Engine.Form × Fp)) : Prop :=
  ∀ f p', Relation.ReflTransGen (fun a b => program.Program.shed a = ok b) p p' →
    program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ y =>
      let sum := ∑ i, filled P seen.length f i • seen[i]
      y.1.val.length = 16384 * (cts r + r.pairs.length) ∧ (∀ v, Inside r v → Word y.1.val[placeOf r v]! (sum.1.1 v)) ∧
        Word y.2 (sum.2 - sum.1.2) ⦄
/-- The code's stages follow run on any returned values, and a party keeps its coins. -/
def Follows {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} (pl : place.Placement) (far : U64)
    (B : Box I pl.layout En σ) (run : Run ω) : Prop :=
  Begins pl.layout B.nf ∧ pl.layout.tosses.val = 3 ∧ gates.Gates.new pl far ⦃ s => ∀ mine p y z o,
    Began pl.layout p (started mine) → Holds B.nf B.np En.shown.length mine y z o → program.Program.take_products p y z ⦃ p =>
      Walks gates.Gates.impl.stage (fun s p x => B.Weighed p x.2 ∧
        (mine.isSome → gates.Gates.keep s p ⦃ y => CoinsAre y.val pl.attempts.val x.1 ⦄)) (run mine o) s p ⦄ ⦄
/-- **The placement is the model's layout.** It refuses just a pool with no attempt, a chain under 3 bits, or more ciphertexts or pairs than the caps. -/
def Places : Prop := Wide → ∀ (A n : Usize) far, let r : Request := ⟨n.val, A.val, far⟩
  place.Placement.new A n ⦃ o => (o.isSome ↔ Fits r) ∧ ∀ pl ∈ o, LaidOut r pl.layout ∧ pl.attempts = A ⦄
/-- **The stages are the model's program**, for any engine that reads the final check's combination from what Weighs gives. -/
def Meet : Prop := Wide → ∀ (A n : Usize) (far : U64) pl, place.Placement.new A n = ok (some pl) → n.val ≤ 23 → far.val < Moulin.P →
  let r : Request := ⟨n.val, A.val, far.val⟩
  ∀ (G : Setup) (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ read (B : Box I pl.layout En σ),
    (∀ p seen, p.layout = pl.layout → Weighs r p seen → B.Weighed p (read seen)) → Follows pl far B (run r G read)
end Refine.GlazeEngine
