import MoulinTables.Witness.Engine.KeyedRun
import MoulinTables.Statement.Engine.Forest
import MoulinTables.Statement.Sampled

/-! # A signing run on the engine as specified: the parts that name no form -/
noncomputable section
namespace MoulinTables
/-- The digests of a forest under a fixed function. -/
def Forest.eval {Tag D : Type} (h : Tag → List D → D) : Forest Tag → List D
  | .nil => []
  | .cons t b r => h t (eval h b) :: eval h r

namespace Top
open Finset Function Classical Common SeedEngine SeedEngine.Setting SeedEngine.Specified SeedEngine.Specified.Witness Opened
open Keyed.Proof (Inv)
open scoped ENNReal
variable {G : Setting} [G.Chosen] (V : Build G)

/-- The messages of an honest set-up on the terms `τ`. -/
def messages {P : Setup.Setting} (τ : P.Terms) (run : P.H → P.Id) : (O : Origin P) → Prog O.Post O.Ans Unit
  | .kem _ D => (fun _ => ()) <$> (Setup.Witness.Passing.sending τ run (D.enc (D.gen (Classical.arbitrary _)).1 (Classical.arbitrary _)).1).via
      fun c => .ask (.inl c) .ret
  | .dealer D => (fun _ => ()) <$> dealOut D τ run
/-- The set-up, and the admissions of all holders. -/
def opening (τ : V.P.Terms) (run : V.P.H → V.P.Id) : Prog V.Post Build.Post.Ans Unit := do
  (messages τ run V.O).via fun c => call (R := Build.Post.Ans) (.setup (.inl c))
  (univ : Finset G.H).toList.forM fun j => call (R := Build.Post.Ans) (.admit j (run (V.T.same j)))
/-- A call of the engine, as honest code makes it. -/
def raise : (c : G.Call) → V.Game c.Ans
  | .draw i => V.top (.draw i (V.beside i))
  | c => V.top (.run c)
/-- Each value under a seed is read from some stream. -/
def Onto : Prop := ∀ P rid U, Surjective (V.S.read P (.seed rid U))

/-- A host for the calls of the build, with `g` for `H'`, `val` for the answers of `F` on labels of the engine, and `κ` for the streams of pair keys under other labels. An event
that is possible beside this host has positive chance in the game. After the set-up the host acts as the honest parties do. -/
structure Stage (X : G.Profile) (τ : V.P.Terms) (run : V.P.H → V.P.Id) (g : (z : V.Y.Raw) → V.Y.Ans z) (val : V.S.short.Streams)
    (κ : Sym2 G.H → (x : V.S.Other) → V.S.long.Out x) where
  σ : Type
  host : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)
  (first : σ) (at' : G.Real → σ) (idle : G.Table) (beside : G.H → V.Y.Beside)
  pos : ∀ A : V.Game Prop, (∃ u, (True, u) ∈ (lawWith host A first).support) → 0 < V.chance X A
  opens : ((), at' { Real.first idle with known := some fun _ => idle }) ∈ (lawWith host ((opening V τ run).via fun z : V.Post => (call z.call : V.Game z.Ans)) first).support
  acts : ∀ c x, Inv X x ∧ x.known.isSome → lawWith host (raise V c) (at' x) = (parties' X V.I g val beside c x).map fun r => (r.1, at' r.2)
  hash : ∀ w x, lawWith host (V.top (.hash w)) (at' x) = .pure (g w, at' x)
  stream : ∀ j l y x, lawWith host (V.top (.stream j (.inr (.inl s(j, l))) y)) (at' x) = .pure (if l = j then none else some (κ s(j, l) y), at' x)

/-- **A host exists** for each function for `H'` and all answers of `F` under seeds, on a build with no corrupt party. -/
def Staged : Prop := ∀ (G : Setting) [G.Chosen] (V : Build G) (X : G.Profile) τ run g (a : (rid : G.Dg) → (U : G.Sets) → V.S.short.Ans (.inl (.seed rid U))),
  G.corrupt = ∅ → Nonempty G.H → V.P.Ok → V.T.fits τ → Injective run → Opened.Witness.loss V.O < 1 →
  ∃ val κ, (∀ rid U, val (.inl (.seed rid U)) = a rid U) ∧ Nonempty (Stage V X τ run g val κ)
/-- **The functions can be chosen** so that all requests get the name `rid`, no coin meets a node, and the program reads given values under this name. -/
def Chooses : Prop := ∀ (G : Setting) [G.Chosen] (V : Build G) (X : G.Profile) (η : ℝ) (most : ℕ) x y (rid : G.Dg) (t : G.Sets → G.Stream),
  Onto V → (∀ l, (V.S.reach l).keys ≤ most) → Fintype.card G.Sets * most ≤ Fintype.card G.Dg → Suffices X η → X.parse x = some y → y.prog.Fair →
  y.prog.nodeChance + .ofReal η < 1 → ∃ (g : (z : V.Y.Raw) → V.Y.Ans z) (a : (rid : G.Dg) → (U : G.Sets) → V.S.short.Ans (.inl (.seed rid U))),
    (∀ x, typed g (.name x) = rid) ∧ (∀ r d e, ¬ SeedEngine.Proof.Honest.Hits y.prog r (y.prog.coins r (typed g (.chain r d e)).2)) ∧
    ∀ val : V.S.short.Streams, (∀ rid U, val (.inl (.seed rid U)) = a rid U) → (values g val y.prog).table.src rid = t
/-- **Noise from long chains can cancel.** If the shares of each place sum to zero over its panel, some draws sum to given values of size at most 1, and to zero. -/
def Cancels : Prop := ∀ (n : ℕ) (d : Chains) (ι : Type) (wide : Fin (5 * 256) → Finset ι) (narrow : Fin (6 * 256) → Finset ι)
  (a₁ : ι → Fin (5 * 256) → ZMod (2 ^ n)) (a₂ : ι → Fin (6 * 256) → ZMod (2 ^ (n - 1))) (o : Vec 5 ℤ), n = 17 ∨ n = 18 → (∀ i, |o i| ≤ 1) → 7 ≤ d.first.1 → 7 ≤ d.second.1 →
  (∀ i, (wide i).Nonempty ∧ ∑ j ∈ wide i, a₁ j i = 0) → (∀ i, (narrow i).Nonempty ∧ ∑ j ∈ narrow i, a₂ j i = 0) →
  ∃ y : ι → Pair, (∀ j, y j ∈ (drawn n d (fun i => some (a₁ j i).val, fun i => some (a₂ j i).val)).support) ∧
    (∀ i, ∑ j ∈ wide i, modq (y j).1 i = modq o i) ∧ ∀ i, ∑ j ∈ narrow i, modq (y j).2 i = 0
/-- **Chains at the widths of a profile are long.** -/
def Long : Prop := ∀ (n : ℕ) (d : Chains) (m₁ m₂ : ℕ), n = 17 ∨ n = 18 → ChainsFit d → m₁ ≤ 256 → m₂ ≤ 256 →
  32 * 1183 ^ 2 ≤ m₁ * (devs n d).1 ^ 2 → 1200 ^ 2 ≤ m₂ * (devs n d).2 ^ 2 → 7 ≤ d.first.1 ∧ 7 ≤ d.second.1

end Top
end MoulinTables
