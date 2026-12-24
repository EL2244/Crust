import Refine.GlazeJoined.Statement.Calls
import Refine.MoulinUnaided.Statement.Met
import Glaze.Joined.Statement.Engine
import Rust.GlazeJoinedPool.Funs
/-! # The layout and the program of a pool

Both are the model's: the pairs, the opened squares, the rounds, the outputs and the links of Glaze.Game.Joined.OnEngine. The claims say
that the code's placement is that layout, and that its stages open the same forms in the same order, refuse the same replies, keep the shares of
the model's outputs and open its links, on any values that the coordinator returns. -/
noncomputable section
namespace Refine.GlazeJoined.Pooled
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc glaze_joined
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Steps Engine Seat Box Walks Began Begins Holds Wide Holding started filled)
open _root_.Glaze.Game.Joined.OnEngine (Request Kind Fresh signs root)
open _root_.Moulin.Engine (Var Cell Setup)
open Refine.Glaze (fp fourOf Four)

abbrev Abort := MoulinUnaided.Wire.Abort

/-! ## Places -/
variable (r : Request)
def cts : ℕ := r.span Kind.all
/-- The code numbers the slots of all ciphertexts, and then those of all pairs. -/
def placeOf : Var → ℕ
  | .inl x => 16384 * x.1.val + x.2.val
  | .inr x => 16384 * (cts r + x.1.val) + x.2.val
def Inside : Var → Prop
  | .inl x => x.1.val < cts r
  | .inr x => x.1.val < r.pairs.length
/-- The slots of pairs that the engine opens, rising: the squares of the sources of signs. -/
def shownSlots : List (Fin 192 × Cell) :=
  ((List.finRange 192).product (List.finRange 16384)).filter fun x => ∃ k < r.A, ∃ s ∈ signs r.n r.w, x = r.square k s
structure LaidOut (L : layout.Layout) : Prop where
  ciphertexts : L.ciphertexts.val = cts r
  pairs : L.pairs.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = r.pairs
  shown : (L.shown.val.flatMap fun x => List.range' x.start.val (x.end.val - x.start.val)) = (shownSlots r).map fun x => placeOf r (.inr x)
  tosses : L.tosses.val = 3

/-! ## The program at one holder -/
abbrev Mine := Option (List Fp × List Fp × Bool)
abbrev Seen := List (Moulin.Engine.Form × Fp)
/-- What the rounds before List leave: the shares of E by coin and of mu by quartet, and what the final check reads once the links on
the sixteen columns have opened to some values. -/
structure Left (ω : Type) where
  e : List Fp
  mu : List Four
  weighed : List Fp → List Fp → ω
abbrev Run (ω : Type) := Mine → List Fp → Steps (Left ω)
def holder : Mine → Holder
  | some (a, b, least) => .party (fun v => if Inside r v then (a ++ b).getD (placeOf r v) 0 else 0) least
  | none => .coordinator
def cells (o : List Fp) (p : Fin 192) (c : Cell) : Fp := o.getD ((shownSlots r).idxOf (p, c)) 0
def first (cells : Fin 192 → Cell → Fp) : Seen := (shownSlots r).map fun x => (Moulin.Engine.one (.inr x), cells x.1 x.2)
variable {ω : Type} (read : Seen → ω)
/-- The model's rounds up to List. -/
def walk (h : Holder) (c : Fin 192 → Cell → Fp) : List (List (Fresh × ℕ)) → (Fresh × ℕ → Fp) → Seen → Steps (Left ω)
  | [], t, seen => let x := (r.held c t).map h.share
    .done (.ok ⟨(List.range r.A).map fun k => x.getD (2 * k) 0, (List.range r.G).map fun g j => x.getD (2 * (4 * g + j) + 1) 0,
      fun lam sums => read (seen ++ (r.links c t lam).zip sums)⟩)
  | l :: ls, t, seen => let v := l.map fun y => let w := r.wires c t y.2; w.carried r.n r.far r.w y.1 - w.x y.1
    .round (v.map h.share) fun y => walk h c ls (Request.note l y t) (seen ++ v.zip y)
def run : Run ω := fun mine o =>
  if ∀ k < r.A, ∀ s ∈ signs r.n r.w, root (Function.uncurry (cells r o) (r.square k s)) ≠ 0 then
    walk r read (holder r mine) (cells r o) r.plan 0 (first r (cells r o)) else .done (.error .OpenedValue)
/-- The same rounds, and then List, Toss and Link as the model has them: two rounds with no opening, whose second reply begins with the
columns, and the shares of the links. -/
def extended : Steps (Left ω) → Steps (List Fp × ω)
  | .round x next => .round x fun y => extended (next y)
  | .done (.error a) => .done (.error a)
  | .done (.ok x) => .round [] fun _ => .round [] fun lam =>
      .round ((List.range x.e.length).map fun k => x.mu[k / 4]! (Fin.ofNat 4 k) + ∑ p ∈ Finset.range 4, lam.getD (4 * p + k % 4) 0 * x.e.getD (k / 4 * 4 + p) 0)
        fun sums => .done (.ok ((List.range (2 * x.e.length)).map fun i => if i % 2 = 0 then x.e.getD (i / 2) 0 else x.mu[i / 8]! (Fin.ofNat 4 (i / 2)),
          x.weighed lam sums))

/-! ## The claims -/
/-- **These rounds are the model's program**, at each holder and on all replies. -/
def AsModel : Prop := ∀ (r : Request) (G : Setup) (ω : Type) (read : Seen → ω) mine o, let h := holder r mine
  extended (run r read mine o) =
    Runs.walk read h (fun _ => .OpenedValue) (fun out => out.held.map h.share) (r.program (G := G) (cells r o)) [first r (cells r o)]
variable [glaze_joined.Ext]
/-- The final check's combination of all that was opened, under the weights of any stream: the weight of each slot, and the
weighted sum of the values less the constant part. It may follow calls that wipe the shares. -/
def Weighs (p : program.Program) (seen : Seen) : Prop :=
  ∀ f p', Relation.ReflTransGen (fun a b => program.Program.shed a = ok b) p p' →
    program.Program.weigh p' (moulin_core.hash.opened 136#usize f) ⦃ y =>
      let sum := ∑ i, filled P seen.length f i • seen[i]
      y.1.val.length = 16384 * (cts r + r.pairs.length) ∧ (∀ v, Inside r v → Word y.1.val[placeOf r v]! (sum.1.1 v)) ∧
        Word y.2 (sum.2 - sum.1.2) ⦄
abbrev Columns := Std.Array Fours 4#usize
def columnsOf (lam : Columns) : List Fp := lam.val.flatMap (·.val.map fp)
/-- After the last stage a party keeps its shares, and the links on any columns open and are weighed. -/
def Leaves {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} {L : layout.Layout} (B : Box I L En σ) (n : ℕ) (party : Bool)
    (s : gates.Gates) (p : program.Program) (x : Left ω) : Prop :=
  x.e.length = 4 * n ∧ x.mu.length = n ∧
  (party → gates.Gates.keep s p ⦃ y => y.e.val.map fp = x.e ∧ y.mu.val.map fourOf = x.mu ∧ Words (y.e.val ++ y.mu.val.flatMap (·.val)) ⦄) ∧
  ∀ lam : Columns, Words (lam.val.flatMap (·.val)) → gates.Gates.links s p lam ⦃ p => ∀ (y : Slice U64) v, Holding y.val v → v.length = 4 * n →
    program.Program.receive p y ⦃ p => B.Weighed p (x.weighed (columnsOf lam) v) ⦄ ⦄
/-- The code's stages follow run on any returned values. -/
def Stages {E ε ω : Type} {I : engine.Engine E} {En : Engine ε ω} {σ : Seat} (pl : place.Placement) (far : U64)
    (B : Box I pl.layout En σ) (n : ℕ) (run : Run ω) : Prop :=
  Begins pl.layout B.nf ∧ pl.layout.tosses.val = 3 ∧ gates.Gates.new pl far ⦃ s => ∀ mine p y z o,
    Began pl.layout p (started mine) → Holds B.nf B.np En.shown.length mine y z o → program.Program.take_products p y z ⦃ p =>
      Walks gates.Gates.impl.stage (Leaves B n mine.isSome) (run mine o) s p ⦄ ⦄
/-- **The placement is the model's layout.** On chains of at most 23 bits, which requests keep, it refuses just a pool with no quartet, a chain under 3 bits, another comb, or more ciphertexts
or pairs than the caps. -/
def Places : Prop := Wide → ∀ (G n comb : Usize) far, n.val ≤ 23 → let r : Request := ⟨n.val, G.val, far, comb.val ≠ 64⟩
  place.Placement.new G n comb ⦃ o => (o.isSome ↔ r.Accepted ∧ (comb.val = 64 ∨ comb.val = 128)) ∧ ∀ pl ∈ o, LaidOut r pl.layout ⦄
/-- **The stages are these rounds**, for any engine that reads the final check's combination from what Weighs gives. -/
def Meet : Prop := Wide → ∀ (G n comb : Usize) (far : U64) pl, place.Placement.new G n comb = ok (some pl) → n.val ≤ 23 → far.val < Moulin.P →
  let r : Request := ⟨n.val, G.val, far.val, comb.val ≠ 64⟩
  ∀ (E ε ω : Type) (I : engine.Engine E) (En : Engine ε ω) σ read (B : Box I pl.layout En σ),
    (∀ p seen, p.layout = pl.layout → Weighs r p seen → B.Weighed p (read seen)) → Stages pl far B G.val (run r read)
end Refine.GlazeJoined.Pooled
