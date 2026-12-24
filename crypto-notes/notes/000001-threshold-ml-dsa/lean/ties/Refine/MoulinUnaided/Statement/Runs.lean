import Refine.MoulinUnaided.Statement.Programs
import Refine.MoulinUnaided.Statement.Boxes
/-! # The programs as the sessions read them

The claims on sessions take any programs that meet the premises of Boxes. Here the model's programs are written in that
form: the rounds at one holder, on values, and the outputs as the shares that the steps after the final check read. -/
noncomputable section
namespace Refine.MoulinUnaided.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Wire
open _root_.MoulinUnaided.Layout (Kind takenBy spotAt)
open _root_.Moulin.Engine (Cell Rounds Results Setup)
open _root_.Moulin.Proof (intt)
variable {β ω : Type} (G : Setup) (k : Kind) (read : List (Moulin.Engine.Form × Fp) → ω)

/-- A party's shares of the fresh values and of the products lie in the order of places. -/
def holder : Option (List Fp × List Fp × Bool) → Holder
  | some (a, b, least) => .party (fun v => (a ++ b).getD (place k v) 0) least
  | none => .coordinator
/-- The opened products, by slot. -/
def cells (o : List Fp) (p : Fin 192) (c : Cell) : Fp := o.getD ((shownSlots k).idxOf (p, c)) 0
/-- The rounds F at the holder h. -/
def walk {G : Setup} (h : Holder) (why : List (List (Moulin.Engine.Form × Fp)) → Abort) (keep : Results → β) :
    Rounds G (Option Results) → List (List (Moulin.Engine.Form × Fp)) → Steps (β × ω)
  | .done none, seen => .done (.error (why seen))
  | .done (some o), seen => .done (.ok (keep o, read seen.flatten))
  | .step _ _ v next, seen => .round (v.map h.share) fun y => walk h why keep (next ⟨0, 0, y⟩) (seen ++ [v.zip y])
/-- The model's row of parameters. -/
def row : Size → Moulin.Proof.Row | .small => Moulin.Proof.Class.c32.row | .large => Moulin.Proof.Class.c128.row

/-! ## Outputs -/
/-- 5,895 values as 982 elements, one element and 982 elements. -/
def authOf (x : Fin 5895 → Fp) : Auth := (fun g => group x g, group x 982, fun g => group x (983 + g))
/-- The coefficients of n polynomials from their slots, which w holds from a on. -/
def unslots {S : Type} [AddCommGroup S] [Module Fp S] (n a : ℕ) (w : ℕ → S) : Vec n S :=
  fun c => intt (fun i => w (a + 256 * c.divNat + i)) c.modNat
/-- The values of the test row by coefficient, from the code's order. -/
def outSlots {S : Type} [AddCommGroup S] [Module Fp S] (w : Fin 3201 → S) : TestMask → S :=
  let v (i : ℕ) := w (.ofNat _ i)
  Sum.elim (Sum.elim (unslots 5 0 v) (unslots 6 1280 v)) (Sum.elim (unslots 1 2816 v) (Sum.elim (fun i => v (3072 + i)) fun _ => v 3200))
/-- A row with its values numbered by m. -/
def numbered {κ : Type} {w : ℕ} (m : κ ≃ Fin w) (x : Held (Fin w)) : Held κ := (x.1, x.2.1 ∘ m, x.2.2 ∘ m)
variable (h : Holder) (o : Results)
def masksOf : Auth := authOf fun i => match spotAt i with
  | .inl b => kept h o (.mask (.key b.1) (b.2.castLE (show 3 ≤ 9 by decide)))
  | .inr (.inl l) => kept h o (.key .tag l)
  | .inr (.inr b) => kept h o (.mt b)
def keyRows (j : Fin 982) : Held (Fin 3) := joined ((rowsOf h o 9 .key).held h.least j)
/-- The shares of an attempt's rows, of the values of its test row and of mw. -/
def attemptOf (a : Slot) : Shares AttemptRow.Mask × (TestMask → Fp) × (Fin 768 → Fp) :=
  let d := rowsOf h o 3 (.digit a); let t := rowsOf h o 3201 fun _ : Fin 1 => .gate a
  let c := rowsOf h o 1 (.cover a)
  ((fun | .digit g => d.share g | .test => (t.key 0, outSlots (t.share 0).2)
        | .cell => (rowsOf h o 120 fun _ : Fin 1 => .cell a).share 0,
      coords.symm fun l => c.mask (l.castLE (by norm_num)) 0, fun j => ((c.share j).1, (c.share j).2 0)),
    outSlots fun i => t.mask 0 i + if h.least then t.tie 0 i else 0,
    fun i => d.mask ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩)
def batchOf (nb : ℕ) : BatchKept :=
  (⟨0, (masksOf h o, keyRows h o, attemptOf h o), 0, 0, 0, 0, fun a =>
      let tie (i : ℕ) := (rowsOf h o 3201 fun _ : Fin 1 => .gate a).tie 0 (.ofNat _ i); (unslots 5 0 tie, unslots 6 1280 tie)⟩,
    ((List.finRange 8).product (List.finRange 4)).filter fun a => a.1.val < nb ∧ (takenBy (told o) a).isSome)
def conversionOf (ι : Fin 7) := numbered (finSumFinEquiv (m := 5 * 256) (n := 3)) ((rowsOf h o 1283 .tie).held h.least ι)
def madeOf : KeyKept :=
  ((0, 0, conversionOf h o, (rowsOf h o 3 .omega).held h.least, (rowsOf h o 2 fun _ : Fin 1 => .bits).held h.least 0,
      fun g => numbered (finSumFinEquiv (m := 5) (n := 3))
        ((rowsOf h o 8 fun i : Fin (256 * 2) => .tz (i.divNat, i.modNat)).held h.least (finProdFinEquiv g))),
    authOf fun i => told o (.Δ (spotAt i)))
def movedOf : KeyKept := ((masksOf h o, keyRows h o, conversionOf h o, (rowsOf h o 3 .omega).held h.least, 0, 0), 0)

/-! ## The three programs -/
def batchRun (nb : ℕ) (size : Size) : BatchRun ω := fun mine x => let k := Kind.batch nb; let h := holder k mine
  walk read h (fun _ => .OpenedValue) (batchOf h · nb) (rounds k G (row size) (cells k x) 0) [first k (cells k x)]
/-- A key session. Its first round needs the weights of toss 4. -/
def keyRun [Ext] (r : Moulin.Proof.Row) (why : List (List (Moulin.Engine.Form × Fp)) → Abort) (keep : Holder → Results → KeyKept) : KeyRun ω where
  masks x _ i := x.getD (k.address (k.base ((finSumFinEquiv (m := 5895) (n := 6).symm i).map spotAt id))) 0
  run mine x c := let h := holder k mine; let g (l : Fin 6) := draw P 5895 (c.stream calls (l + 1) 0)
    match walk read h why (keep h) (rounds k G r (cells k x) fun l => (g l).getD 0) [first k (cells k x)] with
    | .round v next => if ∀ l, (g l).isSome then .ok (v, next) else .error .Draw
    | .done _ => .error .OpenedValue

variable [X : Ext]
/-- The crate's programs meet the premises of the claims on sessions, for any engine that reads the final check's
combination from what Weighs gives. -/
def Meet : Prop := ∀ (G : Setup) (E ε ω : Type) (I : engine.Engine E) (En : Wire.Engine ε ω) (σ : Seat) (read : List (Moulin.Engine.Form × Fp) → ω)
    (pl : placement.Placement) (B : Box I pl.layout En σ) (k : Kind),
  (∀ p seen, p.layout = pl.layout → Weighs k p seen → B.Weighed p (read seen)) →
  (∀ nb (n : Usize) size, 1 ≤ nb → nb ≤ 8 → n.val = 4 * nb → k = .batch nb → placement.Placement.batch n = ok pl →
    BatchRuns pl B (4 * nb) size (batchRun G read nb size)) ∧
  (∀ size, k = .keygen → placement.Placement.keygen .Fips204 = ok pl →
    KeygenRuns pl B size (keyRun G k read (row size) keygenAbort madeOf)) ∧
  ∀ r, k = .reshare → placement.Placement.reshare = ok pl →
    ReshareRuns pl B (keyRun G k read r (fun _ => .OpenedValue) movedOf)
end Refine.MoulinUnaided.Runs
