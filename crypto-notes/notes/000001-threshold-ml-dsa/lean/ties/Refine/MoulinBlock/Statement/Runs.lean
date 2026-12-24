import Refine.MoulinBlock.Statement.Programs
import Refine.MoulinBlock.Statement.Sessions
import Refine.MoulinUnaided.Statement.Runs
/-! # The program as the session reads it

The claims on a block take any program that meets BlockRuns. Here the model's program is written in that form: the rounds at
one holder, on values, and the outputs as the shares that the steps after the final check read. These shares are the ones
that Block.Joined hands the scheme. -/
noncomputable section
namespace Refine.MoulinBlock.Runs
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_mpc moulin_block
open Refine.MoulinUnaided (joined)
open Refine.MoulinUnaided.Wire (Steps Calls calls Seat Box Wide)
open Refine.MoulinUnaided.Runs (authOf unslots outSlots)
open _root_.MoulinUnaided (Auth AttemptRow TestMask Held)
open _root_.Block.Joined (Tn)
open _root_.Block.Joined.Layout (placing spotAt coinOf signsOf)
open _root_.MoulinBlock.Engine (Form Cell Results Setup)
variable {β ω : Type} (G : Setup) (read : List (Form × Fp) → ω)

/-- A party's shares of the fresh values and of the products lie in the order of places. -/
def holder : Option (List Fp × List Fp × Bool) → Holder
  | some (a, b, least) => .party (fun v => (a ++ b).getD (place .block v) 0) least
  | none => .coordinator
/-- The opened products, by slot. -/
def cells (o : List Fp) (p : Fin 728) (c : Cell) : Fp := o.getD ((shownSlots .block).idxOf (p, c)) 0
/-- The rounds F at the holder h. -/
def walk {G : Setup} (h : Holder) (keep : Results → β) :
    _root_.MoulinBlock.Engine.Rounds G (Option Results) → List (Form × Fp) → Steps (β × ω)
  | .done none, _ => .done (.error .OpenedValue)
  | .done (some o), seen => .done (.ok (keep o, read seen))
  | .step _ _ v next, seen => .round (v.map h.share) fun y => walk h keep (next ⟨0, 0, y⟩) (seen ++ v.zip y)
variable (h : Holder) (o : Results)
def masksOf : Auth := authOf fun i => match spotAt i with
  | .inl b => kept h o (.mask (.key b.1) (b.2.castLE (show 3 ≤ 9 by decide)))
  | .inr (.inl l) => kept h o (.key .tag l)
  | .inr (.inr b) => kept h o (.mt b)
def keyRows (j : Fin 982) : Held (Fin 3) := joined ((rowsOf h o 9 .key).held h.least j)
/-- The shares of an attempt's rows, of the values of its test row and of mw. -/
def attemptOf (a : Tn) : Shares AttemptRow.Mask × (TestMask → Fp) × (Fin 768 → Fp) :=
  let d := rowsOf h o 3 (.digit a); let t := rowsOf h o 3201 fun _ : Fin 1 => .gate a
  let c := rowsOf h o 1 (.cover a)
  ((fun | .digit g => d.share g | .test => (t.key 0, outSlots (t.share 0).2)
        | .cell => (rowsOf h o 120 fun _ : Fin 1 => .cell a).share 0,
      coords.symm fun l => c.mask (l.castLE (by norm_num)) 0, fun j => ((c.share j).1, (c.share j).2 0)),
    outSlots fun i => t.mask 0 i + if h.least then t.tie 0 i else 0,
    fun i => d.mask ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩)
variable [set : Grade]
def blockOf : BlockKept :=
  (⟨0, (masksOf h o, keyRows h o, attemptOf h o), 0, 0, 0, 0, fun a =>
      let tie (i : ℕ) := (rowsOf h o 3201 fun _ : Fin 1 => .gate a).tie 0 (.ofNat _ i); (unslots 5 0 tie, unslots 6 1280 tie)⟩,
    live o)
/-- The program under the signs that the calls O read from toss 1. -/
def blockRun (O : Calls) : BlockRun ω := fun t mine x => let h := holder mine
  walk read h (blockOf h ·) (rounds G (_root_.MoulinUnaided.Joined.rowOf set.size) (cells x) (signsIn O t)) (first .block (cells x))

omit set in
/-- This layout and these rounds are those of a block in Block.Joined. What a holder keeps of them is what that game hands the
scheme, and the coin that it names is the list of signs that the rounds read. -/
def Outputs : Prop := ∀ [set : Grade] Z C R (t : Block.Joined.Job Z C R) S home no K h o, t.kind = .batch S home no K →
  let b := blockOf h o; let m := Block.Joined.batchOf h.least t (told o) (kept h o)
  Block.Joined.layout t = (placing .block).layout .block (_root_.MoulinUnaided.Joined.rowOf set.size) none ∧
    (∀ x g y, (Block.Joined.layout t).run x g y = rounds _ (_root_.MoulinUnaided.Joined.rowOf set.size) x y) ∧
    (∀ a, a ∈ b.2 ↔ Block.Joined.Live t (told o) a) ∧
    (∀ a ∈ b.2, b.1.pub a = Block.Joined.pubOf t (told o) a) ∧
    ∀ G r x y, Leads (rounds G r x y) o → coinOf o.told = signsOf y ∧ b.1.batch.1 = m.1 ∧ b.1.batch.2.1 = m.2.1 ∧
      ∀ a ∈ b.2, b.1.batch.2.2 a = m.2.2 a
omit set in
/-- The crate's program meets BlockRuns on the tables that new gives, for any engine that reads the final check's combination
from what Weighs gives. -/
def Meet [moulin_unaided.Ext] : Prop := Wide → ∀ [Grade] (G : Setup) (E ε ω : Type) (I : engine.Engine E)
    (En : MoulinUnaided.Wire.Engine ε ω) (σ : Seat) (read : List (Form × Fp) → ω) c (t : Tables) (B : Box I t.placement.layout En σ),
  tables.Tables.new eighteen c = ok t → (∀ p seen, p.layout = t.placement.layout → Weighs .block p seen → B.Weighed p (read seen)) →
  BlockRuns t B (blockRun G read calls)
end Refine.MoulinBlock.Runs
