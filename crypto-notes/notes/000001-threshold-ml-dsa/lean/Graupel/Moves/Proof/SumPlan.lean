import Graupel.Adaptive.Keys.Proof.Plan
import Graupel.Moves.Statement.Sums
/-! # Across resharing under adaptive corruption: the game on sums, and the step to one ideal signer -/
noncomputable section
namespace Graupel.Reshare.Moves.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Game)
open Graupel.Adaptive.After (Staged staged blank)
open Graupel.Tamper (above any)
variable {Z : Type} {R : Z → Type} {L : Line} (E : Evaluator) (T : Table)

/-- The noisy values of party j on the shares f, and their sum over the signers H. -/
def noisy {k : Kind} (f : Seat L → RQ) (read : (z : Place L) → Prog Z R z.Ans) (y : Family L k) (j : Party) : Prog Z R (Fin k.n → ℤ) :=
  (fun u i => smudge E k.noise k.m (y.part j (f (y.c, j)) i) (k.coins.symm u i)) <$> read (y.place j)
def total {k : Kind} (f : Seat L → RQ) (read : (z : Place L) → Prog Z R z.Ans) (y : Family L k) (H : Finset Party) : Prog Z R (Fin k.n → ℤ) :=
  (fun v => ∑ j, v j) <$> each 128 fun j => if j ∈ H then noisy E f read y j else pure 0
/-- The real sums on the shares that resharing gives. The state lists the values μ of attempts whose lock was given on a
true value and an accepting bit at each honest signer. -/
def real (ok : rowsOk.Sec) (up : (z : Top) → Prog Z R (z.Ans engine)) (read : (z : Place L) → Prog Z R z.Ans)
    (cell : (z : Deal.Cell L) → Prog Z R z.Ans) : Code R L (Vec 5 Fq) (Deal.Stock L × List Bytes) where
  up := up
  piece _ := sample (unif Digest)
  shown _ wide narrow _ H s := do
    let y ← total E s.1.share read wide H; let y' ← total E s.1.share read narrow H
    pure (Common.image T.A (y, y'), modq y, s)
  told _ y _ H s := (fun r => ((r 0 : ValueShare), s)) <$> total E s.1.share read y H
  sealed h y keys H s := do
    let r ← total E s.1.share read y H
    let m ← each 128 fun j => if j ∈ H then read (h.string keys j) >>= Up.masking up h.x.τ j else pure 0
    pure (raised h.y + Up.fine r + ∑ j, m j, s)
  locked h y _ l' _ keys H s := do
    let r ← total E s.1.share read y H
    let sd ← each 128 fun j => if j ∈ H then read (h.string keys j) else pure 0
    pure (fun π => if π.val < lockPlaces #h.x.S then (r π : ZMod (2 ^ 11)) + (∑ j ∈ H, encodeString h.x.S j (sd j) π : ℕ) else 0, s.1,
      if ∀ j ∈ H, Falls.Sums.Holds E T ok j (E.eval T h.α) h.x.τ.2 h.c l' then h.mu :: s.2 else s.2)
  fall _ m s := pure (s.1.share m, s)
  look z _ := read z
  deal y s := (fun r => (r.1, r.2.1, r.2.2, s.2.2)) <$> Deal.serve T cell none y (s.1, s.2.1)
/-- The oracles of the game on sums. -/
abbrev Cell (L : Line) := Top ⊕ Own L
abbrev Cell.Ans : Cell L → Type := Two (Sign.Top.Ans engine) Own.Ans
def Cell.law : (z : Cell L) → PMF z.Ans := laws (Sign.Top.dist engine) (laws Place.law Deal.Cell.law)
variable (L) in
/-- The game on sums. At the change it tests the errors, moves the keys and adds the named vectors to the shares. -/
def sums (S : Source) (rel : Bool) : Game (Public engine) (Staged (Call.Reply (L := L)) Change S.Choice) Output :=
  let own (z : Cell L) : Prog (Empty ⊕ Cell L) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr z)
  let host (x : Call L) (s : Up.Keys engine × Tries L (Vec 5 Fq) × Deal.Stock L × List Bytes) :
      Prog (Empty ⊕ Cell L) (Two Nothing Cell.Ans) (x.Reply × _) := (fun r => (r.1, s.1, r.2)) <$>
    (real E (.above s.1.table) s.1.x' (fun z => own (.inl z)) (fun z => own (.inr (.inl z))) fun z => own (.inr (.inr z))).serve
      E (.above s.1.table) x s.2
  staged Cell.law host (fun o s => Up.forges s.1.table (fun z => own (.inl z)) o (if rel then s.2.2.2 else s.2.1.mus)) false
    (fun _ => do
      let κ ← (Two.Up.start engine).via fun z => own (.inl z); let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
      pure (blank κ.table.toPublic, κ, .start, .start (ringElement κ.x') a, []))
    (fun x s => if x.isEarly then host x s else pure (any x, s)) (fun c s => (fun y => (y.1, After.put s.1 y, s.2)) <$> sample (S.draw c (above s.1)))
    fun d s => pure (d.passes s.1, d.low s.1, { s.2.1 with deal := s.2.1.deal.dealt }, s.2.2.1.changed d.shares, s.2.2.2)
/-- Each threshold is at least 1 and at most the size, which is at most 128. -/
abbrev Sized (L : Line) : Prop := ∀ r, 0 < L.t r ∧ L.t r ≤ L.n r ∧ L.n r ≤ 128
/-- The noise hides the shares, the blinds hide the errors, and one ideal signer stands for the honest parties. -/
def Smudged : Prop := ∀ S (E : Evaluator) (L : Line) (e : ℝ) rel B, Sized L → 0 ≤ e → After.Rare S E 1 e →
  (sums L E S rel).chance B ≤ e + (1.04 * (After.sign S rel).chance ((toSign L E S).run B) + 1 / 2 ^ 250) ^ (4095 / 4096 : ℝ)
/-- Weights on the requests for sums: d for an oracle, s for a look at coins, and g for any other call. A request on a run
of resharing makes no call below. -/
def Call.rate (d s g : ℕ) : Call L → ℕ | .ora _ => d | .look _ => s | .deal _ => 0 | _ => g
/-- What the steps of toSign cost below. -/
def Paid : Prop := ∀ S (E : Evaluator) (L : Line) d s g, Whole.Pays (toSign L E S) (After.rate (Signer.Call.rate d s g) g) 0
  (After.rate (Call.rate d s (35 * d + g)) (35 * d + g)) (3 * d) 0

/-! ## The values of resharing as a box -/
namespace Box
/-- A request on a run, a corruption, the change with a new table and the named vectors, and the amount by which the
weighted shares of the honest signers among S differ from the secret. -/
inductive Call (L : Line)
  | deal (y : Deal.Call L) | fall (m : Seat L) | change (T : Table) (v : Party → RQ) | gap (c : L.Place) (S : Finset Party)
abbrev Call.Reply : Call L → Type | deal y => y.Reply | change .. => Unit | fall _ | gap .. => Option RQ
/-- The answers on shares of the secret x. The table is none before the change, when only corruptions are answered. -/
def host (x : RQ) (flood : Option (Table → Weights → PMF Values)) : (y : Call L) → Option Table × Deal.Record L × Deal.Stock L →
    Prog (Deal.Cell L) Deal.Cell.Ans (y.Reply × Option Table × Deal.Record L × Deal.Stock L)
  | .deal y, (some T, s) => (fun r => (r.1, some T, r.2)) <$> Deal.serve T call (flood.map fun f w => sample (f T w)) y s
  | .deal y, s => pure (any (R := Deal.Call.Reply) y, s)
  | .fall m, (T, r, s) => if r.Falls m then (fun u => (some (s.share m), T, r.fall m, u)) <$>
      match flood, T with | some _, some T => s.fall T call r m | _, _ => pure s
    else pure (none, T, r, s)
  | .change T v, (none, r, s) => pure ((), some T, r.dealt, s.changed v)
  | .change .., s => pure ((), s)
  | .gap c S, (T, r, s) => let H := S \ r.fallen c
      pure (if L.t c ≤ #S ∧ ∀ j ∈ H, r.held (c, j) then some (∑ j ∈ H, lagrange S j • s.share (c, j) - x) else none, T, r, s)
/-- The box. -/
def game (x : RQ) (flood : Option (Table → Weights → PMF Values)) : Game Unit (Call.Reply (L := L)) Bool :=
  .on Deal.Cell.law ((fun a => ((), none, .start, .start x a)) <$> sample (unif (Fin (L.t 0 - 1) → RQ))) (host x flood) fun b _ => pure b
/-- The last blind with the weighted phases of the encryptions of zero under x. -/
def exact (x : RQ) (T : Table) (w : Weights) : PMF Values := (unif Deal.Blinds).map fun u => Deal.worth u + listOf T w (x, 0)
/-- Shares of the secret x are shares of 0 to each caller, which may know x. -/
def Dealt : Prop := ∀ (L : Line) (x : RQ) B, Sized L → (game (L := L) x none).chance B ≤ (game 0 (some (exact x))).chance B
/-- The three encryptions of zero under x have errors of norm at most 42,200. -/
def Call.Tame (x : RQ) : Call L → Prop
  | .change T _ => ∀ z, Tamper.ShortBy ringElement ((zeroRow T z).1 + (zeroRow T z).2 * x)
  | _ => True
/-- The last blind hides the weighted errors, in at most 2 ^ 32 runs. -/
def Blinded : Prop := ∀ (L : Line) (x : RQ) (B : Hop.Caller (Call.Reply (L := L))), (B ()).Calls (fun y => decide ¬ y.Tame x) 0 →
  (game 0 (some (exact x))).chance B ≤ 1.001 * (game 0 (some fun _ _ => Deal.flooding)).chance B + 1 / 2 ^ 260
end Box
end Graupel.Reshare.Moves.Sums
