import Graupel.Proof.Release.Plan
import Graupel.Turns.Whole.Proof.SmudgePlan
import Graupel.Turns.Whole.Proof.SplitPlan
import Graupel.Turns.Whole.Proof.TopPlan
import Graupel.Turns.Whole.Statement.Pass.Claim
/-! # Graupel with tokens: the games and hops of the proof for the count at a pass

Each game has a list of passed attempts. The real game reads it from the members' states, the game on single attempts
from the locks and the keys, the games on sums from a layer that is shown the keys, and the games with one ideal signer
from the state of the lock. Each hop shows that the list below lies within the list above. -/
noncomputable section
namespace Graupel.Turns.Whole.Pass
open Classical Finset Function Common Common.Threshold
open Common.Hop (once)
open Graupel.Proof
open Graupel.Reductions (toCore toInner)
open Graupel.Release (Freed recorded relast showing against given noting read)

/-! ## The upper game -/
section
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)
/-- The game with fresh coins, as Whole.ideal but for the record and the verdict. -/
def ideal (strict : Bool) : Game (Given E) (Moves F Z) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, (y.2, []), [])) <$> opening F Z C fun z => ora (.inl z))
    (fun x s => (fun r => (r.1, r.2, entries F Z s.1.1 x r.1 ++ s.2)) <$> hosting F Z (fun z _ u => (·, u) <$> ora z)
      (fun r x s _ u => (step Z s r x).serve (listing F C ora freshly s.secrets) u) x s.1)
    fun f g => do
      let b ← (fun b => decide b) <$> (clean F Z g.2 f g.1.1).via ora
      let μ (m : Bytes) := digest (fun x => ora (.inl (.H x))) g.1.1.log.pub.pk m
      let own ← μ f.msg
      let others ← ((named F Z g.1.1.log).filter (· ≠ f.msg)).mapM μ
      pure (b && decide (Apart F g.1.2 ∧ (strict → own ∉ others)))
end

/-! ## The game on single attempts -/
section
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide (Tokens.Input Tokens.Call Tokens.Call.Reply Tokens.control Tokens.shares Tokens.middle
  Tokens.store Tokens.holders)
open Graupel.Proof.Two.Whole.Wide.Tokens (At Content Links Memory)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask)
open Graupel.Proof.Up (Seeds Ls position)
open Graupel.Proof.Up.Held (Ends added)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E}
/-- The data of a lock that a member sent for one attempt. -/
structure Closing (S : Two.Up.Setup E) where (a : At S) (W : Content S) (r : Seeds) (o : Up.Pick) (ls : Ls) (l' : Fin P4)
def Closing.lock (c : Closing S) (T : Up.Table E) : Tokens.Input S := c.a.onLock T c.W c.r c.o c.ls c.l'
def Closing.Holds (c : Closing S) (κ : Proof.Up.Keys E) (T : Up.Table E) : Prop :=
  Release.Holds S κ T c.a.party c.a.b (position c.a.i) c.o.2 c.l'
variable (R : Rosters S) (N : Links S) (C : Sign.Caps) (H : ℕ)
/-- The values μ of attempts on which all honest members sent on one input, each with a true value and an accepting bit. -/
def freed (κ : Proof.Up.Keys E) (T : Up.Table E) (l : List (Closing S)) : List Bytes :=
  (l.filter fun c => decide (∀ k ∈ c.W.task.hon R, ∃ d ∈ l, d.a.party = k ∧ d.lock T = c.lock T ∧ d.Holds κ T)).map (·.W.mu)
variable {C} in
/-- The lock that the call sends from the memory m, if any. -/
def closings (m : Memory S) : Tokens.Call C S → List (Closing S)
  | .close n i ls => match m.tries n i, ls i with
    | .told a W x o, some l' => [⟨a, W, x, o, ls, l'⟩]
    | _, _ => []
  | _ => []
/-- The layer control, which also returns the list of locks. -/
def control := recorded (Tokens.control R N C Sign.Output) [] (fun x s _ l => closings s.2 x ++ l)
  fun (o : Sign.Output) s l => pure ((o, l), s.2.log)
abbrev Ended (S : Two.Up.Setup E) := (Sign.Output × List (Closing S)) × List (Party × Content S)
def shares := relast (Tokens.shares R N C H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Tokens.shares R N C H (fun a _ _ => a) (against (freed R s.1 (added s.1.table s.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def middle := relast (Tokens.middle R N C H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Tokens.middle R N C H (fun a _ _ => a) (against (freed R s.1 (added s.1.table s.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def store := relast (Tokens.store C R N H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Tokens.store C R N H (fun a _ _ => a) (against (freed R s.1.1 (added s.1.1.table s.1.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def wide : Game (Two.Up.Given S) (Tokens.Call.Reply (C := C) (S := S)) Sign.Output :=
  ((control R N C).comp (shares R N C H)).comp (Commit.real (Up.seals C E))

/-! ## The games on sums -/
/-- An attempt with a pick: its committee, request, streams, challenge and μ. -/
structure Live where (r : ℕ) (x : Up.Tokens.Moment) (α : Streams) (c : Challenge) (mu : Bytes)
/-- What the layer guard keeps: the added error, the streams of the blocks, the attempts with a pick, and the values μ of
passed attempts. -/
structure Seen (S : Two.Up.Setup E) where
  (e : E.sub.R) (blocks : List Streams) (live : Sign.Name → Option Live) (freed : List Bytes)
abbrev Guarded (S : Two.Up.Setup E) := Prog (Ask S ⊕ Empty) (Two Two.Up.Tokens.Held.Ask.Reply Nothing)
def ask (x : Ask S) : Guarded S x.Reply := call (Sum.inl x)
def top (z : Sign.Top) : Guarded S (z.Ans E) := ask (.sum (.ora z) 0 0)
variable (κ : Proof.Up.Keys E) (s : Seen S)
/-- The ciphertexts of each honest member hold l' and an accepting bit. -/
def Seen.Frees (h : Live) (l' : Fin P4) : Prop := let T := added κ.table s.e
  ∀ j ∈ h.x.set \ R.bad h.r, Release.Holds S κ T j (S.eval T h.α) h.x.k h.c l'
def guarding : (x : Ask S) → Seen S → Guarded S (x.Reply × Seen S)
  | .add e, s => (fun b => (b, if b then { s with e := e } else s)) <$> ask (.add e)
  | .sum (.more x) r n, s => ask (.sum (.more x) r n) >>= fun
    | none => pure (none, s)
    | some u => top (.inl (.inr (.tau (x.pre ++ List.ofFn u ++ x.post)))) >>= fun tau =>
      (fun b => (some u, { s with blocks := s.blocks ++ List.ofFn b })) <$> Up.streams top tau x.nb
  | .sum (.moment x) r n, s => ask (.sum (.moment x) r n) >>= fun y => match y, x.m, s.blocks[x.no]? with
    | some w, some m, some α => digest (Up.hashing top) κ.table.pk m >>= fun mu =>
      (fun o => (y, { s with live := update s.live x.τ (o.map fun o => ⟨r, x, α, o.2, mu⟩) })) <$>
        Up.steer top κ.table.A mu (x.rounded w)
    | _, _, _ => pure (y, s)
  | .sum (.close τ l') r n, s => (fun y => (y, match y, s.live τ with
      | some _, some h => if s.Frees R κ h l' then { s with freed := h.mu :: s.freed } else s
      | _, _ => s)) <$> ask (.sum (.close τ l') r n)
  | x, s => (·, s) <$> ask x
/-- A layer of the proof, which is shown the keys. It changes no request, follows the attempts on the sums, and returns the
list of passed messages with the output. -/
def guard : Layer (Two.Up.Given S) (Two.Up.Tokens.Held.Ask.Reply (S := S)) Sign.Output (Proof.Up.Keys E × Two.Up.Given S)
    (Two.Up.Tokens.Held.Ask.Reply (S := S)) (Sign.Output × List Bytes) where
  σ := Proof.Up.Keys E × Seen S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.2, i.1, ⟨0, [], fun _ => none, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> guarding R s.1 x s.2
  last o s := pure (o, s.2.freed)
variable {α : Type} (v : Ends E α)
def holders := showing (Tokens.holders R C H (fun a _ _ => a) v) fun s : Proof.Up.Keys E × _ => s.1
def handed : Game (Proof.Up.Keys E × Two.Up.Given S) (Two.Up.Tokens.Held.Ask.Reply (S := S)) α :=
  showing (Two.Up.Tokens.Held.handed R C H v) fun s : Proof.Up.Keys E × _ => s.1
def held : Game (Proof.Up.Keys E × Sign.Public E) (Two.Up.Tokens.Held.Call.Reply (S := S)) α :=
  showing (Two.Up.Tokens.Held.held R C H v) fun s : Proof.Up.Keys E × _ => s.1
def asks := showing (Two.Up.Tokens.Held.asks R C H v) fun s : Proof.Up.Keys E × _ => s.1
end

/-! ## The games with one ideal signer -/
section
open Graupel.Proof.Sign
open Graupel.Proof.Sign.Tokens.Listed (wins)
/-- The record after a call to the signer with tokens, which leads from the tries t to the tries t'. -/
def noted {β : Type} (n : Freed) (t t' : Tries β) : Tokens.Call → Freed
  | .moment x .. => n.next t t' (.use (.moment x) : Sign.Call Sign.Top Sign.Batch)
  | .lock x => match t.stage x.τ, t'.stage x.τ with
    | .ready _ a _, .over => if a.delta x.l' = 0 ∧ a.rejected x.l' = 0 then { n with freed := n.mu x.τ :: n.freed } else n
    | _, _ => n
  | _ => n
variable (C : Caps) (E : Two.Sign.Engine)
/-- The game with one ideal signer with tokens, won by a valid signature on a message whose lock never opened. -/
def tokens : Game (Public E) (Tokens.Call.Reply E) Sign.Output :=
  .on (Top.dist E) ((fun r => (r.1, (r.2, (Tries.start, ()), fun _ => none), Freed.start)) <$> Two.Sign.start E)
    (fun x s => (fun r => (r.1, (s.1.1, r.2), noted s.2 s.1.2.1.1 r.2.1.1 x)) <$> Tokens.answer C E s.1.1 x s.1.2)
    fun o s => Up.Held.forging o s.1.1.1.pk s.2.freed
/-- The games of Release.Plan, with the last step that also counts the flag as a win. -/
def sign : Game (Public E) (Sign.Reply E) Sign.Output :=
  .on (Top.dist E) ((fun r => (r.1, (r.2, Tries.start, ()), Freed.start)) <$> Two.Sign.start E)
    (noting C (Sign.signing C E) (·.1.pk)) fun o s => wins (Sign.signing C E s.1.1) s.1.1.1.pk o (read s)
def core : Game Sign.Given MidReply Sign.Output := .on Mid.dist
  (do let k ← sample (Two.Sign.holders E); let K ← sample (unif GeneratorSeed)
      pure (k.given, ((k, K), Tries.start, ()), Freed.start))
  (noting C (coring C E) (·.1.pk)) fun o s => wins (coring C E s.1.1) s.1.1.1.pk o (read s)
def tried (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E))
  (noting C (code C E m) (·.pk)) fun o s => (· && decide (ok s.1.1.pk.A)) <$> wins (code C E m s.1.1) s.1.1.pk o (read s)
end

/-! ## The upper hops -/
section
open Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
/-- A forgery is clean, or a member was barred. -/
def Split : Prop := Always fun _ F Z C A =>
  chance F Z (goal F Z) C A ≤ Whole.chance F Z (barred F Z) C A + chance F Z (clean F Z) C A
/-- The PRF, collisions of the hash, and repeated strings. -/
def Outer : Prop := Always fun _ F Z C A =>
  chance F Z (clean F Z) C A ≤ outer F Z C A + 1 / 2 ^ 257 + (ideal F Z C false).chance A
/-- Two messages with one μ. -/
def Mus : Prop := Always fun _ F Z C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F Z C false).chance A ≤ (ideal F Z C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- An attempt that passed in the game on single attempts passed in the log and the record above, and its message was
approved unless a member was barred. -/
def Mirrors : Prop := Always fun E F Z C A => (ideal F Z C true).chance A ≤
  (wide (rosters E Z C) (links F Z C) caps 0).chance ((toWide F Z C).run A) + 2 ^ (-1248 : ℝ)

/-! ## The hops on single attempts and on sums -/
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Fits Ranges floods toHeld caller)
def Upward : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Tokens.Caller C S Sign.Output) u x e M,
  Tokens.Limits C A u x e M → let B := (shares R N C H).run ((control R N C).run A); let n := Up.own M - 32 * (M + 2)
  Law.Calls Commit.Call.tests (B ()) (Up.tests M) ∧ ((u.under id (32 * (M + 2))).under id n).Bounds Commit.Call.isOra B ∧
  Commit.Parts Commit.Call.isOra B (fun k m => x k (m + k * n + k * (32 * (M + 2)))) fun k m => e k (m + k * n + k * (32 * (M + 2)))
def Waits : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Tokens.Caller C S Sign.Output),
  (Commit.last (Up.seals C E)).chance ((shares R N C H).run ((control R N C).run A)) ≤
    (Up.Pad.real (Tokens.pads R N)).chance ((middle R N C H).run ((control R N C).run A))
/-- An attempt that guard lists was locked by all honest members on one input. The layer toHanded asks for the sum of the
locks only then. -/
def Agrees : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Tokens.Caller C S Sign.Output), Fits R →
  (Up.Pad.ideal (Tokens.pads R N)).chance ((middle R N C H).run ((control R N C).run A)) ≤
    (once Up.Tokens.Draws.dist false).chance ((holders R C H given).run ((guard R).run
      ((Tokens.toHanded R N C _).run ((Tokens.control R N C _).run A))))
def Fresh : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) (α : Type) (v : Up.Held.Ends E α) B,
  (once Up.Tokens.Draws.dist true).chance ((holders R C H v).run B) ≤ (handed R C H v).chance B
def Relayed : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) (α : Type) (v : Up.Held.Ends E α), Fits R → ∀ B,
  (handed R C H v).chance B ≤ (held R C H v).chance ((Release.passing (toHeld R α) _).run B)
def Hop5 : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) eK a, Ranges C R eK a →
  ∀ (α : Type) (v : Up.Held.Ends E α) B,
  (held R C H v).chance B ≤ (floods (Sign.Top.dist E) R.most H SumRequest.real).chance ((asks R C H v).run B) + eK
/-- A lock that opens at the signer with tokens belongs to an attempt that guard lists. -/
def Known : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ B,
  (floods (Sign.Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance
      ((asks R C H given).run ((Release.passing (toHeld R _) _).run ((guard R).run B))) ≤ (tokens C E).chance (caller R C H B)
end

/-! ## The hops at the ideal signer -/
section
open Graupel.Proof.Sign Graupel.Proof.Two.Sign
open Graupel.Proof.Sign.Tokens (flag toTokens ownMasks fresh eMask eToken Paid)
/-- The signer with tokens reads no mask. -/
def Masked : Prop := ∀ C (E : Two.Sign.Engine) B, (tokens C E).chance B ≤ (tokens C E).chance ((ownMasks E).run B)
/-- The layer toTokens plays the signer with tokens until its flag is up, and both records agree. -/
def Carried : Prop := ∀ C (E : Two.Sign.Engine) B, (tokens C E).chance B ≤ (sign C E).chance ((toTokens E flag).run B) + eMask
/-- The table becomes uniform at the price of the two plain problems. -/
def Rows : Prop := ∀ (L : Sign.Constants) (B : Two.Sign.Caller engine), Premises caps engine L →
  (sign caps engine).chance B ≤ splitFactor * ((core caps engine).chance ((toCore engine.toEngine).run B) +
    (advantage openingLwe (toOpening.run B ()) + advantage circular (toCircular.run B ()) + L.eK))
def Hop12 : Prop := ∀ C (E : Two.Sign.Engine) B v, Positive v → v.Bounds Sign.Call.isOra B →
  Near ((core C E).chance B) ((tried C E .real).chance (toInner.run B))
    (2 * v.freshX 1 (Sign.own C) C.blocks eTau + v.freshX 1 (Sign.own C) C.blocks eName)
    (2 * v.freshE 1 (Sign.own C) C.blocks eTau + v.freshE 1 (Sign.own C) C.blocks eName +
      gap (Sign.blocks E) ((toBlocks C E).run B ()))
def Hop7 : Prop := ∀ C (E : Two.Sign.Engine) B,
  (tried C E .real).chance B ≤ (tried C E .real fun A => Smooth A ∧ Sign.Apart A).chance B + (eSmooth + eApart)
def Hop8 : Prop := ∀ C (E : Two.Sign.Engine) B (v : Gains), v.Bounds Sign.Call.isOra B →
  Near ((tried C E .real fun A => Smooth A ∧ Sign.Apart A).chance B) ((tried C E .set).chance B)
    (v.freshX 1 (Sign.own C) C.tries eCell) (v.freshE 1 (Sign.own C) C.tries eCell)
def Hop9 : Prop := ∀ C (E : Two.Sign.Engine) B v, 11 ≤ C.bits → Positive v → v.Bounds Sign.Call.isOra B →
  Near ((tried C E .set).chance B) ((tried C E .ideal).chance B) (2 * v.freshX 1 (Sign.own C) C.tries Lock.mass)
    (2 * v.freshE 1 (Sign.own C) C.tries Lock.mass + Lock.advantages (Sign.setup C E) ((toLock C E).run B))
/-- Over the ideal lock the flag seldom goes up. -/
def Raised : Prop := ∀ C (E : Two.Sign.Engine) B, 11 ≤ C.bits →
  (tried C E .ideal).chance (fresh E flag B) ≤ (Release.tried C E .ideal).chance (fresh E none B) + C.tries * eToken
/-- The masked z of an attempt that is shut becomes uniform, for a caller with one mask at most for each attempt. -/
def Hidden : Prop := ∀ C (E : Two.Sign.Engine) B, Paid B →
  (Release.tried C E .ideal).chance B ≤ (Release.tried C E .hidden).chance B + (C.tries + C.tries) * eSeed
/-- The solvers ask their problems within the caps. -/
def Capped : Prop := (∀ B, Asks (toOpening.run B ()) 1) ∧ (∀ B, Asks (toCircular.run B ()) 1) ∧
  ∀ B, Asks ((toBlocks caps engine).run B ()) (2 ^ 64)
end
end Graupel.Turns.Whole.Pass
