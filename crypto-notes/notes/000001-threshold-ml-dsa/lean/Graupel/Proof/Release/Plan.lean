import Graupel.Proof.LastMessage.SignPlan
import Graupel.Proof.Top.Plan
import Graupel.Proof.Top.RowHop
import Graupel.Proof.TwoUpHeldPlan
import Graupel.Proof.TwoWholeSplitPlan
import Graupel.Statement.LastMessage.Base
import Graupel.Statement.Release.Costs
open Graupel.Reductions
/-! # Graupel: the games and hops of the proof for the count at a true release

Each game has a list of released messages. The real game reads it from the parties' states, the game on single attempts
from the last messages and the keys, the games on sums from a layer that is shown the keys, and the games with one ideal
signer from the state of the lock. Each hop shows that the list below lies within the list above. -/
noncomputable section
namespace Graupel.Release
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof

/-! ## Layers with a changed first or last step -/
section
variable {I Q α β I' Q' α' K : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α')
/-- The layer L with another last step. -/
def relast (last : β → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) α') : Layer I R β I' R' α' :=
  ⟨L.σ, L.Z, L.V, L.ν, L.first, L.host, last⟩
/-- The layer L, which also shows a part of its first state to its caller. -/
def showing (peek : L.σ → K) : Layer (K × I) R α I' R' α' :=
  { L with first := fun i => (fun y => ((peek y.2, y.1), y.2)) <$> L.first i }
/-- The layer L, which passes a value from its input to its caller. -/
def passing (K : Type) : Layer (K × I) R α (K × I') R' α' :=
  { L with first := fun i => (fun y => ((i.1, y.1), y.2)) <$> L.first i.2 }
end

/-! ## The upper games -/
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The game with fresh coins, as Graupel.ideal but for the record and the verdict. -/
def ideal (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, (y.2, []), [])) <$> opening F T N C ora)
    (fun x s => (fun r => (r.1, r.2, entries F T N s.1.1 x r.1 ++ s.2)) <$> hosting F T N ora (listing F C ora freshly) x s.1)
    fun f g => do
      let ok ← (goal F T N g.2 f g.1.1).via ora
      let μ (m : Bytes) := digest (fun x => ora (.H x)) g.1.1.log.pub.pk m
      let own ← μ f.msg
      let others ← (g.1.1.log.events.filterMap fun
        | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
      pure (decide ok && decide (Apart F g.1.2 ∧ (strict → own ∉ others)))
end

/-! ## The game on single attempts -/
section
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up (Seeds Ls position)
open Graupel.Proof.Up.Held (Ends added forging)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E}
/-- Under the opening key of κ, the ciphertexts of party j hold l' and an accepting bit. -/
def Holds (S : Two.Up.Setup E) (κ : Proof.Up.Keys E) (T : Up.Table E) (j : Party) (b : S.Block) (k : Fin 7) (c : Challenge) (l' : Fin P4) : Prop :=
  nearest P4 (S.coef (S.phase κ (S.ctL j T b k c)) 0) = l' ∧ nearest P (S.coef (S.phase κ (S.ctB j T b k (rangeOf l'))) 0) = 0
/-- The data of a last message for one attempt. -/
structure Closing (S : Two.Up.Setup E) where (a : At S) (W : Content S) (r : Seeds) (o : Up.Pick) (ls : Ls) (l' : Fin P4)
def Closing.lock (c : Closing S) (T : Up.Table E) : Wide.Input S := c.a.onLock T c.W c.r c.o c.ls c.l'
def Closing.z (c : Closing S) (T : Up.Table E) : Wide.Input S := c.a.onZ T c.W c.r c.o c.ls
def Closing.Holds (c : Closing S) (κ : Proof.Up.Keys E) (T : Up.Table E) : Prop :=
  Release.Holds S κ T c.a.party c.a.b (position c.a.i) c.o.2 c.l'
variable (R : Rosters S) (N : Links S) (C : Sign.Caps) (H : ℕ)
/-- The values μ of attempts on which all honest signers sent on the same two inputs, each with a true value and an accepting bit. -/
def freed (κ : Proof.Up.Keys E) (T : Up.Table E) (l : List (Closing S)) : List Bytes :=
  (l.filter fun c => decide (∀ k ∈ c.W.task.hon R, ∃ d ∈ l, d.a.party = k ∧ d.lock T = c.lock T ∧ d.z T = c.z T ∧ d.Holds κ T)).map
    (·.W.mu)
variable {C} in
/-- The last message that the call sends from the memory m, if any. -/
def closings (m : Memory S) : Wide.Call C S → List (Closing S)
  | .close n i ls => match m.tries n i, ls i with
    | .told a W x o, some l' => [⟨a, W, x, o, ls, l'⟩]
    | _, _ => []
  | _ => []
/-- The layer control, which also returns the list of last messages. -/
def control := recorded (Reductions.control R N C Sign.Output) [] (fun x s _ l => closings s.2 x ++ l)
  fun (o : Sign.Output) s l => pure ((o, l), s.2.log)
/-- The last step that reads the list l. -/
def against (l : List Bytes) : Ends E Sign.Output := fun o pk _ => forging o pk l
abbrev Ended (S : Two.Up.Setup E) := (Sign.Output × List (Closing S)) × List (Party × Content S)
def shares := relast (Wide.shares R N C H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Wide.shares R N C H (fun a _ _ => a) (against (freed R s.1 (added s.1.table s.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def middle := relast (Wide.middle R N C H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Wide.middle R N C H (fun a _ _ => a) (against (freed R s.1 (added s.1.table s.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def store := relast (Whole.store C R N H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Whole.store C R N H (fun a _ _ => a) (against (freed R s.1.1 (added s.1.1.table s.1.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def wide : Game (Two.Up.Given S) (Wide.Call.Reply (C := C) (S := S)) Sign.Output :=
  ((control R N C).comp (shares R N C H)).comp (Commit.real (Up.seals C E))

/-! ## The games on sums -/
/-- What the layer guard keeps: the added error, the streams of the blocks, the attempts that wait for step W3 with their
committees, and the values μ of released attempts. -/
structure Seen (S : Two.Up.Setup E) where
  (e : E.sub.R) (blocks : List Streams) (live : Sign.Name → Option (ℕ × Proof.Up.Kept Unit)) (freed : List Bytes)
abbrev Guarded (S : Two.Up.Setup E) := Prog (Held.Ask S ⊕ Empty) (Two Held.Ask.Reply Nothing)
def ask (x : Held.Ask S) : Guarded S x.Reply := call (Sum.inl x)
def top (z : Sign.Top) : Guarded S (z.Ans E) := ask (.sum (.ora z) 0 0)
variable (κ : Proof.Up.Keys E) (s : Seen S)
/-- The value that guard reports below: l' if the builds agree, and else v + 1. -/
def Seen.reported (τ : Sign.Name) (l' : Fin P4) : Fin P4 := (s.live τ).elim l' fun h =>
  if Agreed (R.at h.1) (added κ.table s.e) h.2 l' then l' else (Up.Sums.armed κ h.2.α h.2.x.k h.2.c).v + 1
/-- The builds agree, and the ciphertexts of each honest signer hold l' and an accepting bit. -/
def Seen.Frees (h : ℕ × Proof.Up.Kept Unit) (l' : Fin P4) : Prop := let T := added κ.table s.e
  Agreed (R.at h.1) T h.2 l' ∧ ∀ j ∈ h.2.x.set \ R.bad h.1, Holds S κ T j (S.eval T h.2.α) h.2.x.k h.2.c l'
def guarding : (x : Held.Ask S) → Seen S → Guarded S (x.Reply × Seen S)
  | .add e, s => (fun b => (b, if b then { s with e := e } else s)) <$> ask (.add e)
  | .sum (.more x) r n, s => ask (.sum (.more x) r n) >>= fun
    | none => pure (none, s)
    | some u => top (.inl (.inr (.tau (x.pre ++ List.ofFn u ++ x.post)))) >>= fun tau =>
      (fun b => (some u, { s with blocks := s.blocks ++ List.ofFn b })) <$> Up.streams top tau x.nb
  | .sum (.moment x) r n, s => ask (.sum (.moment x) r n) >>= fun y => match y, x.m, s.blocks[x.no]? with
    | some w, some m, some α => digest (Up.hashing top) κ.table.pk m >>= fun mu =>
      (fun o => (y, { s with live := update s.live x.τ (o.map fun o => (r, ⟨x, α, o.1, o.2, ()⟩)) })) <$>
        Up.steer top κ.table.A mu (roundTo 14 (w + x.uo) + x.sh)
    | _, _, _ => pure (y, s)
  | .sum (.close τ l') r n, s => ask (.sum (.close τ (s.reported R κ τ l')) r n) >>= fun y => match y, s.live τ with
    | some _, some h => (fun mu => (y, { s with
        live := update s.live τ none, freed := if s.Frees R κ h l' then mu :: s.freed else s.freed })) <$>
        digest (Up.hashing top) κ.table.pk (h.2.x.m.getD [])
    | _, _ => pure (y, s)
  | x, s => (·, s) <$> ask x
/-- A layer of the proof, which is shown the keys. It follows the attempts on the sums, reports a false value where the
builds differ, and returns the list of released messages with the output. -/
def guard : Layer (Two.Up.Given S) (Held.Ask.Reply (S := S)) Sign.Output (Proof.Up.Keys E × Two.Up.Given S) (Held.Ask.Reply (S := S))
    (Sign.Output × List Bytes) where
  σ := Proof.Up.Keys E × Seen S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.2, i.1, ⟨0, [], fun _ => none, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> guarding R s.1 x s.2
  last o s := pure (o, s.2.freed)
/-- The last step that reads the list in the output. -/
def given : Ends E (Sign.Output × List Bytes) := fun o pk _ => forging o.1 pk o.2
variable {α : Type} (v : Ends E α)
def holders := showing (Wide.holders R C H (fun a _ _ => a) v) fun s : Proof.Up.Keys E × _ => s.1
def handed : Game (Proof.Up.Keys E × Two.Up.Given S) (Held.Ask.Reply (S := S)) α := showing (Held.handed R C H v) fun s : Proof.Up.Keys E × _ => s.1
def held : Game (Proof.Up.Keys E × Sign.Public E) (Held.Call.Reply (S := S)) α := showing (Held.held R C H v) fun s : Proof.Up.Keys E × _ => s.1
def asks := showing (Held.asks R C H v) fun s : Proof.Up.Keys E × _ => s.1
end

/-! ## The games with one ideal signer -/
section
open Graupel.Proof.Sign Graupel.Proof.Two.Sign
variable {Q Z γ ρ β κ σ : Type} {R : Q → Type} {V : Z → Type}
/-- The host of the ideal signer, with the record. -/
def noting (C : Caps) (code : κ → Sign.Code R V β γ ρ σ) (key : κ → PK) (x : Sign.Call Z γ) (s : (κ × Tries β × σ) × Freed) :
    Prog Q R (x.Reply V ρ × (κ × Tries β × σ) × Freed) :=
  (fun r => (r.1, r.2, s.2.next s.1.2.1 r.2.2.1 x)) <$> Sign.hosting C code key x s.1
/-- The state that the last step reads. -/
abbrev read (s : (κ × Tries β × σ) × Freed) : Tries β × σ := (relisted s.1 s.2.freed).2
variable (C : Caps) (E : Two.Sign.Engine)
def sign : Game (Public E) (Sign.Reply E) Sign.Output :=
  .on (Top.dist E) ((fun r => (r.1, (r.2, Tries.start, ()), Freed.start)) <$> Two.Sign.start E)
    (noting C (Sign.signing C E) (·.1.pk)) fun o s => (Sign.signing C E s.1.1).forges s.1.1.1.pk o (read s)
def core : Game Sign.Given MidReply Sign.Output := .on Mid.dist
  (do let k ← sample (Two.Sign.holders E); let K ← sample (unif GeneratorSeed)
      pure (k.given, ((k, K), Tries.start, ()), Freed.start))
  (noting C (coring C E) (·.1.pk)) fun o s => (coring C E s.1.1).forges s.1.1.1.pk o (read s)
def tried (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none), Freed.start)) <$> sample (Two.Sign.holders E))
  (noting C (code C E m) (·.pk)) fun o s => (· && decide (ok s.1.1.pk.A)) <$> (code C E m s.1.1).forges s.1.1.pk o (read s)
def plain (C : Caps) (E : Proof.Sign.Engine) (t : Mat → PMF (Vec 6 Fq)) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  (do let A ← sample (unif Mat); let T ← sample (t A); let k ← sample (plains C (A, T))
      pure (k.given, (k, Tries.start, fun _ => none), Freed.start))
  (noting C (simulated C E call) (·.pk)) fun o s => (simulated C E call s.1.1).forges s.1.1.pk o (read s)
end

/-! ## The upper hops -/
section
open Graupel.Proof.Two Graupel.Proof.Two.Whole
/-- The PRF, collisions of the hash, and repeated strings. -/
def Outer : Prop := Always fun _ F T N C A =>
  forge F T N C A ≤ advPrf F T N C A + advCollision F T N C A + 1 / 2 ^ 257 + (ideal F T N C false).chance A
/-- Two messages with one μ. -/
def Mus : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- A message that is released in the game on single attempts is released in the log and the record above. -/
def Mirrors : Prop := Always fun E F T N C A => (ideal F T N C true).chance A ≤
  (wide (rosters E T N C) (links F T N C) caps 0).chance ((toWide F T N C).run A) + 2 ^ (-1248 : ℝ)

/-! ## The hops on single attempts and on sums -/
open Graupel.Proof.Two.Up Graupel.Proof.Two.Up.Held
def Upward : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Wide.Caller C S Sign.Output) u x e M,
  Wide.Limits C A u x e M → let B := (shares R N C H).run ((control R N C).run A); let n := Up.own M - 32 * (M + 2)
  Law.Calls Commit.Call.tests (B ()) (Up.tests M) ∧ ((u.under id (32 * (M + 2))).under id n).Bounds Commit.Call.isOra B ∧
  Commit.Parts Commit.Call.isOra B (fun k m => x k (m + k * n + k * (32 * (M + 2)))) fun k m => e k (m + k * n + k * (32 * (M + 2)))
def Waits : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Wide.Caller C S Sign.Output),
  (Commit.last (Up.seals C E)).chance ((shares R N C H).run ((control R N C).run A)) ≤
    (Up.Pad.real (Wide.pads R N)).chance ((middle R N C H).run ((control R N C).run A))
/-- An attempt that guard lists was closed by all honest signers on the same inputs. Where the builds differ, the layer
toHanded drops the sum of the locks, so the false value changes nothing. -/
def Agrees : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Wide.Caller C S Sign.Output), R.Fits →
  (Up.Pad.ideal (Wide.pads R N)).chance ((middle R N C H).run ((control R N C).run A)) ≤
    (once Up.Draws.dist false).chance ((holders R C H given).run ((guard R).run
      ((toHanded R N C _).run ((Reductions.control R N C _).run A))))
def Fresh : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) (α : Type) (v : Up.Held.Ends E α) B,
  (once Up.Draws.dist true).chance ((holders R C H v).run B) ≤ (handed R C H v).chance B
def Relayed : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) (α : Type) (v : Up.Held.Ends E α), R.Fits → ∀ B,
  (handed R C H v).chance B ≤ (held R C H v).chance ((passing (toHeld R α) _).run B)
def Hop5 : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) eK a, Ranges C R eK a →
  ∀ (α : Type) (v : Up.Held.Ends E α) B,
  (held R C H v).chance B ≤ (floods (Sign.Top.dist E) R.most H SumRequest.real).chance ((asks R C H v).run B) + eK
/-- A lock that opens at the ideal signer belongs to an attempt that guard lists. -/
def Known : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ B,
  (floods (Sign.Top.dist E) R.most H (SumRequest.ideal (2 ^ C.bits))).chance
      ((asks R C H given).run ((passing (toHeld R _) _).run ((guard R).run B))) ≤
    (sign C E).chance ((toSign R C H _).run ((toHeld R _).run B))
end

/-! ## The hops at the ideal signer -/
section
open Graupel.Proof.Sign Graupel.Proof.Two.Sign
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
def Hop10 : Prop := ∀ C (E : Two.Sign.Engine) B v, Positive v → v.Bounds Sign.Call.isOra B →
  Near ((tried C E .ideal).chance B) ((tried C E .hidden).chance B) (v.hideX 1 (Sign.own C) eSeed) (v.hideE 1 (Sign.own C) eSeed)
def Hop13 : Prop := ∀ C (E : Two.Sign.Engine) B,
  (tried C E .hidden).chance B ≤ phi ^ C.tries * (tried C E .early).chance B + eSmooth
def Hop14 : Prop := ∀ C (E : Two.Sign.Engine) L, Premises C E L → ∀ B,
  (tried C E .early).chance B ≤ L.CG * (tried C E .sim).chance B ^ (1 - 1 / 450 : ℝ) + L.est
def Hop15 : Prop := ∀ C (E : Two.Sign.Engine) L, Premises C E L → ∀ B,
  (tried C E .sim).chance B ≤ L.eγ + L.Fρ * keyTestRate⁻¹ * (plain C E fun A => Stock.key.map (Common.image A)).chance B
/-- A valid signature on a message whose lock never opened gives a key-only forgery. A call of the lock at a false value
or on a rejected attempt shows nothing of the coin by which the forger rejects in advance. -/
def Ending : Prop := ∀ (C : Caps) (E : Proof.Sign.Engine) B (v : Gains), C.bits = 400 → (∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) →
  Positive v → v.Bounds Sign.Call.isOra B → (∀ i, Leaves Key.Hinted (B i)) →
  (plain C E fun A => Stock.key.map (image A)).chance B ≤
    LastMessage.unseen * (√(Common.World.rom.nma65 true ((LastMessage.toForger C E).run B) + v.freshE 1 (Sign.own C) C.tries eCell) +
      v.freshX 1 (Sign.own C) C.tries eCell) ^ 2 + (max 0 (v.search 1 (Sign.own C) (1 / 2 ^ 512)) + 1 / 2 ^ 198)
end
end Graupel.Release
