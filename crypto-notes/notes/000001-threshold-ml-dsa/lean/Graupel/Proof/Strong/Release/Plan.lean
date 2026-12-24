import Graupel.Proof.OneMore.LowSound
import Graupel.Proof.Release.Plan
import Graupel.Statement.Strong.Release.Claim
open Graupel.Reductions
/-! # Graupel: the games and hops of the proof for the strong and one-more forms at a true release

Above the ideal signer each game has a list of released attempts, each with its μ, its name and its picked point, and a
packed list wins if it holds a point that is not listed, or more entries than there are listed attempts. The games with
one ideal signer keep the points that released attempts picked, and a valid signature at another point wins. -/
noncomputable section
namespace Graupel.Release.Marks
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof
open Graupel.OneMore (unpack High packed advMsis)

/-! ## The upper games -/
section
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
/-- The real game, won by a packed list that goes beyond the released attempts. -/
def beyond := success F T N (beyondGoal F T N)
/-- The game with fresh coins, as Graupel.ideal but for the record and the verdict. -/
def ideal (strict : Bool) : Game (Given E) (Moves F T N) (Forgery types) :=
  let ora (z : Oracle) : Prog Cell Cell.Ans z.Ans := call (Sum.inl z)
  .on Cell.dist ((fun y => (y.1, (y.2, []), [])) <$> opening F T N C ora)
    (fun x s => (fun r => (r.1, r.2, marked F T N s.1.1 (entries F T N s.1.1 x r.1) ++ s.2)) <$>
      hosting F T N ora (listing F C ora freshly) x s.1)
    fun f g => do
      let ok ← (beyondGoal F T N g.2 f g.1.1).via ora
      let μ (m : Bytes) := digest (fun x => ora (.H x)) g.1.1.log.pub.pk m
      let own ← μ f.msg
      let others ← (g.1.1.log.events.filterMap fun
        | .step _ _ (.inl (.sign r)) (.openers ..) _ => if r.msg = f.msg then none else some r.msg | _ => none).mapM μ
      pure (decide ok && decide (Apart F g.1.2 ∧ (strict → own ∉ others)))
end

/-! ## The game on single attempts -/
/-- A released attempt: its μ, its name and its point. -/
abbrev Done := Bytes × Sign.Name × Bytes
/-- The list L holds a point that no attempt of l with this μ has, or more entries than l has such attempts. -/
def Outruns (l : List Done) (mu : Bytes) (L : List (High × Sig)) : Prop :=
  (∃ e ∈ L, ∀ τ, (mu, τ, mu ++ w1Encode e.1) ∉ l) ∨ {τ | ∃ z, (mu, τ, z) ∈ l}.ncard < L.length
/-- The program steer, which also gives the picked point. -/
def steerAt {Q : Type} {V : Q → Type} {E : Sign.Engine} (up : (z : Sign.Top) → Prog Q V (z.Ans E)) (A : Mat) (mu : Bytes)
    (wt : Rounded) : Prog Q V (Option Up.Pick × Option Bytes) := do
  let o ← each 16 fun j => Up.hashing up (Signer.points Sign.row A mu wt j)
  (fun c => ((firstGood c).map fun j => (Sign.short (o j), c j), (firstGood c).map (Signer.points Sign.row A mu wt))) <$>
    Sign.balls (Up.hashing up) o
section
open Graupel.Proof.Two Graupel.Proof.Two.Up Graupel.Proof.Two.Whole Graupel.Proof.Two.Whole.Wide
open Graupel.Proof.Two.Up.Held (Rosters)
open Graupel.Proof.Up (Seeds Ls position)
open Graupel.Proof.Up.Held (Ends added)
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) (C : Sign.Caps) (H : ℕ)
/-- A point that a party picked, with its data of step W1, the openers and the attempt. -/
abbrev Note (S : Two.Up.Setup E) := Content S × Seeds × Fin 56 × Bytes
/-- The last messages and the picked points. -/
abbrev Book (S : Two.Up.Setup E) := List (Closing S) × List (Note S)
variable {C} in
/-- The answer of the layer control, with the point that the request picks, if any. -/
def answering (T : Up.Table E) : (x : Wide.Call C S) → Memory S → Wide.Above C S ((x.Reply × Memory S) × List (Note S))
  | .steer r i x, s => match s.tries r i with
    | .opened a W => tested W.task.set (.w (W.rid N) i) (W.reply i).2 (x i) >>= fun
      | none => pure ((none, s), [])
      | some y => (fun o => ((some o.1, s.put r i (o.1.elim .over (.steered a W x))), o.2.toList.map (W, x, i, ·))) <$>
          steerAt asking T.A W.mu ((W.reply i).1 - ∑ k ∈ W.task.set, (y k).2)
    | _ => pure ((none, s), [])
  | x, s => (·, []) <$> Wide.answer R N T x s
abbrev Ended (S : Two.Up.Setup E) := (Sign.Output × Book S) × List (Party × Content S)
/-- The layer control, which also returns the last messages and the picked points. -/
def control : Layer (Two.Up.Given S) (Wide.Call.Reply (C := C) (S := S)) Sign.Output (Up.Table E × (Party → S.Share))
    (Op.Reply (C := C) (S := S)) (Ended S) where
  σ := (Up.Table E × Memory S) × Book S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun y => (y.1, y.2, [], [])) <$> (Reductions.control R N C Sign.Output).first i
  host x s := (fun r => (r.1.1, (s.1.1, r.1.2), closings s.1.2 x ++ s.2.1, r.2 ++ s.2.2)) <$>
    answering R N (added s.1.1 (s.1.2.e.getD 0)) x s.1.2
  last o s := pure ((o, s.2), s.1.2.log)
/-- The attempts on which all honest signers sent on the same two inputs, each with a true value and an accepting bit. -/
def freed (κ : Proof.Up.Keys E) (T : Up.Table E) (l : Book S) : List Done :=
  ((l.1 ×ˢ l.2).filter fun (c, n) => decide ((∀ k ∈ c.W.task.hon R, ∃ d ∈ l.1, d.a.party = k ∧ d.lock T = c.lock T ∧
    d.z T = c.z T ∧ d.Holds κ T) ∧ c.Holds κ T ∧ n = (c.W, c.r, c.a.i, n.2.2.2))).map fun (c, n) =>
      (c.W.mu, (c.W.rid N, c.a.i), n.2.2.2)
/-- The last step that reads the list l. -/
def against (l : List Done) : Ends E Sign.Output := fun o pk _ => o.elim (pure false) fun f =>
  (fun mu => decide (Outruns l mu (unpack f.2.ct))) <$> digest (Up.hashing call) pk f.1
def shares := relast (Wide.shares R N C H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Wide.shares R N C H (fun a _ _ => a) (against (freed R N s.1 (added s.1.table s.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def middle := relast (Wide.middle R N C H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Wide.middle R N C H (fun a _ _ => a) (against (freed R N s.1 (added s.1.table s.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def store := relast (Whole.store C R N H (fun a _ _ => a) (against [])) fun (o : Ended S) s =>
  (Whole.store C R N H (fun a _ _ => a) (against (freed R N s.1.1 (added s.1.1.table s.1.2.1.1.e) o.1.2))).last (o.1.1, o.2) s
def wide : Game (Two.Up.Given S) (Wide.Call.Reply (C := C) (S := S)) Sign.Output :=
  ((control R N C).comp (shares R N C H)).comp (Commit.real (Up.seals C E))

/-! ## The games on sums -/
/-- What the layer guard keeps: the added error, the streams of the blocks, the attempts that wait for step W3 with their
committees, the picked points, and the released attempts. -/
structure Seen (S : Two.Up.Setup E) where
  (e : E.sub.R) (blocks : List Streams) (live : Sign.Name → Option (ℕ × Proof.Up.Kept Unit)) (point : Sign.Name → Option Bytes)
  (freed : List Done)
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
      (fun o => (y, { s with
        live := update s.live x.τ (o.1.map fun o => (r, ⟨x, α, o.1, o.2, ()⟩)), point := update s.point x.τ o.2 })) <$>
        steerAt top κ.table.A mu (roundTo 14 (w + x.uo) + x.sh)
    | _, _, _ => pure (y, s)
  | .sum (.close τ l') r n, s => ask (.sum (.close τ (s.reported R κ τ l')) r n) >>= fun y => match y, s.live τ with
    | some _, some h => (fun mu => (y, { s with
        live := update s.live τ none
        freed := if s.Frees R κ h l' then (mu, τ, (s.point τ).getD []) :: s.freed else s.freed })) <$>
        digest (Up.hashing top) κ.table.pk (h.2.x.m.getD [])
    | _, _ => pure (y, s)
  | x, s => (·, s) <$> ask x
/-- A layer of the proof, which is shown the keys. It follows the attempts on the sums, reports a false value where the
builds differ, and returns the list of released attempts with the output. -/
def guard : Layer (Two.Up.Given S) (Held.Ask.Reply (S := S)) Sign.Output (Proof.Up.Keys E × Two.Up.Given S) (Held.Ask.Reply (S := S))
    (Sign.Output × List Done) where
  σ := Proof.Up.Keys E × Seen S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.2, i.1, ⟨0, [], fun _ => none, fun _ => none, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> guarding R s.1 x s.2
  last o s := pure (o, s.2.freed)
/-- The last step that reads the list in the output. -/
def given : Ends E (Sign.Output × List Done) := fun o pk _ => against o.2 o.1 pk []
end

/-! ## The games with one ideal signer -/
section
open Graupel.Proof.Sign Graupel.Proof.Two.Sign
variable {Q Z γ ρ β κ σ : Type} {R : Q → Type} {V : Z → Type}
/-- The host of the ideal signer, with the record. -/
def noting (C : Caps) (code : κ → Sign.Code R V β γ ρ σ) (key : κ → PK) (x : Sign.Call Z γ) (s : (κ × Tries β × σ) × Points) :
    Prog Q R (x.Reply V ρ × (κ × Tries β × σ) × Points) :=
  (fun r => (r.1, r.2, s.2.next (key s.1.1).A s.1.2.1 r.2.2.1 x r.1)) <$> Sign.hosting C code key x s.1
/-- The last step, on the hash as the code reads it. -/
abbrev ending (code : κ → Sign.Code R V β γ ρ σ) (key : κ → PK) (o : Sign.Output) (s : (κ × Tries β × σ) × Points) : Prog Q R Bool :=
  s.2.beaten ((code s.1.1).hash s.1.2.2) (key s.1.1) o
variable (C : Caps) (E : Two.Sign.Engine)
def sign : Game (Public E) (Sign.Reply E) Sign.Output :=
  .on (Top.dist E) ((fun r => (r.1, (r.2, Tries.start, ()), Points.start)) <$> Two.Sign.start E)
    (noting C (Sign.signing C E) (·.1.pk)) (ending (Sign.signing C E) (·.1.pk))
def core : Game Sign.Given MidReply Sign.Output := .on Mid.dist
  (do let k ← sample (Two.Sign.holders E); let K ← sample (unif GeneratorSeed)
      pure (k.given, ((k, K), Tries.start, ()), Points.start))
  (noting C (coring C E) (·.1.pk)) (ending (coring C E) (·.1.pk))
def tried (m : Mode) (ok : Mat → Prop := fun _ => True) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  ((fun k => (k.given, (k, Tries.start, fun _ => none), Points.start)) <$> sample (Two.Sign.holders E))
  (noting C (code C E m) (·.pk)) fun o s => (· && decide (ok s.1.1.pk.A)) <$> ending (code C E m) (·.pk) o s
def plain (C : Caps) (E : Proof.Sign.Engine) (t : Mat → PMF (Vec 6 Fq)) : Game Sign.Given InReply Sign.Output := .on Inner.dist
  (do let A ← sample (unif Mat); let T ← sample (t A); let k ← sample (plains C (A, T))
      pure (k.given, (k, Tries.start, fun _ => none), Points.start))
  (noting C (simulated C E call) (·.pk)) (ending (simulated C E call) (·.pk))
end

/-! ## The upper hops -/
section
open Graupel.Proof.Two Graupel.Proof.Two.Whole
/-- Two signatures with one commitment solve MSIS, and otherwise the list is packed. -/
def SplitMore : Prop := ∀ E (F : Primitives E) T N C n (A : ManyAdversary F T N), (∀ x, Leaves (·.2.2.length ≤ n) (A x)) →
  forgeMore F T N C A ≤ advMsis F T N C n A + beyond F T N C (packed F T N n A)
/-- Two signatures with one hash solve MSIS, or they show two inputs of the hash with equal first 48 bytes. -/
def SplitStrong : Prop := ∀ E (F : Primitives E) T N C (A : StrongAdversary F T N) (v : Gains) (M : ℕ), v.Bounds Move.isOracle A →
  Sends Move.isOracle A M → forgeStrong F T N C A ≤ advMsis F T N C 2 (Marked.both F T N A) +
    v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 384) + beyond F T N C (packed F T N 1 (single F T N A))
/-- The PRF, collisions of the hash, and repeated strings. -/
def Outer : Prop := Always fun _ F T N C A =>
  beyond F T N C A ≤ advPrf F T N C A + advCollision F T N C A + 1 / 2 ^ 257 + (ideal F T N C false).chance A
/-- Two messages with one μ. -/
def Mus : Prop := Always fun _ F T N C A => ∀ (v : Gains) (M : ℕ), v.Bounds Move.isOracle A → Sends Move.isOracle A M →
  (ideal F T N C false).chance A ≤ (ideal F T N C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- An attempt that is released in the game on single attempts is released in the log and the record above, and the least
honest signer picked its point. -/
def Mirrors : Prop := Always fun E F T N C A => (∀ x, Leaves (fun f : Forgery types => weight f.sig.h ≤ 55) (A x)) →
  (ideal F T N C true).chance A ≤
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
/-- An attempt that guard lists was closed by all honest signers on the same inputs, and they picked its point. -/
def Agrees : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) N (A : Wide.Caller C S Sign.Output), R.Fits →
  (Up.Pad.ideal (Wide.pads R N)).chance ((middle R N C H).run ((control R N C).run A)) ≤
    (once Up.Draws.dist false).chance ((holders R C H given).run ((guard R).run
      ((toHanded R N C _).run ((Reductions.control R N C _).run A))))
/-- A lock that opens at the ideal signer belongs to an attempt that guard lists. So a list of valid signatures with
different commitments that goes beyond guard's list holds one at a point that is not spent. -/
def Known : Prop := ∀ C H (E : Two.Sign.Engine) (S : Two.Up.Setup E) (R : Rosters S) eK a, Ranges C R eK a → ∀ B,
  (∀ v A i, Sign.Low.Gives (Sign.Low.trueAsk v i.1.rho A) (Sign.Low.Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)) →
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
/-- A valid signature at a point that no released attempt picked gives a key-only forgery. -/
def Ending : Prop := 0.035 ≤ filterRate → ∀ (C : Caps) (E : Proof.Sign.Engine) B (v : Gains), C.bits = 400 →
  (∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) → v.Bounds Sign.Call.isOra B →
  (plain C E fun A => Stock.key.map (image A)).chance B ≤
    LastMessage.unseen * (√(Common.World.rom.nma65 true ((toForger C E).run B) + v.freshE 1 (OneMore.own C + 2) C.tries eCell) +
      v.freshX 1 (OneMore.own C + 2) C.tries eCell) ^ 2 +
      (max 0 (v.search 1 (Sign.own C) (1 / 2 ^ 512)) + (1 / 2 ^ 198 + 1 / 2 ^ 300))
end
end Graupel.Release.Marks
