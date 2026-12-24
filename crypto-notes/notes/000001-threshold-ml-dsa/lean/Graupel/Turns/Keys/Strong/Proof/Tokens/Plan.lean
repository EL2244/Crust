import Graupel.Turns.Keys.Strong.Proof.LowPlan
import Graupel.Turns.Keys.Strong.Statement.Tokens
open Graupel.Proof
/-! # After key generation, the strong forms with tokens: the games and the hops

Above the signer with tokens each game has a list of passed attempts, each with its μ, its name and its picked point, and a
packed list wins if it holds a point that is not listed, or more entries than there are listed attempts. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Tokens
open Classical Finset Function Common Common.Threshold
open Common (Game Layer Gains Sends)
open Common.Hop (once)
open Graupel.Proof.Two
open Graupel.Proof.Two.Whole.Wide (Tokens.Call Tokens.Call.Reply Tokens.Op Tokens.Op.Reply)
open Graupel.Proof.Two.Whole.Wide.Tokens (Content Links Memory tested)
open Graupel.Proof.Two.Up.Tokens.Held (Rosters Ask Fits floods)
open Graupel.Proof.Up (Seeds)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Sign.Tokens (flag eMask eToken)
open Graupel.Tamper (Change Near any ora shifted)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (halves bare blank below)
open Graupel.Release (relast)
open Graupel.Release.Marks (Done Points steerAt against given)
export Graupel.Turns.Whole.Pass (Closing closings Live Guarded ask top)
export WithTokens (Shift Forger Caller both drawing low store toWide toHanded toHeld toSign ownMasks toTokens fresh resharing Rare setup
  rosters links)

/-! ## The games with no stages -/
section
variable {E : Two.Sign.Engine} {S : Two.Up.Setup E} (R : Rosters S) (N : Links S) (C : Sign.Caps) (H : ℕ)
/-- A point that a member picked, with its data of round R1, the openers and the attempt. -/
abbrev Picked (S : Two.Up.Setup E) := Content S × Seeds × Fin 56 × Bytes
/-- The locks and the picked points. -/
abbrev Book (S : Two.Up.Setup E) := List (Closing S) × List (Picked S)
variable {C} in
/-- The answer of the layer control, with the point that the call picks, if any. -/
def answering (T : Up.Table E) : (x : Tokens.Call C S) → Memory S → Whole.Wide.Tokens.Above C S ((x.Reply × Memory S) × List (Picked S))
  | .steer r i x, s => match s.tries r i with
    | .opened a W => tested W.task.set (.w (W.rid N) i) (W.reply i).2 (x i) >>= fun
      | none => pure ((none, s), [])
      | some y => (fun u => ((some u.1, s.put r i (u.1.elim .over (.steered a W x))), u.2.toList.map (W, x, i, ·))) <$>
          steerAt Whole.Wide.Tokens.asking T.A W.mu (Graupel.widen (Whole.drop #W.task.set) ((W.reply i).1 - ∑ k ∈ W.task.set, (y k).2))
    | _ => pure ((none, s), [])
  | x, s => (·, []) <$> Whole.Wide.Tokens.answer R N T x s
abbrev Ended (S : Two.Up.Setup E) := (Sign.Output × Book S) × List (Party × Content S)
/-- The layer control, which also returns the locks and the picked points. -/
def booking : Layer (Two.Up.Given S) (Tokens.Call.Reply (C := C) (S := S)) Sign.Output (Up.Table E × (Party → S.Share))
    (Tokens.Op.Reply (C := C) (S := S)) (Ended S) where
  σ := (Up.Table E × Memory S) × Book S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := (fun y => (y.1, y.2, [], [])) <$> (Whole.Wide.Tokens.control R N C Sign.Output).first i
  host x s := (fun r => (r.1.1, (s.1.1, r.1.2), closings s.1.2 x ++ s.2.1, r.2 ++ s.2.2)) <$>
    answering R N (added s.1.1 (s.1.2.e.getD 0)) x s.1.2
  last y s := pure ((y, s.2), s.1.2.log)
/-- The attempts on which all honest members sent on one input, each with a true value and an accepting bit. -/
def freed (κ : Proof.Up.Keys E) (T : Up.Table E) (l : Book S) : List Done :=
  ((l.1 ×ˢ l.2).filter fun (c, n) => decide ((∀ k ∈ c.W.task.hon R, ∃ d ∈ l.1, d.a.party = k ∧ d.lock T = c.lock T ∧ d.Holds κ T) ∧
    c.Holds κ T ∧ n = (c.W, c.r, c.a.i, n.2.2.2))).map fun (c, n) => (c.W.mu, (c.W.rid N, c.a.i), n.2.2.2)
def shares₀ := relast (Whole.Wide.Tokens.shares R N C H (fun a _ _ => a) (against [])) fun (y : Ended S) s =>
  (Whole.Wide.Tokens.shares R N C H (fun a _ _ => a) (against (freed R N s.1 (added s.1.table s.2.1.1.e) y.1.2))).last (y.1.1, y.2) s
def middle₀ := relast (Whole.Wide.Tokens.middle R N C H (fun a _ _ => a) (against [])) fun (y : Ended S) s =>
  (Whole.Wide.Tokens.middle R N C H (fun a _ _ => a) (against (freed R N s.1 (added s.1.table s.2.1.1.e) y.1.2))).last (y.1.1, y.2) s
/-- What the layer guard keeps: the added error, the streams of the blocks, the attempts with a pick, the picked points and
the passed attempts. -/
structure Seen (S : Two.Up.Setup E) where
  (e : E.sub.R) (blocks : List Streams) (live : Sign.Name → Option Live) (point : Sign.Name → Option Bytes) (freed : List Done)
variable (κ : Proof.Up.Keys E)
/-- The ciphertexts of each honest member hold l' and an accepting bit. -/
def Seen.Frees (s : Seen S) (h : Live) (l' : Fin P4) : Prop := let T := added κ.table s.e
  ∀ j ∈ h.x.set \ R.bad h.r, Graupel.Release.Holds S κ T j (S.eval T h.α) h.x.k h.c l'
def guarding : (x : Ask S) → Seen S → Guarded S (x.Reply × Seen S)
  | .add e, s => (fun b => (b, if b then { s with e := e } else s)) <$> ask (.add e)
  | .sum (.more x) r n, s => ask (.sum (.more x) r n) >>= fun
    | none => pure (none, s)
    | some u => top (.inl (.inr (.tau (x.pre ++ List.ofFn u ++ x.post)))) >>= fun tau =>
      (fun b => (some u, { s with blocks := s.blocks ++ List.ofFn b })) <$> Up.streams top tau x.nb
  | .sum (.moment x) r n, s => ask (.sum (.moment x) r n) >>= fun y => match y, x.m, s.blocks[x.no]? with
    | some w, some m, some α => digest (Up.hashing top) κ.table.pk m >>= fun mu =>
      (fun u => (y, { s with live := update s.live x.τ (u.1.map fun u => ⟨r, x, α, u.2, mu⟩), point := update s.point x.τ u.2 })) <$>
        steerAt top κ.table.A mu (x.rounded w)
    | _, _, _ => pure (y, s)
  | .sum (.close τ l') r n, s => (fun y => (y, match y, s.live τ with
      | some _, some h => if s.Frees R κ h l' then { s with freed := (h.mu, τ, (s.point τ).getD []) :: s.freed } else s
      | _, _ => s)) <$> ask (.sum (.close τ l') r n)
  | x, s => (·, s) <$> ask x
/-- A layer of the proof, which is shown the keys. It changes no request, and it returns the list of passed attempts. -/
def guard₀ : Layer (Two.Up.Given S) (Two.Up.Tokens.Held.Ask.Reply (S := S)) Sign.Output (Proof.Up.Keys E × Two.Up.Given S)
    (Two.Up.Tokens.Held.Ask.Reply (S := S)) (Sign.Output × List Done) where
  σ := Proof.Up.Keys E × Seen S
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i.2, i.1, ⟨0, [], fun _ => none, fun _ => none, []⟩)
  host x s := (fun r => (r.1, s.1, r.2)) <$> guarding R s.1 x s.2
  last y s := pure (y, s.2.freed)
end
/-- The record after a call to the signer with tokens, which leads from the tries t to the tries t'. -/
def pointing {β : Type} {E : Proof.Sign.Engine} (n : Points) (A : Mat) (t t' : Sign.Tries β) : (x : Sign.Tokens.Call) → x.Reply E → Points
  | .moment x .., r => n.used A t t' (.moment x) r
  | .lock x, _ => match t.stage x.τ, t'.stage x.τ with
    | .ready _ a _, .over => if a.delta x.l' = 0 ∧ a.rejected x.l' = 0 then { n with freed := x.τ :: n.freed } else n
    | _, _ => n
  | _, _ => n
/-- The game with one ideal signer with tokens, won by a valid signature at a point that is not spent. -/
def tokens₀ (C : Sign.Caps) (E : Two.Sign.Engine) : Game (Sign.Public E) (Sign.Tokens.Call.Reply E) Sign.Output :=
  .on (Sign.Top.dist E) ((fun r => (r.1, (r.2, (Sign.Tries.start, ()), fun _ => none), Points.start)) <$> Two.Sign.start E)
    (fun x s => (fun r => (r.1, (s.1.1, r.2), pointing s.2 s.1.1.1.pk.A s.1.2.1.1 r.2.1.1 x r.1)) <$> Sign.Tokens.answer C E s.1.1 x s.1.2)
    fun y s => s.2.beaten (Up.hashing call) s.1.1.1.pk y

/-! ## The games with stages -/
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party)
def ideal (strict : Bool) : Game (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) (Forgery Crew.types) :=
  let Γ := Whole.ideal F Z C strict
  let up (z : Crew.Oracle) : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) z.Ans := call (Sum.inr (Sum.inl z))
  (WithTokens.dealt F Z C).playing o C Γ.ν up [] Γ.host (WithTokens.noting F Z Opens) (fun f l g => do
    let b ← (fun b => decide b) <$> (beyond F Z l f g.1).via up
    let μ (m : Bytes) := digest (fun x => up (.inl (.H x))) g.1.log.pub.pk m
    let own ← μ f.msg
    let others ← ((Whole.named F Z g.1.log).filter (· ≠ f.msg)).mapM μ
    pure (b && decide (Whole.Apart F g.2 ∧ (strict → own ∉ others)))) false
def listing := both o (booking (rosters E Z C) (links F Z C) caps) Tokens.Call.isOra ((none, [], []), []) id
  (fun (d : Change) s => ((d.below s.1.1, s.1.2), s.2)) fun b s => ((below b s.1.1, s.1.2), s.2)
def shares := let L := shares₀ (rosters E Z C) (links F Z C) caps 0
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Tokens.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E Z C d κ s.1, s.2)
def middle := let L := middle₀ (rosters E Z C) (links F Z C) caps 0
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Tokens.Op.isOra (Prod.map blank id) halves
    fun d κ s => (store E Z C d κ s.1, s.2)
variable (E)
def guard := IdealKeygen.relayed (D := o.Choice) (Tamper.passing (guard₀ (rosters E Z C)) Ask.isOra any (none, []) id
  fun (d : Change) s => pure (d.low s.1, s.2)) (onBelow Ask.isOra) any (Prod.map bare id) halves fun κ s => (s.1, κ, s.2.2)
def holders := let L := Whole.Pass.holders (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => store E Z C d κ s
def handed := let L := Whole.Pass.handed (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Ask.isOra id id fun d κ s => store E Z C d κ s
def offsets := IdealKeygen.relayed (D := o.Choice) (Tamper.passing (Graupel.Release.passing
    (Up.Tokens.Held.toHeld (rosters E Z C) (Sign.Output × List Done)) (Up.Keys engine)) Ask.isOra any (none, []) id
    fun (d : Change) s => pure ⟨d.below s.T, d.disks E (Z.f + 1) Z.N C 0 s.d, s.y⟩) (onBelow Ask.isOra) any id id
  fun (κ : Up.Keys engine) s => (s.1, ⟨below (halves κ) s.2.T, s.2.d, s.2.y⟩)
def held := let L := Whole.Pass.held (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Tokens.Held.Call.isOra id id fun _ _ s => s
def asks := let L := Whole.Pass.asks (rosters E Z C) caps 0 given
  drawing o (ν := L.ν) (f := L.first) (h := L.host) (l := L.last) Up.Tokens.Held.Call.isOra id id fun _ _ s => s
variable {E}
def tokens := IdealKeygen.twice (I₀ := Unit) (tokens₀ caps engine) Sign.Tokens.Call.isOra any false
  (fun d s => (true, (shifted d s.1.1, s.1.2), s.2))
  (fun _ => (fun κ => (bare κ.table.toPublic, κ, ((κ.k, seedOf κ.x), (.start, ()), fun _ => none), Points.start)) <$>
    (Up.start engine).via fun z => call (Sum.inr z))
  (fun (c : o.Choice) κ _ => low o c κ) fun κ s => (halves κ, ((κ.k, seedOf κ.x), s.1.2), s.2)

/-! ## The hops -/
/-- A list that wins solves MSIS, or a member was barred, or the packed list goes beyond the attempts that excuse. -/
def Split : Prop := ∀ (form : Form) (E : Evaluator) (F : Whole.Primitives E) Z o C n (A : Caller F Z o Listed),
  (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → WithTokens.chance F Z o C Opens (form.goal F Z) A ≤
    WithTokens.chance F Z o C Opens (WithTokens.barred F Z) A + World.rom.msis65 ((form.solver F Z o C n).run A) +
      WithTokens.chance F Z o C Opens (beyond F Z) ((form.first F Z o n).run A)
/-- Each count lies below the count on ciphertexts, at one more ε in the clear. -/
def Counts : Prop := ∀ (form : Form) (E : Evaluator) (F : Whole.Primitives E) Z (o : Origin) C (c : Count) (ε : ℝ) A, 0 ≤ ε →
  o.Correct E ε → WithTokens.chance F Z o C c.test (form.goal F Z) A ≤ WithTokens.chance F Z o C Opens (form.goal F Z) A + (c.error ε - ε)
export WithTokens (Always Fitting control)
def Outer : Prop := Always fun _ F Z o C A => WithTokens.chance F Z o C Opens (beyond F Z) A ≤
  advantage (Whole.pairPrf F) ((WithTokens.toPairPrf F Z o C (beyond F Z)).run A ()) +
    Whole.collision F ((WithTokens.toCollision F Z o C).run A ()) + 1 / 2 ^ 257 + (ideal F Z o C false).chance A
def Mus : Prop := Always fun _ F Z o C A => ∀ (v : Gains) (M : ℕ), v.Bounds (isOracle o) A → Sends (isOracle o) A M →
  (ideal F Z o C false).chance A ≤ (ideal F Z o C true).chance A + v.collide 1 (2 ^ 14 * (M + 2)) (1 / 2 ^ 512)
/-- An attempt that passed in the game on single attempts excuses above, and the least honest member picked its point. -/
def Mirrors : Prop := Always fun _ F Z o C A => (∀ i, Leaves (fun f : Forgery Crew.types => weight f.sig.h ≤ 55) (A i)) →
  (ideal F Z o C true).chance A ≤
    (Commit.real (Up.seals caps engine.toEngine)).chance ((shares F Z o C).run ((listing F Z o C).run ((toWide F Z o C).run A)))
def Waits : Prop := Fitting fun _ F Z o C => ∀ B,
  (Commit.last (Up.seals caps engine.toEngine)).chance ((shares F Z o C).run ((listing F Z o C).run B)) ≤
    (Up.Pad.real (Whole.Wide.Tokens.pads (rosters _ Z C) (links F Z C))).chance ((middle F Z o C).run ((listing F Z o C).run B))
def Agrees : Prop := Fitting fun E F Z o C => ∀ B,
  (Up.Pad.ideal (Whole.Wide.Tokens.pads (rosters _ Z C) (links F Z C))).chance ((middle F Z o C).run ((listing F Z o C).run B)) ≤
    (once Up.Tokens.Draws.dist false).chance ((holders E Z o C).run ((guard E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run B))))
def Fresh : Prop := Fitting fun E _ Z o C => ∀ B,
  (once Up.Tokens.Draws.dist true).chance ((holders E Z o C).run B) ≤ Game.chance (handed E Z o C) B
def Avoids : Prop := Always fun E F Z o C A => ∀ i, Law.Calls resharing
  ((guard E Z o C).run ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A))) i) 0
def Relayed : Prop := Fitting fun E _ Z o C => ∀ B, (∀ i, Law.Calls resharing (B i) 0) →
  Game.chance (handed E Z o C) B ≤ Game.chance (held E Z o C) ((offsets E Z o C).run B)
def Hop5 : Prop := Fitting fun E _ Z o C => ∀ e, 0 ≤ e → Rare E Z o C e → ∀ B, Game.chance (held E Z o C) B ≤
  (floods (Sign.Top.dist engine.toEngine) Z.N 0 SumRequest.real).chance ((asks E Z o C).run B) + e
/-- The hash answers by v, and the matrix at rho is A. -/
def trueAsk {E : Two.Sign.Engine} {S : Two.Up.Setup E} {D D₀ ρ : Type} (v : Bytes → Out) (rho : Key) (A : Mat) :
    (x : (Ask S ⊕ D) ⊕ D₀) → IdealKeygen.Drawn (Tamper.Named Up.Tokens.Held.Ask.Reply D) D₀ ρ x → Prop
  | .inl (.inl (.sum (.ora z) ..)), y => Sign.Low.trueTop v rho A z y
  | _, _ => True
/-- The caller returns a list of valid signatures with different commitments. -/
def Sound {E : Two.Sign.Engine} {S : Two.Up.Setup E} {D D₀ ρ : Type} (B : Two.Up.Given S → Prog _
    (IdealKeygen.Drawn (Tamper.Named (Up.Tokens.Held.Ask.Reply (S := S)) D) D₀ ρ) Sign.Output) : Prop :=
  ∀ v A i, Sign.Low.Gives (trueAsk v i.1.rho A) (Sign.Low.Sound v ⟨i.1.rho, A, high i.1.T⟩) (B i)
def Packed : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C n (A : Caller F Z o Listed), let A' := (packs F Z o n).run A
  (∀ i, Leaves (fun f : Forgery Crew.types => weight f.sig.h ≤ 55) (A' i)) ∧
  Sound ((toHanded F Z o C).run ((control F Z o C).run ((toWide F Z o C).run A')))
/-- A lock that opens at the signer with tokens belongs to an attempt that guard lists. So such a list that goes beyond
guard's list holds a signature at a point that is not spent. -/
def Known : Prop := Fitting fun E _ Z o C => ∀ B, Sound B →
  (floods (Sign.Top.dist engine.toEngine) Z.N 0 (SumRequest.ideal (2 ^ caps.bits))).chance
      ((asks E Z o C).run ((offsets E Z o C).run ((guard E Z o C).run B))) ≤
    Game.chance (tokens o) ((toSign E Z o C).run ((toHeld E Z o C).run B))
def Masked : Prop := ∀ o B, Game.chance (tokens o) B ≤ Game.chance (tokens o) ((ownMasks o).run B)
def Carried : Prop := ∀ o B, Game.chance (tokens o) B ≤ Game.chance (sign o (· = flag)) ((toTokens o flag).run B) + eMask
def Raised : Prop := ∀ o B, Game.chance (tried o (· = flag) .ideal) (fresh o flag B) ≤
  Game.chance (bare' o .ideal) (fresh o none B) + caps.tries * eToken
def Hidden : Prop := ∀ o B, let B' := fresh o none ((ownMasks o).run B)
  Game.chance (bare' o .ideal) B' ≤ Game.chance (bare' o .hidden) B' + (caps.tries + caps.tries) * Sign.eSeed
structure Hops : Prop where
  (split : Split) (counts : Counts) (outer : Outer) (mus : Mus) (mirrors : Mirrors) (waits : Waits) (agrees : Agrees) (fresh : Fresh)
  (avoids : Avoids) (relayed : Relayed) (hop5 : Hop5) (packed : Packed) (known : Known) (masked : Masked) (carried : Carried)
  (raised : Raised) (hidden : Hidden)
end Graupel.Turns.Keys.Strong.Tokens
