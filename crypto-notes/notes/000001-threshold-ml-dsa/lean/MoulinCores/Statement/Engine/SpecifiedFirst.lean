import MoulinCores.Statement.Engine.Specified
import MoulinCores.Statement.Engine.First.Translator

/-! # Serac on the engine as specified: keys of the first kind

The game is `play` of `Engine/First/Game` on the ports of `Engine/Specified`, with noise from the chains and the masked values of key generation. A private reply
comes inside the string of a round, as `intake.split` reads it. The adversary has no call of its own for it, as in section 8 of specs/seed-engine.md. The bound runs from the messages of the set-up to the key-only forger. -/
noncomputable section
namespace MoulinCores.Run.First
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open SeedEngine.Specified (Dealing goal Counted Top)
open SeedEngine.Setup.Setting (Hedging freshOpens freshSimulator)
open Frame.Supply (Post Port Wired moves)
namespace Supplied
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C')
  {B α : Type} {RB : B → Type}
variable (B RB) in
/-- The ports of `Engine/Specified`, with the stores for the tag keys. -/
def ports : Ports F C C' (K.Port B) (Port.Ans RB) (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB :=
  { K.ports B RB with low i v y := K.run (.store .low i v y), high i v y := K.run (.store .high i v y) }
variable (B RB) in
abbrev Caller := Player F (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB
/-- The adversary of the functionality, around an adversary of the specified engine, as for the second kind. -/
def relayed (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (P : Caller K B RB α) : RunPlayer F C C' α := do
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let w ← sample (K.lots Z)
  let deep (c : K.Port B) (s : K.Memory Z) : RunPlayer F C C' (c.Ans RB × K.Memory Z) := (K.stack X opens Z w c s).via
    (moves (fun j => ask (.inr (.draw j))) (fun j x => ask (.inr (.start j x))) fun c => ask (.inr (.engine c)))
  Prod.fst <$> P.serve (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.hash z), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.key d), s => (·, s) <$> ask (.inr (.key d))
    | .inr (.collect j n m), s => (·, s) <$> ask (.inr (.collect j n m))
    | .inr (.fail j n), s => (·, s) <$> ask (.inr (.fail j n))
    | .inr (.late x m), s => (·, s) <$> ask (.inr (.late x m))
    | .inr (.deposit j y m), s => (·, s) <$> ask (.inr (.deposit j y m))
    | .inr (.answer a j e), s => (·, s) <$> ask (.inr (.answer a j e))
    | .inr (.draw j), s => deep (.draw j) s
    | .inr (.start j x), s => deep (.top (.inr (.run (.start j x 0)))) s
    | .inr (.engine z), s => deep z.port s) (K.first Z w)
variable {K}
/-- The counts of `Supply.Calls`. Deposits and answers are among the `m` moves. -/
structure Calls (P : Caller K B RB α) (h h' u m n b : ℕ) : Prop where
  hash : P.Calls Sum.isLeft h
  late : P.Calls (fun | .inr (.hash _) => true | _ => false) h'
  raw : P.Calls (fun | .inr (.engine z) => z.hashes | _ => false) u
  moves : P.Calls (fun | .inl _ | .inr (.hash _) => false | .inr (.engine z) => z.steps | _ => true) m
  starts : P.Calls (fun | .inr (.start ..) => true | .inr (.engine z) => z.reads | _ => false) n
  names : Few (fun c (r : Two (fun _ => Out) (Turn.Reply _ _) c) => match c, r with | .inr (.start _ x), some _ => some x | _, _ => none) b P ∅
/-- At most `q` messages and looks of the set-up in the class `o`. -/
def Sends (P : Caller K B RB α) (o : B ⊕ K.setup.Look → Bool) (q : ℕ) : Prop := P.Calls (fun | .inr (.engine z) => z.sends o | _ => false) q
variable (K) in
/-- The adversary of `game` around all translators. -/
def forging (N : Counts) (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB)
    (P : Opened → Caller K B RB (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  MoulinCores.Wire.First.translate panel C C'.1 N (MoulinCores.Wire.First.moving roundings (feigning fun w => translate panel N X (relayed K X opens Z (P w))))
end Supplied
open Supplied

/-- **The ideal world is the game on the functionality,** for each sampler, each value that is shown first and each simulator of the set-up. -/
def IdealIsRuns : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (N : Counts) (ν : Vec 5 Short → PMF Pair) (Y : Type) (show' : Vec 5 ℤ → PMF Y) (B : Type) (RB : B → Type) opens
  (Z : K.setup.Simulator B RB) (P : Y → Caller K B RB (Bytes × Sig)),
  goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (play panel N ν (ports K B RB) show' P)) =
    onRuns panel N ν X show' fun w => relayed K X opens Z (P w)
/-- **The counts,** as for the second kind. -/
def SpecifiedCalls : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (N : Counts) (B : Type) (RB : B → Type) (h h' u m n b : ℕ),
  (∀ ν (Y : Type) (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig)), (∀ w, Calls (P w) h h' u m n b) →
    let G := K.joint (play panel N ν (ports K B RB) show' P)
    Counted G { hashes := 0, steps := m, salts := m, tests := m, names := b } u m ∧ G.Calls (Top.mark Specified.Streaming.Act.brings) n ∧
      ∀ o q, (∀ w, Sends (P w) o q) → G.Calls (fun | .inl c => o c | _ => false) q) ∧
  ∀ opens (Z : K.setup.Simulator B RB) (α : Type) (P : Caller K B RB α), Calls P h h' u m n b →
    (translate panel N X (relayed K X opens Z P)).Calls (h + 4 * m) h' (F.perMove * m)
/-- **The bound from the set-up on,** as for the second kind, with the term for messages of the first kind. -/
def OnSpecified : Prop := ∀ (p : Profile) (F : Frame p) (panel : p.Crew → Finset p.Party) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C')
  (X : F.Rules C C') (N : Counts) (d : Chains) (z : Specified.Sizes) (h h' u m n b : ℕ) (ε a : ℝ), d.Serve p N → Tagged panel X z.k →
  K.Ok X z → MoulinCores.Wire.First.Ok F.rings panel ε →
  let m' := F.perMove * m
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + 4 * m') * ε) (endTerm C N A (h + 4 * m + 4 * m') m')
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 8 * m')
  (∀ (W : K.setup.Wiring) (D : Hedging W) (P : Opened → Caller K (K.Wired D) (Wired.Ans K D) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Calls (P w) h h' u m n b ∧ Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := play panel N d.draw (ports K _ _) opened P; let A := forging panel K X N (freshOpens D) (freshSimulator D) P
    K.onKem X D G ≤ K.kemError X z u m n b D G q q' + ends A ∧ counted A) ∧
  ∀ (D : Dealing K.setup) (P : Opened → Caller K D.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Calls (P w) h h' u m n b ∧ Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := play panel N d.draw (ports K _ _) opened P; let A := forging panel K X N Dealing.Post.opens (Specified.dealtSimulator D) P
    K.onDeal X D G ≤ K.dealError X z u m n b D G e q + ends A ∧ counted A

end MoulinCores.Run.First
