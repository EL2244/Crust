import MoulinCores.Statement.Engine.Specified

/-! # Serac on the engine as specified: keys of the second kind

The game is `playShown` of `Engine/Joined` on the ports of `Engine/Specified`. A dealer makes the signing key, the honest signers draw their noise from the
chains, and the adversary first gets the masked values of key generation. The bound runs from the messages of the set-up to the key-only forger. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open SeedEngine.Specified (Dealing goal Counted Top)
open SeedEngine.Setup.Setting (Hedging freshOpens freshSimulator)
namespace Frame.Supply
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (K : F.Supply C C') (X : F.Rules C C') {B α : Type} {RB : B → Type}
variable (B RB) in
abbrev Player := F.Player (K.Post B) (F.Dg × (p.Party → F.Mac)) fun z => z.port.Ans RB
/-- The adversary of the functionality, around an adversary of the specified engine. It draws its tables at the start, runs `stack` on salts, starts and its
own calls, and hands all other moves on. -/
def through (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (P : K.Player B RB α) : F.RunPlayer C C' α := do
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let w ← sample (K.lots Z)
  let down (c : K.Port B) (s : K.Memory Z) : F.RunPlayer C C' (c.Ans RB × K.Memory Z) := (K.stack X opens Z w c s).via
    (moves (fun j => ask (.inr (.draw j))) (fun j x => ask (.inr (.start j x))) fun c => ask (.inr (.engine c)))
  Prod.fst <$> P.serve (fun
    | .inl z, s => (·, s) <$> ask (.inl z)
    | .inr (.hash z), s => (·, s) <$> ask (.inr (.hash z))
    | .inr (.key a b), s => (·, s) <$> ask (.inr (.key a b))
    | .inr (.collect j n), s => (·, s) <$> ask (.inr (.collect j n))
    | .inr (.fail j n), s => (·, s) <$> ask (.inr (.fail j n))
    | .inr (.late x m), s => (·, s) <$> ask (.inr (.late x m))
    | .inr (.draw j), s => down (.draw j) s
    | .inr (.start j x), s => down (.top (.inr (.run (.start j x 0)))) s
    | .inr (.engine z), s => down z.port s) (K.first Z w)
variable {K}
/-- At most `h` calls of `H`, `h'` of `Hash` and `u` of `H'`, `m` other moves (calls for time among them), and `n` starts and reads of keys. Messages and looks of the set-up, admissions
and namings of what salts hash are no moves. Parties take at most `b` distinct requests. This count is taken over all answers, so a caller that ignores
refusals must stop at the cap. -/
structure Calls (P : K.Player B RB α) (h h' u m n b : ℕ) : Prop where
  hash : P.Calls Sum.isLeft h
  late : P.Calls (fun | .inr (.hash _) => true | _ => false) h'
  raw : P.Calls (fun | .inr (.engine z) => z.hashes | _ => false) u
  moves : P.Calls (fun | .inl _ | .inr (.hash _) => false | .inr (.engine z) => z.steps | _ => true) m
  starts : P.Calls (fun | .inr (.start ..) => true | .inr (.engine z) => z.reads | _ => false) n
  names : Few (fun c (r : Two (fun _ => Out) (Turn.Reply _ _) c) => match c, r with | .inr (.start _ x), some _ => some x | _, _ => none) b P ∅
/-- At most `q` messages and looks of the set-up in the class `o`. -/
def Sends (P : K.Player B RB α) (o : B ⊕ K.setup.Look → Bool) (q : ℕ) : Prop := P.Calls (fun | .inr (.engine z) => z.sends o | _ => false) q
variable (K) in
/-- The adversary of `game` around all translators. -/
def adversary (N : Counts) (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB)
    (P : Opened → K.Player B RB (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  MoulinCores.Wire.translate C C'.1 N (MoulinCores.Wire.moving roundings (feigning fun w => translate N X (K.through X opens Z (P w))))
end Frame.Supply
open Frame.Supply

/-- **The ideal world is the game on the functionality,** at the written adversary, for each simulator of the set-up. -/
def IdealIsRuns : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (N : Counts)
  (ν : Vec 5 Short → PMF Pair) (B : Type) (RB : B → Type) opens (Z : K.setup.Simulator B RB) (P : Opened → K.Player B RB (Bytes × Sig)),
  goal K.serves X.profile K.intake K.form.fn opens Z (F.hidden C C') X.matching (K.joint (Frame.playShown ν N (K.ports B RB) P)) =
    (func X.profile X.matching).Pr (Frame.playShown ν N (F.runPorts C C') fun w => K.through X opens Z (P w))
/-- **The counts.** The game keeps to the counts that `Specified.Whole` and the claims on the calls of its solvers ask for. All translators together call `H` at
most four times for each move, and make at most `perMove` calls of the game on messages. -/
def SpecifiedCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (N : Counts)
  (B : Type) (RB : B → Type) (h h' u m n b : ℕ),
  (∀ ν (P : Opened → K.Player B RB (Bytes × Sig)), (∀ w, Calls (P w) h h' u m n b) → let G := K.joint (Frame.playShown ν N (K.ports B RB) P)
    Counted G { hashes := 0, steps := m, salts := m, tests := m, names := b } u m ∧ G.Calls (Top.mark Specified.Streaming.Act.brings) n ∧
      ∀ o q, (∀ w, Sends (P w) o q) → G.Calls (fun | .inl c => o c | _ => false) q) ∧
  ∀ opens (Z : K.setup.Simulator B RB) (α : Type) (P : K.Player B RB α), Calls P h h' u m n b →
    (Frame.translate N X (K.through X opens Z P)).Calls (h + 4 * m) h' (F.perMove * m)
/-- **The bound from the set-up on.** On a KEM and on keys from a dealer, the chance of a forgery is at most the error of set-up and engine plus `joinedBound` at
the written forger. The last part of each line counts the calls of this forger. -/
def OnSpecified : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (K : F.Supply C C') (X : F.Rules C C') (N : Counts)
  (d : Chains) (z : Specified.Sizes) (h h' u m n b : ℕ) (ε a : ℝ), d.Serve p N → Joined X z.k → K.Ok X z → F.rings.Ok ε →
  let m' := F.perMove * m
  let ends (A : Adversary p (Bytes × Sig)) := joinedBound p N a ((h' + m') * ε) (endTerm C N A (h + 4 * m + 4 * m') (2 * m'))
  let counted (A : Adversary p (Bytes × Sig)) := ∀ k, Law.Calls (fun _ => true) (forger N C A k) (h + 4 * m + 12 * m')
  (∀ (W : K.setup.Wiring) (D : Hedging W) (P : Opened → K.Player (K.Wired D) (Wired.Ans K D) (Bytes × Sig)) (q q' : ℕ),
    (∀ w, Calls (P w) h h' u m n b ∧ Sends (P w) (fun | .inl (.inl (.hash _)) => true | _ => false) q ∧
      Sends (P w) (fun | .inl (.inr _) => true | _ => false) q') →
    let G := Frame.playShown d.draw N (K.ports _ _) P; let A := K.adversary X N (freshOpens D) (freshSimulator D) P
    K.onKem X D G ≤ K.kemError X z u m n b D G q q' + ends A ∧ counted A) ∧
  ∀ (D : Dealing K.setup) (P : Opened → K.Player D.Post Dealing.Post.Ans (Bytes × Sig)) (e q : ℕ),
    (∀ w, Calls (P w) h h' u m n b ∧ Sends (P w) (Sum.elim Dealing.Post.deals fun _ => false) e ∧
      Sends (P w) (Sum.elim Dealing.Post.hashes fun _ => false) q) →
    let G := Frame.playShown d.draw N (K.ports _ _) P; let A := K.adversary X N Dealing.Post.opens (Specified.dealtSimulator D) P
    K.onDeal X D G ≤ K.dealError X z u m n b D G e q + ends A ∧ counted A

end MoulinCores.Run
