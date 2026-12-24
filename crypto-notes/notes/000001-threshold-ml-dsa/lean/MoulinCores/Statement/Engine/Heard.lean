import MoulinCores.Statement.Engine.Deployed

/-! # Serac on the engine: the adversary hears how each run has ended

In `Engine/Game` the pass of a helper shows only at a later start, which gives the adversary less than the specification. Here it may ask at any time, for each party and run,
whether the run has passed. Such a question is no move: it has no cap and no price. All other parts of the model, and its other limits, are those of `Engine/Joined`.
The translators are those of `Engine/Translator`, and the second one answers a question from its own copy of the functionality. -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire
namespace Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (ν : Vec 5 Short → PMF Pair) (N : Counts)
variable {Q Z β α : Type} {A : Q → Type} {B : Z → Type} (E : Ports F C C' Q A Z β B)
variable (F) in
/-- The moves of `Engine/Game`, and the questions on a party and the number of its run. -/
abbrev Hearer (Z β : Type) (A : Z → Type) (α : Type) :=
  Prog ((Bytes ⊕ F.Turn Z) ⊕ p.Party × ℕ) (Two (Two (fun _ => Out) (Turn.Reply β A)) fun _ => Prop) α
/-- A program that asks no question. -/
def deaf (P : F.Player Z β B α) : F.Hearer Z β B α := P.via fun c => call (R := Two (Two _ (Turn.Reply β B)) fun _ => Prop) (.inl c)
/-- `playShown` with the questions. -/
def playHeard (P : Opened → F.Hearer Z β B (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| aside Table.law do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s) ← (P w).serve (σ := F.Home C C') (fun
    | .inl (.inl z), s => (·, s) <$> hashed z | .inl (.inr x), s => turnWith ν N E key x s
    | .inr y, s => (fun o => (o ≠ none, s)) <$> port (E.result y.1 y.2)) {}
  pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ s.desk.book.key ≠ none ∧ msg ∉ s.desk.book.signed)
variable (F C C') in
abbrev MailHearer := F.Hearer (F.Mail C C') (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call
variable (F C C') in
abbrev RunHearer := F.Hearer (F.setting C C').Adv (F.Dg × ℕ) (Adv.Ans _)
variable (X : F.Rules C C')
/-- The chance of a forgery with all batches and all steps after the message on messages. -/
def onMessagesHeard (P : Opened → F.MailHearer C C' (Bytes × Sig)) : ℝ := (real X.profile).Pr (playHeard ν N (F.mailPorts C C') P)

/-- The code of `through` for one move. -/
def throughMove : (c : Bytes ⊕ F.Turn (F.Mail C C')) → (F.setting C C').Sim →
    F.RunPlayer C C' (Two (fun _ => Out) (Turn.Reply (F.Dg × (p.Party → F.Mac)) fun z => Call.Ans _ z.call) c × (F.setting C C').Sim) :=
  let ask := call (R := Two (fun _ => Out) (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C'))))
  let sim (c : (F.setting C C').Bare) (s : (F.setting C C').Sim) := (simulator X.profile X.matching c s).via fun z => ask (.inr (.engine z))
  fun
  | .inl z, s => (·, s) <$> ask (.inl z)
  | .inr (.hash z), s => (·, s) <$> ask (.inr (.hash z))
  | .inr (.key a b), s => (·, s) <$> ask (.inr (.key a b))
  | .inr (.draw j), s => (·, s) <$> ask (.inr (.draw j))
  | .inr (.collect j n), s => (·, s) <$> ask (.inr (.collect j n))
  | .inr (.fail j n), s => (·, s) <$> ask (.inr (.fail j n))
  | .inr (.late x m), s => (·, s) <$> ask (.inr (.late x m))
  | .inr (.start j x), s => do
    match (← ask (.inr (.start j x)) : Option (F.Dg × ℕ)) with
    | none => pure (none, s)
    | some (rid, n) => (fun o => (some (rid, o.1), o.2)) <$> sim (.started j n x rid) s
  | .inr (.engine (.hash z)), s => (·, s) <$> ask (.inr (.engine (.hash z)))
  | .inr (.engine (.fix k)), s => sim (.fix k) s
  | .inr (.engine (.join j n y)), s => sim (.join j n y) s
  | .inr (.engine (.reply j n e)), s => sim (.reply j n e) s
  | .inr (.engine (.verdict j n y)), s => sim (.verdict j n y) s
/-- The adversary of the functionality. It hands each question on. -/
def throughHeard (P : F.MailHearer C C' α) : F.RunHearer C C' α := Prod.fst <$> P.serve (σ := (F.setting C C').Sim) (fun
    | .inl c, s => deaf (throughMove X c s)
    | .inr y, s => (·, s) <$> call (R := Two (Two _ (Turn.Reply (F := F) (F.Dg × ℕ) (Adv.Ans (F.setting C C')))) fun _ => Prop) (.inr y))
  ⟨none, fun _ _ => .unused, fun _ => none, fun _ _ _ => none, fun _ _ => none, fun _ _ _ => (0, none)⟩
/-- The adversary of `Wire/Game`. -/
def translateHeard (P : F.RunHearer C C' α) : Wire.Player F.rings α := Prod.fst <$> aside (Setting.Hash.law _)
  (P.serve (σ := F.Copy C C') (fun
    | .inl (.inl z), s => (·, s) <$> relay (.inl z) | .inl (.inr x), s => Copy.move N X x s
    | .inr y, s => pure (∃ out, s.func.stand y.1 y.2 = .passed out, s))
    { func := ⟨fun _ => (default, 0), none, fun _ _ => none, 0, fun _ => none, fun _ _ => .idle, fun _ _ => none, fun _ _ => none,
        fun _ => none, fun _ => none, fun _ _ => False, fun _ _ _ => none⟩ })
/-- The adversary of the game on ideal steps. It runs `P` once. -/
def heardAdversary (P : Opened → F.MailHearer C C' (Bytes × Sig)) : Adversary p (Bytes × Sig) :=
  Wire.translate C C'.1 N (Wire.moving roundings (feigning fun w => translateHeard N X (throughHeard X (P w))))
/-- The counts of `MailCalls` and `Names`. Questions do not count. -/
structure HeardCalls (P : F.MailHearer C C' α) (h h' h'' m b : ℕ) : Prop where
  hash : P.Calls (fun | .inl (.inl _) => true | _ => false) h
  late : P.Calls (fun | .inl (.inr (.hash _)) => true | _ => false) h'
  engine : P.Calls (fun | .inl (.inr (.engine (.hash _))) => true | _ => false) h''
  moves : P.Calls (fun | .inr _ | .inl (.inl _) | .inl (.inr (.hash _)) | .inl (.inr (.engine (.hash _))) => false | _ => true) m
  names : Few (fun c (r : Two _ (fun _ => Prop) c) => match c, r with | .inl c, r => taken c r | .inr _, _ => none) b P ∅
end Frame
open Frame

/-- **The joined bound stays.** An adversary that asks no question wins as often as in `onMessagesShown`. With questions, the bound and the count of the forger's calls are those of
`JoinedOnEngine`. -/
def HeardOnEngine : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (d : Chains),
  (∀ P, onMessagesHeard d.draw N X (fun w => deaf (P w)) = onMessagesShown d.draw N X P) ∧
  ∀ (P : Opened → F.MailHearer C C' (Bytes × Sig)) (k h h' h'' m b : ℕ) (ε a : ℝ), d.Serve p N → Joined X k → F.rings.Ok ε →
    (∀ w, HeardCalls (P w) h h' h'' m b) → let m' := F.perMove * m
    onMessagesHeard d.draw N X P ≤ F.error k h'' m b +
      joinedBound p N a ((h' + m') * ε) (endTerm C N (heardAdversary N X P) (h + 4 * m + 4 * m') (2 * m')) ∧
    ∀ key, Law.Calls (fun _ => true) (forger N C (heardAdversary N X P) key) (h + 4 * m + 12 * m')
/-- **The forger's calls, by the kind of move.** Beside the adversary's `h` calls of `H`, the forger calls the hash at most twelve times for each step after the message, and once for each
index of a batch when a signer takes a pass. No other move costs it a call. -/
def HeardCounts : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (P : Opened → F.MailHearer C C' (Bytes × Sig)) (h l c : ℕ), (∀ w, (P w).Calls (fun | .inl (.inl _) => true | _ => false) h ∧
    (P w).Calls (fun | .inl (.inr (.late ..)) => true | _ => false) l ∧ (P w).Calls (fun | .inl (.inr (.collect ..)) => true | _ => false) c) →
  ∀ key, Law.Calls (fun _ => true) (forger N C (heardAdversary N X P) key) (h + 12 * l + F.most * c)

end MoulinCores.Run
