import RobustTables.Proof.PassesJoined.Ports

/-! # Blame with joined accounts and the run on messages: the steps of the proof, on calls -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}

/-- A claim for all settings in bounds, all hidden streams and all fixed functions. -/
def Each (P : ∀ {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}, Sets p.Party p.f → Hid J C → ℕ → Key → Fns J C → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] (C : Finset p.Party) (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (ε : ℝ) (key : Key) (g : Fns J C),
    X.Fine C U.1 ε → J.Ok C → P U w Q key g

/-! ## The record -/
/-- Without counts and chains a call is that of the simulator. -/
def Marginal : Prop := Each fun U w Q key g => ∀ x u, (onDeed U w Q key g x u).map (fun r => (r.1, r.2.up)) =
  (right U w Q key g x (u.up.1, u.log, u.book, u.note, u.low, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
/-- Counts add, bad events stay, and only names, steps and accounts change the chains. -/
def Recorded : Prop := Each fun U w Q key g => ∀ x u r u', Step U w Q key g x u r u' → u'.count = u.count + deedFee x ∧ (u.Bad → u'.Bad) ∧
  (∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a) ∧ (∀ y v, u.chains.2 y = some v → u'.chains.2 y = some v) ∧ match x with
    | .inr (.ask (.name j c)) => u'.chains = (update u.chains.1 (.name (j, c)) (u.chains.1 (.name (j, c)) <|> full g (.name (j, c))),
        update u.chains.2 (j, c) (u.chains.2 (j, c) <|> some (trueVal U g u (j, c))))
    | .inr (.ask (.step n d e)) => u'.chains = (update u.chains.1 (.step n d e) (u.chains.1 (.step n d e) <|> full g (.step n d e)), u.chains.2)
    | .inr (.prove ..) => True
    | _ => u'.chains = u.chains
/-- The run without counts and chains. -/
def Forget : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ (α : Type) (A : J.Player C α) (test : X.Look α),
  (fixed g (watched U w Q key A test)).map (fun r => (r.1, r.2.note, r.2.trail)) = fixed g (simRun U w Q key A test)
def Counted : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ (α : Type) (A : J.Player C α) (test : X.Look α) (h h' m : ℕ) b, A.Calls h h' m →
  ∀ r ∈ (fixed g (watchedFrom U w Q key A test b)).support, r.2.count ≤ (h, h', m)
/-- A claim on whole runs under random oracles. -/
def Whole (P : ∀ {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}, Sets p.Party p.f → ℕ → ℝ → Laws → Key → ∀ {α : Type},
    J.Player C α → X.Look α → ℕ → ℕ → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] (C : Finset p.Party) (U : Sets p.Party p.f) (Q : ℕ) (ε : ℝ) (ν : Laws) (key : Key) (α : Type)
    (A : J.Player C α) (test : X.Look α) (h h' m : ℕ), X.Fine C U.1 ε → J.Ok C → A.Calls h h' m → P U Q ε ν key A test h' m
/-- Chains of accounts are rarely lucky. -/
def Rarely : Prop := Whole fun {_ _ J _ _ _ _} U Q _ ν key _ A test h' m => ∀ w, let n : ℕ := h' + (J.Y.deep + 3) * m
  mean (Knitting.drawn ν (watched U w Q key A test)) (fun r => ind (Freed r.2.chains)) ≤
    n * (∑ c : Ring, 15 / (residues (J.Y.carrier c) : ℝ≥0∞)) + (n : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Dg
/-- Digests of summaries rarely collide. -/
def Clashes : Prop := Whole fun {_ _ J _ _ _ _} U Q _ ν key _ A test h' m => ∀ w,
  mean (Knitting.drawn ν (simRun U w Q key A test)) (fun r => ind (Clash summaryOf r.2.1)) ≤ ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Sm
/-- Chains of runs are rarely knotted. -/
def Knots : Prop := Whole fun {_ _ J _ _ _ _} U Q _ ν key _ A test h' m => ∀ w, let n : ℕ := h' + 2 * m
  mean (Knitting.drawn ν (simRun U w Q key A test)) (fun r => ind (Knotted r.2.2)) ≤ n * (15 / (J.R.least : ℝ≥0∞)) + (n : ℝ≥0∞) ^ 2 / Fintype.card J.R.Dg
/-- Signatures rarely fail. -/
def Signed : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ (α : Type) (A : J.Player C α) (test : X.Look α) (h h' m : ℕ) (δ : ℝ), Ledger.Signs J.Y.Γ δ → A.Calls h h' m →
  mean (fixed g (watched U w Q key A test)) (fun r => ind r.2.failed) ≤ m * ENNReal.ofReal δ

/-! ## From the game to the simulated run -/
/-- The game of the run, with a test at its end. -/
def ranTest (U : Sets p.Party p.f) (Q : ℕ) (key : Key) {α : Type} (P : J.R.Player C α) (test : X.Look α) : X.Whole Prop := do
  let r ← Course.shownRan U Q key P; (· ∨ r.2.2.2.1) <$> test r.1 r.2.1.1 r.2.1.2.1.toCore r.2.1.2.2
/-- Accounts, signatures and pair keys go out, for a test that calls no oracle for pads. -/
def Unsworn : Prop := Whole fun {p _ J _ _ _ C} U Q ε ν key _ A test h' m => (∀ a F W V, Law.Calls Padded (test a F W V) 0) →
  let G := looked U Q key A test; let E := J.oracles C ν.1 ν.2
  (J.Y.Γ.beside p.N False E).Pr G ≤ price E G ε h' m + (lazy ν.1 (closed ν.2 (ranTest U Q key (unsworn U A) test)) (fun _ => none) True).toReal ∧
    ∀ j k, Law.Calls Sum.isRight (Scheme.forger G j k) m
/-- The runs for `u` may stand on a nonce and a key of zero, at twice the price of the run. -/
def Blanked : Prop := Whole fun {_ _ J _ _ _ C} U Q _ ν key _ A test h' m =>
  lazy ν.1 (closed ν.2 (ranTest U Q key (unsworn U A) test)) (fun _ => none) True ≤
    (mean (wordStreams (J.R.words C)) fun w₁ => mean (tallyStreams (J.R.tallying C)) fun w₂ => mean (Knitting.drawn ν (simRun U (w₁, w₂) Q key A test)) fun r => ind r.1) +
      .ofReal (2 * J.R.price C (h' + m) ((J.Y.most + 2) * m))

/-! ## Single calls of the simulated run -/
/-- The calls that meet `P` keep the invariant. -/
def KeepsOn (P : ∀ {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}, Bytes ⊕ J.Deed C → Prop) : Prop := Each fun U w Q key g =>
  ∀ x u r u', P x → Upheld U w key g u → Fair u x → Step U w Q key g x u r u' → Grows u u' ∧ (u'.Bad ∨ Upheld U w key g u')
def KeepsProve : Prop := KeepsOn fun x => ∃ j c, x = .inr (.prove j c)
def KeepsAnswer : Prop := KeepsOn fun x => ∃ l s σ, x = .inr (.answer l s σ)
def KeepsTurn : Prop := KeepsOn fun x => ∃ y, x = .inr (.move (.inr y))
def KeepsRest : Prop := KeepsOn fun x => (∀ j c, x ≠ .inr (.prove j c)) ∧ (∀ l s σ, x ≠ .inr (.answer l s σ)) ∧ ∀ y, x ≠ .inr (.move (.inr y))
def Keeps : Prop := KeepsOn fun _ => True
/-- The first state meets it. -/
def Starts : Prop := Each fun {p _ J _ _ _ _} U w _ key g => ∀ b ∈ (J.Y.Γ.start p.N).support, Upheld U w key g (.start b)
/-- All but the record of calls, the counts and the chains stays. -/
def Still (u u' : Sim J C) : Prop := u'.up.1 = u.up.1 ∧ u'.log = u.log ∧ u'.book = u.book ∧ u'.low = u.low
/-- The hash and the moves of the holders. -/
def OnMoves : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ u u', Upheld U w key g u →
  (∀ z r, Step U w Q key g (.inl z) u r u' → r = Fixed.hash (low g) z ∧ u'.up = u.up) ∧
  (∀ (x : X.Move) r, Step U w Q key g (.inr (.move (.inl x))) u r u' → heldOf u' = heldOf u ∧ u'.note = u.note ∧ u'.trail = u.trail ∧ (Ledger.Gone x → r = none ∧ u'.up = u.up) ∧
    (Passed (.inr x) → u'.front = u.front ∧ opened u'.state = opened u.state ∧ ∃ a, r = some a ∧ Moves C U.1 Q key (low g) (.inr x) u.state a u'.state)) ∧
  (∀ j n K r, Step U w Q key g (.inr (.move (.inl (.pass j n K)))) u r u' → r = some () ∧ u'.up = u.up) ∧
  (∀ a k n r, Step U w Q key g (.inr (.move (.inl (.late (.call (.nonce a k) n))))) u r u' → u'.front = u.front ∧
    ∃ y, r = some y ∧ Moves C U.1 Q key (low g) (.inr (.late (.call (.nonce a k) n))) u.state y u'.state ∧
      opened u'.state = heard (X := X) (opened u.state) (.hear (.nonce a k) y.1)) ∧
  ∀ y m n r, Step U w Q key g (.inr (.move (.inl (.name y (J.placed y m) n)))) u r u' → let made := u.state.2.1.desk.book.made; let x : X.Move := .name y (trim (J.placed y m)) n
    r = some () ∧ u'.state = (u.state.1.note made x, u.state.2) ∧ u'.front = u.front.note made x
/-- A step of a run, with the records after it. -/
def OnTurn : Prop := Each fun {_ _ J _ _ _ C} U w Q key g => ∀ u u' (x : J.R.Turn C) r, Upheld U w key g u → Step U w Q key g (.inr (.move (.inr x))) u r u' →
  u'.oath = u.oath ∧ u'.log = u.log ∧ u'.book = u.book ∧ u'.note = u.note ∧ u'.front = u.front ∧ ∃ y ∈ (trailed U w u.low (mid g).links x).support,
    r = some y.1.1.1 ∧ u'.inside = (Knitting.passed u.inside y.1.1.2.1 y.1.1.2.2, y.1.2) ∧ (∀ z a, y.2 z = some a → u'.trail z = some a) ∧
      u'.board.records = Knitting.recordOf (mid g).links u.board.records x y.1.1.1
/-- The further oracles, keys and streams. -/
def OnSmall : Prop := Each fun {_ _ _ _ _ _ C} U w Q key g => ∀ u u',
  (∀ z r, (∀ l e k, z ≠ .pad l e k) → Step U w Q key g (.inr (.ask z)) u r u' → r = more g z ∧ Still u u' ∧ u'.note = Knitting.noted z r u.note) ∧
  (∀ l e k r, Step U w Q key g (.inr (.ask (.pad l e k))) u r u' → Still u u' ∧ (Meets C e → k = keysIn g e → r = Fixed.pads (low g) C l e)) ∧
  (∀ r, Step U w Q key g (.inr .pairs) u r u' → u'.up = u.up) ∧
  (∀ r, Step U w Q key g (.inr .keys) u r u' → (r = fun j => (u.book.key j).1) ∧ u'.up = u.up) ∧
  (∀ j r, Step U w Q key g (.inr (.secret j)) u r u' → u'.up.1 = u.up.1 ∧ u'.log = u.log ∧ u'.low = u.low ∧ (j ∈ C → j ∈ u'.book.shown)) ∧
  ∀ a k r, Step U w Q key g (.inr (.fix a k)) u r u' → u'.up.1.1 = u.up.1.1 ∧ u'.up.2 = u.up.2 ∧ u'.oath.fixed ≠ none
/-- An honest prover gives its account if it owes it. -/
def OnProve : Prop := Each fun {_ _ _ _ _ _ C} U w Q key g => ∀ u u' j c r, Upheld U w key g u → j ∉ C → u.front.names none ≠ none → Step U w Q key g (.inr (.prove j c)) u r u' →
  u'.up.1.1 = u.up.1.1 ∧ u'.low = u.low ∧ u'.log.said = u.log.said ∧
    (u'.Bad ∨ (Owes u j c → ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ) ∧ (¬ Said u.state j c → r = none))
/-- An honest holder answers on a valid summary, on the polynomial through the points on `C`. -/
def OnAnswer : Prop := Each fun {_ _ J _ _ _ C} U w Q key g => ∀ u u' l (z : J.Summary C) σ r, Upheld U w key g u → Step U w Q key g (.inr (.answer l z σ)) u r u' →
  let G := (J.accounting C).toChecks
  u'.up.1 = u.up.1 ∧ u'.book = u.book ∧ u'.low = u.low ∧
    (l ∉ C → u.board.Stands z.sources z.runs → Allowed C z.claim → z.talk.length = Checks.depth (G := G) (flat C z.claim) + 2 →
      Blame.Passes u.book z.prover (textOf g z) σ → u'.Bad ∨ ∃ v, r = some v ∧ u'.log.said z.prover (more g (.summary z)) l = some v ∧
        Blame.Lined (Y := J.Y) C (u'.log.said z.prover (more g (.summary z))) z.prover (pointsOf U g u z))
/-- Both halves of (D3). -/
def OnPair : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ u u', Upheld U w key g u →
  (∀ j l d mine ψ r, j ∉ C → Step U w Q key g (.inr (.sign j l d mine ψ)) u r u' → u'.up.1 = u.up.1 ∧ u'.log = u.log ∧ bare u'.state = bare u.state ∧
    u'.track = u.track ∧ u'.seats = u.seats ∧ (u'.Bad ∨ if Sworn.Told u.state j (.inr (.row d mine ψ)) ∧ Holding u.state j d.view.list.coin l then
      ∃ σ, r = some σ ∧ Blame.Passes u'.book j (J.Y.code (.sketch j (more g (.sketch s(j, l) d)) (ψ l))) σ else r = none)) ∧
  ∀ i j l (d : X.Dispute) ψ ψ' σ σ' r, Step U w Q key g (.inr (.point i j l d ψ ψ' σ σ')) u r u' → Still u u' ∧
    (i ∉ C → j ≠ l → ψ ≠ ψ' → Meets C s(j, l) → ∀ k, u.oath.fixed = some k → Blame.Passes u.book j (J.Y.code (.sketch j (more g (.sketch s(j, l) d)) ψ)) σ →
      Blame.Passes u.book l (J.Y.code (.sketch l (more g (.sketch s(j, l) d)) ψ')) σ' → let m := Fixed.masks (low g) d s(j, l)
      r = some (X.R.ptsK.fill 0 U.1 (keysIn g s(j, l)) (k.1.pair s(j, l)) i, X.R.ptsK.fill 0 U.1 m.1 (fun x => (k.1.mask d s(j, l) none x).1) i,
        X.R.ptsL.fill 0 U.1 m.2 (fun x => (k.1.mask d s(j, l) none x).2) i))

/-! ## Values -/
/-- The rows of the statement for a matter are zero on the points that the simulator holds for `j`. -/
def Cleared (U : Sets p.Party p.f) (g : Fns J C) (u : Sim J C) (j : p.Party) (c : J.Matter) : Prop := ∃ (h : (J.accounting C).Hand) (e : (J.accounting C).Part),
  (∀ r, (h r).1 = hand U (worldAt g u (sourcesOf c).1 (sourcesOf c).2) j r) ∧ Checks.Sound (G := (J.accounting C).toChecks) (flat C (claimOf (low g) u.front j c)) h e
/-- A corrupt prover that is cleared on a claim of `Parties` has said the truth, and such statements are admitted. -/
def Converse : Prop := Each fun {_ _ J _ _ _ C} U w _ key g => ∀ u j c, Upheld U w key g u → Allowed (J := J.toJoint) C (claimOf (low g) u.front j (.inl c)) ∧
  ∀ l, j ∈ C → Placed l c → (∀ x ∈ l, Laid u.state.2.1.desk x) → Cleared U g u j (.inl c) → True' U.1 key (low g) u.state j c
/-- The clerk has formed each reply from the messages on the view before it. -/
structure Formed (b : Name) (K : Finset Name) (y : J.Dossier C) : Prop where
  length : y.view.said.length = Course.Sight.rounds J.R b ∧ y.said.length = y.view.said.length
  replies : ∀ n (h : n < y.said.length) (h' : n < y.view.said.length),
    y.said[n].1.name = y.view.name ∧ y.said[n].1.said = y.view.said.take n ∧ y.view.said[n].1 = replyTo b K y.said[n].1 y.said[n].2
/-- If the records of the honest preparers are those of the clerk, and all corrupt ones are cleared, the entries sum to zero. -/
def Summed : Prop := Each fun {_ X J _ _ _ C} U w _ key g => ∀ u b K (y : J.Dossier C), Upheld U w key g u → K ⊆ (X.attempts b).toFinset → Formed b K y →
  (∀ j ∈ X.crew b \ C, u.board.records j b = some (y.record j)) → (∀ j ∈ X.crew b ∩ C, Cleared U g u j (.inr (b, y.record j))) → ∑ j ∈ X.crew b, (y.list j).1 () = 0

end RobustTables.Passes.Onward
