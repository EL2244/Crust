import RobustTables.Proof.Blame.Kept

/-! # Blame with accounts as messages: the steps of the proof -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}

/-- A claim for all settings in bounds and all fixed functions. -/
def Each (P : ∀ {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}, Finset p.Party → ℕ → Key → Fns Y C → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g : Fns Y C), X.Fine C C' ε → Y.Ok C → P C' Q key g
/-- One call in the simulated run. -/
abbrev Step (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C) (x : Bytes ⊕ Y.Deed C) (u : Sim Y C) (r : Two (fun _ => Out) Ledger.Deed.Reply x) (u' : Sim Y C) : Prop :=
  (r, u') ∈ (onDeed C' Q key g x u).support

/-! ## The record -/
/-- Without counts and chains a call is that of the simulator. -/
def Marginal : Prop := Each fun C' Q key g => ∀ x u, (onDeed C' Q key g x u).map (fun r => (r.1, r.2.up)) =
  (right C' Q key g x (u.up.1, u.log, u.book, u.note, u.state, ())).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1)
/-- Counts add, bad events stay, and only names, steps and accounts change the chains. -/
def Recorded : Prop := Each fun C' Q key g => ∀ x u r u', Step C' Q key g x u r u' → u'.count = u.count + deedFee x ∧ (u.Bad → u'.Bad) ∧
  (∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a) ∧ (∀ y v, u.chains.2 y = some v → u'.chains.2 y = some v) ∧ match x with
    | .inr (.ask (.name j c)) => u'.chains = (update u.chains.1 (.name (j, c)) (u.chains.1 (.name (j, c)) <|> full g (.name (j, c))),
        update u.chains.2 (j, c) (u.chains.2 (j, c) <|> some (trueVal C' key g u (j, c))))
    | .inr (.ask (.step n d e)) => u'.chains = (update u.chains.1 (.step n d e) (u.chains.1 (.step n d e) <|> full g (.step n d e)), u.chains.2)
    | .inr (.prove ..) => True
    | _ => u'.chains = u.chains
/-- The run without counts and chains. -/
def Forget : Prop := Each fun {_ X Y C} C' Q key g => ∀ (α : Type) (A : Y.Player C α) (test : X.Look α),
  (fixed g (watched C' Q key A test)).map (fun r => (r.1, r.2.note)) = fixed g (simRun C' Q key A test)
def Counted : Prop := Each fun {_ X Y C} C' Q key g => ∀ (α : Type) (A : Y.Player C α) (test : X.Look α) (h h' m : ℕ) b, A.Calls h h' m →
  ∀ r ∈ (fixed g (watchedFrom C' Q key A test b)).support, r.2.count ≤ (h, h', m)
/-- Chains are rarely lucky. -/
def Rarely : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (ν : Laws) (key : Key) (α : Type) (A : Y.Player C α)
  (test : X.Look α) (h h' m : ℕ), X.Fine C C' ε → Y.Ok C → A.Calls h h' m → let n : ℕ := h' + (Y.deep + 3) * m
  mean (Sworn.drawn ν (watched C' Q key A test)) (fun r => ind (Freed r.2.chains)) ≤
    n * (∑ c : Ring, 15 / (residues (Y.carrier c) : ℝ≥0∞)) + (n : ℝ≥0∞) ^ 2 / Fintype.card Y.Dg

/-- Signatures rarely fail. -/
def Signed : Prop := Each fun {p X Y C} C' Q key g => ∀ (α : Type) (A : Y.Player C α) (test : X.Look α) (h h' m : ℕ) (δ : ℝ), Signs Y.Γ δ → A.Calls h h' m →
  mean (fixed g (watched C' Q key A test)) (fun r => ind r.2.failed) ≤ m * ENNReal.ofReal δ

/-! ## Single calls of the simulated run -/
/-- The calls that meet `P` keep the invariant. -/
def KeepsOn (P : ∀ {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}, Bytes ⊕ Y.Deed C → Prop) : Prop := Each fun C' Q key g =>
  ∀ x u r u', P x → Upheld C' key g u → Fair u x → Step C' Q key g x u r u' → Grows u u' ∧ (u'.Bad ∨ Upheld C' key g u')
def KeepsProve : Prop := KeepsOn fun x => ∃ j c, x = .inr (.prove j c)
def KeepsAnswer : Prop := KeepsOn fun x => ∃ l s σ, x = .inr (.answer l s σ)
def KeepsRest : Prop := KeepsOn fun x => (∀ j c, x ≠ .inr (.prove j c)) ∧ ∀ l s σ, x ≠ .inr (.answer l s σ)
def Keeps : Prop := KeepsOn fun _ => True
/-- The first state meets it. -/
def Starts : Prop := Each fun {p _ Y _} C' _ key g => ∀ b ∈ (Y.Γ.start p.N).support, Upheld C' key g (.start b)
/-- All but the record of calls, the counts and the chains stays. -/
def Still (u u' : Sim Y C) : Prop := u'.up.1 = u.up.1 ∧ u'.log = u.log ∧ u'.book = u.book ∧ u'.state = u.state
/-- The hash and the moves. -/
def OnMoves : Prop := Each fun {_ X _ C} C' Q key g => ∀ u u', Upheld C' key g u →
  (∀ z r, Step C' Q key g (.inl z) u r u' → r = Fixed.hash (low g) z ∧ u'.up = u.up) ∧
  (∀ (x : X.Move) r, Step C' Q key g (.inr (.move x)) u r u' → heldOf u' = heldOf u ∧ u'.note = u.note ∧ (Gone x → r = none ∧ u'.up = u.up) ∧
    (Passed (.inr x) → u'.front = u.front ∧ ∃ a, r = some a ∧ Moves C C' Q key (low g) (.inr x) u.state a u'.state)) ∧
  ∀ y m n r, Step C' Q key g (.inr (.move (.name y m n))) u r u' → let made := u.state.2.1.desk.book.made; let x : X.Move := .name y (trim m) n
    r = some () ∧ u'.state = (u.state.1.note made x, u.state.2) ∧ u'.front = u.front.note made x
/-- The further oracles, keys and streams. -/
def OnSmall : Prop := Each fun {_ _ _ C} C' Q key g => ∀ u u',
  (∀ z r, (∀ l e k, z ≠ .pad l e k) → Step C' Q key g (.inr (.ask z)) u r u' → r = more g z ∧ Still u u' ∧ u'.note = Sworn.noted z r u.note) ∧
  (∀ l e k r, Step C' Q key g (.inr (.ask (.pad l e k))) u r u' → Still u u' ∧
    (Meets C e → k = keysIn g e → r = Fixed.pads (low g) C l e)) ∧
  (∀ r, Step C' Q key g (.inr .pairs) u r u' → u'.up = u.up) ∧
  (∀ r, Step C' Q key g (.inr .keys) u r u' → (r = fun j => (u.book.key j).1) ∧ u'.up = u.up) ∧
  (∀ j r, Step C' Q key g (.inr (.secret j)) u r u' → u'.up.1 = u.up.1 ∧ u'.log = u.log ∧ u'.state = u.state ∧ (j ∈ C → j ∈ u'.book.shown)) ∧
  ∀ a k r, Step C' Q key g (.inr (.fix a k)) u r u' → u'.up.1.1 = u.up.1.1 ∧ u'.up.2 = u.up.2 ∧ u'.oath.fixed ≠ none
/-- An honest prover gives its account if it has sent the values. -/
def OnProve : Prop := Each fun {_ _ _ C} C' Q key g => ∀ u u' j c r, Upheld C' key g u → j ∉ C → u.oath.fixed ≠ none → Step C' Q key g (.inr (.prove j c)) u r u' →
  u'.up.1.1 = u.up.1.1 ∧ u'.state = u.state ∧ u'.log.said = u.log.said ∧
    (u'.Bad ∨ if Sworn.Told u.state j c then ∃ t σ, r = some (t, some σ) ∧ Given g u' j c t σ else r = none)
/-- An honest holder answers on a valid summary, on the polynomial through the points on `C`. -/
def OnAnswer : Prop := Each fun {_ _ Y C} C' Q key g => ∀ u u' l (z : Y.Summary C) σ r, Upheld C' key g u → Step C' Q key g (.inr (.answer l z σ)) u r u' →
  let G := (Y.accounting C).toChecks
  u'.up.1 = u.up.1 ∧ u'.book = u.book ∧ u'.state = u.state ∧
    (l ∉ C → Y.Stands u.front z.sources → Checks.Valid (G := G) z.claim → Checks.Straight (G := G) z.claim → z.talk.length = Checks.depth (G := G) z.claim + 2 →
      Passes u.book z.prover (textOf g z) σ → u'.Bad ∨ ∃ v, r = some v ∧ u'.log.said z.prover (more g (.summary z)) l = some v ∧
        Lined C (u'.log.said z.prover (more g (.summary z))) z.prover (pointsOf C' g u z))
/-- Both halves of (D3). -/
def OnPair : Prop := Each fun {_ X Y C} C' Q key g => ∀ u u', Upheld C' key g u →
  (∀ j l d mine ψ r, j ∉ C → Step C' Q key g (.inr (.sign j l d mine ψ)) u r u' → u'.up.1 = u.up.1 ∧ u'.log = u.log ∧ bare u'.state = bare u.state ∧
    (u'.Bad ∨ if Sworn.Told u.state j (.inr (.row d mine ψ)) ∧ Sworn.Holding u.state j d.view.list.coin l then
      ∃ σ, r = some σ ∧ Passes u'.book j (Y.code (.sketch j (more g (.sketch s(j, l) d)) (ψ l))) σ else r = none)) ∧
  ∀ i j l (d : X.Dispute) ψ ψ' σ σ' r, Step C' Q key g (.inr (.point i j l d ψ ψ' σ σ')) u r u' → Still u u' ∧
    (i ∉ C → j ≠ l → ψ ≠ ψ' → Meets C s(j, l) → ∀ k, u.oath.fixed = some k → Passes u.book j (Y.code (.sketch j (more g (.sketch s(j, l) d)) ψ)) σ →
      Passes u.book l (Y.code (.sketch l (more g (.sketch s(j, l) d)) ψ')) σ' → let m := Fixed.masks (low g) d s(j, l)
      r = some (X.R.ptsK.fill 0 C' (keysIn g s(j, l)) (k.1.pair s(j, l)) i, X.R.ptsK.fill 0 C' m.1 (fun x => (k.1.mask d s(j, l) none x).1) i,
        X.R.ptsL.fill 0 C' m.2 (fun x => (k.1.mask d s(j, l) none x).2) i))

/-! ## Values -/
/-- The honest holders form a quorum, and each quorum gives the true values. -/
def Quorum : Prop := ∀ (p : Profile) (R : Type) [CommRing R] (π : Points p.Party R) (C : Finset p.Party) (w y : p.Party → R), p.N = 3 * p.f + 1 → #C ≤ p.f →
  Lies π Set.univ p.f w → (∀ l ∉ C, y l = w l) → (2 * p.f + 1 ≤ #(univ \ C) ∧ Firm.Fits π (univ \ C) y) ∧
    ∀ T : Finset p.Party, 2 * p.f + 1 ≤ #T → Firm.Fits π T y → (∀ l, valueAt π (π.x l) T y = w l) ∧ ∀ a v, π.Shares a Set.univ p.f w v → valueAt π a T y = v
/-- Rows that are zero on the true points make the claim true, for each prover. -/
def Converse : Prop := Each fun {_ X Y C} C' _ key g => ∀ (s : X.State) l j c side (h : (Y.accounting C).Hand) e, Kept C C' key (low g) s → Placed l c →
  (∀ x ∈ l, Laid s.2.1.desk x) → (∀ r, (h r).1 = handOf Y C' (worldOf key (low g) (keysIn g) s.1 s.2.2 (sourcesOf c) side) j r) →
  Checks.Sound (G := (Y.accounting C).toChecks) (statementOf Y (low g) s.1 j c) h e → True' C' key (low g) s j c

/-! ## Code of the network in both runs -/
/-- Code of honest parties runs alike. -/
def Outer : Prop := Each fun {_ X _ _} C' Q key g => ∀ (α : Type) (c : X.Player α) D u v, Safely Passed (fun _ => True) c → Upheld C' key g u → Near D u v →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = some r'.1 ∧ Upheld C' key g r.2 ∧ Near D r.2 r'.2 ∧ Grows u r.2 ∧ heldOf r.2 = heldOf u ∧ r.2.front = u.front) 1 0
    (lawWith (onDeed C' Q key g) (passed c) u) (lawWith (onMove C' Q key g) c v)
/-- The cheaters of the ideal run answer the calls that fit as the simulator does. -/
def Inside : Prop := Each fun {_ _ Y C} C' Q key g => ∀ (α : Type) (c : Y.Player C α) (post : α → Prop) M s told D u T v,
  Safely (Fitting M s u.front told) post c → Upheld C' key g u → Near D u v → Calm s u.state → (∀ y, u.front.names (some y) ≠ none → y ∈ M) →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1.1 ∧ post r.1 ∧ heldOf r.2 = r'.1.2 ∧ Upheld C' key g r.2 ∧ Near D r.2 r'.2.2 ∧ Grows u r.2 ∧ Calm s r.2.state ∧
      r.2.front = u.front) 1 0
    (lawWith (onDeed C' Q key g) c u) (lawWith (onPeep C' Q key g M) (within C' (extras g) u.front told c (heldOf u)) (T, v))
/-- The same for paths of the simulated run alone. -/
def Along : Prop := Each fun {_ _ Y C} C' Q key g => ∀ (α : Type) (c : Y.Player C α) (post : α → Prop) M s told u a u',
  Safely (Fitting M s u.front told) post c → Upheld C' key g u → Calm s u.state → (∀ y, u.front.names (some y) ≠ none → y ∈ M) → Acts C' Q key g c u a u' →
  u'.Bad ∨ post a ∧ Upheld C' key g u' ∧ Grows u u' ∧ Calm s u'.state ∧ u'.front = u.front
/-- The calls of the cheaters fit, and they change their memory and the record of their calls alone. -/
def Tells : Prop := ∀ (p : Profile) (X : Firm p) (Y : X.Ledger) (C : Finset p.Party) (Z : Y.Cheats C) w (N : Y.Net Z.σ) s told,
  Safely (Fitting N.fixed s N.front told) (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) (Ledger.tell Z w N)
/-- Each order keeps the two records of the ideal run together. -/
def Owns : Prop := Each fun {_ _ Y C} C' Q key g => ∀ (Z : Y.Cheats C) b x τ, Own C' g Z b τ.1 → ∀ r ∈ (idealOrder C' Q key Z g b x τ).support, Own C' g Z b r.2.1
/-- The verdicts of the simulated run. -/
def Verdicts : Prop := Each fun {_ _ Y C} C' Q key g => ∀ (Z : Y.Cheats C) S c l (N N' : Y.Net Z.σ) u u' r, Upheld C' key g u → Ready u → N.front = u.front → N.off ⊆ C →
  (∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed) →
  (∀ j, Placed l (c j)) → (∀ x ∈ l, Laid u.state.2.1.desk x) → Acts C' Q key g (Ledger.network Z (.inr (.account S c)) N) u (r, N') u' →
  u'.Bad ∨ N'.off ⊆ C ∧ (∀ j ∉ S, r j = none) ∧ (∀ j ∈ S \ C, r j = if Sworn.Told u.state j (c j) then some True else none) ∧
    (∀ j ∈ S ∩ C, ∀ t ∈ r j, t → True' C' key (low g) u.state j (c j)) ∧ u.count.2.2 + #(S \ C) + #{j ∈ S ∩ C | r j ≠ none} ≤ u'.count.2.2

/-! ## Orders -/
/-- A claim on orders. -/
def Orders (P : ∀ {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party} (C' : Finset p.Party), ℕ → Key → (g : Fns Y C) → (Z : Y.Cheats C) → Keys Y → Prop) : Prop :=
  Each fun {_ _ Y C} C' Q key g => ∀ (Z : Y.Cheats C) b, P C' Q key g Z b
def Plain : Prop := Orders fun C' Q key g Z b => ∀ x l k, Easy x → Alike C' Q key g Z b (Tied C' key g Z b l k) (call x) fun _ => Tied C' key g Z b l k
/-- List lays the points if all signers answer, and each request of a list leaves a move to spare. -/
def Requests : Prop := Orders fun {p _ _ _} C' Q key g Z b => ∀ k,
  (∀ l : Listing p, #l.signers = p.T → Alike C' Q key g Z b (Tied C' key g Z b none k) (order (.round l.signers (.list l))) fun a σ τ =>
    Tied C' key g Z b none k σ τ ∧ ((∀ j ∈ l.signers, a j ≠ none) → Tied C' key g Z b (some l) (k + 1) σ τ)) ∧
  ∀ l S n toss D more, #S = p.T → Alike C' Q key g Z b (Tied C' key g Z b l k) (order (.round S (.step n toss D more))) fun _ => Tied C' key g Z b l (k + 1)
def Account : Prop := Orders fun C' Q key g Z b => ∀ S c l k, (∀ j, Placed l (c j)) →
  Alike C' Q key g Z b (Tied C' key g Z b l k) (order (.account S c)) fun _ => Tied C' key g Z b l k
def Apart : Prop := Orders fun C' Q key g Z b => ∀ d ψ i j l k, i ≠ j → ψ i j ≠ ψ j i →
  Alike C' Q key g Z b (Tied C' key g Z b l (k + (trail d.view).length)) (apart d ψ i j).run fun _ => Tied C' key g Z b l k
/-- The first order. -/
def First : Prop := Orders fun {p _ Y C} C' Q key g Z b => b ∈ (Y.Γ.start p.N).support →
  Alike C' Q key g Z b (fun σ τ => σ = ({ own := Z.start }, .start b) ∧ τ = ({ own := (cheats C' Z (extras g) b).start }, 0, {}, {}, {})) (order .key) fun k σ τ =>
    σ.1.off ⊆ C ∧ (k ≠ none → Tied C' key g Z b none 0 σ τ)
/-- All steps after the key. -/
def Walk : Prop := Orders fun C' Q key g Z b => ∀ k next n B,
  Alike C' Q key g Z b (Tied C' key g Z b none 0) (session k Q next n B) fun _ => Tied C' key g Z b none 0

end RobustTables.Blame
