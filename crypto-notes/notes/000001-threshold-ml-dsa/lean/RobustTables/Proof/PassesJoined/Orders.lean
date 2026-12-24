import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Blame.Rules

/-! # Blame with joined accounts and the run on messages: the steps of the proof, on code and orders -/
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

/-! ## Code of the network in both runs -/
/-- Code of honest parties runs alike. -/
def Outer : Prop := Each fun {_ X _ _ _ _ _} U w Q key g => ∀ (α : Type) (c : X.Player α) D u v, Safely Passed (fun _ => True) c → Upheld U w key g u → Near D u v →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = some r'.1 ∧ Upheld U w key g r.2 ∧ Near D r.2 r'.2 ∧ Grows u r.2 ∧ heldOf r.2 = heldOf u ∧ r.2.front = u.front ∧
      opened r.2.state = opened u.state) 1 0
    (lawWith (onDeed U w Q key g) (passed c) u) (lawWith (onMove U Q key g) c v)
/-- The cheaters of the ideal run answer the calls that fit as the simulator does. -/
def Inside : Prop := Each fun {_ _ J _ _ _ C} U w Q key g => ∀ (α : Type) (c : J.Player C α) (post : α → Prop) M O s told D u T v,
  Safely (Fitting M O s u.front told) post c → Upheld U w key g u → Near D u v → Calm s u.state → (∀ y, u.front.names (some y) ≠ none → y ∈ M) →
  (∀ n ∈ O, u.board.offers n ≠ none) →
  Coupled (fun r r' => r.2.Bad ∨ r.1 = r'.1.1 ∧ post r.1 ∧ heldOf r.2 = r'.1.2 ∧ Upheld U w key g r.2 ∧ Near D r.2 r'.2.2 ∧ Grows u r.2 ∧ Calm s r.2.state ∧
      r.2.front = u.front) 1 0
    (lawWith (onDeed U w Q key g) c u) (lawWith (onPeep U Q key g M) (within U w (extras g) u.front (opened u.state) told c (heldOf u)) (T, v))
/-- They also take a list as an honest party does, and make no move for it. -/
def TakesList : Prop := Each fun U w Q key g => ∀ j n E M told u T v, Upheld U w key g u → u.state.1.stage j n = .ready →
  Coupled (fun r r' => r.1 = r'.1.1 ∧ heldOf r.2 = r'.1.2 ∧ r'.2 = (T, v)) 1 0 (onDeed U w Q key g (.inr (.move (.inr (.list j n E)))) u)
    (lawWith (onPeep U Q key g M) (within U w (extras g) u.front (opened u.state) told (turn (.list j n E)) (heldOf u)) (T, v))
/-- The same for paths of the simulated run alone. -/
def Along : Prop := Each fun {_ _ J _ _ _ C} U w Q key g => ∀ (α : Type) (c : J.Player C α) (post : α → Prop) M O s told u a u',
  Safely (Fitting M O s u.front told) post c → Upheld U w key g u → Calm s u.state → (∀ y, u.front.names (some y) ≠ none → y ∈ M) → (∀ n ∈ O, u.board.offers n ≠ none) →
  Acts U w Q key g c u a u' → u'.Bad ∨ post a ∧ Upheld U w key g u' ∧ Grows u u' ∧ Calm s u'.state ∧ u'.front = u.front
/-- The calls of the cheaters: on oracles, keys and what is shown. -/
def Peeping : Bytes ⊕ J.Deed C → Prop
  | .inl _ | .inr (.ask _) | .inr .pairs | .inr .keys | .inr (.secret _) | .inr (.move (.inr (.ask _))) => True
  | .inr (.move (.inl x)) => match x with
    | .ask _ | .keys _ | .shown _ | .late (.hash _) | .late (.ask _) | .late (.masks _) | .late (.pads ..) | .late (.probe ..) | .late (.call (.plus ..) _) => True | _ => False
  | _ => False
/-- The calls of the cheaters fit, and they change their memory and the record of their calls alone. -/
def Tells : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] (C : Finset p.Party) (Z : J.Cheats C) x (N : J.Net Z.σ) s told,
  Safely (fun y => Fitting N.fixed N.begun s N.front told y ∧ Peeping y) (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) (Knit.tell Z x N)
/-- Each order keeps the two records of the ideal run together. -/
def Owns : Prop := Each fun {_ _ J _ _ _ C} U w Q key g => ∀ (Z : J.Cheats C) b x τ, Own U w g Z b τ.1 → ∀ r ∈ (idealOrder U w Q key Z g b x τ).support, Own U w g Z b r.2.1
/-- The record of the network fits the simulated run. -/
structure Filed {σ : Type} (N : J.Net σ) (u : Sim J C) : Prop where
  front : N.front = u.front
  named : ∀ y, u.front.names (some y) ≠ none → y ∈ N.fixed
  begun : ∀ n ∈ N.begun, u.board.offers n ≠ none
  off : N.off ⊆ C
/-- The clerks change the memory of the cheaters, the record of their calls and the noted holders alone. -/
def Noted {σ : Type} (N N' : J.Net σ) : Prop := ∃ o T S, N' = { N with own := o, asked := T, off := S }
/-- The calls of accounts fit. -/
def AccountsFit : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] (C : Finset p.Party) (Z : J.Cheats C) S (c : p.Party → J.Matter) (N : J.Net Z.σ) s told,
  (∀ j ∈ S \ C, ∀ y, c j = .inl y → (told j ↔ Sworn.Told s j y)) → (∀ y, N.front.names (some y) ≠ none → y ∈ N.fixed) →
  Safely (Fitting N.fixed N.begun s N.front told) (fun r => Noted N r.2) (accounts Z S c N)
/-- The verdicts of the simulated run. -/
def Verdicts : Prop := Each fun {p _ J _ _ _ C} U w Q key g => ∀ (Z : J.Cheats C) S (c : p.Party → J.Matter) (N N' : J.Net Z.σ) u u' r, Upheld U w key g u → Ready u → Filed N u →
  (∀ j ∈ S, Proper' (c j) ∧ Allowed C (claimOf (low g) u.front j (c j)) ∧ ∀ n ∈ (sourcesOf (c j)).2, N.Stands (c j)) →
  (∀ j ∈ S \ C, Said u.state j (c j) → Owes u j (c j)) → Acts U w Q key g (accounts Z S c N) u (r, N') u' →
  u'.Bad ∨ N'.off ⊆ C ∧ (∀ j ∉ S, r j = none) ∧ (∀ j ∈ S \ C, (Owes u j (c j) → r j = some True) ∧ (¬ Said u.state j (c j) → r j = none)) ∧
    (∀ j ∈ S ∩ C, ∀ t ∈ r j, t → Cleared U g u j (c j)) ∧ u.count.2.2 + #(S \ C) + #{j ∈ S ∩ C | r j ≠ none} ≤ u'.count.2.2

/-! ## The run for `u` in the simulated run -/
/-- The calls that leave batches and runs as they are. -/
def Quiet : Bytes ⊕ J.Deed C → Prop
  | .inr (.move (.inl (.spoil _))) => False
  | .inr (.move (.inr x)) => (∃ z, x = .ask z) ∨ ∃ k, x = .fix k
  | _ => True
def Quietly : Prop := Each fun U w Q key g => ∀ x u r u', Quiet x → Step U w Q key g x u r u' → u'.state.1.spoiled = u.state.1.spoiled ∧ u'.state.1.chosen = u.state.1.chosen ∧
  u'.track.offers = u.track.offers ∧ u'.track.string = u.track.string ∧ u'.track.runs = u.track.runs ∧ u'.seats = u.seats ∧ u'.board.records = u.board.records
/-- After the reveal each honest preparer holds the view and the record of the clerk, and a seat with the root of the list. -/
structure AtList (c : Links J C) (n : Name) (K : Finset Name) (y : J.Dossier C) (u : Sim J C) : Prop where
  formed : Formed n K y
  lengths : y.said.map (·.1.said.length) = List.range (Course.Sight.rounds J.R n)
  first : y.view.first.2 = K
  held : ∀ j ∈ X.crew n \ C, u.track.runs j n = some (y.view, .committed) ∧ u.board.records j n = some (y.record j) ∧ ∃ x, u.seats.1.seat y.view.last j = some x ∧
    x.root = some (c (.inr (.root y.view.last fun l => if l ∈ X.crew n then some (c (.inr (.commit y.view.last l (y.list l).1 (y.list l).2))) else none))) ∧
    ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧ x.frame = ⟨X.crew n, univ, y.view.name⟩
/-- The calls up to the reveal fit. -/
def OpeningFits : Prop := ∀ (p : Profile) (X : Firm p) (J : X.Knit) [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] (C : Finset p.Party) (Z : J.Cheats C) n K x (N : J.Net Z.σ) s told,
  Staged (C := C) n .ready s → Safely (Fitting N.fixed N.begun s N.front told) (fun r => ∃ o T, r.2 = { N with own := o, asked := T }) (opening Z n K x N)
/-- From the offer to the reveal only cheaters fall silent or are named. -/
def Opening : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ (Z : J.Cheats C) n K x (N N' : J.Net Z.σ) D u u' r, Upheld U w key g u → Filed N u → Fresh (insert n D) u →
  Staged (C := C) n .ready u.state → K ⊆ (X.attempts n).toFinset → u.track.offers n ≠ none → u.track.string n = none → (∀ j, u.track.runs j n = none) →
  Acts U w Q key g (opening Z n K x N) u (r, N') u' →
  u'.Bad ∨ Fresh (insert n D) u' ∧ r.elim (fun e => e.all.Nonempty ∧ e.all ⊆ X.crew n ∩ C) fun y => AtList (mid g).links n K y u'
/-- All honest preparers pass if the entries sum to zero, and none does otherwise. -/
def Lists : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ n K (y : J.Dossier C) j D u u' r, Upheld U w key g u → j ∈ X.crew n \ C → u.state.1.stage j n = .ready →
  u.track.runs j n = some (y.view, .committed) → y.view.first.2 = K → Fresh (insert n D) u →
  (∃ x, u.seats.1.seat y.view.last j = some x ∧ x.root = some ((mid g).links (.inr (.root y.view.last fun l => if l ∈ X.crew n then
      some ((mid g).links (.inr (.commit y.view.last l (y.list l).1 (y.list l).2))) else none))) ∧ ¬ x.listed ∧ ¬ x.gone ∧ y.list j = (x.m, x.salt) ∧
    x.frame = ⟨X.crew n, univ, y.view.name⟩) → Step U w Q key g (.inr (.move (.inr (.list j n y.list)))) u r u' →
  Fresh (insert n D) u' ∧ u'.board.records = u.board.records ∧ (∀ l ≠ j, u'.track.runs l n = u.track.runs l n ∧ u'.seats.1.seat y.view.last l = u.seats.1.seat y.view.last l) ∧
    u'.state = if ∑ l ∈ X.crew n, (y.list l).1 () = 0 then (u.state.1.note ∅ (.pass j n K), u.state.2) else u.state

/-! ## Orders -/
/-- A claim on orders. -/
def Orders (P : ∀ {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party} (U : Sets p.Party p.f) (w : Hid J C), ℕ → Key → (g : Fns J C) →
    (Z : J.Cheats C) → Keys J.Y → Prop) : Prop := Each fun {_ _ J _ _ _ C} U w Q key g => ∀ (Z : J.Cheats C) b, P U w Q key g Z b
def Plain : Prop := Orders fun U w Q key g Z b => ∀ x l k, Easy x → Alike U w Q key g Z b (Tied U w key g Z b l k) (call x) fun _ => Tied U w key g Z b l k
/-- List lays the points if all signers answer, and each request of a list leaves a move to spare. -/
def Requests : Prop := Orders fun {p _ _ _ _ _ _} U w Q key g Z b => ∀ k,
  (∀ l : Listing p, #l.signers = p.T → Alike U w Q key g Z b (Tied U w key g Z b none k) (order (.round l.signers (.list l))) fun a σ τ =>
    Tied U w key g Z b none k σ τ ∧ ((∀ j ∈ l.signers, a j ≠ none) → Tied U w key g Z b (some l) (k + 1) σ τ)) ∧
  ∀ l S n toss D more, #S = p.T → Alike U w Q key g Z b (Tied U w key g Z b l k) (order (.round S (.step n toss D more))) fun _ => Tied U w key g Z b l (k + 1)
def Account : Prop := Orders fun U w Q key g Z b => ∀ S c l k, (∀ j, Placed l (c j)) →
  Alike U w Q key g Z b (Tied U w key g Z b l k) (order (.account S c)) fun _ => Tied U w key g Z b l k
def Apart : Prop := Orders fun U w Q key g Z b => ∀ d ψ i j l k, i ≠ j → ψ i j ≠ ψ j i →
  Alike U w Q key g Z b (Tied U w key g Z b l (k + (trail d.view).length)) (apart d ψ i j).run fun _ => Tied U w key g Z b l k
/-- The first order. -/
def First : Prop := Orders fun {p _ J _ _ _ C} U w Q key g Z b => b ∈ (J.Y.Γ.start p.N).support →
  Alike U w Q key g Z b (fun σ τ => σ = ({ own := Z.start }, .start b) ∧ τ = ({ own := (cheats U w Z (extras g) b).start }, 0, {}, {}, {})) (order .key) fun k σ τ =>
    (σ.1.off ⊆ C ∧ ¬ σ.1.stalled) ∧ (k ≠ none → Tied U w key g Z b none 0 σ τ)
/-- Orders leave the batches that have not begun, and the rounds before the run bring all honest preparers to their stage. -/
def Stages : Prop := Each fun {_ X J _ _ _ C} U w Q key g => ∀ (Z : J.Cheats C) (σ : Left' Z) D, Fresh D σ.2 →
  (∀ x, (∀ n K, x ≠ .inr (.settle n K)) → ∀ r ∈ (simOrder U w Q key Z g x σ).support, Fresh D r.2.2) ∧
  (∀ n, ∀ r ∈ (simOrder U w Q key Z g (.inr (.settle n none)) σ).support, Fresh (insert n D) r.2.2 ∧ (r.1 = none → Fresh D r.2.2)) ∧
  ∀ n, Upheld U w key g σ.2 → Filed σ.1 σ.2 →
    (∀ r ∈ (simOrder U w Q key Z g (.inr (.round (X.crew n) (.lock n))) σ).support, r.2.2.Bad ∨ ((∀ j ∈ X.crew n, r.1 j ≠ none) → Staged (C := C) n .locked r.2.2.state)) ∧
    (n ∉ D → Staged (C := C) n .locked σ.2.state → ∀ r ∈ (simOrder U w Q key Z g (.inr (.notice (X.crew n) (.ready n))) σ).support,
      r.2.2.Bad ∨ Staged (C := C) n .ready r.2.2.state ∧ n ∈ r.2.2.state.1.live)
/-- The run for `u` ends with a pass of all honest preparers, or with an event on a cheater. -/
def Settle : Prop := Orders fun {_ X J _ _ _ C} U w Q key g Z b => ∀ n K D, n ∉ D → J.Roomy C n → K ⊆ (X.attempts n).toFinset →
  Alike U w Q key g Z b (fun σ τ => Tied U w key g Z b none 0 σ τ ∧ Fresh D σ.2 ∧ Staged (C := C) n .ready σ.2.state ∧ n ∈ σ.2.state.1.live) (order (.settle n (some K)))
    fun r σ τ => Fresh (insert n D) σ.2 ∧ r.elim (Poised U w key g Z b n K σ τ) fun _ => Tied U w key g Z b none 0 σ τ
/-- The round after a pass. -/
def Opens : Prop := Orders fun {_ X _ _ _ _ _} U w Q key g Z b => ∀ n K,
  Alike U w Q key g Z b (Poised U w key g Z b n K) (order (.round (X.crew n) (.opens n K))) fun _ => Tied U w key g Z b none 0
/-- All steps after the key. -/
def Walk : Prop := Orders fun {p _ J _ _ _ C} U w Q key g Z b => ∀ k next n (B : Books p), J.Room C next →
  Alike U w Q key g Z b (fun σ τ => Tied U w key g Z b none 0 σ τ ∧ Fresh {c | c ∈ B.batches.map (·.1)} σ.2) (session k Q next n B) fun _ => Tied U w key g Z b none 0

end RobustTables.Passes.Onward
