import RobustTables.Proof.PassesJoined.Cheats
import RobustTables.Proof.Passes.Foul.Plan

/-! # Blame with joined accounts and the run on messages: invariants and relations -/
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
variable (U : Sets p.Party p.f) (w : Hid J C) (Q : ℕ) (key : Key) (g : Fns J C)

/-! ## The game below -/
/-- What the steps of a run on the batch `b` read, once it stands. -/
def groundOf (s : J.Inside C) (b : Name) : Option J.R.Ground := s.1.2.1.known.bind fun k => (s.1.2.1.offers b).map fun o =>
  ⟨blanked (opened s.1.1), k, o.1, o.2, fun a => s.1.1.1.at' (some (.attempt a))⟩
/-- What holds of runs, of their records and of the calls on chains, under the functions `c`. -/
structure Runs (c : Links J C) (s : Low J C) (K : Records J) : Prop where
  run : Run.Kept C key s.1.1.1
  slots : ∀ n m, s.1.1.1.1.names (some (.attempt n)) = some m → m.slot = J.R.slotOf n
  offers : ∀ b, s.1.1.2.1.offers b ≠ none → s.1.1.2.1.known ≠ none ∧ ∀ n ∈ X.attempts b, s.1.1.1.1.names (some (.attempt n)) ≠ none
  trail : ∀ z a, s.2 z = some a → c (.inl z) = a
  leads : ∀ j b u ph, s.1.1.2.1.runs j b = some (u, ph) → ∃ x, Leads s.2 (b, x) u.name u.last u.said
  seats : ∀ j b u, s.1.1.2.1.runs j b = some (u, .committed) → ∃ G ∈ groundOf s.1 b, ∃ x, s.1.2.1.seat u.last j = some x ∧ x.m = Knitting.entryOf U w G b j u ∧
    x.frame = ⟨X.crew b, univ, u.name⟩
  seated : ∀ κ j, s.1.2.1.seat κ j ≠ none → ∃ b u ph, s.1.1.2.1.runs j b = some (u, ph) ∧ ph ≠ .talking ∧ u.last = κ
  records : ∀ j b r, K j b = some r → j ∈ X.crew b ∧ s.1.1.1.1.names none ≠ none ∧ (∃ u ph, s.1.1.2.1.runs j b = some (u, ph) ∧ (ph ≠ .over → u = r.now)) ∧
    ∃ G ∈ groundOf s.1 b, (∀ y ∈ r.said, y.2 = Wording.real w.1 (y.1.sending C U.1 G b j)) ∧ ∀ e ∈ r.entry, e = Knitting.entryOf U w G b j r.now ()

/-! ## The simulated run -/
/-- All values on names and steps. -/
def full : Tb (Named' J) J.Y.Dg (J.accounting C).Part (J.accounting C).Coins
  | .name x => some (more g (.name x.1 x.2))
  | .step r d e => some (more g (.step r d e))
/-- The statement for a matter. -/
def claimOf (a : All X) (F : X.Front) (j : p.Party) : J.Matter → J.Statement
  | .inl c => fun r => Groups.lone (wider (Sworn.statementOf J.Y a F j c) r) | .inr y => J.account y.1 j y.2
/-- The view of a row masks positions of its list alone. -/
def Proper' : J.Matter → Prop | .inl c => Blame.Proper' c | .inr _ => True
/-- What the simulator holds of the wires of a matter. -/
def worldAt (u : Sim J C) (src : X.Sources) (runs : List Name) : J.World C := falseOf C (low g) (keysIn g) u.board src runs (streams u.oath).1
/-- The statement and the hands for a name. Those of corrupt provers count. -/
def trueVal (u : Sim J C) (x : Named' J) : Val J C :=
  valOf U (streams u.oath).2 x.1 (claimOf (low g) u.front x.1 x.2) (worldAt g u (sourcesOf x.2).1 (sourcesOf x.2).2)
/-- The summary that a prover or the coordinator forms. -/
def summaryAt (F : X.Front) (j : p.Party) (c : J.Matter) (t : (J.accounting C).Talk) : J.Summary C :=
  ⟨j, (sourcesOf c).1, (sourcesOf c).2, more g (.name j c), claimOf (low g) F j c, t, fun _ => [], fun _ => (0, 0)⟩
/-- The text that is signed for a summary. -/
def textOf (z : J.Summary C) : Bytes := J.Y.code (.summary z.prover (more g (.summary z)))
/-- A whole message whose coins are those of its chain and meet no node, with a signature that passes. -/
structure Given (u : Sim J C) (j : p.Party) (c : J.Matter) (t : (J.accounting C).Talk) (σ : J.Y.Γ.Sig) : Prop where
  leads : ∃ d, Leads (full g) (j, c) (more g (.name j c)) d t
  goes : ¬ Checks.Stops (G := (J.accounting C).toChecks) (flat C (claimOf (low g) u.state.1 j c)) t
  length : t.length = Checks.depth (G := (J.accounting C).toChecks) (flat C (claimOf (low g) u.state.1 j c)) + 2
  passes : Blame.Passes u.book j (textOf g (summaryAt g u.state.1 j c t)) σ
/-- The points that the simulator holds for a summary. Those on `C` count. -/
def pointsOf (u : Sim J C) (z : J.Summary C) : p.Party → J.Y.Vals := z.points U (streams u.oath).2 (worldAt g u z.sources z.runs) (more g (.summary z)) 0
/-- A claim of `Parties` was told. -/
def Said (s : X.State) (j : p.Party) : J.Matter → Prop | .inl c => Told s j c | .inr _ => True
/-- The party has sent the values of the matter, and the caps admit it. -/
def Owes (u : Sim J C) (j : p.Party) : J.Matter → Prop
  | .inl c => Told u.state j c | .inr y => u.board.records j y.1 = some y.2 ∧ Allowed C (J.account y.1 j y.2)
/-- What holds of the simulated run while no bad event has come. -/
structure Upheld (u : Sim J C) : Prop where
  kept : Sworn.Kept C U.1 key (low g) u.state
  sane : Sane C key u.state
  runs : Runs U w key (mid g).links u.low u.board.records
  tracks : Tracks u.up.1.1 u.inside
  first : u.front.names none ≠ none → u.oath.fixed ≠ none ∧ u.board.known ≠ none
  table : ∀ z a, u.chains.1 z = some a → full g z = some a
  vals : ∀ x v, u.chains.2 x = some v → Named u.inside (sourcesOf x.2).1 (sourcesOf x.2).2 ∧ (Proper' x.2 → v = trueVal U g u x)
  keys : ∀ j, u.book.key j ∈ J.Y.Γ.keygen.support
  proved : ∀ j c r, u.oath.proved j c = some r → j ∉ C ∧ Said u.state j c ∧ ∃ t σ, r = some (t, some σ) ∧ Given g u j c t σ
  said : ∀ j sm l, u.log.said j sm l ≠ none → ∃ z : J.Summary C, z.prover = j ∧ Asked g u.note (.summary z) ∧ more g (.summary z) = sm ∧
    Named u.inside z.sources z.runs ∧ Blame.Lined (Y := J.Y) C (u.log.said j sm) j (pointsOf U g u z)
/-- The calls that keep it: names are hashed after their values stand, and the points of the key are named after the streams. -/
def Fair (u : Sim J C) : Bytes ⊕ J.Deed C → Prop
  | .inr (.ask (.name _ c)) => u.board.Stands (sourcesOf c).1 (sourcesOf c).2
  | .inr (.move (.inl (.name none ..))) => u.oath.fixed ≠ none ∧ u.board.known ≠ none
  | _ => True
/-- What stays from one state to a later one. -/
structure Grows (u u' : Sim J C) : Prop where
  count : u.count ≤ u'.count
  later : Later u.state u'.state
  told : ∀ j c, Told u.state j c → Told u'.state j c
  note : u.note ⊆ u'.note
  table : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a
  vals : ∀ x v, u.chains.2 x = some v → u'.chains.2 x = some v
  key : u'.book.key = u.book.key
  signed : u.book.signed ⊆ u'.book.signed
  shown : u.book.shown ⊆ u'.book.shown
  fixed : ∀ k, u.oath.fixed = some k → u'.oath.fixed = some k
  said : ∀ j sm l v, u.log.said j sm l = some v → u'.log.said j sm l = some v
  known : ∀ k, u.track.known = some k → u'.track.known = some k
  offers : ∀ b o, u.track.offers b = some o → u'.track.offers b = some o
  trail : ∀ z a, u.trail z = some a → u'.trail z = some a
def heldOf (u : Sim J C) : Held' J C := (u.oath, u.log, u.book, { u.board with front := {} }, u.track, u.seats)
/-- The key stands with its points and the streams, and the cheaters hold their keys for claims. -/
structure Ready (u : Sim J C) : Prop where
  key : u.state.2.1.desk.book.key ≠ none
  named : u.front.names none ≠ none
  shown : ∀ j ∈ C, j ∈ u.book.shown
/-- Nothing has touched the batches outside `D`, but for their items and locks. -/
def Fresh (D : Set Name) (u : Sim J C) : Prop := ∀ b ∉ D, b ∉ u.state.1.spoiled ∧ u.state.1.chosen b = none ∧ u.track.offers b = none ∧ u.track.string b = none ∧
  ∀ j, u.track.runs j b = none
/-- All honest preparers stand at this stage of the batch. -/
def Staged (b : Name) (t : Firm.Stage) (s : X.State) : Prop := ∀ j ∈ X.crew b \ C, s.1.stage j b = t

/-! ## Both runs -/
/-- The holders agree, and the counts of the ideal run follow those of the simulated one, with `D` further moves. -/
structure Near (D : ℤ) (u : Sim J C) (v : Ideal X) : Prop where
  state : bare u.state = bare v.2
  hash : v.1.1 ≤ u.count.1
  tries : v.1.2.1 ≤ u.count.2.1 + u.count.2.2
  others : (v.1.2.2 : ℤ) ≤ J.Y.most * u.count.2.2 + D
/-- The moves that both runs make alike. -/
def Passed (x : Bytes ⊕ X.Move) : Prop := Blame.Passed x ∧ (∀ j b K, x ≠ .inr (.pass j b K)) ∧ ∀ a k n, x ≠ .inr (.late (.call (.nonce a k) n))
/-- The calls that the cheaters of the ideal run can answer, while the items `M` are fixed, the runs `O` have begun, the holders are in the state `s` and the points `F` are named. -/
def Fitting (M : Set Item) (O : Set Name) (s : X.State) (F : X.Front) (told : p.Party → Prop) : Bytes ⊕ J.Deed C → Prop
  | .inr (.move (.inl x)) => Blame.Fitting (Y := J.Y) (C := C) M s F told (.inr (.move x))
  | .inr (.move (.inr (.start j b _))) | .inr (.move (.inr (.reply j b _))) | .inr (.move (.inr (.root j b _))) => s.1.stage j b = .ready
  | .inr (.move (.inr (.list ..))) => False
  | .inr (.ask (.name _ c)) => J.Y.Stands F (sourcesOf c).1 ∧ ∀ b ∈ (sourcesOf c).2, b ∈ O
  | .inr (.prove j (.inl c)) => j ∉ C → (told j ↔ Told s j c)
  | .inr (.sign j l d mine ψ) => j ∉ C → (told j ↔ Told s j (.inr (.row d mine ψ)) ∧ Holding s j d.view.list.coin l)
  | _ => True
variable (Z : J.Cheats C) (b : Keys J.Y)
/-- The record of the ideal network follows the record that its cheaters keep. -/
structure Own (N : X.Net (cheats U w Z (extras g) b).σ) : Prop where
  fixed : N.fixed = N.own.1.fixed
  holds : Fixed.Holds (low g) N.asked
  asked : Sub N.own.1.asked N.asked
  roots : ∀ n, (N.roots n).1 = (N.own.1.roots n).1 ∧ Sub (N.own.1.roots n).2 (N.roots n).2
  back : Back N.asked N.own.1.asked ∧ ∀ n, Back (N.roots n).2 (N.own.1.roots n).2
/-- The states of both runs between orders. -/
abbrev Left' := J.Net Z.σ × Sim J C
abbrev Right' := X.Net (cheats U w Z (extras g) b).σ × Ideal X
/-- The two runs between orders, with `k` moves to spare. The points of the list `l` are laid. -/
structure Tied (l : Option (Listing p)) (k : ℕ) (σ : Left' Z) (τ : Right' U w g Z b) : Prop where
  inv : Upheld U w key g σ.2
  ready : Ready σ.2
  near : Near (2 * σ.2.count.2.2 - k) σ.2 τ.2
  own : Own U w g Z b τ.1
  held : τ.1.own = (σ.1, heldOf σ.2, opened σ.2.state)
  front : σ.1.front = σ.2.front
  named : ∀ y, σ.2.front.names (some y) ≠ none → y ∈ σ.1.fixed
  off : σ.1.off ⊆ C ∧ ¬ σ.1.stalled
  begun : ∀ n ∈ σ.1.begun, σ.2.board.offers n ≠ none
  laid : ∀ x ∈ l, Laid σ.2.state.2.1.desk x
/-- The state after the parties in `S` have passed the run of the batch `n` on the set `K`. -/
def passing (n : Name) (K : Finset Name) (S : Finset p.Party) (s : X.State) : X.State :=
  ({ s.1 with stage := fun j c => if j ∈ S ∧ c = n then .passed else s.1.stage j c, chosen := update s.1.chosen n (some K) }, s.2)
/-- The honest preparers have passed in the simulated run, and stand before their pass in the ideal one. -/
def Poised (n : Name) (K : Finset Name) (σ : Left' Z) (τ : Right' U w g Z b) : Prop :=
  Tied U w key g Z b none 0 σ (τ.1, τ.2.1, passing n K (X.crew n \ C) τ.2.2) ∧ Staged (C := C) n .ready τ.2.2 ∧ τ.2.2.1.chosen n = none ∧ K ⊆ (X.attempts n).toFinset
/-- Code of the coordinator gives one result in both runs, unless a bad event comes. -/
def Alike {α : Type} (pre : Left' Z → Right' U w g Z b → Prop) (c : X.Office α) (post : α → Left' Z → Right' U w g Z b → Prop) : Prop :=
  ∀ σ τ, pre σ τ → Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ post r.1 r.2 r'.2) 1 0
    (lawWith (simOrder U w Q key Z g) c σ) (lawWith (idealOrder U w Q key Z g b) c τ)
/-- The orders that need no more than the relation. -/
def Easy (x : Bytes ⊕ X.Order) : Prop := Blame.Easy x ∧ (∀ n K, x ≠ .inr (.settle n (some K))) ∧ ∀ S n K, x ≠ .inr (.round S (.opens n K))

end RobustTables.Passes.Onward
