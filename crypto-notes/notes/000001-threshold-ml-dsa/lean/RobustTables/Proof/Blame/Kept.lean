import RobustTables.Proof.Blame.Defs
import RobustTables.Proof.Sound.Values

/-! # Blame with accounts as messages: invariants and relations -/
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
variable (C' : Finset p.Party) (Q : ℕ) (key : Key) (g : Fns Y C)

/-! ## The simulated run -/
/-- All values on names and steps. -/
def full : Tb (Named' X) Y.Dg (Y.accounting C).Part (Y.accounting C).Coins
  | .name x => some (more g (.name x.1 x.2))
  | .step r d e => some (more g (.step r d e))
/-- The view of a row masks positions of its list alone. -/
def Proper' : X.Fore ⊕ X.Aft → Prop | .inr (.row d ..) => Firm.Within d.view | _ => True
/-- The statement and the true hands for a name. -/
def trueVal (u : Sim Y C) (x : Named' X) : Val Y C := valOf C' (streams u.oath).2 x.1 (statementOf Y (low g) u.state.1 x.1 x.2)
  (worldOf key (low g) (keysIn g) u.state.1 u.state.2.2 (sourcesOf x.2) (streams u.oath).1)
/-- The summary that a prover or the coordinator forms. -/
def summaryAt (F : X.Front) (j : p.Party) (c : X.Fore ⊕ X.Aft) (t : (Y.accounting C).Talk) : Y.Summary C :=
  ⟨j, sourcesOf c, more g (.name j c), statementOf Y (low g) F j c, t, fun _ => [], fun _ => (0, 0)⟩
/-- The text that is signed for a summary. -/
def textOf (z : Y.Summary C) : Bytes := Y.code (.summary z.prover (more g (.summary z)))
/-- The logged service passes the signature. -/
def Passes (b : Keys Y) (j : p.Party) (m : Bytes) (σ : Y.Γ.Sig) : Prop := Y.Γ.checks (b.key j).1 m σ ∧ (j ∈ b.shown ∨ (j, m) ∈ b.signed)
/-- A whole message whose coins are those of its chain and meet no node, with a signature that passes. -/
structure Given (u : Sim Y C) (j : p.Party) (c : X.Fore ⊕ X.Aft) (t : (Y.accounting C).Talk) (σ : Y.Γ.Sig) : Prop where
  leads : ∃ d, Leads (full g) (j, c) (more g (.name j c)) d t
  goes : ¬ Checks.Stops (G := (Y.accounting C).toChecks) (statementOf Y (low g) u.state.1 j c) t
  length : t.length = Checks.depth (G := (Y.accounting C).toChecks) (statementOf Y (low g) u.state.1 j c) + 2
  passes : Passes u.book j (textOf g (summaryAt g u.state.1 j c t)) σ
/-- The points that the simulator holds for a summary. Those on `C` count. -/
def pointsOf (u : Sim Y C) (z : Y.Summary C) : p.Party → Y.Vals :=
  z.points C' (streams u.oath).2 (falseOf (low g) (keysIn g) C u.front z.sources (streams u.oath).1) (more g (.summary z)) 0
variable (C) in
/-- The answers so far lie on one polynomial with the points on `C`, which is zero at an honest prover. -/
def Lined (said : p.Party → Option Y.Vals) (j : p.Party) (y : p.Party → Y.Vals) : Prop := ∀ c, ∃ w : p.Party → Y.carrier c,
  Lies (Y.points c) Set.univ p.f w ∧ (∀ l ∈ C, w l = y l c) ∧ (j ∉ C → w j = 0) ∧ ∀ l v, said l = some v → l ∉ C ∧ w l = v c
/-- What holds of the simulated run while no bad event has come. -/
structure Upheld (u : Sim Y C) : Prop where
  kept : Kept C C' key (low g) u.state
  sane : Sane C key u.state
  tracks : Tracks u.up.1.1 u.state
  first : u.front.names none ≠ none → u.oath.fixed ≠ none
  table : ∀ z a, u.chains.1 z = some a → full g z = some a
  vals : ∀ x v, u.chains.2 x = some v → Sworn.Named u.state.1 (sourcesOf x.2) ∧ (Proper' x.2 → v = trueVal C' key g u x)
  keys : ∀ j, u.book.key j ∈ Y.Γ.keygen.support
  proved : ∀ j c r, u.oath.proved j c = some r → j ∉ C ∧ Sworn.Told u.state j c ∧ ∃ t σ, r = some (t, some σ) ∧ Given g u j c t σ
  said : ∀ j sm l, u.log.said j sm l ≠ none → ∃ z : Y.Summary C, z.prover = j ∧ Asked g u.note (.summary z) ∧ more g (.summary z) = sm ∧
    Sworn.Named u.state.1 z.sources ∧ Lined C (u.log.said j sm) j (pointsOf C' g u z)
/-- The calls that keep it: names are hashed after their items are named, and the points of the key are named after the streams. -/
def Fair (u : Sim Y C) : Bytes ⊕ Y.Deed C → Prop
  | .inr (.ask (.name _ c)) => Y.Stands u.front (sourcesOf c)
  | .inr (.move (.name none ..)) => u.oath.fixed ≠ none
  | _ => True
/-- What stays from one state to a later one. -/
structure Grows (u u' : Sim Y C) : Prop where
  count : u.count ≤ u'.count
  later : Later u.state u'.state
  told : ∀ j c, Sworn.Told u.state j c → Sworn.Told u'.state j c
  note : u.note ⊆ u'.note
  table : ∀ z a, u.chains.1 z = some a → u'.chains.1 z = some a
  vals : ∀ x v, u.chains.2 x = some v → u'.chains.2 x = some v
  key : u'.book.key = u.book.key
  signed : u.book.signed ⊆ u'.book.signed
  shown : u.book.shown ⊆ u'.book.shown
  fixed : ∀ k, u.oath.fixed = some k → u'.oath.fixed = some k
  said : ∀ j sm l v, u.log.said j sm l = some v → u'.log.said j sm l = some v
/-- The state without the records of ideal signatures and of opened pairs. -/
def bare (s : X.State) : X.State := (s.1, { s.2.1 with signed := ∅, opened := ∅ }, s.2.2)
/-- The holders are as they were, but for these records and for the table of shifts. -/
def Calm (s t : X.State) : Prop := ∃ T, bare t = bare (s.1, s.2.1, { s.2.2 with shifts := T })
def heldOf (u : Sim Y C) : Held' Y C := (u.oath, u.log, u.book)
/-- The key stands with its points and the streams, and the cheaters hold their keys for claims. -/
structure Ready (u : Sim Y C) : Prop where
  key : u.state.2.1.desk.book.key ≠ none
  named : u.front.names none ≠ none
  shown : ∀ j ∈ C, j ∈ u.book.shown

/-! ## Both runs -/
/-- All calls of the code meet `ok`, and each result meets `post`. -/
def Safely {Z α : Type} {V : Z → Type} (ok : Z → Prop) (post : α → Prop) : Prog Z V α → Prop
  | .ret a => post a
  | .draw _ k => ∀ b, Safely ok post (k b)
  | .ask x k => ok x ∧ ∀ r, Safely ok post (k r)
/-- The holders agree, and the counts of the ideal run follow those of the simulated one, with `D` further moves. -/
structure Near (D : ℤ) (u : Sim Y C) (v : Ideal X) : Prop where
  state : bare u.state = bare v.2
  hash : v.1.1 ≤ u.count.1
  tries : v.1.2.1 ≤ u.count.2.1 + u.count.2.2
  others : (v.1.2.2 : ℤ) ≤ Y.most * u.count.2.2 + D
/-- The moves that both runs make alike. -/
def Passed : Bytes ⊕ X.Move → Prop | .inl _ => True | .inr x => ¬ Gone x ∧ ∀ y m n, x ≠ .name y m n
/-- The calls that the cheaters of the ideal run can answer, while the items `M` are fixed, the holders are in the state `s` and the points `F` are named. -/
def Fitting (M : Set Item) (s : X.State) (F : X.Front) (told : p.Party → Prop) : Bytes ⊕ Y.Deed C → Prop :=
  let Made (v : View p) := ∀ y ∈ .coin v.list.coin :: v.list.items, y ∈ M
  fun
  | .inr (.move (.keys a)) => .attempt a ∈ M
  | .inr (.move (.late (.ask (.tag v ..)))) => Made v
  | .inr (.move (.late (.ask (.weights d)))) => Made d.view
  | .inr (.move (.late (.call x n))) => (∃ κ l i, x = .plus κ l i) ∧ n = fun _ => {}
  | .inr (.move (.ask _)) | .inr (.move (.shown _)) | .inr (.move (.late (.hash _))) | .inr (.move (.late (.ask _))) | .inr (.move (.late (.masks _)))
  | .inr (.move (.late (.probe ..))) | .inr (.move (.late (.pads ..))) => True
  | .inr (.move _) => False
  | .inr (.ask (.name _ c)) => Y.Stands F (sourcesOf c)
  | .inr (.prove j c) => j ∉ C → (told j ↔ Sworn.Told s j c)
  | .inr (.sign j l d mine ψ) => j ∉ C → (told j ↔ Sworn.Told s j (.inr (.row d mine ψ)) ∧ Sworn.Holding s j d.view.list.coin l)
  | _ => True
/-- The second record of calls holds the first. -/
def Sub (T T' : X.Asked) : Prop := ∀ z y, T z = some y → T' z = some y
variable (Z : Y.Cheats C) (b : Keys Y)
/-- The record of the ideal network follows the record that its cheaters keep. -/
structure Own (N : X.Net (cheats C' Z (extras g) b).σ) : Prop where
  fixed : N.fixed = N.own.1.fixed
  holds : Fixed.Holds (low g) N.asked
  asked : Sub N.own.1.asked N.asked
  roots : ∀ n, (N.roots n).1 = (N.own.1.roots n).1 ∧ Sub (N.own.1.roots n).2 (N.roots n).2
/-- The states of both runs between orders. -/
abbrev Left' := Y.Net Z.σ × Sim Y C
abbrev Right' := X.Net (cheats C' Z (extras g) b).σ × Ideal X
/-- The two runs between orders, with `k` moves to spare. The points of the list `l` are laid. -/
structure Tied (l : Option (Listing p)) (k : ℕ) (σ : Left' Z) (τ : Right' C' g Z b) : Prop where
  inv : Upheld C' key g σ.2
  ready : Ready σ.2
  near : Near (2 * σ.2.count.2.2 - k) σ.2 τ.2
  own : Own C' g Z b τ.1
  held : τ.1.own = (σ.1, heldOf σ.2)
  front : σ.1.front = σ.2.front
  named : ∀ y, σ.2.front.names (some y) ≠ none → y ∈ σ.1.fixed
  off : σ.1.off ⊆ C
  laid : ∀ x ∈ l, Laid σ.2.state.2.1.desk x
/-- Code of the coordinator gives one result in both runs, unless a bad event comes. -/
def Alike {α : Type} (pre : Left' Z → Right' C' g Z b → Prop) (c : X.Office α) (post : α → Left' Z → Right' C' g Z b → Prop) : Prop :=
  ∀ σ τ, pre σ τ → Coupled (fun r r' => r.2.2.Bad ∨ r.1 = r'.1 ∧ post r.1 r.2 r'.2) 1 0
    (lawWith (simOrder C' Q key Z g) c σ) (lawWith (idealOrder C' Q key Z g b) c τ)
/-- The orders that need no more than the relation. -/
def Easy : Bytes ⊕ X.Order → Prop
  | .inr .key | .inr (.late (.known _)) | .inr (.round _ (.sign ..)) | .inr (.account ..) | .inr (.pair ..) | .inr (.pads ..) => False
  | _ => True
/-- A claim after the message is on the list `l`, at one of its positions or on a regular view. -/
def Placed (l : Option (Listing p)) : X.Fore ⊕ X.Aft → Prop
  | .inl _ => True
  | .inr (.lanes v i ..) => l = some v.list ∧ i.val < v.list.positions.length
  | .inr (.row d ..) => l = some d.view.list ∧ Firm.Within d.view ∧ Regular d.view
/-- The part of a dispute from the signatures to the pads. -/
def apart (d : X.Dispute) (ψ : p.Party → p.Party → X.Both) (j l : p.Party) : X.Work (Option X.Both × X.Opens) := do
  let _ ← round {j, l} (.sign d ψ fun i => if i = j then l else j)
  let r : Option X.Both ← orders (.pair j l d (ψ j l) (ψ l j))
  let π : X.Opens ← Firm.does (List.sum <$> (trail d.view).mapM fun y => (fun m : Option (y.Msg X.R) => spread y (y.gather j fun _ => m.getD 0)) <$>
    order (.pads y s(j, l)))
  pure (r, π)

end RobustTables.Blame
