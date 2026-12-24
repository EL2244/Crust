import RobustTables.Witness.Names.Cheat
import RobustTables.Proof.Sound.Whole

/-! # Cheaters that follow the steps: the plan

Runs under fixed functions that meet no luck are read as in the proof of progress. This file states what the cheaters answer, how a batch ends and how a list ends. -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal Valid)
open Sound.Dispute (sketches)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (key : Key) (g : X.Fixed) (t : Twist X)

/-! ## Values -/
/-- All named points are zero. -/
def Zero (s : X.State) : Prop := (∀ y m, s.1.names y = some m → m = {}) ∧ s.1.points = 0
/-- The values of (A1) of a cheater, before the twist. -/
def shown (a : Name) (j : p.Party) : X.Claimed := shows a j (g.keys a)
/-- Its Commit, before the twist. -/
def mine (a : Name) (j : p.Party) : Sent := g.remade key.1.2 a j (shown g a j)
/-- Its leaves. -/
def leafs (b : Name) (j : p.Party) : List Dig := (X.leaves b j).map fun a => g.early (.leaf a j 0 (mine key g a j))
/-- Its root. -/
def root (b : Name) (j : p.Party) : Dig := g.early (.root b j (leafs key g b j))
/-- The record of calls holds the root and the leaves of `j`. -/
def Known (T : X.Asked) (b : Name) (j : p.Party) : Prop := T (.root b j (leafs key g b j)) = some (root key g b j) ∧
  ∀ a ∈ X.leaves b j, T (.leaf a j 0 (mine key g a j)) = some (g.early (.leaf a j 0 (mine key g a j)))
/-- The memory holds the view, its challenges and the pads of the cheaters. -/
def Recalls (v : View p) (chals : List Chal) (M : Memory X) : Prop := M.view = v ∧ M.chals = chals ∧ ∀ j ∈ C, M.pads j = g.pairPads C j v
/-- A message with the twist. -/
def twisted (S : Finset p.Party) (j : p.Party) (m : (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) : (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags :=
  (((m.1.1.1, m.1.1.2.1, m.1.1.2.2.1, fun i l => m.1.1.2.2.2 i l + t.seed), fun i => m.1.2 i + t.point S j), m.2)
/-- What the twist adds to the decoded response. -/
def shift (S : Finset p.Party) : Vec 5 Fq := Clerk.decode (R := X.R) ∅ S fun j => if j ∈ C then t.point S j else 0
/-- The signature that the coordinator forms from the points as they were sent. -/
def shifted (H : Bytes → Out) (V : Vault p) (l : Listing p) (e : Name → Vec 5 Fq) (x : Position) (y : Plus) (r : Fin 16) : Sig := let c := chalAt H key l x y r
  p.assemble key.pub x y r (hashAt H key l x y r) c (e x.attempt) ((V.nonces x.attempt).mask + modq (scale c key.2.1) + shift C t l.signers)
/-- The record of the network and the state of the holders, beside these cheaters. -/
abbrev Here := Both' (cheat C key.pub t)
/-- A claim for all settings in bounds and all twists. -/
def All (P : (p : Profile) → (X : Firm p) → (C C' : Finset p.Party) → ℕ → Key → X.Fixed → Twist X → Prop) : Prop :=
  ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Q : ℕ) (ε : ℝ) (key : Key) (g : X.Fixed) (t : Twist X), X.Fine C C' ε → P p X C C' Q key g t

/-! ## What the cheaters answer -/
/-- The named points stay zero. -/
def StaysZero : Prop := All fun _ X C C' Q key g t => ∀ (α : Type) (A : X.Office' α) (u : Here C key t) a u',
  Runs' C C' Q key g _ A u a u' → Zero u.2 → Zero u'.2
/-- Opened pairs and answered disputes stay, and only the second half of (D3) opens a pair. -/
def StaysHeld : Prop := All fun _ _ C C' Q key g t => ∀ x (u : Here C key t) r u', Carries C C' Q key g _ x u r u' → u.2.2.1.opened ⊆ u'.2.2.1.opened ∧
  (∀ i n, u.2.2.1.answered i n ≠ none → u'.2.2.1.answered i n ≠ none) ∧ ((∀ j l d ψ ψ', x ≠ .inl (.inr (.pair j l d ψ ψ'))) → u'.2.2.1.opened = u.2.2.1.opened)
/-- The true values of a holder whose points are named are those of the cheaters. -/
def TrueAhead : Prop := All fun _ X _ C' _ key g _ => ∀ s : X.State, Zero s → ∀ j ∈ C', ∀ a, g.truth C' s.1 s.2.2 a j = shown g a j ∧
  g.honest C' key s.1 s.2.2 a j = mine key g a j ∧ True' C' key g s j (.inl (.keys a 0)) ∧ ∀ K x, True' C' key g s j (.inl (.sums a K x 0))
/-- The answers in a batch. -/
def SaysAhead : Prop := All fun _ X C C' Q key g t => ∀ (u u' : Here C key t) (b : Name) (S : Finset _),
  (∀ K r, Runs C C' Q key g _ (order (.settle b K)) u r u' → r = none) ∧
  (∀ a, (∀ y ∈ X.items b, y ∈ u.1.fixed) → g.Holds u.1.asked → Runs C C' Q key g _ (order (.round S (.lock b))) u a u' →
    ∀ j ∈ C, a j = some (root key g b j) ∧ Known key g u'.1.asked b j) ∧
  (∀ K a, (∀ y ∈ X.items b, y ∈ u.1.fixed) → Runs C C' Q key g _ (order (.round S (.opens b K))) u a u' → ∀ j ∈ C, ∃ o, a j = some o ∧ ∀ x ∈ X.leaves b j,
    o.1 x = (0, mine key g x j + t.commit) ∧ o.2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })) ∧
  (∀ K s a, Runs C C' Q key g _ (order (.round S (.sums K s))) u a u' → ∀ j ∈ C, a j = some 0) ∧
  ∀ x a, Runs C C' Q key g _ (order (.round S (.single x))) u a u' → ∀ j ∈ C, a j = some 0
/-- In an account each cheater is judged. -/
def SaysJudged : Prop := All fun _ _ C C' Q key g t => ∀ (u u' : Here C key t) S c r, Runs C C' Q key g _ (order (.account S c)) u r u' →
  ∀ j ∈ S ∩ C, ∃ τ : Prop, r j = some τ ∧ (τ ↔ True' C' key g u.2 j (c j))
/-- The answer to List is that of honest code. -/
def SaysList : Prop := All fun _ _ C C' Q key g t => ∀ (u u' : Here C key t) S l a, Firm.Set C key g _ u → Zero u'.2 →
  Runs C C' Q key g _ (order (.round S (.list l))) u a u' → Recalls C g { list := l } [] u'.1.own ∧
    ∀ j ∈ C, a j = some (paddedAt C C' key g u'.2.2.1.desk u'.2.2.2 0 [] j (.list l))
/-- The answer to a later request is that of honest code, with the twist. -/
def SaysStep : Prop := All fun p _ C C' Q key g t => ∀ (u u' : Here C key t) S (v : View p) (chals more : List Chal) (toss : Toss) (D : List Fp) a,
  Firm.Set C key g _ u → Zero u'.2 → (∀ y ∈ .coin v.list.coin :: v.list.items, y ∈ u.1.fixed) → Recalls C g v chals u.1.own →
  (v.steps ≠ [] → v.toss = toss) → chals.length + more.length ≤ 16 → (∀ k < more.length, PickAt key g u.2.2.2 v.list toss (chals.length + k) (more.getD k 0)) →
  Runs C C' Q key g _ (order (.round S (.step v.list.coin toss D more.length))) u a u' →
  let v' : View p := ⟨v.list, toss, v.steps ++ [(D, more.length)]⟩
  Recalls C g v' (chals ++ more) u'.1.own ∧ ∀ j ∈ C, ∃ m, a j = some (twisted t v.list.signers j m) ∧ Stepped C C' key g u'.2.2.1.desk u'.2.2.2 v' (chals ++ more) j m
/-- The sketches are those of honest code, with the twist, and both ends sign. -/
def SaysDispute : Prop := All fun _ X C C' Q key g t => ∀ (u u' : Here C key t) S (d : X.Dispute),
  (∀ ch a, (∀ y ∈ .coin d.view.list.coin :: d.view.list.items, y ∈ u.1.fixed) → Recalls C g d.view d.chals u.1.own →
    Runs C C' Q key g _ (order (.round S (.dispute d.view.list.coin d.height d.dl ch))) u a u' →
    ∀ j ∈ C, a j = some fun l => if l ∈ d.view.list.signers.erase j then sketches C g d j l + t.sketch else 0) ∧
  ∀ ψ other a, Runs C C' Q key g _ (order (.round S (.sign d ψ other))) u a u' → ∀ j ∈ C, a j = some ()
/-- Both seeds of a holder whose points are named are zero. -/
def TrueSeeds : Prop := All fun _ X C C' _ key g _ => ∀ s : X.State, Sane C key s → Zero s → ∀ j ∈ C', ∀ v i c, seedOf C' g s.2.1.desk v i j c = 0

/-! ## A batch -/
/-- The premises of one batch. -/
structure Begins (Q : ℕ) (b : Name) (size : ℕ) (u : Here C key t) : Prop where
  set : Firm.Set C key g _ u
  zero : Zero u.2
  fresh : Fresh b u.2
  size : size ≤ (X.attempts b).length
  cap : u.2.2.1.desk.book.tries + (X.attempts b).length ≤ Q
/-- With true keys and true Commits the batch ends with no event, and the leaves and roots of the cheaters were known calls when the roots stood. -/
def BatchPasses : Prop := All fun _ X C C' Q key g t => t.keys = 0 → t.commit = 0 → ∀ b size u r u', Begins C key g t Q b size u →
  Runs C C' Q key g _ (prepare key.1.2 b size).run u r u' → (∃ x, r = .ok x) ∧
    ∀ j ∈ X.crew b ∩ C, (u'.1.roots b).1 j = some (root key g b j) ∧ Known key g (u'.1.roots b).2 b j
/-- With false keys the batch ends with an event, or no cheater is a member of an audited attempt. -/
def BatchKeys : Prop := All fun _ X C C' Q key g t => t.keys ≠ 0 → ∀ b size u r u', Begins C key g t Q b size u →
  Runs C C' Q key g _ (prepare key.1.2 b size).run u r u' → ∀ x, r = .ok x → ∀ a ∈ X.attempts b, a ∉ x.map (·.attempt) → Disjoint (members a) C
/-- With false Commits the batch ends with an event, or no cheater is a member of an attempt that it gives. -/
def BatchCommit : Prop := All fun _ _ C C' Q key g t => t.commit ≠ 0 → ∀ b size u r u', Begins C key g t Q b size u →
  Runs C C' Q key g _ (prepare key.1.2 b size).run u r u' → ∀ x, r = .ok x → ∀ y ∈ x, Disjoint (members y.attempt) C

/-! ## A list -/
/-- The open elements of the cheaters and all chains are true, the memory holds the view, and no body has opened under false terms. -/
structure Straight (w : X.Walk) (u : Here C key t) : Prop where
  zero : Zero u.2
  opens : ∀ j ∈ w.view.list.signers ∩ C, w.opens j = below w.height (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j)
  chained : Chained ∅ C' g w u.2.2.1.desk
  recalls : Recalls C g w.view w.chals u.1.own
  seed : t.seed = 0 ∨ w.height = 0
/-- The bodies of one request open in order. The record stays straight, or the list ends with `P`, which reads the states before and after. -/
def Opening (Q : ℕ) (l : Listing p) (e : Name → Vec 5 Fq) (P : Except (Event p) (Ending p) → X.State → X.State → Prop) : Prop :=
  ∀ (toss : Toss) (D : List Fp) (m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags) (n : ℕ) (w : X.Walk) (u : Here C key t) r u', w.view.list = l →
  Firm.Set C key g _ u → Walking C C' key g _ toss D w u → Straight C C' key g t w u → w.height + n = done w.view →
  (∀ j ∈ l.signers \ C, Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j (m j)) →
  (∀ j ∈ l.signers ∩ C, ∃ m', m j = twisted t l.signers j m' ∧ Stepped C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j m') →
  (∀ i, Released w.view i → bodyView w.view i = w.view) → Runs' C C' Q key g _ (release' key.pub e m (List.range' w.height n) w).run u r u' → match r with
    | .ok (.inl w') => Straight C C' key g t w' u' ∧ u'.2.2.1.opened = u.2.2.1.opened
    | .ok (.inr x) => P (.ok x) u.2 u'.2
    | .error x => P (.error x) u.2 u'.2
/-- How a list ends beside true terms: no dispute ends it, and the test of the verifier was made on the points as they were sent. -/
def EndsTrue (H : Bytes → Out) (l : Listing p) (e : Name → Vec 5 Fq) (V : Vault p) : Ending p → Prop
  | .signed i _ σ => ∃ x y r, Picked H key V l i x y r ∧ σ = shifted C key t H V l e x y r
  | .event _ (some (i, _)) => ∃ x y r, Picked H key V l i x y r ∧ ¬ Valid H key.pub.pk l.msg (shifted C key t H V l e x y r)
  | .event _ none => False
  | _ => True
/-- Beside true terms the bodies open in order, and the list ends as `EndsTrue` says. -/
def OpensTrue : Prop := All fun _ _ C C' Q key g t => t.seed = 0 → ∀ l e, Opening C C' key g t Q l e fun r _ s => ∃ x, r = .ok x ∧ EndsTrue C key t g.hash l e s.2.2 x
/-- How a list ends beside a false term of `j`: all honest signers have answered a dispute, which ends with an event. With true sketches no pair opens. With false ones
a pair of `j` opens. -/
def EndsFalse (j : p.Party) (l : Listing p) (s s' : X.State) : Prop := (∀ i ∈ l.signers.erase j, s'.2.1.answered i l.coin ≠ none) ∧
  (t.sketch = 0 → s'.2.1.opened = s.2.1.opened) ∧ (t.sketch ≠ 0 → ∃ i ∈ l.signers.erase j, s(j, i) ∈ s'.2.1.opened)
/-- Beside a false term the first bodies that open end the list in a dispute. -/
def OpensFalse : Prop := All fun _ _ C C' Q key g t => t.seed ≠ 0 → ∀ j l e, C = {j} → j ∈ l.signers →
  Opening C C' key g t Q l e fun r s s' => (∃ x, r = .error x) ∧ EndsFalse t j l s s'
/-- The premises of one list, in which each position has a pick. -/
structure Listed (l : Listing p) (plan : List ℕ) (u : Here C key t) : Prop where
  set : Firm.Set C key g _ u
  zero : Zero u.2
  form : Formed X l
  free : ∀ j ∈ l.signers \ C, (∀ y ∈ .coin l.coin :: l.items, u.2.2.1.desk.book.mark j y = some .free) ∧
    (∀ x ∈ l.positions, u.2.2.1.desk.book.took j x.attempt = x.commit) ∧ u.2.2.1.answered j l.coin = none
  fixed : ∀ y ∈ .coin l.coin :: l.items, y ∈ u.1.fixed
  sum : plan.sum = l.positions.length
  chain : (0 :: plan ++ [0]).IsChain fun a b => 0 < a + b
  pick : ∀ x y, firstRank (chalAt g.hash key l x y) ≠ none
/-- Beside true terms a list ends as `EndsTrue` says. -/
def ListTrue : Prop := All fun _ _ C C' Q key g t => t.seed = 0 → ∀ l e plan u r u', Listed C key g t l plan u →
  Runs' C C' Q key g _ (serve' key.pub e l plan) u r u' → EndsTrue C key t g.hash l e u'.2.2.2 r
/-- Beside a false term toward the seeds a list ends with an event in a dispute. -/
def ListFalse : Prop := All fun _ _ C C' Q key g t => t.seed ≠ 0 → ∀ j l e plan u r u', C = {j} → j ∈ l.signers → Listed C key g t l plan u →
  Runs' C C' Q key g _ (serve' key.pub e l plan) u r u' → (∃ x, r = .event x none) ∧ EndsFalse t j l u.2 u'.2

end RobustTables.Witness.Names
