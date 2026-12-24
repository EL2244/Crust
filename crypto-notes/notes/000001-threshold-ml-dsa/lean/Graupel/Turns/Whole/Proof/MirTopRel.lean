import Graupel.Turns.Whole.Proof.MirRel
open Common.Hop Graupel.Proof
/-! Graupel with tokens: both games at one family of tables, and the relation between their states. -/
noncomputable section
namespace Graupel.Turns.Whole.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call beside avg_under host_on)
open Graupel.Proof.Sign (Yields)
open Graupel.Proof.Hops.Core (muOf)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α : Type}
/-- A party outside the committee starts nothing. -/
def Outside (N : ℕ) (i : Party) (s : State E) : Prop :=
  N ≤ i.val ∧ s.secrets.id = i ∧ s.secrets.N = N ∧ (∀ r, s.run r = .idle) ∧ ∀ rid, s.batch rid = none
theorem Outside.refuses {i : Party} {s : State E} (h : Outside Z.N i s) (z g r x) : step Z s r x = pure (.refused, s) ∧
    thin (Z := Z) (C := C) F (s.bare z) g r x = pure (.refused, s.bare z, g) := by
  obtain ⟨a, b, d, e, f⟩ := h
  have e' : (s.bare z).run r = .idle := by show (s.run r).bare = _; rw [e]; rfl
  have f' (rid) : (s.bare z).batch rid = none := by show (s.batch rid).map _ = _; rw [f]; rfl
  have no (t : Task) : ¬ (s.secrets.id ∈ t.signers ∧ s.secrets.T ≤ #t.signers ∧ (Z.approvers ∨ Z.T ≤ #t.signers) ∧
      ∀ j ∈ t.signers, j.val < s.secrets.N) := fun u => by have := u.2.2.2 _ u.1; rw [b, d] at this; omega
  have no' (S D) : ¬ Z.Approves s.secrets.id S D := fun u => by have := u.2.1.2 _ u.2.2.1; rw [b] at this; omega
  cases x <;> simp only [step, thin, e, e', f, f', and_self]
  exacts [⟨if_neg (no _), if_neg (no _)⟩, ⟨if_neg (no' _ _), if_neg (no' _ _)⟩]
namespace Ground
variable (G : Ground F Z C)
/-- The table of the ideal game. -/
def cells : (c : Cell) → c.Ans | .inl z => G.ora z | .inr c => G.cell c
def leftGame := (ideal F Z C true).fix G.cells
def rightGame := G.low.beneath.under (toWide F Z C) G.side
/-- What the first step fixes: the shares below, no list of weights, and short rows. -/
structure Dealt : Prop where
  (sound : G.Sound) (lists : G.store.1.lists = 0) (short : (rosters E Z C).Short G.keys G.low.T)
/-- The entry e of the list of signing runs below stands for a step R1 in the log. -/
def Logged (events : List (Event (scheme F Z))) (l : Seen E) (e : Party × Wide.Tokens.Content (setup E Z C)) : Prop :=
  let rid := e.2.rid (links F Z C); let view := (links F Z C).hash (e.2.requestIn (links F Z C))
  ∃ t cmd msg run o k, Event.step (S := scheme F Z) e.1 run (.inl cmd) (Output.openers view t.signers o k) [] ∈ events ∧
    asked cmd = some (e.2.signers, msg, rid, e.2.tries) ∧ e.2.mu = G.mu msg ∧ G.Batched l t rid e.2.toFixed ∧
    (e.1 ∈ e.2.signers → cmd = .sign ⟨holding Z.toSizes G.table.pk, e.2.signers, msg, .opening rid e.2.tries⟩) ∧
    Z.Takes e.2.signers ∧ (Z.approvers ∨ e.2.signers ⊆ t.signers)
/-- The ideal game is in the state c with the list l, the layer in the state H, and the game below in the state w. -/
structure Rel (c : Config (scheme F Z)) (l : Seen E) (H : Holding F Z) (w : Under E Z C) : Prop where
  log : H.log = c.log
  pub : c.log.pub = G.table
  corrupt : ∀ i : Party, c.log.Corrupt i ↔ i ∈ C
  quiet : ∀ i r x o n, Event.step i r x o n ∈ c.log.events → n = []
  count : (attempts F Z c.log).ncard ≤ 2 ^ 60
  next : w.mem.next ≤ blocks F Z c.log
  global : G.Global l w
  members : ∀ i : Party, i ∉ C → H.state i = State.bare (c.state i) G.offset ∧
    (G.Member l w i (c.state i) (H.numbers i) ∨ Outside Z.N i (c.state i))
  logged : ∀ e ∈ w.mem.log, G.Logged c.log.events l e

/-! ## The hosts at the tables -/
variable {G}
theorem left_listing (p : Secrets) :
    (fun x t => fixed G.cells (listing F C (fun z => call (Sum.inl z)) freshly p x t)) = G.left p := by
  have keys (j y) : fixed G.cells (keyed F C freshly p j y) = G.key p j y := by
    unfold keyed key
    split_ifs
    · rfl
    · rcases y with (_ | _ | _) | (_ | _ | _)
      exacts [rfl, rfl, PMF.bind_pure _, PMF.bind_pure _, rfl, rfl]
  funext x t
  rcases x with (z | x | ⟨j, x⟩) | (q | x | ⟨j, x⟩ | ⟨j, x⟩)
  case inl.prf => exact (fixed_map ..).trans (congrArg (PMF.map _) (keys ..))
  case inr.prf => exact (fixed_map ..).trans (congrArg (PMF.map _) (keys ..))
  case inr.approval =>
    show fixed _ (_ <$> ite _ _ _) = PMF.pure (F.approve (ite _ _ _) x, t)
    split_ifs <;> rfl
  all_goals rfl
theorem ops_ora (z) (Φ) (o : G.low.ops.σ) : avg (G.low.ops.host (.ora z) o) Φ = Φ (G.below z, o) := by
  obtain ⟨⟨⟨κ, st, inputs⟩, lots, drawn⟩, read⟩ := o
  refine (avg_under ..).trans ((val_map ..).trans ((val_serve ..).trans ((val_map ..).trans ((val_map ..).trans ?_))))
  exact (Low.val_seal (G := G.low) (.ora z) _).trans (avg_pure ..)
theorem below_ora (z) (Φ) (s : G.low.beneath.σ) : avg (G.low.beneath.host (.ora z) s) Φ = Φ (G.below z, s) := by
  obtain ⟨⟨T', mem⟩, o⟩ := s
  exact (avg_under ..).trans ((val_map ..).trans ((val_map ..).trans ((val_call G.low.above (Sum.inl (.ora z)) ..).trans
    (ops_ora ..))))
/-- The layer's oracle calls read the tables, over any host that answers oracle calls by the tables. -/
theorem relay_on {σ : Type} {M : (y : Below (E := E) Z C) → σ → PMF (y.Reply × σ)} {s : σ}
    (h : ∀ z Φ, avg (M (.ora z) s) Φ = Φ (G.below z, s)) (z : Oracle) (Y) :
    Hop.val (Up.beside G.side M) Y (relay Z C z) s = Y (G.ora z) s := by
  have top (z Y) : Hop.val (Up.beside G.side M) Y (call (Sum.inl (Wide.Tokens.Call.ora z))) s = Y (G.below z) s :=
    (val_call (Up.beside G.side M) (Sum.inl (Wide.Tokens.Call.ora z)) ..).trans (h ..)
  have own (z Y) : Hop.val (Up.beside G.side M) Y (call (Sum.inr z)) s = Y (G.side z) s :=
    (val_call (Up.beside G.side M) (Sum.inr z) ..).trans (avg_pure ..)
  rcases z with z | q
  swap; · exact own ..
  cases z
  case coinCommit tid i o => exact (val_map ..).trans (top (.inr (.coin tid i, o)) _)
  case wCommit rid a i o => exact (val_map ..).trans (top (.inr (.w rid a i, o)) _)
  case gate => exact own ..
  case zMask => exact own ..
  all_goals exact top ..
theorem val_relay (z : Oracle) (Y) (s) : Hop.val (Up.beside G.side G.low.beneath.host) Y (relay Z C z) s = Y (G.ora z) s :=
  relay_on (below_ora · · s) z Y
theorem val_routed (p : Secrets) (x) (Y) (s) : Hop.val (Up.beside G.side G.low.beneath.host) Y
    (routed F C (relay Z C) (fun c => call (Sum.inr (Sum.inr c))) (approving F fun c => call (Sum.inr (Sum.inr c)))
      { p with share := 0 } x) s = Y (G.ans p x) s := by
  have own (z Y) : Hop.val (Up.beside G.side G.low.beneath.host) Y (call (Sum.inr z)) s = Y (G.side z) s :=
    (val_call (Up.beside G.side G.low.beneath.host) (Sum.inr z) ..).trans (avg_pure ..)
  have keys (j y Y) : Hop.val (Up.beside G.side G.low.beneath.host) Y
      (keyed F C (fun c => call (Sum.inr (Sum.inr c))) { p with share := 0 } j y) s = Y (G.kept p j y) s := by
    unfold keyed kept
    split_ifs
    exacts [val_pure .., own ..]
  rcases x with (z | x | ⟨j, x⟩) | (q | x | ⟨j, x⟩ | ⟨j, x⟩)
  · exact val_relay (.inl z) ..
  · exact val_pure ..
  · exact keys ..
  · exact val_relay (.inr q) ..
  · exact val_pure ..
  · exact keys ..
  · show Hop.val _ _ (ite _ _ _) _ = Y (F.approve (ite _ _ _) x) s
    split_ifs
    exacts [val_pure .., (val_map ..).trans (own (.inr ((min p.id j, max p.id j), .inr (.approvalKey x.toDirection))) _)]
theorem val_thin {p : Secrets}
    {r : (y : (Call E ⊕ Extra) ⊕ Below (E := E) Z C) → Lower (E := E) Z C (Two (Two Call.Ans Extra.Ans) Wide.Tokens.Call.Reply y)}
    (h : ∀ y Y s, Hop.val (Up.beside G.side G.low.beneath.host) Y (r y) s = avg (G.mixed p y s) fun u => Y u.1 u.2)
    (b : Mixed (E := E) Z C α) (Y) : ∀ s, Hop.val (Up.beside G.side G.low.beneath.host) Y (b.via r) s = Hop.val (G.mixed p) Y b s := by
  induction b with
  | ret a => exact fun s => (val_pure ..).trans (val_pure _ Y a s).symm
  | draw q k ih => exact fun s => (val_draw ..).trans ((congrArg _ (funext fun b => ih b s)).trans (val_draw ..).symm)
  | ask y k ih =>
    exact fun s => (val_bind ..).trans ((h ..).trans ((congrArg _ (funext fun u => ih _ _)).trans (val_ask ..).symm))
end Ground
end Graupel.Turns.Whole.Mirror
