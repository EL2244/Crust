import Graupel.Proof.Resharing.SigTables
import Graupel.Proof.TwoWholeWideWaitSafe
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the relation between the ideal game and the game below -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common Common.Threshold
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (beside avg_under host_on val_call)
open Graupel.Proof.Whole (code number under)
open Graupel.Reshare.Out (hashed drawn Hid)
open Graupel.Reshare.Runs
open Graupel.Mirror (Outside Under)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)} {α β : Type}

/-! ## States with no secret -/
def _root_.Graupel.Reshare.Stage.bare : Stage L → Stage L
  | .added o d _ b => .added o d 0 b | .weighed o d v _ w => .weighed o d v 0 w | .listed o d v _ l => .listed o d v 0 l
  | x => x
def _root_.Graupel.Reshare.Stage.veil (lives : List Digest) (x : Stage L) : Stage L := if x.Live lives then x.bare else x
/-- The state with no secret of a live run or share. -/
def _root_.Graupel.Reshare.Core.veil (f : Flags L) (c : Core E L) : Core E L :=
  { c with held := c.held.map fun st => if f.Holds c.seat then st.bare else st, runs := fun r => (c.runs r).veil f.lives }

/-! ## The hosts of a machine's code -/
variable (E C) in
/-- The records and processes below, and the streams that were read. -/
structure Deep where (store : Wide.Store (setup E C)) (reads : List (Unit × Keyed' × Offsets.Cell 128))
abbrev Lasting (L : Line) (kem : Kem) := (Seat L → kem.EK) × (Seat L → Ring kem)
/-- The lasting keys, and the flags at the start of a step. -/
abbrev Setting (L : Line) (kem : Kem) := Lasting L kem × Flags L
namespace Tables
variable (g : Tables F C) (κ : Up.Keys engine) (k : Setting L kem) (s : Seat L)
def leftKey (x : KeyCall L kem.CT) (v : Vault L kem.CT) : PMF (x.Ans × Vault L kem.CT) :=
  fixed (V := Spot.Ans) (fun c => g.cells κ (.inr c)) (vault F C 6 true (means k.1 (steered k.2 s call)) (s, x) v)
def rightKey (x : KeyCall L kem.CT) (v : Vault L kem.CT) : PMF (x.Ans × Vault L kem.CT) :=
  fixed (V := Spot.Ans) (fun c => g.side (.inr c)) (vault F C 6 true
    (means k.1 fun n o x => if (x matches .base _) ∧ k.2.Holds s then call (.inr o, x) else steered k.2 s call n o x) (s, x) v)
/-- The host of the code of machine s in the ideal game. -/
def leftAsk : (x : Ask E L kem.CT) → Trace E L × Vault L kem.CT → PMF (x.Ans × Trace E L × Vault L kem.CT)
  | .oracle z, u => .pure (g.cells κ (.inl z), u)
  | .hash x, u => .pure (F.hash x, hashed u.1 x, u.2)
  | .key x, u => (g.leftKey κ k s x u.2).map fun y => (y.1, Out.drawn u.1 x y.1, y.2)
/-- The host of its public work above the layer. -/
def rightAsk : (y : Ask E L kem.CT ⊕ Below E C) → Vault L kem.CT × (g.bare κ).low.beneath.σ →
    PMF (Two Ask.Ans Wide.Call.Reply y × Vault L kem.CT × (g.bare κ).low.beneath.σ)
  | .inl (.oracle z), u => .pure (g.cells κ (.inl z), u)
  | .inl (.hash x), u => .pure (F.hash x, u)
  | .inl (.key x), u => (g.rightKey k s x u.1).map fun y => (y.1, y.2, u.2)
  | .inr y, u => ((g.bare κ).low.beneath.host y u.2).map fun z => (z.1, u.1, z.2)
abbrev at' (d : Deep E C) (site : Digest → ℕ × Digest × ℕ) : Base' F C := g.base κ d.store d.reads site
def up (d : Deep E C) (w : Under E (L.t 0) (L.n 0) (bad C 0)) : (g.bare κ).low.beneath.σ := (g.at' κ d 0).low.up w
/-- The code a in the ideal game and the code b above the layer end in values and states that meet P, unless the game
is lost. The memory of signing stays w. -/
def Sim (a : Steps E L kem.CT α) (b : Mixed (E := E) L kem C β) (l : Trace E L) (v : Vault L kem.CT) (d : Deep E C)
    (w : Under E (L.t 0) (L.n 0) (bad C 0)) (P : α → Trace E L → Vault L kem.CT → β → Deep E C → Prop) : Prop :=
  ∀ (X : α → Trace E L × Vault L kem.CT → ℝ≥0∞) (Y : β → Vault L kem.CT × (g.bare κ).low.beneath.σ → ℝ≥0∞),
    (∀ x l' v', ¬ Both F l' → X x (l', v') = 0) → (∀ x l' v' y d', P x l' v' y d' → X x (l', v') ≤ Y y (v', g.up κ d' w)) →
    Hop.val (g.leftAsk κ k s) X a (l, v) ≤ Hop.val (g.rightAsk κ k s) Y b (v, g.up κ d w)

/-! ## Runs of resharing and processes below -/
variable (table : Table) (f : Flags L) (P : Past L) (core : Seat L → Core E L) (l : Trace E L) (v : Vault L kem.CT) (u : Ghost L)
  (d : Deep E C) (r : ℕ)
variable (F) in
/-- The name below of the run r of s on the request q. -/
def boxName (q : Request L) : Offsets.Rid 128 := ⟨q.below F table, u.named s r ∘ oldNo, u.named s r ∘ newNo⟩
/-- The weights of the run rid with the bytes b. -/
def weights (rid : Digest) (b : ByParty Digest) : Weights := fun l k => (g.side (.inl (.inr (rid, b))) l k).val - 128
/-- The process of the run r of s. -/
def Process : Stage L → Prop
  | .idle => True
  | .greeted o .. | .joined o _ => (o.me.val < 128 → f.Holds s) → d.store.2.proc (u.process s r) = if o.me.val < 128 then
      .old (o.q.below F table) o.me.party ((core s).held.elim 0 (·.secrets.share)) else .new (o.q.below F table) o.me.party
  | .added o rid p _ => rid ∈ f.lives → d.store.2.proc (u.process s r) = .added (boxName F s table u r o.q) o.me.party p
  | .weighed o rid view p ws => rid ∈ f.lives → d.store.2.proc (u.process s r) =
      .added (boxName F s table u r o.q) o.me.party p ∧ ∃ b, Listed F l (.view rid b) view ∧ ws = g.weights rid b
  | .listed o rid _ x _ => rid ∈ f.lives → d.store.2.proc (u.process s r) = .listed (boxName F s table u r o.q) o.me.party x
/-- The process may still list. -/
def Waiting {M N : Type} : Offsets.Proc M N 128 → Prop | .new .. | .added .. => True | _ => False
/-- n bounds the number of processes. -/
structure Handed (n : ℕ) : Prop where
  next : d.store.2.next ≤ n
  drew : ∀ s r x, P.nonce s r = some x → u.drew.lookup x = some (u.process s r)
  drawn : ∀ x p, u.drew.lookup x = some p → .inr x ∈ l.runs ∧ p < d.store.2.next ∧ ∀ x', u.drew.lookup x' = some p → x' = x
  named : ∀ s r o rid, P.joined s r = some (o, rid) → ∀ y, Ran F l o.q rid y → u.named s r = fun k => u.code (y k)
  process : ∀ s r, g.Process s table f core l u d r ((core s).runs r)
  echo : ∀ ρ W, d.store.2.echo ρ = some W → ∃ s r o rid view b, P.joined s r = some (o, rid) ∧ P.view s r = some view ∧
    Listed F l (.view rid b) view ∧ ρ = boxName F s table u r o.q ∧ W = (rosters E C).weights (g.at' κ d 0).low.T (g.weights rid b)
  lists : d.store.1.lists + #{p ∈ range d.store.2.next | Waiting (d.store.2.proc p)} ≤ d.store.2.next
  reads : ∀ e ∈ d.reads, ∃ s r o rid near j i, P.joined s r = some (o, rid) ∧
    e = ((), Whole.under ⟨keyNumber rid, near, boxName F s table u r o.q, j, i⟩, ⟨keyNumber rid, near, boxName F s table u r o.q, j, i⟩)
  disk : ∀ s ∉ C, (core s).held = none → ∀ name, d.store.2.disk s.1 name s.2 = none
variable (site : Digest → ℕ × Digest × ℕ) (w : Under E (L.t 0) (L.n 0) (bad C 0))
/-- The machine s as a member of the sharing that it holds. -/
abbrev holder (st : State E) : Ground' F C := g.member κ d.store d.reads site st.secrets.handle s (v.ring s)
/-- All that ties the states of both games, apart from their logs. -/
structure Ties (Begun : Seat L → ℕ → Prop) (n : ℕ) : Prop where
  book : Book F C P core l v (g.at' κ d site).table Begun
  global : (g.at' κ d site).Global l.base w
  short : (rosters E C).Short κ (g.at' κ d site).low.T
  members : ∀ s ∉ C, ∀ st ∈ (core s).held, f.Holds s →
    site st.secrets.handle = (s.1.val, (v.ring s).rid, code (first F (g.at' κ d site).table) st.secrets.handle) ∧
    ((g.holder κ s v d site st).Sound s.2 ∧ (g.holder κ s v d site st).Member l.base w s.2 st (u.numbers s) ∨
      s.1 = 0 ∧ Outside (L.n 0) s.2 st)
  handed : g.Handed κ (g.at' κ d site).table f P core l u d n
  alive : Alive F C f P core l v
end Tables
/-- One more request, if x is one. -/
def asks {EK : Type} : Command (types L EK) ⊕ Input ⊕ Msg kem.CT → ℕ | .inl (.reshare ..) => 1 | _ => 0
/-- A step that does not sign keeps the ties, if no request that all honest old signers took up names a committee that
is not tolerated. The places of sharings that a listed task names stay, and a share is stored only in a run that began
on a request to reshare. -/
def Hands : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (C : Finset (Seat L)) (g : Tables F C) κ
  (k : Setting L kem) (s : Seat L) (r : ℕ) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) P core l v u d site w
  (Begun Begun' : Seat L → ℕ → Prop) (n n' : ℕ), Fits C → g.Ties κ k.2 P core l v u d site w Begun n → s ∉ C →
  (∀ q y, q.Admits → Tolerated C q.old → k.2.Present C q y → Tolerated C q.new) →
  (∀ y, action (core s) x ≠ some (.sign y)) → (∀ s r, Begun s r → Begun' s r) →
  (∀ h new aux, x = .inl (.reshare h new aux) → ¬ Begun s r ∧ Begun' s r) → n + asks x ≤ n' → n' ≤ 2 ^ 32 →
  g.Sim κ k s ((core s).step r x) (steer F C k.2 ((core s).veil k.2) (v.ring s) u r x) l v d w fun y l' v' y' d' =>
    let f' := k.2.after C (core s) r x y
    y'.1 = y.1 ∧ y'.2.1 = y.2.veil f' ∧ y.1.isRight ∧ (∀ t, y.1 = .inr (.stored t) → Begun s r) ∧ l.base ⊆ l'.base ∧
    d'.store.1.e = d.store.1.e ∧ (∀ s' ≠ s, (core s').veil f' = (core s').veil k.2) ∧ ∃ P' site',
      g.Ties κ f' P' (update core s y.2) l' v' y'.2.2 d' site' w Begun' n' ∧ After P core v P' (update core s y.2) v' ∧
      Runs.Near s r P P' ∧ Steady k.2 P core f' ∧ ∀ h t, .task h t ∈ l.base → site' h = site h
end Graupel.Reshare.Mirror
