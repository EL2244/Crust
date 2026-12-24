import Sylvanite.Proof.Impl.Tokens.Machine
import Sylvanite.Spec.Tokens.Client
import Sylvanite.Proof.Math.Tokens.Trace
/-! Every run of the code is a run of the model. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Cl
open Sylvanite.Tok Sylvanite.Tok.Client

abbrev MObj := Client.Obj L Bytes Bytes Bytes
abbrev MAct := Action Bytes Bytes Bytes
abbrev MEv := Event Bytes Bytes Bytes

/-- The model reads the event as a wallet after `readW`, as nonces after `random`. -/
def evOf (a : MAct) (ev : machine.Event) : MEv :=
  match a with
  | .readW => (eventV ev).wallet
  | .random _ => (eventV ev).nonces
  | _ => (eventV ev).plain

def PairRel (x : machine.Action × machine.Event) (y : MAct × MEv) : Prop := actionV x.1 = y.1.bytes ∧ y.2 = evOf y.1 x.2
def HistRel (x : machine.Action × Option machine.Event) (y : MAct × Option MEv) : Prop :=
  actionV x.1 = y.1.bytes ∧ y.2 = x.2.map (evOf y.1)

structure Rel (c : accept.Config) (o : Runs.Run) (o' : MObj) : Prop where
  ok : ConfigOk (cfgV c)
  reach : o'.Reach (cfgV c)
  mem : memV o.mem = o'.mem
  pos : atV o.pos = o'.pos
  act : actionV o.act = o'.act.bytes
  inv : o'.pos.Inv (cfgV c)
  op : o'.op = o.op.val
  now : o'.now = o.now.val
  field : o'.field = bytesV o.field.val
  origin : o'.origin = bytesV o.origin.val
  cur : List.Forall₂ PairRel o.cur o'.cur
  hist : List.Forall₂ HistRel o.hist o'.hist

def moveOf (a : MAct) : Runs.Move → Move Bytes Bytes Bytes
  | .begin op field origin now => .begin op.val (bytesV field.val) (bytesV origin.val) now.val
  | .got ev => .got (evOf a ev)

theorem val_ok {α} {x : Result α} {P : α → Prop} (h : x ⦃ r => P r ⦄) : ∃ a, val x = some a ∧ P a := by
  obtain ⟨a, rfl, ha⟩ := WP.spec_imp_exists h
  exact ⟨a, rfl, ha⟩

theorem step_evOf {c : Config L} {o : MObj} (h : o.Reach c) (ev) :
    step c o.mem o.pos ((eventV ev).typed o.pos) = step c o.mem o.pos (evOf o.act ev) := by
  have g := h.good.2
  dsimp only at g
  generalize o.pos = pos at g ⊢
  generalize o.act = act at g ⊢
  cases pos
  case idle => rfl
  case takeSwap => obtain ⟨-, -, -, _, _, _, -, -, rfl⟩ := g; rfl
  case keyOld => rcases g with ⟨-, -, -, rfl | ⟨rfl, -⟩⟩ <;> rfl
  case beginSwap => obtain ⟨-, -, -, _, _, -, -, rfl⟩ := g; rfl
  case dueSwap | keySwap | post | addSwap | refundSwap | forgetSwap => obtain ⟨⟨_, _, rfl⟩, -⟩ := g; rfl
  case finalize => obtain ⟨⟨_, rfl⟩, -⟩ := g; rfl
  all_goals obtain ⟨rfl, -⟩ := g; rfl

theorem act_shape {c : Config L} {o : MObj} (h : o.Reach c) : o.act ≠ .read 2 ∧ ∀ a b, o.act ≠ .swap 2 a b := by
  have g := h.good.2
  dsimp only at g
  generalize o.pos = pos at g
  generalize o.act = act at g ⊢
  cases pos
  case idle => cases act <;> first | (simp; done) | cases g.1
  case takeSwap => obtain ⟨-, -, -, _, _, _, -, -, rfl⟩ := g; simp
  case keyOld => rcases g with ⟨-, -, -, rfl | ⟨rfl, -⟩⟩ <;> simp
  case beginSwap => obtain ⟨-, -, -, _, _, -, -, rfl⟩ := g; simp
  case dueSwap | keySwap | post | addSwap | refundSwap | forgetSwap => obtain ⟨⟨_, _, rfl⟩, -⟩ := g; simp
  case finalize => obtain ⟨⟨_, rfl⟩, -⟩ := g; simp
  all_goals obtain ⟨rfl, -⟩ := g; simp

theorem Rel.move {c o o'} (h : Rel c o o') (mv) : ∃ n, o.move c mv = some n ∧ Rel c n (o'.move (cfgV c) (moveOf o'.act mv)) := by
  cases mv with
  | begin op field origin now =>
    obtain ⟨x, e, h1, h2, h3, h4⟩ := val_ok (start_spec c h.ok o.mem op field origin now)
    rw [h.mem] at h1 h2 h3 h4
    exact ⟨_, by simp only [Runs.Run.move, e]; rfl, h.ok, h.reach.move _, h1, h2, h3, h4, rfl, rfl, rfl, rfl, .nil,
      .cons ⟨h.act, rfl⟩ h.hist⟩
  | got ev =>
    obtain ⟨x, e, h1, h2, h3, h4⟩ := val_ok (step_spec c h.ok o.mem o.pos ev (h.pos ▸ h.inv))
    rw [h.mem, h.pos, step_evOf h.reach] at h1 h2 h3 h4
    refine ⟨_, (congrArg (Option.map _) e :), ?_⟩
    exact ⟨h.ok, h.reach.move _, h1, h2, h3, h4, h.op, h.now, h.field, h.origin,
      .cons ⟨h.act, rfl⟩ h.cur, .cons ⟨h.act, rfl⟩ h.hist⟩

theorem rel_init {c m} (hc : accept.config_ok c = .ok true) (hm : machine.memory = .ok m) : Rel c { mem := m } {} := by
  have a := config_ok_spec c
  have b := memory_spec
  rw [hc] at a; rw [hm] at b
  simp only [WP.spec_ok] at a b
  exact ⟨a trivial, .init, b, rfl, rfl, trivial, rfl, rfl, rfl, rfl, .nil, .nil⟩

theorem reach_rel {c o} (h : Runs.Reach c o) : ∃ o', Rel c o o' := by
  induction h with
  | init hc hm => exact ⟨_, rel_init hc hm⟩
  | move mv _ e ih =>
    obtain ⟨o', r⟩ := ih
    obtain ⟨n, e', r'⟩ := r.move mv
    exact ⟨_, Option.some.inj (e'.symm.trans e) ▸ r'⟩

theorem noPanic : Runs.NoPanic := fun _ _ mv h => by
  obtain ⟨o', r⟩ := reach_rel h
  obtain ⟨n, e, -⟩ := r.move mv
  rw [e]; rfl

end Sylvanite.Impl.Tok.Cl
