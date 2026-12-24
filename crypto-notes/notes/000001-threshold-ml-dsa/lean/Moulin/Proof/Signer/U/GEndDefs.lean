import Moulin.Proof.Signer.U.GPlan
import MoulinUnaided.Proof.Box.EndLeaves
open Moulin.Proof.Box
noncomputable section
namespace Moulin.Proof.FirmUp.End
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Box.KeepWave
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

abbrev Ent := (u : Use) × u.Value
def Loud : Ent → Prop
  | ⟨.commit .., _⟩ | ⟨.release .., _⟩ => True
  | _ => False
def Says : (x : Box.Call) → x.Reply → ℕ → Ent → Prop
  | .under κ' (.use u), some w, κ, E => κ' = κ ∧ E = ⟨u, w⟩ ∧ Loud E
  | _, _, _, _ => False
def Tells (S : α → ℕ → Ent → Prop) : Boxed α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Tells S (k b)
  | .ask x k => ∀ v, Tells S (k v) ∧ ∀ κ E, Says x v κ E → Yields (S · κ E) (k v)

def Named (m : Sim G) (κ no : ℕ) (i' : Fin 4) (P : MoulinUnaided.Box.Run G → Request G → Tn → Note → Prop) : Prop :=
  ∃ c u a i, m.s.led c = some (u, a) ∧ i ∈ a.took ∧ a.out2 = none ∧ u.of = κ ∧ no = blockNo a.run i ∧ i' = i.2 ∧
    P u a i (m.notes a.run i)
structure Inv (t : Trio G) : Prop where
  first : ∀ κ no i m aw sh w, (⟨.commit no i m aw sh, w⟩ : Ent) ∈ t.2.2 κ → Named t.1.1 κ no i fun u a _ n =>
    m = a.m ∧ n.W = aw + pack (enc' 14 w) ∧ sh = shown u.row a.A n.tie
  third : ∀ κ no i z, (⟨.release no i, z⟩ : Ent) ∈ t.2.2 κ → Named t.1.1 κ no i fun u a _ n =>
    ∃ e ∈ t.2.1, e.counted = true ∧ e.of = u.of ∧ e.row = u.row ∧ e.A = a.A ∧ e.mu = a.mu ∧
      e.wt = unpack n.W + shown u.row a.A n.tie
  late : ∀ c u a i, t.1.1.s.led c = some (u, a) → a.attempts.Late i → ∃ e ∈ t.2.1, e.c = c ∧ e.i = i ∧ e.of = u.of ∧
    e.row = u.row ∧ e.A = a.A ∧ e.mu = a.mu ∧ e.m = a.m ∧ e.wt = wTilde u.row a.A (t.1.1.notes a.run i).tie (a.W i)

structure Keeps (m m' : Sim G) (fresh : ℕ → Prop) : Prop where
  runs : ∀ (r : ℕ) u, m.s.runs[r]? = some u → m'.s.runs[r]? = some u
  led : ∀ c u a, m.s.led c = some (u, a) → ∃ a', m'.s.led c = some (u, a') ∧ a'.run = a.run ∧ a'.start = a.start ∧
    a'.A = a.A ∧ a'.mu = a.mu ∧ a'.m = a.m ∧ (a.out2 = none → a'.out2 = none) ∧
    (¬ fresh c → a'.W = a.W ∧ ∀ i, a'.attempts.Late i → a.attempts.Late i)
  notes : ∀ c u a i, m.s.led c = some (u, a) → (m'.notes a.run i).tie = (m.notes a.run i).tie ∧
    (a.out2 = none → i ∈ a.took → (m'.notes a.run i).W = (m.notes a.run i).W)
  new : ∀ c u a', m'.s.led c = some (u, a') → (∃ a, m.s.led c = some (u, a)) ∨ ∀ i, ¬ a'.attempts.Late i
def FirstOk (m : Sim G) (κ : ℕ) (E : Ent) : Prop := ∀ no i mm aw sh w, E = ⟨.commit no i mm aw sh, w⟩ →
  Named m κ no i fun u a _ n => mm = a.m ∧ n.W = aw + pack (enc' 14 w) ∧ sh = shown u.row a.A n.tie
def ThirdOk (m : Sim G) (l : Book) (κ : ℕ) (E : Ent) : Prop := ∀ no i z, E = ⟨.release no i, z⟩ →
  Named m κ no i fun u a _ n => ∃ e ∈ l, e.counted = true ∧ e.of = u.of ∧ e.row = u.row ∧ e.A = a.A ∧ e.mu = a.mu ∧
    e.wt = unpack n.W + shown u.row a.A n.tie
def LateOk (m : Sim G) (l : Book) (c : ℕ) (u : MoulinUnaided.Box.Run G) (a : Request G) (i : Tn) : Prop := ∃ e ∈ l, e.c = c ∧ e.i = i ∧
  e.of = u.of ∧ e.row = u.row ∧ e.A = a.A ∧ e.mu = a.mu ∧ e.m = a.m ∧ e.wt = wTilde u.row a.A (m.notes a.run i).tie (a.W i)
def Book.Later (l l' : Book) : Prop := ∀ e ∈ l, ∃ e' ∈ l', e' = e ∨ e' = { e with counted := true }
end Moulin.Proof.FirmUp.End
