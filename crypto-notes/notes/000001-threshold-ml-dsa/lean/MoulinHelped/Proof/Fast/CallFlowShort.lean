import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.Blame.Plan
import MoulinHelped.Proof.FlowStBasic
import MoulinHelped.Proof.Simulation.ShapeDigest
open Common MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof
namespace Fast.CallFlow
variable {G : Setup} {β : Type}

variable (t : Task G) (g : Oracles) in
def AlongStep : PostCommit G β → (Party G → PostCommit G Unit) → Prop
  | .ask x k, q => AlongStep (k (x.at g)) q
  | .send s k, q => ∃ k' : Party G → Broadcast G → (Party G → Vals) → PostCommit G Unit,
      (∀ j ∈ t.signers \ G.corrupt, ∃ f, (q j).run g = .send f (k' j) ∧ f.step = s.step ∧ ∀ r a, k' j { r with aux := a } 0 = k' j r 0) ∧ ∀ r, AlongStep (k r 0) fun j => k' j r 0
  | _, q => ∀ j ∈ t.signers \ G.corrupt, ∀ f k, (q j).run g ≠ .send f k

def ShortAlong : Prop := ∀ (G : Setup) (t : Task G) (g : Oracles) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (msg : Bytes),
  AlongStep t g (fastSigning t i p ts msg) fun j => fastSigning t j p ts msg

variable (g : Oracles) in
inductive Alike : PostCommit G β → PostCommit G Unit → Prop
  | hask {x k q} : Alike (k (x.at g)) q → Alike (.ask x k) q
  | kask {p x k} : Alike p (k (x.at g)) → Alike p (.ask x k)
  | fly {s s' k k'} : s'.step = s.step ∧ (∀ r a, k' { r with aux := a } 0 = k' r 0) → (∀ r, Alike (k r 0) (k' r 0)) → Alike (.send s k) (.send s' k')
  | stop {p q} : (∀ x k, p ≠ .ask x k) → (∀ s k, p ≠ .send s k) → (∀ s k, q.run g ≠ .send s k) → Alike p q

variable {g : Oracles}

theorem Alike.run_fly {s k} {q : PostCommit G Unit} (h : Alike g (.send s k : PostCommit G β) q) :
    ∃ s' k', q.run g = .send s' k' ∧ (s'.step = s.step ∧ ∀ r a, k' { r with aux := a } 0 = k' r 0) ∧ ∀ r, Alike g (k r 0) (k' r 0) := by
  generalize e : (PartySteps.send s k : PostCommit G β) = p at h
  induction h with
  | hask _ _ => cases e
  | kask _ ih => exact ih e
  | fly hs hk => cases e; exact ⟨_, _, rfl, hs, hk⟩
  | stop _ h2 _ => exact absurd e.symm (h2 s k)

theorem Alike.run_stop {p : PostCommit G β} {q : PostCommit G Unit} (h : Alike g p q) (h1 : ∀ x k, p ≠ .ask x k) (h2 : ∀ s k, p ≠ .send s k) :
    ∀ s k, q.run g ≠ .send s k := by
  induction h with
  | hask _ _ => exact absurd rfl (h1 _ _)
  | kask _ ih => exact ih h1 h2
  | fly _ _ => exact absurd rfl (h2 _ _)
  | stop _ _ h3 => exact h3

variable (t) in
theorem along_of_alike (p : PostCommit G β) : ∀ q : Party G → PostCommit G Unit, (∀ j ∈ t.signers \ G.corrupt, Alike g p (q j)) → AlongStep t g p q := by
  induction p with
  | ask x k ih =>
    intro q h
    refine ih _ q fun j hj => ?_
    have := h j hj
    generalize e : (PartySteps.ask x k : PostCommit G β) = p at this
    generalize q j = Q at this ⊢
    induction this with
    | hask u _ => cases e; exact u
    | kask u ih' => exact .kask (ih' e)
    | fly _ _ => cases e
    | stop h1 _ _ => exact absurd e.symm (h1 x k)
  | send s k ih =>
    intro q h
    have u (j) (hj : j ∈ t.signers \ G.corrupt) := (h j hj).run_fly
    have : Nonempty (Outgoing G OutputShares) := ⟨{}⟩
    have : Nonempty (Broadcast G → (Party G → Vals) → PostCommit G Unit) := ⟨fun _ _ => .fail⟩
    choose! s' k' h1 h2 h3 using u
    exact ⟨k', fun j hj => ⟨s' j, h1 j hj, h2 j hj⟩, fun r => ih r 0 _ fun j hj => h3 j hj r⟩
  | done b =>
    intro q h j hj
    exact (h j hj).run_stop nofun nofun
  | fail =>
    intro q h j hj
    exact (h j hj).run_stop nofun nofun

theorem done_bind' {α γ : Type} (a : α) (f : α → PostCommit G γ) : (PartySteps.done a : PostCommit G α).bind f = f a := rfl
theorem short_alike (t : Task G) (i j : Party G) (p : ReadyBatch) (ts : List ℕ) (msg : Bytes) :
    Alike g (fastSigning t i p ts msg) (fastSigning t j p ts msg) := by
  refine .hask (.kask ?_)
  refine .fly ⟨rfl, fun _ _ => rfl⟩ fun r => ?_
  refine .hask (.kask ?_)
  simp only [done_bind', st_require_bind]
  split_ifs
  · refine .fly ⟨rfl, fun _ _ => rfl⟩ fun r => ?_
    refine .fly ⟨rfl, fun _ _ => rfl⟩ fun r => ?_
    refine .fly ⟨rfl, fun _ _ => rfl⟩ fun r => ?_
    exact .stop nofun nofun fun _ _ h => by cases h
  · exact .stop nofun nofun fun _ _ h => by cases h

theorem shortAlong : ShortAlong := fun _ t _ i p ts msg => along_of_alike t _ _ fun j _ => short_alike t i j p ts msg

end Fast.CallFlow
end MoulinHelped
