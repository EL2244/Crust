import Moulin.Proof.Majority.Game
import MoulinUnaided.Proof.Majority.Claim
noncomputable section
namespace Moulin.Engine.Maj.End
open Classical Finset
variable {G : Setup} {α β : Type}

def Shut : Flow G β → Prop
  | .fly s k => s.echo ≠ some .four ∧ ∀ r, Shut (k r)
  | _ => True
theorem Shut.bind {p : Flow G α} {f : α → Flow G β} (hp : Shut p) (hf : ∀ a, Shut (f a)) : Shut (p.bind f) := by
  induction p with
  | done a => exact hf a
  | fail => trivial
  | fly s k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem shut_shows (P : Plan G) (t : Task G) (j : Party G) (f : Rounds G (Option β)) (ho : Opens f 0) (h seen) :
    Shut (P.shows t j f h seen) := by
  induction f generalizing h seen with
  | done b => trivial
  | step toss say v k ih =>
    obtain ⟨h1, -, h3⟩ := ho
    have : toss = false := by simpa using h1
    subst this
    refine ⟨by simp, fun r => ?_⟩
    dsimp only
    split
    · exact ih _ (h3 _) _ _
    · trivial
theorem shut_listing (P : Plan G) (t : Task G) (j : Party G) (v : ℕ) (e : Option Echo) (he : e ≠ some .four) :
    Shut (P.listing t j v e) := by
  refine ⟨he, fun r => ?_⟩
  dsimp only
  cases listedValue t r.body.coin <;> trivial
theorem shut_summing (f : Own G → Sums) : Shut (summing f) := ⟨by simp, fun _ => trivial⟩
theorem shut_check (P : Plan G) (t : Task G) (j : Party G) (l) : Shut (P.check t j l) := by
  refine (shut_listing P t j 0 none (by simp)).bind fun _ => (shut_summing _).bind fun _ =>
    (shut_listing P t j 1 _ (by split <;> simp)).bind fun _ => (shut_summing _).bind fun _ =>
    (shut_listing P t j 2 none (by simp)).bind fun _ => Shut.bind ?_ fun _ => trivial
  unfold require
  split <;> trivial
def Starts (p : Flow G β) (rest : Got G → Flow G β) : Prop := ∃ s₀ s₁ s₂ : Sent G,
  p = .fly s₀ (fun _ => .fly s₁ fun _ => .fly s₂ rest) ∧ s₀.echo = none ∧ s₁.echo = none ∧ s₂.echo = some .one
theorem starts_steps (ρ : Rules G) (t : Task G) (j : Party G) : ∃ rest, Starts (ρ.steps t j) rest ∧
    (j ∈ t.old → (∀ cells, Opens ((ρ.plan t).run cells) 0) → ∀ r, Shut (rest r)) := by
  unfold Rules.steps
  split
  · refine ⟨_, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, fun _ ho r => (shut_shows _ t j _ (ho _) _ _).bind ?_⟩
    rintro ⟨_ | out, h, seen⟩
    · trivial
    · exact (shut_check _ t j _).bind fun _ => trivial
  · exact ⟨_, ⟨_, _, _, rfl, rfl, rfl, rfl⟩, fun h => absurd h ‹_›⟩

@[simp] theorem upto_t (d : Digest G) (n : ℕ) : (d.upto n).t = d.t := rfl
theorem rid_eq {d d' : Digest G} (ht : d.t = d'.t)
    (h : d.past.getLast?.map (fun r => (r.nonces, r.body.vals)) = d'.past.getLast?.map (fun r => (r.nonces, r.body.vals))) :
    d.rid = d'.rid := by
  unfold Digest.rid
  cases h1 : d.past.getLast? <;> cases h2 : d'.past.getLast? <;> simp_all
end Moulin.Engine.Maj.End
