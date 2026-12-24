import ExactSeeds.SlotBatch.Proof.Joined.RunForms
/-! The rounds of a run do not read the names of attempts and gates. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common
open SlotRuns SlotRuns.Engine

variable {Γ : Profile} {G : Engine Γ} {φ : ℕ → ℕ} {t : Vec 6 Fq} {u u' : G.Sight}

theorem step_renamed (r : RunReq Γ.N) (e : ℕ → Vec 6 ℤ) (v : List Reply) : step Γ (onRun φ r) e v = step Γ r e v := by
  have a : unmarked (onRun φ r) = unmarked r := by funext l; simp [unmarked, onRun]
  have b : Γ.short (onRun φ r) = Γ.short r := by simp [Profile.short, onRun]
  have c : (onRun φ r).gates.length = r.gates.length := by simp [onRun]
  unfold step
  split <;> simp only [a, b, c]
theorem chalOf_renamed (H : Bytes → Out) (pk : Online.Key) (r : RunReq Γ.N) :
    ExactSeeds.Proof.chalOf Γ H pk (onRun φ r) = ExactSeeds.Proof.chalOf Γ H pk r := by
  funext o
  unfold ExactSeeds.Proof.chalOf
  split <;> simp [onRun]

/-- The two views are equal but for names. -/
structure Like (φ : ℕ → ℕ) (u u' : G.Sight) : Prop where
  req : u'.req = onRun φ u.req
  plan : u'.plan = u.plan
  view : u'.view = u.view
  sub : u'.sub = u.sub
  round : u'.round = u.round
  g : u'.g = u.g
  last : u'.last = u.last
  seen : ∀ a, nameless (u'.seen a) = nameless (u.seen a)
theorem Sights.like {m : G.Mem noRule} (h : Sights φ t m u u') : Like φ u u' :=
  ⟨h.req, h.plan, h.same.1, h.same.2.1, h.same.2.2.1, h.same.2.2.2.1, h.same.2.2.2.2, h.seen⟩

namespace Like
variable (h : Like φ u u')
include h
theorem O : u'.req.O = u.req.O := by rw [h.req]; rfl
theorem S : u'.req.S = u.req.S := by rw [h.req]; rfl
theorem length : u'.req.attempts.length = u.req.attempts.length := by simp [h.req, onRun]
theorem short : Γ.short u'.req = Γ.short u.req := by simp only [Profile.short, h.length]
theorem one : u'.one = u.one := by simp only [Sight.one, h.length]
theorem step (t) : u'.step t = u.step t := by
  simp only [Sight.step, h.req, step_renamed, h.view, fun a => same_c (h.seen a)]
theorem active : u'.Active = u.Active := by funext a; simp only [Sight.Active, h.length, h.view]
theorem clock (t) : u'.clock t = u.clock t := by simp only [Sight.clock, h.step, h.one, h.sub]
theorem level (t) : u'.level t = u.level t := by funext c; simp only [Sight.level, h.clock, h.one]
theorem holds (t) : u'.Holds t = u.Holds t := by
  funext a x
  rcases x with ⟨_ | _ | _, x⟩ | _ | _
  all_goals try cases x
  all_goals simp only [Sight.Holds, h.step, h.active, h.one, h.sub, h.level, h.clock, same_lay (h.seen a)]
theorem senders (t) : u'.senders t = u.senders t := by
  funext a x; simp only [Sight.senders, h.holds, h.O, h.S, same_doubt (h.seen a)]
theorem packed (t) : u'.packed t = u.packed t := by funext c; simp only [Sight.packed, h.holds]
theorem home : u'.home = u.home := by funext c y; simp only [Sight.home, same_home (h.seen _)]
theorem pos (t) : u'.pos t = u.pos t := by funext c y; simp only [Sight.pos, h.packed, h.home]
theorem bundle (t) : u'.bundle t = u.bundle t := by funext c n; simp only [Sight.bundle, h.packed, h.pos]
theorem check (t) : u'.check t = u.check t := by simp only [Sight.check, h.step, h.short]
theorem keep (t) : u'.keep t = u.keep t := by funext e a x; simp only [Sight.keep, h.holds]
theorem ends (t) : u'.Ends t = u.Ends t := by simp only [Sight.Ends, h.step, h.sub, h.one]
theorem said (t) : u'.said t = u.said t := by funext e; simp only [Sight.said, h.step]; rfl
theorem skips (t) : u'.skips t = u.skips t := by simp only [Sight.skips, h.step]
theorem stops (t) : u'.Stops t = u.Stops t := by funext y; simp only [Sight.Stops, h.level]
theorem goes (t) : u'.Goes t = u.Goes t := by simp only [Sight.Goes, h.step]
theorem tests (t) : u'.Tests t = u.Tests t := by funext c; simp only [Sight.Tests, h.check, h.short]
theorem took (t e ch) : Like φ (u.took t e ch) (u'.took t e ch) := by
  refine ⟨h.req, h.plan, ?_, ?_, h.round, h.g, h.last, fun a => ?_⟩
  · simp only [Sight.took, h.ends, h.view, h.said]
  · simp only [Sight.took, h.ends, h.sub]
  · have := h.seen a
    simp only [Sight.took, nameless, same_tag this, same_lay this, same_gateAt this, same_doubt this, same_got this, same_wt this, same_z this]
theorem replies (t e ch) : u'.replies t e ch = u.replies t e ch := by
  simp only [Sight.replies, h.ends, h.said, (h.took t e ch).skips]
theorem next (t e ch y) : Like φ (u.next t e ch y) (u'.next t e ch y) := by
  have k := h.took t e ch
  let mid (u : G.Sight) : G.Sight := { u.took t e ch with
    view := (u.took t e ch).view ++ (u.took t e ch).skips t, round := u.round + 1, g := y.1, last := fun c => (y.2 c).1 }
  have m : Like φ (mid u) (mid u') :=
    ⟨k.req, k.plan, by simp only [mid, k.view, k.skips], k.sub, by simp only [mid, h.round], rfl, rfl, k.seen⟩
  refine ⟨m.req, m.plan, m.view, m.sub, m.round, rfl, rfl, fun a => ?_⟩
  have := m.seen a
  have l := m.level t
  have s := m.step t
  simp only [mid] at this l s
  simp only [Sight.next, nameless, same_tag this, same_lay this, same_gateAt this, h.plan,
    same_doubt this, same_got this, same_wt this, same_z this, same_c this,
    same_ct this, h.level, l, s]
end Like
end ExactSeeds.SlotBatch.Joined.Proof
