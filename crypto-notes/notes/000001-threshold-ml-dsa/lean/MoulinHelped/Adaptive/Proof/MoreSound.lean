import MoulinHelped.Adaptive.Proof.MoreSide
import MoulinHelped.Adaptive.Proof.MoreBent
/-! # What is sound on the left is sound on the right -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {dep mac : Party G → Vals}
variable {b : PrepRun G} {κ : PrepResult G} {k : ℕ} {X : Scene G} {y : Moved G} {c c' : Coins G} {d : Transcript G} {L R : Party G → PartyState G}

theorem scene_holds_eq (due : Patch.Due P j X) (u : Coins G) {i : Party G} (hi : i ∈ X.d.task.parties \ P) :
    @Scene.holds (Bad.of P) G X (u.T, u.dith) i = Patch.holds P X.crew X.d u.T u.dith i := by
  letI := Bad.of P
  rw [Scene.holds, if_pos (Later.honest_old (by rwa [corrupt_of])), Patch.holds]
  split_ifs with e
  · rfl
  · rw [due.dither i e]
/-- The points of all parties of a deal move by one polynomial, which has no value at the secrets. -/
theorem Side.bends (S : Side P j X y dep mac c c' d κ L R) (x : Bool) : ∃ v : ℕ → Vals, let t := d.task
    let f := if t.slots = 0 then t.f else Packed.degree t x
    (∀ s, s = 0 ∨ x = false ∧ s < t.slots → MoulinMajority.curve f v (Packed.slotAt s) = 0) ∧
    ∀ i ∈ (if t.slots = 0 then t.dealtTo x else Packed.dealtTo t x),
      (if t.slots = 0 then t.plan.points t i (L i) x else Packed.points t i (L i) x) =
        (if t.slots = 0 then t.plan.points t i (R i) x else Packed.points t i (R i) x) + MoulinMajority.curve f v (G.point i) := by
  letI := Bad.of P
  obtain ⟨v, gone, zero, e⟩ := S.bent x
  have ok := S.due.ok
  have plan := S.due.plan
  have left := S.left
  have right := S.right
  rw [← S.task] at left right ⊢
  refine ⟨v, zero, fun i hi => ?_⟩
  have hp : i ∈ X.d.task.parties := by
    split_ifs at hi
    exacts [seats_subset_old plan.2 x (List.mem_toFinset.2 hi), Packed.seats_sub x (List.mem_toFinset.2 hi)]
  by_cases hP : i ∈ P
  · rw [S.fixed i hP, gone i (mem_inter.2 ⟨old_subset ok hp, hP⟩), add_zero]
  · have hi' := mem_sdiff.2 ⟨hp, hP⟩
    have := e i hi hP
    simp only [Scene.points, Scene.pointsK, scene_holds_eq S.due _ hi', plan.1] at this
    rw [left i hi', right i hi']
    exact this
section
variable (goal : Goal g P j Sx ω ω' tot zf nf lf) (h : z.Tidy) (sub : z.fallen ⊆ P) (fed : redo z.w ω = z.w) (gr : (cold P z).Grows (cold P zf))
  (hb : b ∈ z.w.runs) (kept : b.result = some κ) (index : z.w.index b.transcript = some k)
include goal h sub fed gr hb kept index
theorem sound_twin' (sound : @World.Sound (Bad.of z.fallen) G Task.plan z.w b.transcript) :
    @World.Sound (Bad.of z.fallen) G Task.plan (redo z.w ω') b.transcript := by
  letI := Bad.of z.fallen
  by_cases hp : Patched j b.transcript.task
  swap
  · exact (World.sound_congr fun i _ => congrFun (held_same h fed index (unpatched goal gr index hp)) i).2 sound
  obtain ⟨no, ⟨I, v⟩, at', sid⟩ := record goal h gr hb kept
  obtain ⟨y, -, X, S⟩ := side goal h sub fed gr hb kept index hp at' sid
  have ok : b.transcript.task.Ok := S.task ▸ S.due.ok
  choose u zero e using S.bends
  refine ⟨fun h0 hn => ?_, fun hk => ?_⟩
  · simp only [if_pos h0] at zero e
    exact soundOn_bend (h.ok goal.fit) ok hn (fun x => zero x 0 (.inl rfl)) (fun x i hi _ => e x i hi) (sound.1 h0 hn)
  · simp only [if_neg hk] at zero e
    exact packed_bend ⟨h.ok goal.fit, ok, hk⟩ zero (fun x i hi _ => e x i hi) (sound.2 hk)
end
end MoulinHelped.Adaptive.More
