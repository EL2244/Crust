import MoulinMajority.Proof.Packed.Base
import MoulinMajority.Witness.OnBytes.Spec
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

def RosterOk (k : Kit G) (w : Wires G) (ρ : ℕ) (data y : Bytes) : Prop :=
  data.take 3 = [G.threshold ρ, #(G.members ρ), Up.most (G.params ρ) + 65].map (.ofNat 256) ∧ data.length = 3 + 1568 * #(G.members ρ) + 96 ∧
    ((List.range #(G.members ρ)).map (keyAt data)).Nodup ∧ y ∉ w.barred ∧ (∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ data) ∧
    ∀ j ∈ G.members ρ, if j ∈ G.corrupt then ∀ i, keyAt data (G.point j - 1) ≠ w.pk (k.host i) else keyAt data (G.point j - 1) = w.pk (k.host j)

def rosterStep (k : Kit G) (w : Wires G) (ρ : ℕ) (data y : Bytes) : Option Bytes × Wires G :=
  if RosterOk k w ρ data y then (some [], { w with committees := (ρ, data, y) :: w.committees }) else (none, w)

theorem act_roster (k : Kit G) (w : Wires G) (ρ : ℕ) (data : Bytes) :
    act k (.committee ρ data) w = .ask (.sec (.hash (encode [label "cohort", data]))) fun y =>
      .ret (rosterStep k w ρ data y) := by
  unfold rosterStep
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext y
  by_cases h : RosterOk k w ρ data y
  · rw [if_pos h]
    have h' := h
    unfold RosterOk keyAt at h'
    dsimp only [Prog.bind, need']
    rw [if_pos h']
    rfl
  · rw [if_neg h]
    have h' := h
    unfold RosterOk keyAt at h'
    dsimp only [Prog.bind, need']
    rw [if_neg h']
    rfl
theorem host_roster (k : Kit G) (s : St k) (ρ : ℕ) (data : Bytes) : (Γ k).host (.committee ρ data) s =
    .ask (.inr (funAt k (.hash (encode [label "cohort", data])))) fun v =>
      .ret ((rosterStep k s.1.1 ρ data (List.ofFn v)).1, ((rosterStep k s.1.1 ρ data (List.ofFn v)).2, s.1.2), s.2) := by
  simp only [Γ, onBytes, above, Layer.comp, wire, Wires.answer, Law.nest, act_roster]
  rfl
theorem answers_roster (k : Kit G) (g : Tab k) (s s' : St k) (ρ : ℕ) (data : Bytes) (r : Option Bytes) :
    Answers k g s (.committee ρ data) r s' ↔ (r, s') = ((rosterStep k s.1.1 ρ data (rosterHash k g data)).1,
      ((rosterStep k s.1.1 ρ data (rosterHash k g data)).2, s.1.2), s.2) := by
  unfold Answers
  rw [host_roster]
  exact PMF.mem_support_pure_iff _ _

theorem refuses : Refuses := by
  intro G k g s ρ data h r s' hs
  have hn : ¬ RosterOk k s.1.1 ρ data (rosterHash k g data) := by
    rintro ⟨-, -, -, hb, hr, hk⟩
    rcases h with ⟨j, hj, i, hi⟩ | ⟨x, hx, hxρ⟩ | h
    · rw [mem_inter] at hj
      have := hk j hj.1
      rw [if_pos hj.2] at this
      exact this i hi
    · exact (hr x hx).1 hxρ
    · exact hb h
  rw [answers_roster] at hs
  simp only [rosterStep, if_neg hn] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact ⟨rfl, rfl⟩
end MoulinMajority.ByteMove.Wit
