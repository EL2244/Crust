import Refine.MoulinMajorityFull.Proof.JoinPlanKeysEarly
import Refine.MoulinMajorityFull.Proof.JoinPlanSignsC
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Send
variable {G : Setup} {β : Type}

theorem endsIn_bind {α γ : Type} {Q : γ → Prop} (p : PreCommit G α) (f : α → PreCommit G γ) (h : ∀ a, EndsIn Q (f a)) :
    EndsIn Q (p >>= f) := by
  induction p with
  | done a => exact h a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l
  | ask x k => exact x.elim

theorem endsIn_party_packed (t : MoulinMajority.Task G) (i : Party G) (hk : t.slots ≠ 0) (hK : t.attempts ≤ 32) :
    EndsIn (fun κ : PrepResult G => ∀ τ, 32 ≤ τ → κ.revealed τ = none) (t.plan.party t i) := by
  unfold Plan.party
  refine endsIn_bind _ _ fun _ => ?_
  rw [if_pos hk]
  unfold Packed.engine
  refine endsIn_bind _ _ fun _ => endsIn_bind _ _ fun x => ?_
  obtain ⟨r, _⟩ := x
  refine endsIn_bind _ _ fun _ => endsIn_bind _ _ fun y => ?_
  obtain ⟨ends, l, u⟩ := y
  refine endsIn_bind _ _ fun _ => endsIn_bind _ _ fun _ => endsIn_bind _ _ fun _ => ?_
  intro τ hτ
  show Option.map _ (if τ < t.attempts then _ else none) = none
  rw [if_neg (by omega)]; rfl

variable {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {I : RunOf G → Cont G β → Prop} {r : RunOf G} {k : Cont G β}

theorem turn_all_early {c p : Bytes} {φ : ℕ} {h : Host} (T : Turn X view d t I r k c p φ h) (hp : r.passed = false)
    (hr : r.round ≠ readyAt) : TurnAll X view d t I r k c p φ h := by
  unfold Turn at T; unfold TurnAll
  dsimp only at T ⊢
  simp only [hp, Bool.false_eq_true, if_false]
  rcases e : next X (k (some (c, p, φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, k', l'⟩ <;>
    rw [e] at T <;> try exact T
  obtain ⟨t1, t2, t3, t4⟩ := T
  refine ⟨t1, t2, t3, ?_⟩
  generalize view v = w at t4 ⊢
  cases w with
  | ready y _ => exact absurd t4.2.1 hr
  | reshared _ => exact Or.inl t4
  | _ => exact t4

theorem Turn.imp {I₂ : RunOf G → Cont G β → Prop} {c p : Bytes} {φ : ℕ} {h : Host} (T : Turn X view d t I r k c p φ h)
    (hm : ∀ m k', I ((r.heard X c p).kept t m) k' → I₂ ((r.heard X c p).kept t m) k') : Turn X view d t I₂ r k c p φ h := by
  unfold Turn at T ⊢
  dsimp only at T ⊢
  rcases e : next X (k (some (c, p, φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, k', l'⟩ <;>
    rw [e] at T <;> try exact T
  dsimp only at T ⊢
  exact ⟨hm _ _ T.1, T.2⟩

theorem heard_kept_marks (r : RunOf G) (t : MoulinMajority.Task G) (c p m : Bytes)
    (hpass : ¬ (t.slots ≠ 0 ∧ (r.heard X c p).kind = 2 ∧ (r.heard X c p).slots ≠ 0 ∧ ¬ (r.heard X c p).passed ∧
      (r.heard X c p).round = packedPassAt)) :
    ((r.heard X c p).kept t m).passed = r.passed ∧ ((r.heard X c p).kept t m).slots = r.slots := by
  have hrd : (r.heard X c p).passed = r.passed ∧ (r.heard X c p).slots = r.slots := by
    unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> exact ⟨rfl, rfl⟩
  rw [← hrd.1, ← hrd.2]
  unfold RunOf.kept
  split_ifs
  all_goals first | exact ⟨rfl, rfl⟩ | exact (hpass ‹_›).elim

theorem kept_after_of_passed (r : RunOf G) (hp : r.passed = true) (hk : r.kind = 2) (m : Bytes) :
    r.kept t m = r.kept t.afterCommit m := by
  have noPass (t' : MoulinMajority.Task G) : ¬ (t'.slots ≠ 0 ∧ r.kind = 2 ∧ r.slots ≠ 0 ∧ ¬ r.passed ∧ r.round = packedPassAt) :=
    fun h => h.2.2.2.1 hp
  have hs : ¬ r.Stores := by unfold RunOf.Stores; omega
  unfold RunOf.kept
  rw [if_neg hs, if_neg hs, if_neg (noPass t), if_neg (noPass t.afterCommit)]
  simp [hk]

theorem turn_all_late {c p : Bytes} {φ : ℕ} {h : Host} (T : Turn X view d t.afterCommit I r k c p φ h) (hp : r.passed = true)
    (hk : r.kind = 2) (hw : r.party ∈ t.signers) : TurnAll X view d t I r k c p φ h := by
  have hrd : (r.heard X c p).passed = r.passed := by
    unfold RunOf.heard RunOf.keyed; dsimp only; split_ifs <;> rfl
  obtain ⟨k1, -, -⟩ := heard_keeps (X := X) (c := c) (p := p) r
  have ke (m : Bytes) : (r.heard X c p).kept t m = (r.heard X c p).kept t.afterCommit m :=
    kept_after_of_passed _ (hrd.trans hp) (k1.trans hk) m
  unfold Turn at T; unfold TurnAll
  dsimp only at T ⊢
  simp only [hp, if_true]
  rcases e : next X (k (some (c, p, φ))) (stepLine h) with ⟨(_ | _ | _ | _ | _) | ⟨v, H'⟩, l'⟩ | ⟨m, k', l'⟩ <;>
    rw [e] at T <;> try exact T
  · obtain ⟨t1, t2, t3, t4⟩ := T
    refine ⟨t1, t2, t3, ?_⟩
    generalize view v = w at t4 ⊢
    cases w with
    | reshared _ => exact Or.inl t4
    | _ => exact t4
  · dsimp only at T ⊢; rw [ke]; exact T

end Refine.MoulinMajorityFull
