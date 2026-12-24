import Graupel.Proof.OffsetsStep
import Graupel.Proof.OffsetsTool
noncomputable section
namespace Graupel.Proof.Offsets
open Classical Finset Function Common
variable {K M N Z Z' W α : Type} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}
namespace Setting
variable {G : Setting K N n} {x : M} {φ : Rid n → N} {g : Cell n → M × N}

def Tested (G : Setting K N n) (s : State K M N n) : Prop := ∀ p T i, s.proc p = .new T i → G.Takes T.source T.set
theorem Tested.put {s : State K M N n} (h : G.Tested s) (p) {v} (hv : ∀ T i, v = .new T i → G.Takes T.source T.set) :
    G.Tested (s.put p v) := fun p' T i e => by
  by_cases c : p' = p
  · subst c; exact hv T i (by simpa [State.put] using e)
  · exact h p' T i ((update_of_ne c ..).symm.trans e)
theorem answer_keeps (read : Cell n → PMF (M × N)) (flood : Rid n → Fin n → PMF N) (q : Call K M N n) {s} (h : G.Tested s) :
    ∀ r ∈ (G.answer .nothing read flood q s).support, G.Tested r.2 ∧ ((∀ p w, q ≠ .list p w) → r.2.echo = s.echo) := by
  intro r hr
  cases q <;> simp only [answer, pure_law, bind_law] at hr
  case deal | add =>
    split at hr
    · split at hr <;> simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      · obtain ⟨_, _, _, _, rfl⟩ := hr
        exact ⟨h.put _ (by simp), fun _ => rfl⟩
      · subst hr; exact ⟨h, fun _ => rfl⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, fun _ => rfl⟩
  all_goals obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
  case startNew T i =>
    split
    · rename_i c; exact ⟨h.put _ fun _ _ e => by cases e; simpa using c.1, fun _ => rfl⟩
    · exact ⟨h, fun _ => rfl⟩
  case list p w =>
    refine ⟨?_, fun e => absurd rfl (e p w)⟩
    split
    · split
      · exact h.put _ (by simp)
      · exact h
    · exact h
  case opens | peek => exact ⟨h, fun _ => rfl⟩
  all_goals
    split
    · split
      · exact ⟨h.put _ (by simp), fun _ => rfl⟩
      · exact ⟨h, fun _ => rfl⟩
    · exact ⟨h, fun _ => rfl⟩
theorem joint_sound (q : Call K M N n) (t) (ht : G.Sound x φ t) : ∀ r ∈ (G.jointAt x φ g q t).support, G.Sound x φ r.2 := by
  obtain ⟨y, s⟩ := t
  intro r hr
  cases q
  case list p w =>
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have tested := (answer_keeps _ _ _ ht.1 u hu).1
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hu
    revert hr tested
    cases s.proc p
    case added ρ i z =>
      by_cases c : s.echo ρ = none ∨ s.echo ρ = some w ∨ Cut.nothing = .echo
      · have val : (y ρ).elim (PMF.pure (w.at x + φ ρ)) pure = PMF.pure (w.at x + φ ρ) := by
          rw [show y ρ = _ from ht.2 ρ]
          rcases c with c | c | c <;> simp_all [pure_law]
        simp only [if_pos c, val, bind_law, pure_law, PMF.pure_bind, PMF.mem_support_pure_iff]
        rintro rfl tested
        refine ⟨tested, fun ρ' => ?_⟩
        by_cases e : ρ' = ρ
        · subst e; simp
        · simpa [update_of_ne e] using ht.2 ρ'
      · simp only [if_neg c]
        intro hr _; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ht
    all_goals intro hr _; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ht
  all_goals
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    have k := answer_keeps _ _ _ ht.1 u hu
    exact ⟨k.1, fun ρ => (ht.2 ρ).trans (by rw [k.2 (by simp)])⟩

def Spent (G : Setting K N n) (s : State K M N n) (S : Set (Rid n)) : Prop := (∀ p, s.next ≤ p → s.proc p = .gone) ∧
  ∀ ρ ∈ S, ∀ j, G.Head ρ.task j → ρ.old j < s.next ∧ s.proc (ρ.old j) = .gone
theorem Spent.put {s : State K M N n} {S} (h : G.Spent s S) {p u} (hp : s.proc p = u) (hu : u ≠ .gone) (v) : G.Spent (s.put p v) S := by
  refine ⟨fun p' e => (update_of_ne ?_ ..).trans (h.1 p' e), fun ρ hρ j hj =>
    ⟨(h.2 ρ hρ j hj).1, (update_of_ne ?_ ..).trans (h.2 ρ hρ j hj).2⟩⟩
  · rintro rfl; exact hu (hp.symm.trans (h.1 _ e))
  · rintro rfl; exact hu (hp.symm.trans (h.2 ρ hρ j hj).2)
theorem Spent.start {s : State K M N n} {S} (h : G.Spent s S) (v) : G.Spent (s.start v) S :=
  ⟨fun p e => (update_of_ne (Nat.ne_of_gt e) ..).trans (h.1 p (Nat.le_of_succ_le e)), fun ρ hρ j hj =>
    ⟨Nat.lt_succ_of_lt (h.2 ρ hρ j hj).1, (update_of_ne (h.2 ρ hρ j hj).1.ne ..).trans (h.2 ρ hρ j hj).2⟩⟩
omit [AddCommGroup M] [AddCommGroup N] in
theorem once_streams (cell : Fin n → Cell n) (hidden known) (S : Set Z') :
    Once (streams (fun z => (call (.inl z) : Both (Cell n) Z' (M × N) _)) cell hidden known) S fun _ S' => S' = S :=
  once_each fun k => by split <;> first | exact fun _ => rfl | exact rfl
variable (G) in
abbrev celled := G.answer (M := M) (m := Both (Cell n) (Rid n) (M × N)) .nothing (fun z => call (.inl z))
  fun ρ j => if G.Head ρ.task j then Prod.snd <$> call (.inr ρ) else sample G.flood
theorem once_celled (q : Call K M N n) (s S) (h : G.Spent s S) : Once (G.celled q s) S fun r S' => G.Spent r.2 S' := by
  cases q <;> simp only [answer]
  case deal p old new key known =>
    split
    · rename_i T j z e
      split
      · rename_i c
        have own : old j = p := by simpa using c
        refine (once_streams ..).bind fun str S' e' => ?_
        subst e'
        split
        · rename_i hj
          refine ⟨fun hρ => by have := (h.2 _ hρ j hj).2; simp [own, e] at this, fun v => ?_⟩
          have k := h.put e (by simp) .gone
          refine ⟨k.1, fun ρ hρ j' hj' => hρ.elim (fun c => ?_) fun c => k.2 ρ c j' hj'⟩
          subst c
          obtain rfl := IsLeast.unique hj' hj
          subst own
          exact ⟨not_le.1 fun c => by have := h.1 _ c; simp [e] at this, update_self ..⟩
        · exact fun _ => h.put e (by simp) _
      · exact h
    · exact h
  case add p old new key known seals =>
    split
    · rename_i T i e
      split
      · exact (once_streams ..).bind fun str S' e' => e' ▸ h.put e (by simp) _
      · exact h
    · exact h
  case startNew => show G.Spent _ S; split; exacts [h.start _, h]
  case startOld =>
    show G.Spent _ S
    split
    · split; exacts [h.start _, h]
    · exact h
  case opens | peek => exact h
  all_goals
    show G.Spent _ S
    split
    · rename_i e; split; exacts [h.put e (by simp) _, h]
    · exact h
theorem once_left (p : Prog Z (fun _ => W) α) (S : Set Z') :
    Once (p.via fun z => (call (.inl z) : Both Z Z' W _)) S fun _ S' => S' = S := by
  induction p with
  | ret a => exact rfl
  | draw q k ih => exact ih
  | ask z k ih => exact ih
theorem once_joint {σ : Type} (h : (q : Call K M N n) → σ → Prog (Cell n) (fun _ => M × N) (q.Reply × σ)) (q t S)
    (ht : ∀ ρ ∈ S, t.1 ρ ≠ none) : Once (G.joint (m := Both (Cell n) (Rid n) (M × N)) x (fun ρ w => (w.at x + ·.2) <$> call (.inr ρ))
      (fun q s => (h q s).via fun z => call (.inl z)) q t) S fun r S' => ∀ ρ ∈ S', r.2.1 ρ ≠ none := by
  cases q
  case list p w =>
    refine (once_left ..).bind fun r S' e => ?_
    subst e
    split
    · rename_i ρ i v _
      have more (z : N) (ρ') (c : ρ' = ρ ∨ ρ' ∈ S') : update t.1 ρ (some z) ρ' ≠ none := by
        by_cases e : ρ' = ρ
        · simp [e]
        · rw [update_of_ne e]; exact ht ρ' (c.resolve_left e)
      cases e : t.1 ρ with
      | none => exact ⟨fun c => ht ρ c e, fun v => more _⟩
      | some z => exact fun ρ' c => more z ρ' (.inr c)
    · exact ht
  all_goals exact (once_left ..).bind fun r S' e => e ▸ ht
end Setting
end Graupel.Proof.Offsets
