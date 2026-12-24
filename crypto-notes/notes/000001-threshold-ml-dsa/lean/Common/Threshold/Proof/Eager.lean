import Common.Threshold.Statement.VotesForge
import Common.Threshold.Proof.VotesMeet
/-! # Proof that the eager coordinator meets the goals of a session over a verifier that accepts everything -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common
variable {N : ℕ}

theorem calm_eager : Calm (eager (N := N)) := by
  refine ⟨fun t r got k h => ?_, fun r got h => ?_, fun t r got k h => ?_⟩ <;> simp [eager] at h
theorem always_det : DetVerifier alwaysSigns := fun _ _ _ => trivial
theorem eager_signed (code : Ballot N → Bytes) {pub sk} {l : List (Event (votes code (eager (N := N))))} {i : Fin N} {run : ℕ} {o n}
    (h : Tr (fun _ => ()) code eager pub sk (.step i run (.inr none) o n :: l)) {r : Request (VoteTypes N alwaysSigns)} (org)
    (hs : (Log.mk pub l).Started i run (.coordinate r)) (hr : Sound r) (hT : r.share.key.1 ≤ #r.signers) :
    Sure (fun _ => ()) ((Log.mk (S := votes code eager) pub (.step i run (.inr none) o n :: l)).signed ⟨org, i, run⟩ r) := by
  refine signed_sure _ _ _ _ (fun _ => some ()) ?_ ?_
  · rw [notes_step, if_pos ⟨rfl, rfl⟩, tick_notes h hs hr, eager]; simp
  · exact votes_verify (π := eager) _ _ _ (fun c s e b hb => by simpa using hb) hr.2 (by simpa using hT)
theorem eager_meets : EagerMeets := by
  intro N code C M W
  have al : ∀ w i run y, (voteRules (Γ := alwaysSigns) code eager).allows w i run (.inr y) := fun _ _ _ _ _ e => by cases e
  refine ⟨⟨one_pos, al, fun A => (adv_zero always_det C _ A fun pub sk a c I b hb => ?_).le⟩, one_pos, al,
    fun A => (adv_zero always_det C _ A fun pub sk a c I b hb => ?_).le,
    fun A => (adv_zero always_det C _ A fun pub sk a c I b hb => ?_).le⟩
  · obtain ⟨⟨org, i, run⟩, r⟩ := a
    obtain ⟨⟨p, l⟩, st, sh⟩ := c
    obtain rfl : p = pub := I.pub_eq
    simp only [Model.stalled] at hb
    split at hb
    · rename_i v hv
      obtain ⟨o, n, u, rfl, t⟩ := first_over calm_eager I.tr hv
      rw [mem_support_fixed_bind] at hb
      obtain ⟨s, hs, hb⟩ := hb
      simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
      rw [hb]; rintro ⟨lv, ns⟩
      have hr := live_sound calm_eager t lv
      obtain ⟨-, st', ⟨-, hT, -⟩, -⟩ := lv
      rw [started_tick] at st'
      rw [hr.1] at hT
      exact ns (eager_signed code t org st' hr hT s hs)
    · simp at hb; simp [hb]
  · obtain ⟨⟨⟨org, i, run⟩, r⟩, c', e⟩ := a
    obtain ⟨⟨p, l⟩, st, sh⟩ := c
    obtain rfl : p = pub := I.pub_eq
    simp only [Model.framed, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
    rw [hb]; rintro ⟨-, st', -, -, v, hv, ap⟩
    obtain ⟨u, rfl, hu, hP', hn⟩ := first_some p l _ v hv
    have tu := I.tr.suffix hu
    cases u with
    | nil => simp [Log.notes] at hP'
    | cons ev u =>
      have := hn ev u rfl
      cases ev with
      | corrupt j => rw [notes_corrupt] at hP'; exact this hP'
      | step j k x o n =>
        rw [notes_step] at hP'
        have hb' := (List.mem_append.1 hP').resolve_right this
        split_ifs at hb' with ej
        · cases tu with
          | step t hm sy =>
            rcases says_note sy hb' with e' | ⟨tk, r', got, a, hc⟩
            · cases e'
            · simp [eager] at a
        · simp at hb'
  · obtain ⟨⟨org, i, run⟩, r⟩ := a
    obtain ⟨⟨p, l⟩, st, sh⟩ := c
    obtain rfl : p = pub := I.pub_eq
    simp only [Model.unexplained] at hb
    split at hb
    · rename_i v hv
      obtain ⟨o, n, u, rfl, t⟩ := first_over calm_eager I.tr hv
      rw [mem_support_fixed_bind] at hb
      obtain ⟨s, hs, hb⟩ := hb
      simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
      rw [hb]; rintro ⟨lv, ns, -⟩
      have hr := live_sound calm_eager t lv
      obtain ⟨-, st', ⟨-, hT, -⟩, -⟩ := lv
      rw [started_tick] at st'
      rw [hr.1] at hT
      exact ns (eager_signed code t org st' hr hT s hs)
    · simp at hb; simp [hb]
end Common.Threshold.Witness
