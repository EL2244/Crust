import MoulinHelped.Proof.Findings.Starts
import MoulinHelped.Witness.Runs.HandNfM
import MoulinHelped.Witness.Runs.MoreJudgeRound
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped MoulinHelped.Witness Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem shows_head {β γ : Type} (P : Plan) (t : Task G) (i : Party G) {p : Program Affine β} (hp : Find.Starts p)
    (at' : Bool → ℕ) (seen : List OpenedRelation) (n : ℕ) (x : PartyState G → Message G) (f : β × List OpenedRelation × ℕ → PreCommit G γ)
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G γ} (hm : (P.openings t i p at' seen n x >>= f) = .send m k)
    (o : PartyState G) : (m.body o).toCoordinator = (x o).toCoordinator ∧ (m.body o).seeds = (x o).seeds := by
  cases p with
  | step c k' => simp only [Plan.openings] at hm; cases hm; exact ⟨rfl, rfl⟩
  | _ => exact hp.elim

theorem after_three (S : Finset (Party G)) (key : KeyInfo) (K : Size) (hK : 4 ≤ K.attempts) (hK0 : K.slots = 0) (i : Party G) (r₀ r₁ r₂ : Broadcast G)
    {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (hm : after (.batch S key K) i [r₀, r₁, r₂] = .send m k) (o : PartyState G) :
    (m.body o).toCoordinator = ((Task.batch S key K).plan.audit (.batch S key K) i o r₂).toCoordinator ∧
      (m.body o).seeds = ((Task.batch S key K).plan.audit (.batch S key K) i o r₂).seeds := by
  obtain ⟨K, k, w, T'⟩ := K
  simp only at hK hK0; subst hK0
  change PartySteps.after (require _ >>= _) [] = _ at hm
  rw [PartySteps.after_nil] at hm
  unfold require at hm
  split at hm
  · have hst : Find.Starts ((Task.batch S key K).plan.program (fun n => (sqrtLow (r₂.sum n).1)⁻¹ • cell false n)
        (candidateOf (.batch S key K) r₂)) := by
      simp only [Task.plan]; exact Find.starts_batching (S := Affine) _ _ _ K hK _
    change (Plan.openings _ _ _ _ _ _ _ _ >>= _) = _ at hm
    have := shows_head _ _ _ hst _ _ _ _ _ hm o
    simpa [Task.attempts, show ¬ K = 0 by omega] using this
  · cases hm

theorem audit_passes (hG : G.Ok) {t : Task G} (ht : t.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size}
    (htb : t = .batch S key K) (hK0 : K.slots = 0) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (hrows : (r 2).rows = fun _ _ => false)
    (hfly : ∀ j, ∃ m k, after t j (L t T δ r 3) = .send m k) (h : RoundLog G) (hd : h.dither = fun _ => δ t.roundingRow) :
    (h.audit t (V t T δ r 2).broadcast (sentAfter t T δ r 3)).1 = [] ∧ (h.audit t (V t T δ r 2).broadcast (sentAfter t T δ r 3)).2 := by
  have hK : 4 ≤ K.attempts := by subst htb; obtain ⟨K, k, w, T'⟩ := K; exact ht.2.2.2.1
  have htr : t.attempts ≠ 0 := by subst htb; show K.attempts ≠ 0; omega
  have hb : ∀ j, (sentAfter t T δ r 3 j).toCoordinator = (t.plan.audit t j (own' t T δ j) (V t T δ r 2).broadcast).toCoordinator ∧
      (sentAfter t T δ r 3 j).seeds = (t.plan.audit t j (own' t T δ j) (V t T δ r 2).broadcast).seeds := fun j => by
    obtain ⟨m, k, hm⟩ := hfly j
    simp only [sentAfter, nextBody, hm]
    subst htb
    exact after_three S key K hK hK0 j _ _ _ hm _
  have hr : (V t T δ r 2).broadcast.rows = fun _ _ => false := hrows
  generalize (V t T δ r 2).broadcast = r₂ at hb hr
  refine ⟨List.filter_eq_nil_iff.2 fun i _ => ?_, ?_⟩
  · simp only [decide_eq_true_eq, not_and, not_exists, mem_inter, and_imp, not_not, (hb i).2, hd]
    intro hi _ c hc
    simp [Plan.audit, hi, hc, own', ownOf, dithOf, htr]
  · have h0 : (fun i => (sentAfter t T δ r 3 i).toCoordinator) = fun _ => 0 := funext fun i => by
      rw [(hb i).1]; funext n; simp [Plan.audit, hr, cut]
    have hcard : t.f + 1 ≤ #t.parties := by
      have := card_le_card (dealers_subset t)
      rw [List.toFinset_card_of_nodup (dealers_nodup t)] at this; have := dealers_ge hG ht (by rw [htb]; rfl); omega
    obtain ⟨c, hc⟩ := fit_zero_some G.point t.parties t.f
    have hc0 : c 0 = 0 := fit_zero_at _ _ (((hG.2 t.committee).1.injOn).mono fun a ha => ht.1 ha) (fun a _ => (hG.1 a).2) _ hcard
      (fun _ _ => rfl) hc
    refine ⟨c, by rw [h0, Task.holders_plain (by rw [htb]; exact hK0)]; exact hc, fun g _ => ?_⟩
    simp [hr, hc0]
    positivity
end MoulinHelped.Witness.More
