import MoulinHelped.Witness.Events.Spec
import MoulinHelped.Proof.Findings.Deal
import MoulinHelped.Witness.Bytes.PartForg
open Common MoulinMajority Common.Hop
noncomputable section
namespace MoulinHelped.Witness.Events
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup}

theorem at_zero (ok : G.Ok) {ρ : ℕ} {S : Finset (Party G)} (h : S ⊆ G.members ρ \ G.corrupt) (f : G.f ρ < #S) {c : ℕ → Vals} {v : Party G → Vals}
    (e : ∀ j ∈ S, v j = curve (G.f ρ) c (G.point j)) : through G.point S v 0 = c 0 := by
  have : through G.point S v 0 = through G.point S (fun j => curve (G.f ρ) c (G.point j)) 0 := sum_congr rfl fun j hj => by rw [e j hj]
  rw [this, Find.through_curve ⟨(ok.2 ρ).1.injOn.mono (h.trans sdiff_subset), fun i _ => ok.1 i⟩ f]
  simp [curve, sum_range_succ']
theorem reported : Reported := fun G g s ok h of => by
  have e (l : List (Party G × KeyInfo)) : fixed g (l.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : Box.X _)) = .pure (l.map fun x => (x.2, g (.a x.2.rho))) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, fixed_bind, fixed_map, show fixed g (call (Ora.a a.2.rho)) = .pure _ from rfl, PMF.pure_map, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
  rw [inconsistent, fixed_bind, e, PMF.pure_bind, fixed_pure] at h
  have inj {a b : Bool} (h : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff b a).1 (h ▸ (PMF.mem_support_pure_iff a a).2 rfl)
  have h := of_decide_eq_false (inj h)
  obtain ⟨k, hk⟩ := not_not.1 fun n => h ⟨of, n⟩
  refine ⟨k, fun x hx ho => ?_⟩
  obtain ⟨a, b, c, cs, d, t, st⟩ := hk _ (List.mem_map_of_mem hx) ho
  refine ⟨⟨a, c⟩, b, fun j => curve (G.f x.2.committee) cs (G.point j), fun S hS f => ?_⟩
  rw [at_zero ok hS f fun _ _ => rfl]
  exact ⟨⟨hS, f, fun j hj => st j (hS hj)⟩, t, d⟩
theorem stored : Stored := fun G s ok h key key' S S' v v' e H H' => by
  obtain ⟨x, t, all⟩ := not_not.1 fun n => h ⟨key'.keyNo, n⟩
  have one {key : KeyInfo} {S v} (e : key.keyNo = key'.keyNo) (H : Hold s key S v) : through G.point S v 0 = x := by
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt H.2.1)
    obtain ⟨c, rfl, hc⟩ := all _ (H.2.2 j hj) e
    exact at_zero ok H.1 H.2.1 fun i hi => hc i (H.1 hi) _ (H.2.2 i hi)
  rw [one e H, one rfl H']
  exact ⟨rfl, t⟩
theorem unapproved : Unapproved := fun G g s d u no m σ y hy j hj ok all no' => by
  have a : fixed g (Approvals.unapproved ((no, m, σ), u, d) s) = .pure true := by
    simp only [Approvals.unapproved, Option.mem_def.1 hy, Option.elim]
    rw [fixed_bind, show fixed g (call (Ora.a y.2.1.rho)) = .pure _ from rfl, PMF.pure_bind, fixed_bind, ok, PMF.pure_bind, fixed_pure]
    exact congrArg _ (@decide_eq_true _ (_) ⟨trivial, fun x hx _ _ => ⟨j, mem_sdiff.2 ⟨all x hx, hj⟩, no'⟩⟩)
  refine ⟨a, ?_⟩
  simp only [OnBytes.outputWins]
  rw [OnBytes.Witness.fixed_or g _ _ (OnBytes.Witness.verdict_eq g s no m σ y hy) a, Bool.or_true]
open OnBytes.Witness in
theorem rejected : Rejected := by
  refine ⟨fun G s h onMu of m mu => ?_, G₁, ⟨[⟨j₁, pwDg, (0, 0), [({ step := .accept fun _ => some 0 }, {})], none, none⟩], pwTags false, [], [], pwWaves, 0, {}⟩, ok₁,
    fun a ha τ j => by rw [List.mem_singleton.1 ha]; rfl, _, List.mem_cons_self, rfl, nofun, fun j hj => ?_, fun j hj => ?_,
    _, List.mem_cons_self, rfl, rfl, List.suffix_rfl, _, List.mem_cons_self, _, rfl, rfl⟩
  · refine Set.encard_eq_zero.2 (Set.eq_empty_of_forall_notMem fun x ⟨y, _, _, _, _, _, o, ho, r⟩ => ?_)
    have no (v) : ¬ Strong.Accepted y.2.1.task.row (secretOf y.2.1.task.parties y.2.1.task.f o) x.2 v := by
      rw [Strong.Accepted, sum_eq_zero fun j _ => ?_]
      · exact zero_ne_one
      simp only [secretOf, through, Finset.sum_apply, Pi.smul_apply, Prod.fst_sum]
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨b, hb, -, e⟩ := ho i ((mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hi)))
      have := h b hb x.2 j
      rw [e] at this
      show _ * (o i (.noise x.2) (1 + j)).1 = 0
      rw [this, mul_zero]
    dsimp only at r
    split_ifs at r
    · obtain ⟨_, _, _, -, _, -, -, a⟩ := r; exact no _ a
    · obtain ⟨_, -, a⟩ := r; exact no _ a
  · rw [pw_keep, mem_singleton] at hj
    exact .inl ⟨_, List.mem_cons_self, hj.symm, rfl⟩
  · exact ⟨_, List.mem_cons_self, (mem_singleton.1 (mem_sdiff.1 hj).1).symm, rfl⟩
theorem all : All := ⟨reported, stored, unapproved, rejected⟩
end MoulinHelped.Witness.Events
