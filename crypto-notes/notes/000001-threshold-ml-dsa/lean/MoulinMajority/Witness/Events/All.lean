import MoulinMajority.Witness.Events.Spec
import MoulinMajority.Proof.Findings.Deal
import MoulinMajority.Witness.Bytes.PartWins
open Common Common.Hop
noncomputable section
namespace MoulinMajority.Witness.Events
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Proof.Box (Ora Finds)
variable {G : Setup}

theorem inj {α : Type} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff b a).1 (h ▸ (PMF.mem_support_pure_iff a a).2 rfl)
theorem at_zero (ok : G.Ok) {ρ : ℕ} {S : Finset (Party G)} (h : S ⊆ G.members ρ \ G.corrupt) (f : G.f ρ < #S) {c : ℕ → Vals} {v : Party G → Vals}
    (e : ∀ j ∈ S, v j = curve (G.f ρ) c (G.point j)) : through G.point S v 0 = c 0 := by
  have : through G.point S v 0 = through G.point S (fun j => curve (G.f ρ) c (G.point j)) 0 := sum_congr rfl fun j hj => by rw [e j hj]
  rw [this, Find.through_curve ⟨(ok.2 ρ).1.injOn.mono (h.trans sdiff_subset), fun i _ => ok.1 i⟩ f]
  simp [curve, sum_range_succ']
theorem unsigned : Unsigned := fun G g s no m σ y hy ok un => by
  have a : fixed g (adversaryWins false (.forged no m σ) s) = .pure true := by
    simp only [adversaryWins, Option.mem_def.1 hy, Option.elim]
    rw [fixed_bind, show fixed g (call (Ora.a y.2.1.rho)) = .pure _ from rfl, PMF.pure_bind, fixed_bind, ok, PMF.pure_bind, fixed_bind]
    refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const ..)
    rw [fixed_pure]
    refine congrArg _ (@decide_eq_true _ (_) ⟨trivial, fun x hx e sg em => ?_⟩)
    obtain ⟨j, hj, hc, no'⟩ := un x hx e em
    obtain ⟨τ, hτ, p, q⟩ := sg j (mem_sdiff.2 ⟨hj, hc⟩)
    exact no' τ hτ p q
  refine ⟨a, fun few all => ?_⟩
  rw [KeyOnly.stock, fixed_map, a, PMF.pure_map]
  exact congrArg _ (by rw [Bool.true_and]; exact @decide_eq_true _ (_) few)
theorem named : Named := fun G g s no b y hy => by
  refine ⟨fun k r e => ?_, congrArg PMF.pure (@decide_eq_true _ (_) ⟨y, hy, rfl⟩), congrArg PMF.pure (@decide_eq_true _ (_) ⟨y, hy, fun _ => rfl⟩)⟩
  simp only [adversaryWins, Option.mem_def.1 hy, Option.elim]
  rw [fixed_map, show fixed g (call (Ora.a y.2.1.rho)) = .pure _ from rfl, PMF.pure_map]
  exact congrArg PMF.pure (@decide_eq_true _ (_) ⟨r, e⟩)
theorem reported : Reported := fun G g s ok h of => by
  have e (l : List (Party G × KeyInfo)) : fixed g (l.mapM fun x => (x.2, ·) <$> (call (Ora.a x.2.rho) : Box.X _)) = .pure (l.map fun x => (x.2, g (.a x.2.rho))) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, fixed_bind, fixed_map, show fixed g (call (Ora.a a.2.rho)) = .pure _ from rfl, PMF.pure_map, PMF.pure_bind, fixed_bind, ih, PMF.pure_bind]; rfl
  rw [inconsistent, fixed_bind, e, PMF.pure_bind, fixed_pure] at h
  have h := of_decide_eq_false (inj h)
  obtain ⟨k, hk⟩ := not_not.1 fun n => h ⟨of, n⟩
  refine ⟨k, fun x hx ho => ?_⟩
  obtain ⟨a, b, c, cs, d, st⟩ := hk _ (List.mem_map_of_mem hx) ho
  refine ⟨⟨a, c⟩, b, fun j => curve (G.f x.2.committee) cs (G.point j), fun S hS f => ?_⟩
  rw [at_zero ok hS f fun _ _ => rfl]
  exact ⟨⟨hS, f, fun j hj => st j (hS hj)⟩, d⟩
theorem stored : Stored := fun G s ok h key key' S S' v v' e H H' => by
  obtain ⟨x, all⟩ := not_not.1 fun n => h ⟨key'.keyNo, n⟩
  have one {key : KeyInfo} {S v} (e : key.keyNo = key'.keyNo) (H : Hold s key S v) : through G.point S v 0 = x := by
    obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt H.2.1)
    obtain ⟨c, rfl, hc⟩ := all _ (H.2.2 j hj) e
    exact at_zero ok H.1 H.2.1 fun i hi => hc i (H.1 hi) _ (H.2.2 i hi)
  rw [one e H, one rfl H']
theorem unapproved : Unapproved := fun G g s d u no m σ y hy ok all => by
  have a : fixed g (Approvals.unapproved ((no, m, σ), u, d) s) = .pure true := by
    simp only [Approvals.unapproved, Option.mem_def.1 hy, Option.elim]
    rw [fixed_bind, show fixed g (call (Ora.a y.2.1.rho)) = .pure _ from rfl, PMF.pure_bind, fixed_bind, ok, PMF.pure_bind, fixed_pure]
    exact congrArg _ (@decide_eq_true _ (_) ⟨trivial, fun x hx a b => let ⟨j, c, d, e⟩ := all x hx a b; ⟨j, mem_sdiff.2 ⟨c, d⟩, e⟩⟩)
  refine ⟨a, ?_⟩
  simp only [OnBytes.outputWins]
  rw [OnBytes.Witness.fixed_or g _ _ (OnBytes.Witness.verdict_eq g s no m σ y hy) a, Bool.or_true]
theorem all : All := ⟨unsigned, named, reported, stored, unapproved⟩
end MoulinMajority.Witness.Events
