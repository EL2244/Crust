import Refine.MoulinMajorityFull.Proof.AuditLaws
import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRoundBase
import Refine.MoulinMajorityFull.Proof.CoordinatorRef
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedGivenGave
import Refine.MoulinMajorityFull.Proof.ReplayCodePlaces
import Rust.MoulinMajorityFull.Funs.Replay
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {p : Usize}
namespace Rc

variable {A : replay.Log} {L : Log G}
theorem seeds_spec (h : QuorumFits c t) (e : LogIs c t A L) (hp : At t p j) : A.seeds p ⦃ r => r.val = 64 * many t j ⦄ := by
  have := attempts_le h; have := big; have := run_key
  have := many_le (i := j) h
  have ct : (UScalar.cast .Usize A.task.attempts).val = t.attempts := by rw [U8.cast_Usize_val_eq, e.attempts]
  have m : j ∈ t.rounders ↔ p.val < t.rounders.card := by
    rw [← Finset.length_sort (· ≤ ·), ← Finset.mem_sort (· ≤ ·), rounders_sort, ← at_get hp, List.mem_take_iff_getElem, List.length_take]
    refine ⟨fun ⟨k, hk, e⟩ => ?_, fun u => ⟨p.val, u, rfl⟩⟩
    have := (List.Nodup.getElem_inj_iff (nodup t)).1 e; omega
  unfold replay.Log.seeds
  simp only [deref_arc, e.group, Std.lift, bind_tc_ok]
  refine spec_bind (Audit.seeds_of_spec (Audit.rounders_of h.is h.ok h.batch.1) h.is.kind p _ ct (attempts_le h)) fun a ha => ?_
  have ha : a.val = many t j := by rw [ha, many]; exact if_congr m.symm rfl rfl
  step as ⟨b, hb⟩
  rw [hb, ha, run_key]
theorem not_packed (h : QuorumFits c t) (z : t.slots = 0) : task.Kind.Insts.CoreCmpPartialEqKind.eq c.kind .Packed = ok false := by
  rw [kind_batch h z]; simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, Aeneas.Std.Discriminant.read_discriminant, task.Kind.read_discriminant]
theorem is_packed (h : QuorumFits c t) : task.Kind.Insts.CoreCmpPartialEqKind.eq c.kind .Packed = ok (decide (t.slots ≠ 0)) := by
  by_cases z : t.slots = 0
  · rw [not_packed h z]; simp [z]
  · rw [h.is.kind, kindOf_packed.2 z]; simp [task.Kind.Insts.CoreCmpPartialEqKind.eq, z]
theorem length_spec (h : QuorumFits c t) (e : LogIs c t A L) (hp : At t p j) : A.length p ⦃ r => r.val = disclosureLength t j ⦄ := by
  have := many_le (i := j) h; have := partners_le (i := j) h; have := big; have := run_key
  unfold replay.Log.length
  refine spec_bind (seeds_spec h e hp) fun a ha => ?_
  simp only [deref_arc, e.group, bind_tc_ok]
  refine spec_bind (Out.partners h hp) fun v hv => ?_
  have n : v.val.length = (t.partners j).length := by simpa using congrArg List.length hv
  step as ⟨b, hb⟩
  step as ⟨r, hr⟩
  simp only [hr, ha, hb, alloc.vec.Vec.len_val, alloc.vec.Vec.length, n, run_key, disclosureLength]; omega
theorem nonce_spec (h : QuorumFits c t) (e : LogIs c t A L) (w : L.Whole t) (hp : At t p j) :
    A.nonce p ⦃ r => bytes r.val = L.nonce t j ∧ r.val.length = 64 ⦄ := by
  have := at_lt hp; have := olds_le h; have := big
  obtain ⟨w1, w2, -, w3, -⟩ := w
  replace w2 : 1 ≤ L.commons.length := by omega
  have n : A.commons.val.length = L.commons.length := by simpa using congrArg List.length e.commons
  have c0 : bytes (A.commons.val[0]'(by omega)).val.val = L.commons.headD [] := by
    rw [← e.commons, List.headD_eq_head?_getD, List.head?_map, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]; rfl
  rw [← Finset.length_sort (· ≤ ·), ← c0, bytes_length] at w3
  change _ = 64 * t.partyList.length at w3
  unfold replay.Log.nonce
  step as ⟨a, ha⟩
  simp only [deref_arc, bind_tc_ok]
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨r, hr, hr'⟩
  refine ⟨?_, by scalar_tac⟩
  rw [hr, Log.nonce, at_idx hp, ← c0, ha, List.slice, bytes_take, bytes_drop, hz, hy, hx]; congr 1; omega
end Rc
end Refine.MoulinMajorityFull.Coordinator
