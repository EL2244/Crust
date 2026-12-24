import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckCame
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Slots
import Rust.MoulinMajorityFull.Funs.PackedCheck
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority
open moulin_majority_full.link.received moulin_majority_full.link.received.Received.impl moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Moulin.Proof MoulinMajority Finset
open Common (Bytes)
variable {G : Setup} {t : MoulinMajority.Task G} {d : Received} {f : MoulinMajority.Field G} {l : Party G → Vals}
variable [MoulinMajority.Rust.Ext]

theorem opens_q_at (hG : G.Ok) (hn : t.receivers = ∅) (ho : Ours t f) (h : Lists d t f l) {side : Side}
    (hside : side = .Dealers ∨ side = .Old) {ls : List (Party G)} (hls : sideParties t side = ls) (hA : Apart ls t.f)
    (hp : ls <+: f.senders t) (pre : Form) (hpre : pre.span.2 = 0)
    (e : ∀ j ∈ ls, ∃ post, f.entry t j = pre ++ (true, 16) :: post ∧ Form.size (pre ++ (true, 16) :: post) ≤ 400) (k : Usize)
    (hk : k.val = pre.length) : OpensQ d t l side ls k 16 :=
  opens_of fqLaws hG hn ho h hside hls hA (numL_nodup_snd hA.1 hA.2.1 hA.2.2.1) hp (y := (true, 16)) (by decide) e k hk
    (rd := fun v g => (v g).2) (fun _ g hg => by simp [cut, skip, span, hpre, hg]) fun s out h1 h2 =>
      have : s.val.length = 46 := h1
      spec_mono (Bits.into_q s h1 out (by scalar_tac) (by scalar_tac)) fun _ ⟨z, e, hz⟩ => ⟨z, e, holdsQ_tab.1 hz⟩

theorem summed_of_any {d : Received} {s : List (Party G)} {m n : ℕ} {kept : Bool} {common private' : Bytes}
    {r : Broadcast G} (h : LandedIs d t n kept [.sum s [(false, m)]] common private') (hc : CommonFits t [.sum s [(false, m)]] common)
    (e : r.sum = MoulinMajority.unpack [(false, m)] common) : Summed d m r := by
  refine spec_mono (landed_values_p_spec h hc 0#usize (by simp) (m := m) rfl) fun v hv => ?_
  have : bytesOf (·.common t) [Field.sum s [(false, m)]] (0#usize).val common = common := by
    have : formsSize [([(false, m)], 0)] = common.length := hc
    show (common.drop 0).take (formsSize [([(false, m)], 0)]) = common
    rw [this]; simp
  rw [e, ← this]; exact holdsP_tab.1 hv
theorem Came.summed_any {s : List (Party G)} {m : ℕ} {r : Broadcast G} (h : Came t (.sum s [(false, m)]) d r l) : Summed d m r := by
  obtain ⟨_, kept, common, private', own, b, k, x, k', w, a, e, hL, rfl, hf, hx, ht, rfl, rfl⟩ := h
  exact summed_of_any hL (by simpa [CommonFits, formsOf] using (cut_one hf hx).2) (sum_one hf hx k' w a e)

section rows
variable {F K ι : Type} {R : F → K → Prop}
theorem rows_body_eq (I : field.Scalar F) {L : Received} {c : Quorum} (hc : quorum L = ok c)
    (k : Usize) (it : core.ops.range.Range Usize) (rows : alloc.vec.Vec F) :
    packed.check.rows_of_loop.body I L k c it rows = engine.check.opened_loop.body I L k it rows := by
  unfold packed.check.rows_of_loop.body engine.check.opened_loop.body engine.check.vector
  simp only [hc, bind_tc_ok, bind_assoc_eq]
  rfl
theorem rows_of_spec (I : field.Scalar F) {L : Received} {side : Side} {k : Usize} {c : Quorum}
    (hc : quorum L = ok c) {a n : ℕ} {ls : List ι} {col : ι → ℕ → K}
    (places : c.places side ⦃ r => r.start.val = a ∧ r.end.val = a + ls.length ⦄)
    (row : ∀ (p : Usize) (h : p.val - a < ls.length), a ≤ p.val → engine.check.vector L p k ⦃ s => ∀ rows : alloc.vec.Vec F,
      rows.val.length ≤ n * ls.length → wire.read_into I s rows ⦃ r => ∃ y, r.val = rows.val ++ y ∧ Tab R y n (col ls[p.val - a]) ⦄ ⦄) :
    packed.check.rows_of I L side k ⦃ r => List.Forall₂ R r.val (rowsOf ls n col) ⦄ := by
  unfold packed.check.rows_of packed.check.rows_of_loop
  simp only [hc, bind_tc_ok]
  refine spec_bind places fun ⟨s, e⟩ ⟨hs, he⟩ => ?_
  dsimp only at hs he
  refine span_loop _ (fun p (rows : alloc.vec.Vec F) => List.Forall₂ R rows.val (rowsOf (ls.take (p - a)) n col))
    (fun (rows : alloc.vec.Vec F) => List.Forall₂ R rows.val (rowsOf ls n col)) _ _ _ (by omega) (by simp [hs, rowsOf]) ?_ ?_
  · intro p it it' rows h1 h2 ei hr
    rw [rows_body_eq I hc]
    simp only [engine.check.opened_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
    have hp : p.val - a < ls.length := by omega
    refine spec_bind (row p hp (by omega)) fun v hv => spec_bind (hv rows ?_) fun r ⟨y, er, hy⟩ => ?_
    · rw [hr.length_eq, rowsOf_length]; exact Nat.mul_le_mul_left _ (List.length_take_le' _ _)
    · refine ⟨_, rfl, ?_⟩
      rw [er, show p.val + 1 - a = p.val - a + 1 by omega, List.take_succ_eq_append_getElem hp, rowsOf, List.flatMap_append]
      exact List.rel_append hr (by simpa using Tab.forall₂.1 hy)
  · intro it it' rows ei hr
    rw [rows_body_eq I hc]
    simp only [engine.check.opened_loop.body, ei, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, by simpa [he] using hr⟩
end rows
end Refine.MoulinMajorityFull.Check
