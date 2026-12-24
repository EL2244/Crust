import Refine.GlazeSamples.Statement.Share
import Refine.GlazeLasting.Proof.Setup.Share.Folds
import Refine.GlazeLasting.Statement.SetupSteps
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeLasting.Proof.Use.Streams
import Refine.MoulinUnaided.Proof.ToolsPads
/-! # Roles, lengths and sums at given places -/
noncomputable section
namespace Refine.GlazeSamples.Share.Own
open GlazeLasting GlazeLasting.Setup GlazeLasting.Setup.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Classical Finset
open Common (Bytes)
open Mldsa (Gives)
open _root_.Moulin (Fp)
open Glaze (F Flow Runs Words64 Vec draws text)
open MoulinUnaided (Word fp_add fp_sub fp_zero fp_centred)
open MoulinUnaided.Wire (Holding packMod write_values_p)
open MoulinUnaided.Ring (big)
variable {s : glaze_lasting_samples.setup.shape.Shape} {a : Ask}

theorem big32 : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
theorem base_val : glaze_lasting_samples.params.BASE.val = 216 := by simp [glaze_lasting_samples.params.BASE]
theorem wide_val : glaze_lasting_samples.setup.shape.WIDE.val = 5 := by simp [glaze_lasting_samples.setup.shape.WIDE]
@[local step] theorem dealt_spec : glaze_lasting_samples.params.Form.SAMPLES.dealt ⦃ r => r.val = 143360 ⦄ := by
  have := big32
  have d : glaze_lasting_samples.params.DEGREE.val = 256 := by simp [glaze_lasting_samples.params.DEGREE]
  have k : glaze_lasting_samples.params.Form.SAMPLES.rank.val = 32 := by simp [glaze_lasting_samples.params.Form.SAMPLES]
  unfold glaze_lasting_samples.params.Form.dealt
  step*
theorem eq_iff_val (x y : Usize) : x = y ↔ x.val = y.val := by constructor <;> intro h <;> scalar_tac
theorem wide (h : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, h]
theorem bne_val {x y : Usize} : (x != y) = true ↔ x.val ≠ y.val := by constructor <;> intro h <;> scalar_tac
theorem cast32 (j : U32) : (UScalar.cast .Usize j).val = j.val := by scalar_tac
theorem mem_others {i j : ℕ} : j ∈ a.others i ↔ j ≠ i ∧ j < a.N := by simp [Ask.others, List.nodup_range.mem_erase_iff]
theorem grows_spec (x y : Usize) : s.grows x y ⦃ b => b = true ↔ Grows x.val y.val ⦄ := by
  unfold glaze_lasting_samples.setup.shape.Shape.grows setup.transfers.grows Grows
  simp only [Std.lift, bind_tc_ok, spec_ok, decide_eq_true_eq, eq_iff_iff, eq_iff_val, UScalar.val_and, UScalar.val_xor, gt_iff_lt, UScalar.lt_equiv]
  have : (x.val ^^^ y.val) &&& (1#usize).val = (x.val + y.val) % 2 := by
    rw [show (1#usize).val = 1 from rfl, Nat.and_one_is_mod, Nat.xor_mod_two_eq]
  rw [this]; rfl
theorem handed_for_spec (h j : Usize) : s.handed_for h j ⦃ r => r.val = handedFor h.val j.val ⦄ := by
  unfold glaze_lasting_samples.setup.shape.Shape.handed_for handedFor glaze_lasting_samples.setup.shape.PER_PAIR
  have := base_val; have := wide_val; have := big32
  step with grows_spec as ⟨b, hb⟩
  cases b <;> simp only [Bool.false_eq_true, false_iff, true_iff, if_true, if_false] at hb ⊢ <;> simp only [hb, if_true, if_false] <;> step*
theorem handedFor_le (h j) : handedFor h j ≤ 1296 := by unfold handedFor; split <;> omega
theorem offset_succ (h j) : offset h (j + 1) = offset h j + if j = h then 0 else handedFor h j := by
  rw [offset, MoulinUnaided.Wire.erase_range_succ, List.map_append, List.sum_append, offset]; split <;> simp
theorem offset_le (h j) : offset h j ≤ j * 1296 := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    have : (if j = h then 0 else handedFor h j) ≤ 1296 := by by_cases c : j = h <;> simp only [c, if_true, if_false, Nat.zero_le, handedFor_le]
    rw [offset_succ]; omega
theorem offset_mono (h) {i j} (e : i ≤ j) : offset h i ≤ offset h j := by
  induction e with
  | refl => rfl
  | step _ ih => rw [offset_succ]; omega
theorem dealtBy_lt {d x} (h : x ∈ a.dealtBy d) : x < 143360 := by
  have (n : ℕ) (p : ℕ → Bool) (h : x ∈ (List.range n).filter p) : x < n := List.mem_range.1 (List.mem_of_mem_filter h)
  unfold Ask.dealtBy at h
  exact this 143360 _ h
theorem dealtBy_length (d) : (a.dealtBy d).length ≤ 143360 := by
  have (n : ℕ) (p : ℕ → Bool) : ((List.range n).filter p).length ≤ n := (List.length_filter_le ..).trans (by simp)
  exact this _ _
section
variable (hs : Shaped s a)
include hs
theorem near_spec (d j : Usize) (hj : j.val < 2 ^ 16) : s.near d j ⦃ b => b = true ↔ a.Near d.val j.val ⦄ := by
  obtain ⟨-, hT, hN, -, -, h4, h32⟩ := hs
  unfold glaze_lasting_samples.setup.shape.Shape.near Ask.Near
  have := big32; have := Nat.mod_lt d.val (show 0 < a.N by omega)
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩
  rw [decide_eq_true_eq, UScalar.lt_equiv, hi3, hi2, hi, hi1, hN, hT]
theorem sums_spec : s.sums ⦃ r => r.val = a.sums ⦄ := by
  obtain ⟨hf, hT, hN, -⟩ := hs
  unfold glaze_lasting_samples.setup.shape.Shape.sums Ask.sums
  rw [hf]
  split <;> rename_i c
  · rw [if_pos (by scalar_tac)]; exact dealt_spec
  · rw [if_neg (by scalar_tac)]; simp
theorem dealt_by_spec (d : Usize) (hd : d.val < 2 ^ 16) : s.dealt_by d ⦃ r => nats r.val = a.dealtBy d.val ⦄ := by
  have ⟨hf, hT, hN, _, _, h4, h32⟩ := hs
  unfold glaze_lasting_samples.setup.shape.Shape.dealt_by glaze_lasting_samples.setup.shape.Shape.dealt_by_loop
  have := big32
  rw [hf]
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩
  have : i1.val * s.threshold.val ≤ 143360 * 32 := Nat.mul_le_mul (by rw [hi1, hi]; exact Nat.div_le_self ..) (by omega)
  step as ⟨i2, hi2⟩; step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩
  refine index_loop _ (fun i v => nats v.val = (List.range i).filter (a.Near · d.val)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro x it it' v hx e hv
    have len : v.val.length ≤ x.val := by
      have := congrArg List.length hv; rw [nats, List.length_map] at this; rw [this]; exact (List.length_filter_le ..).trans (by simp)
    simp only [glaze_lasting_samples.setup.shape.Shape.dealt_by_loop.body, e, bind_tc_ok, List.range_succ, List.filter_append]
    refine spec_bind (near_spec (s := ⟨glaze_lasting_samples.params.Form.SAMPLES, s.threshold, s.parties⟩) ⟨rfl, hs.2⟩ x d hd) fun b hb => ?_
    cases b
    · exact (spec_ok _).2 ⟨v, rfl, by simp [hv, show ¬ a.Near x.val d.val by simpa using hb]⟩
    · simp only [if_true, Std.lift, bind_tc_ok]
      step as ⟨u, hu⟩
      refine ⟨u, rfl, ?_⟩
      have : (UScalar.cast .U32 x).val = x.val := by scalar_tac
      simp [hu, nats, this, ← hv, show a.Near x.val d.val by simpa using hb]
  · intro it it' v e hv
    simp only [glaze_lasting_samples.setup.shape.Shape.dealt_by_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨v, rfl, by rw [hv, hi4]; rfl⟩
end

theorem word_of {l : List U64} {v : List Fp} (h : Holding l v) {i} (hi : i < l.length) : Word l[i] v[i]! := by
  have e := h.size_eq
  have := List.getElem_of_eq h (i := i) (by simpa [nats] using hi)
  rw [getElem!_pos v i (by omega)]; simpa [nats, Word] using this
theorem holding_of_get {l : List U64} {v : List Fp} (e : l.length = v.length) (h : ∀ i (hi : i < l.length), Word l[i] v[i]!) : Holding l v :=
  List.ext_getElem (by simp [nats, e]) fun i h1 h2 => by
    have := h i (by simpa [nats] using h1); rw [getElem!_pos v i (by simpa using h2)] at this; simpa [nats, Word] using this
section
variable {M : Type} [Add M] [Inhabited M]
def addUpto (sums : List M) (pos : List ℕ) (v : List M) (i : ℕ) : List M := ((pos.zip v).take i).foldl (fun s (p, x) => s.set p (s[p]! + x)) sums
theorem addUpto_all (sums : List M) (pos v) {i} (h : v.length ≤ i) : addUpto sums pos v i = addAt sums pos v := by
  rw [addUpto, List.take_of_length_le (by simp; omega)]; rfl
theorem addUpto_succ (sums : List M) (pos v) {i} (h : i < v.length) (h' : i < pos.length) :
    addUpto sums pos v (i + 1) = (addUpto sums pos v i).set pos[i] ((addUpto sums pos v i)[pos[i]]! + v[i]!) := by
  rw [addUpto, List.take_succ_eq_append_getElem (by simp; omega), List.foldl_append, getElem!_pos v i h]; simp [addUpto]
theorem addUpto_length (sums : List M) (pos v i) : (addUpto sums pos v i).length = sums.length := by
  unfold addUpto; generalize (pos.zip v).take i = l
  induction l generalizing sums with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, ih]; simp
theorem addAt_length (sums : List M) (pos v) : (addAt sums pos v).length = sums.length := by
  rw [← addUpto_all sums pos v le_rfl, addUpto_length]
theorem addAt_nil (sums : List M) (pos) : addAt sums pos [] = sums := by simp [addAt]
end
variable [Arith.Laws]
theorem add_at_spec {S V pos} (s : Slice zq.Zq) (p : Slice U32) (v : Slice zq.Zq) (hs : AreZ s.val S) (hp : nats p.val = pos) (hv : AreZ v.val V)
    (h : V ≠ [] → V.length ≤ pos.length ∧ ∀ x ∈ pos, x < S.length) : glaze_lasting_samples.setup.share.add_at s p v ⦃ r => AreZ r.val (addAt S pos V) ⦄ := by
  have lv := hv.length
  have lp : p.val.length = pos.length := by rw [← hp, nats, List.length_map]
  unfold glaze_lasting_samples.setup.share.add_at glaze_lasting_samples.setup.share.add_at_loop
  refine index_loop _ (fun i (x : Slice zq.Zq) => AreZ x.val (addUpto S pos V i)) _ _ _ _ (by simp) (by simpa [addUpto] using hs) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < V.length := by simpa [lv] using hi
    obtain ⟨h1, h2⟩ := h (List.ne_nil_of_length_pos (by omega))
    have lx := hx.length.trans (addUpto_length ..)
    have at' : p.val[i.val].val = pos[i.val] := by subst hp; simp [nats]
    have := h2 _ (List.getElem_mem (show i.val < _ by omega))
    simp only [glaze_lasting_samples.setup.share.add_at_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨j, hj⟩
    have cj : (UScalar.cast .Usize j).val = pos[i.val] := by rw [← at', ← hj]; scalar_tac
    step as ⟨z, back, hz, hb⟩
    step as ⟨y, hy⟩
    refine spec_bind (Arith.Laws.add_assign (hz ▸ hx.get (by omega)) (hy ▸ hv.get (by omega))) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [addUpto_succ _ _ _ hi (by omega), hb, ← cj]; simpa using hx.set hu _
  · intro it it' x e hx
    simp only [glaze_lasting_samples.setup.share.add_at_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨x, rfl, by rwa [addUpto_all _ _ _ (by simp [lv])] at hx⟩

end Refine.GlazeSamples.Share.Own
