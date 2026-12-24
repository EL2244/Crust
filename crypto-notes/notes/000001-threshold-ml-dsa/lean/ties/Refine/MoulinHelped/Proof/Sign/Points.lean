import Refine.MoulinHelped.Core.Proof.Pick.Join
import Refine.MoulinHelped.Core.Proof.Statistic.Cells
import Refine.MoulinHelped.Core.Proof.Statistic.On
import Refine.MoulinHelped.Proof.Sign.Base
import Refine.MoulinHelped.Proof.Sign.Flow
import Refine.MoulinHelped.Proof.Sign.Ready
open Common Refine.Moulin Moulin.Proof MoulinHelped
/-! # The points of one attempt -/
noncomputable section
namespace Refine.Helped.Sign
open Rust hiding le span_loop slice_eq array_eq
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
set_option linter.unusedSectionVars false
variable [X : moulin_majority.Ext] {G : Setup}

omit X in
/-- image gives A y1 + y2. -/
theorem image_spec {key : fips.PublicKey} {rho A T} (hk : PublicKeyIs key rho A T) {x : Slice U32} {xv : ℕ → Fq}
    (hx : Tab x.val 2816 xv) : sign.image key x ⦃ w => Tab (show alloc.vec.Vec U32 from w).val 1536 (nth (imageOf A xv)) ⦄ := by
  have hl := hx.1
  unfold sign.image sign.image_loop
  simp only [fips.PublicKey.impl.matrix, Steer.LEN_L_eq, Steer.LEN_K_eq, bind_tc_ok]
  step as ⟨s, es⟩
  have hs : Tab s.val 1280 xv := by
    rw [es]; exact (hx.slice (a := 0) (b := 1280) (by omega)).congr fun i _ => by simp
  refine spec_bind (Fips.times_spec hk.1 (x := fun i => xv i) hs.below) fun w hw => ?_
  replace hw := below_tab.1 hw
  refine Rust.range_loop _ 1536 (fun i (v : alloc.vec.Vec U32) => Tab v.val 1536 fun k =>
    if k < i then nth (imageOf A xv) k else nth (A.app fun i => xv i) k) _ _ _ rfl (by simp) (hw.congr fun i _ => by simp) ?_ ?_
  · intro i it it' v hi e hv
    have := hv.1
    simp only [sign.image_loop.body, e, bind_tc_ok, secret_deref, secret_deref_mut, Steer.LEN_L_eq]
    refine spec_bind (hv.vec i hi) fun a ea => ?_
    step as ⟨j, ej⟩
    refine spec_bind (hx.at j (by omega)) fun b eb => spec_bind (add_q ea eb) fun c ec => ?_
    step as ⟨z, back, ez, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine hv.set ?_ fun k _ hk => if_congr (by omega) rfl rfl
    rw [ec, ej, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
    simp only [nth, dif_pos hi, imageOf, both, Pi.add_apply]
  · intro it v e hv
    simp only [sign.image_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv.congr fun i hi => if_pos hi⟩

variable {role : Role} {keep : OutputShares} {pub : ℕ → Fq} {τ : ℕ} {img : Vec 6 Fq} {a : sign.Attempt}
omit X in
/-- accept gives a party's point of the accept bit. -/
theorem accept_spec {c : params.Params} {k : Moulin.Proof.Class} (hk : ClassReads c k) {testVal : U64} {v : Moulin.Fp} (hv : testVal.val = v.val)
    (ha : AttemptIs role keep pub τ img a) (hr : role ≠ .follower) :
    sign.accept c testVal a ⦃ x => x.val = (accPoint k.row v τ keep).val ⦄ := by
  have hc := holdsP_tab.1 (ha.coin hr)
  unfold sign.accept sign.accept_loop
  refine spec_bind (Gate.admitted_spec (Gate.rowIs_of hk) hv) fun adm hadm => ?_
  simp only [Std.lift, bind_tc_ok]
  refine Rust.range_loop _ 120 (fun j (s : U64) => s.val = (∑ i ∈ Finset.range j with Admitted k.row v i,
    (keep (.noise τ) (1 + i)).1).val) _ _ _ (by simp [Slice.len]) (by simp) (by simp [field.Fp.ZERO]) ?_ ?_
  · intro i it it' s hi e hs
    simp only [sign.accept_loop.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (Steer.array_get adm i (by simpa using hi)) fun b eb => ?_
    rw [Finset.sum_filter, Finset.sum_range_succ, ← Finset.sum_filter]
    by_cases h : Admitted k.row v i.val
    · rw [eb, (hadm i hi).2 h, if_pos rfl, if_pos h]
      step as ⟨j, ej⟩
      refine spec_bind (hc.vec j (by omega)) fun f ef => spec_bind (add_p hs ef) fun s' es => ?_
      exact (spec_ok _).2 ⟨s', rfl, by rw [es, ej]⟩
    · rw [eb, if_neg (fun u => h ((hadm i hi).1 u)), if_neg h, add_zero]
      exact (spec_ok _).2 ⟨s, rfl, hs⟩
  · intro it s e hs
    simp only [sign.accept_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs⟩

variable {b : sign.Batch} {H : Here G} {p : ReadyBatch} {pk : pick.Pick} {y : Pick} {P : Digits}
omit X in
theorem row_facts (k : Moulin.Proof.Class) : k.row.sc1 ≤ 4096 ∧ k.row.near = 122 := by cases k <;> decide
/-- statistic gives a party's point of the masked statistic. -/
theorem statistic_spec (hb : Loaded role b H keep p) (hp : Steer.PickIs p.A P pk y) (h1 : ∀ k, |y.c k| ≤ 1)
    (ha : AttemptIs role keep pub τ img a) (hr : role ≠ .follower) :
    sign.statistic b pk a ⦃ x => x.val = (testShare H.l.task p.maskedKey y.c τ keep).val ⦄ := by
  unfold sign.statistic
  refine spec_bind (Gate.factors_scaled_spec (d := p.maskedKey) (Gate.rowIs_of hb.params) (row_facts _).1 hp.2.2.2.1 h1 hp.2.2.2.2
    (by rw [Gate.deref_val]; exact hb.difference)) fun fs hfs => ?_
  have hf := (below_tab.1 hfs).congr (g := Gate.factor (G.params H.l.task.committee).row y.c p.maskedKey) fun i hi => dif_pos hi
  have := hf.1
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind Gate.gram_spec fun g hg => ?_
  step as ⟨s1, e1⟩
  have t1 : Tab s1.val 3072 (Gate.factor (G.params H.l.task.committee).row y.c p.maskedKey) := by
    rw [e1, hg]; exact (hf.slice (a := 0) (b := 3072) (by omega)).congr fun i _ => by simp
  have t2 : Tab (alloc.vec.Vec.deref a.statistic).val 3072 (Gate.gateOf τ keep) := by
    rw [Gate.deref_val]; exact holdsP_tab.1 (ha.statistic hr)
  refine spec_bind (dot_tab t1 t2 (by norm_num)) fun u eu => ?_
  refine spec_bind Gate.gram_spec fun g1 hg1 => spec_bind Gate.coin_spec fun c1 hc1 => ?_
  step as ⟨s3, e3⟩
  have t3 : Tab s3.val 128 fun n => Gate.factor (G.params H.l.task.committee).row y.c p.maskedKey (3072 + n) := by
    rw [e3, hg1, hc1]; exact hf.slice (a := 3072) (b := 3200) (by omega)
  have t4 : Tab (alloc.vec.Vec.deref b.gram).val 128 fun j => (keep .key (2816 + j)).1 := by
    rw [Gate.deref_val]; exact holdsP_tab.1 (hb.gram hr)
  refine spec_bind (dot_tab t3 t4 (by norm_num)) fun w ew => spec_bind (add_p eu ew) fun s es => ?_
  refine spec_bind ((holdsP_tab.1 (ha.coin hr)).vec 0#usize (by simp)) fun f ef => spec_mono (add_p es ef) fun x ex => ?_
  rw [ex, Gate.gvPoint_eq, show Gate.factor H.l.task.row y.c p.maskedKey 3200 = 1 from rfl, one_mul]; rfl

omit X in
/-- response gives a party's points of the response. -/
theorem response_spec (hb : Loaded role b H keep p) (hp : Steer.PickIs p.A P pk y)
    (ha : AttemptIs role keep pub τ img a) (hr : role ≠ .follower) :
    sign.response b pk a ⦃ z => Tab (show alloc.vec.Vec U32 from z).val 1280 (nth (zPoint y.c τ keep)) ⦄ := by
  have hm := holdsQ_tab.1 (ha.mask hr)
  unfold sign.response sign.response_loop
  refine spec_bind (Fips.of_spec hp.2.2.2.1) fun c hc => ?_
  simp only [secret_deref, secret_new, Steer.LEN_L_eq, bind_tc_ok]
  refine spec_bind (Fips.challenge_times_spec (n := 5) hc (x := fun k => (keep .key k).2)
    (by rw [Gate.deref_val]; exact (holdsQ_tab.1 (hb.s1 hr)).below)) fun w hw => ?_
  replace hw := below_tab.1 hw
  refine Rust.range_loop _ 1280 (fun i (v : alloc.vec.Vec U32) => Tab v.val 1280 fun k =>
    if k < i then nth (zPoint y.c τ keep) k else nth (scale (n := 5) y.c fun k => (keep .key k).2) k) _ _ _ rfl (by simp)
    (hw.congr fun i _ => by simp) ?_ ?_
  · intro i it it' v hi e hv
    have := hv.1
    simp only [sign.response_loop.body, e, bind_tc_ok, secret_deref, secret_deref_mut]
    refine spec_bind (hv.vec i hi) fun u eu => spec_bind (hm.vec i (by omega)) fun w ew => spec_bind (add_q eu ew) fun c ec => ?_
    step as ⟨z, back, ez, eb⟩
    refine ⟨_, rfl, ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq]
    refine hv.set ?_ fun k _ hk => if_congr (by omega) rfl rfl
    rw [ec, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _), add_comm]
    simp only [nth, dif_pos hi, zPoint]
  · intro it v e hv
    simp only [sign.response_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv.congr fun i hi => if_pos hi⟩

/-- challenge picks the offset and the challenge on the digits of w. -/
theorem challenge_spec (hb : Loaded role b H keep p) (mu : Array U8 64#usize) (ha : AttemptIs role keep pub τ img a)
    {w : Slice U32} {wv : ℕ → Fq} (hw : Tab w.val 1536 wv) :
    sign.challenge b mu a w ⦃ o => Option.Rel (Steer.PickIs p.A (enc' 14 fun k => wv k + img k)) o
      (Steer.steerOf H.l.task.row X.toExt.H p.A (bytes mu.val) (enc' 14 fun k => wv k + img k)) ⦄ := by
  have hi := below_tab.1 ha.image
  unfold sign.challenge sign.challenge_loop
  simp only [Steer.LEN_K_eq, bind_tc_ok]
  refine spec_bind (Rust.range_loop _ 1536 (fun i (v : alloc.vec.Vec U16) => Tab v.val i fun k => Steer.ph (wv k + nth img k))
    (fun v => Tab v.val 1536 fun k => Steer.ph (wv k + nth img k)) _ _ rfl (by simp) (tab_nil _) ?_ ?_) fun v hv => ?_
  · intro i it it' v hi' e hv
    have := hv.1
    simp only [sign.challenge_loop.body, e, bind_tc_ok]
    refine spec_bind (hw.at i hi') fun u eu => spec_bind (hi.vec i hi') fun x ex => spec_bind (add_q eu ex) fun c ec => ?_
    refine spec_bind (Steer.phase_spec ec) fun h eh => ?_
    step as ⟨v', ev⟩
    exact ⟨v', rfl, ev ▸ hv.push eh⟩
  · intro it v e hv
    simp only [sign.challenge_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, hv⟩
  · refine Steer.steer_spec hb.table (row_facts _).2 (hb.params.2.2.2.2.2.2.2.2.1.trans (by rw [(row_facts _).2]; rfl)) mu _
      (Steer.phased_of_below ?_)
    rw [Gate.deref_val]
    refine below_tab.2 (hv.congr fun i hi => ?_)
    simp only [nth, dif_pos hi, Steer.enc_apply]
end Refine.Helped.Sign
