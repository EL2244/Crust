import Refine.MoulinMajorityFull.Proof.AuditField
import Refine.MoulinMajorityFull.Proof.BatchLoadParts
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.PackedDealBlocks
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedRunBlockCovers
import Refine.MoulinMajorityFull.Proof.PackedRunBlockSums
import Refine.MoulinMajorityFull.Proof.PackedRunGive
import Refine.MoulinMajorityFull.Proof.PackedRunLaws
import MoulinMajority.Proof.Simulation.ShapeDigest
open Common Refine.MoulinMajorityFull.Online Moulin MoulinMajority MoulinMajority.Packed
open _root_.Rust moulin_majority_full.dist moulin_majority_full.packed.prepare moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem candidate_spec {T V : Type} {R : T → V → Prop} (cp) (all : Slice T) (x : Usize) {N f} (h : Audit.Tab R all.val N f) (small : x.val < 2 ^ 16) :
    packed.prepare.candidate cp all x ⦃ s => Audit.Tab R s.val (if 2816 * (x.val + 1) ≤ N then 2816 else 0) (after (2816 * x.val) f) ⦄ := by
  have big := usize_room
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  have hl := h.1
  unfold packed.prepare.candidate
  step as ⟨st, hst⟩
  step as ⟨c1, hc1⟩
  step as ⟨en, hen⟩
  rw [hco] at hst hen
  split_ifs with u v v
  · step as ⟨s, hs⟩
    have := h.slice (a := st.val) (b := en.val) (by omega)
    rwa [← hs, show en.val - st.val = 2816 by omega, hst] at this
  · exact absurd (by scalar_tac) v
  · exact absurd (by scalar_tac) u
  · step as ⟨s, hs⟩
    exact ⟨by simp [hs], fun i hi => absurd hi (by simp [hs])⟩

theorem images_spec {key : fips.PublicKey} {rho : Shared.Gauss.Key} {A : Mat} {T : Vec 6 Fq} (hk : PublicKeyIs key rho A T) {x : Slice field.Fq}
    {n : ℕ} {f : ℕ → Fq} (hx : Audit.Tab IsQ x.val (2816 * n) f) (hn : n ≤ 32) :
    fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images key x
      ⦃ r => Audit.Tab IsQ r.val (1536 * n) fun j => nth (imageOf A (after (2816 * (j / 1536)) f)) (j % 1536) ⦄ := by
  have big := usize_room
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  have hl := hx.1
  unfold fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images_loop
  step as ⟨i1, h1⟩
  refine spec_bind (Pₘ := fun y : Usize => y.val = 1536) (by unfold fips.LEN_K fips.K fips.N; step*) fun i2 h2 => ?_
  have : i1.val * i2.val = n * 1536 := by rw [h1, h2, hco]; simp [hl]
  step as ⟨i3, h3⟩
  refine loop.spec_decr_nat (fun z => 2816 * n - z.2.val) (fun z : alloc.vec.Vec field.Fq × Usize => ∃ k ≤ n, z.2.val = 2816 * k ∧
    Audit.Tab IsQ z.1.val (1536 * k) fun j => nth (imageOf A (after (2816 * (j / 1536)) f)) (j % 1536)) _ _ _ ?_ ⟨0, by omega, rfl, .nil _⟩
  rintro ⟨v, a⟩ ⟨k, hk', ha, hv⟩
  dsimp only at ha hv
  have lv := hv.1
  unfold fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images_loop.body
  step as ⟨i, hi⟩
  rw [hco] at hi
  split
  · next c =>
    have c : i.val ≤ x.val.length := by simpa using c
    step as ⟨j, hj⟩
    rw [hco] at hj
    step as ⟨s, hs⟩
    have ts : Audit.Tab IsQ s.val 2816 (after (2816 * k) f) := by
      have := hx.slice (a := a.val) (b := j.val) (by omega)
      rwa [← hs, show j.val - a.val = 2816 by omega, ha] at this
    refine spec_bind (image_spec hk ts) fun w hw => ?_
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (Check.extend_spec field.Fq.Insts.CoreCloneClone (fun _ => rfl) v _ (by rw [Audit.deref_val, hw.1]; omega)) fun r hr => ?_
    step as ⟨a1, ha1⟩
    refine ⟨⟨k + 1, by omega, by rw [ha1, hco]; omega, ?_⟩, by rw [ha1, hco]; omega⟩
    rw [hr, Audit.deref_val, Nat.mul_succ]
    exact hv.append (hw.congr fun j hj => by rw [(pair_at hj).1, (pair_at hj).2])
  · next c =>
    have c : ¬ i.val ≤ x.val.length := by simpa using c
    obtain rfl : k = n := by omega
    exact (spec_ok _).2 hv

theorem imageOf_add (A : Mat) {x y z : ℕ → Fq} (h : ∀ g < 2816, z g = x g + y g) : imageOf A z = imageOf A y + imageOf A x := by
  have add (u v : Vec 5 Fq) : A.app (u + v) = A.app u + A.app v := by
    funext i; simp only [Mat.app, ringMul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have e1 : (both z).1 = (both y).1 + (both x).1 := funext fun k => (h _ (by have := k.isLt; omega)).trans (add_comm ..)
  have e2 : (both z).2 = (both y).2 + (both x).2 := funext fun k => (h _ (by have := k.isLt; omega)).trans (add_comm ..)
  rw [imageOf, imageOf, imageOf, e1, e2, add]; abel

variable [X : MoulinMajority.Rust.Ext]
theorem ys_spec {cls : Params} {k : Proof.Class} (hk : Audit.ClassIs cls k) {dy : alloc.vec.Vec field.Fq} {N : ℕ} {d : ℕ → Fq}
    (hd : Audit.Tab IsQ dy.val (2816 * N) d) {drawn : audit.Drawn} {lv : ℕ → ℕ} (K : Usize) (h32 : K.val ≤ 32) (hN : N ≤ 64)
    (hl : Audit.Tab (fun (x : Usize) n => x.val = n) drawn.live.val K.val lv) (low : ∀ τ, lv τ < N) {made : Slice packed.prepare.Made}
    (hK : K.val ≤ 4 * made.val.length) {x : ℕ → ℕ → Fp}
    (hm : ∀ b (hb : b < made.val.length), Audit.Tab IsP made.val[b].revealed.val 11264 fun g => x (4 * b + g / 2816) (g % 2816)) :
    attempt_round_loop2 ⟨0#usize, K⟩ dy cls drawn made (alloc.vec.Vec.new field.Fq) ⦃ y => Audit.Tab IsQ y.val (2816 * K.val)
      fun j => Audit.roundedAt k.row (x (j / 2816)) (fun _ => 0) (j % 2816) + d (2816 * lv (j / 2816) + j % 2816) ⦄ := by
  have big := usize_room
  have hco : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  unfold attempt_round_loop2
  refine Circ.span_loop _ (fun q (y : alloc.vec.Vec field.Fq) => Audit.Tab IsQ y.val (2816 * q)
    fun j => Audit.roundedAt k.row (x (j / 2816)) (fun _ => 0) (j % 2816) + d (2816 * lv (j / 2816) + j % 2816)) _ _ _ _ (by simp) (.nil _) ?_ ?_
  · intro i it it' y _ hi e I
    have hi : i.val < K.val := hi
    have ly := I.1
    simp only [attempt_round_loop2.body, e, bind_tc_ok]
    step with dist_attempts_spec as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    rw [h1] at h2
    have hb : i2.val < made.val.length := by omega
    step as ⟨md, hmd⟩
    step with dist_attempts_spec as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    rw [h3] at h4; rw [hco, h4] at h5
    have M := hmd ▸ hm _ hb
    have lM := M.1
    step as ⟨s, hs⟩
    step as ⟨sh, hsh⟩
    · simp [Slice.length, hs, hco]; omega
    have tsh : Audit.Tab IsP sh.val 2816 (x i.val) := by
      have := (M.drop i5.val).take (m := 2816) (by omega)
      rw [← hs, show s.val.take 2816 = sh.val by rw [hsh, hco]; rfl] at this
      exact this.congr fun g hg => by congr 1 <;> omega
    step with alloc.vec.from_elem_spec core.clone.CloneI64 0#i64 COORDINATES rfl as ⟨z, hz, _⟩
    refine spec_bind (Audit.rounded_spec hk sh _ tsh (e := fun _ => 0) (by
      rw [Audit.deref_val, hz, hco]; exact .replicate fun _ _ => rfl) (by simp)) fun rd hrd => ?_
    simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (to_vec_val _ _ fun _ => rfl) fun yi hyi => ?_
    refine spec_bind (Audit.tab_vec drawn.live i hl hi) fun c hc => ?_
    have := low i.val
    refine spec_bind (candidate_spec _ _ c hd.deref (by omega)) fun cd hcd => ?_
    rw [if_pos (by omega), hc] at hcd
    have ty : Audit.Tab IsQ yi.slice.val 2816 (Audit.roundedAt k.row (x i.val) fun _ => 0) := by
      rw [show yi.slice.val = yi.val from rfl, hyi, Audit.deref_val]; exact hrd
    refine spec_bind (add_into_spec (ty.1 ▸ ty) (hcd.1 ▸ hcd)) fun w hw => ?_
    rw [ty.1, hcd.1] at hw
    refine spec_bind (Check.extend_spec field.Fq.Insts.CoreCloneClone (fun _ => rfl) y _ (by
      rw [Audit.deref_val, show ({ slice := w } : alloc.vec.Vec field.Fq).val = w.val from rfl, hw.1]; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, Audit.deref_val, Nat.mul_succ]
    exact I.append (hw.congr fun j hj => by rw [(pair_at hj).1, (pair_at hj).2, if_pos (by omega)]; rfl)
  · intro it it' y e I
    simp only [attempt_round_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

omit X in
theorem live_tab {r : Broadcast G} {d : audit.Drawn} (hd : Audit.DrawnIs d t r.audited r.rows) :
    Audit.Tab (fun (x : Usize) n => x.val = n) d.live.val t.attempts (candidateOf t r) := by
  have lv : nats d.live.val = (List.range t.candidates).filter (· ∉ r.audited) := hd.live
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← nats_length, lv, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
      show ((List.range t.candidates).filter (· ∉ r.audited)).toFinset = Finset.range t.candidates \ r.audited by ext; simp,
      Finset.card_sdiff, Finset.inter_eq_left.2 (show _ ⊆ Finset.range t.candidates from hd.within), Finset.card_range, hd.card, Task.candidates]; omega
  · rw [candidateOf, ← lv, List.getD_eq_getElem _ _ (by simpa using hi)]; simp [nats]
theorem word_spec (ht : Ok t) {cls : Params} (hc : ClassReads cls (G.params t.committee)) {key : fips.PublicKey} {rho A T}
    (hk : PublicKeyIs key rho A T) {dy : alloc.vec.Vec field.Fq} {d : ℕ → Fq} (hd : Audit.Tab IsQ dy.val (2816 * t.candidates) d) {r : Broadcast G}
    {drawn : audit.Drawn} (hr : Audit.DrawnIs drawn t r.audited r.rows) (K : Usize) (hK : K.val = t.attempts) {made : Slice packed.prepare.Made}
    (hl : made.val.length = t.attempts / 4) {ρ : ℕ → ℕ → Fp}
    (hm : ∀ b (hb : b < made.val.length), Audit.Tab IsP made.val[b].revealed.val 11264 fun g => shownOf t ρ (4 * b + g / 2816) (g % 2816)) :
    attempt_round_loop2 ⟨0#usize, K⟩ dy cls drawn made (alloc.vec.Vec.new field.Fq) ⦃ y =>
      (do let v ← fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages.images key (alloc.vec.Vec.deref y)
          wire.write_values field.Fq.Insts.Moulin_majority_fullFieldScalar (alloc.vec.Vec.deref v))
        ⦃ w => bytes w.val = MoulinMajority.pack [(true, 1536 * t.attempts)] (coordinatorWord t A r d ρ) ⦄ ⦄ := by
  have F := ht.facts
  have := F.K32; have := F.Kdvd; have := F.cands_le
  have row : t.row = (G.params t.committee).row := rfl
  refine spec_mono (ys_spec (Audit.ClassReads.is hc) hd K (by omega) (by omega) (hK ▸ live_tab hr)
    (fun τ => live_lt r τ (by unfold Task.candidates; omega)) (by omega) hm) fun y hy => ?_
  rw [hK] at hy
  refine spec_bind (images_spec hk hy.deref F.K32) fun v hv => spec_mono (Check.write_q (s := alloc.vec.Vec.deref v) hv.deref (by omega)) fun w hw => ?_
  rw [hw, coordinatorWord]
  refine congrArg (fun f => MoulinMajority.pack _ (ofQ f)) (funext fun j => ?_)
  dsimp only
  rw [imageOf_add A (x := Audit.roundedAt t.row (shownOf t ρ (j / 1536)) fun _ => 0) (y := after (2816 * candidateOf t r (j / 1536)) d)
    fun g hg => by rw [after, (pair_at hg).1, (pair_at hg).2, row]; rfl, Batch.imageOf_rounded]
end Refine.MoulinMajorityFull.PackedRun
