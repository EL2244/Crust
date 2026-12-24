import Refine.MoulinMajorityFull.Proof.PackedCheckFirstPart
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstRun
import Refine.MoulinMajorityFull.Proof.PackedCheckOmegaAll
open MoulinMajority MoulinMajority.Packed moulin_majority_full.field
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

theorem first_part_spec {G : Setup} (t : MoulinMajority.Task G) (hk0 : 0 < t.slots) (hk : t.slots ≤ 256) {Self : Type} {I : packed.claims.Reveals Self}
    {s : Self} {V : View} (hS : ShowsLaw I s V) (hsq : ∀ sh < V.shows, V.kind sh = .square → 0 < V.pairs sh)
    {r : Kp} {ρ σ : Check.Kp} (hr : Check.Is4 r ρ)
    {factors : Slice Kp} (hf : Check.Tab Check.Is4 factors.val t.slots fun s => σ ^ (s + 1))
    {slots : Slice field.Fp} (hs : ∀ y ∈ slots.val, FpOk y) (hsl : slots.val.map fpOf = slotPts t.slots)
    {a : U64} {x : ℕ} (ha : FpOk a) (hax : fpOf a = (x : Moulin.Fp)) (length : Usize)
    (hlen : (Run.of t.slots (polysPerUnit t) ρ σ V).x.length + 1 + polysPerUnit t ≤ length.val) (hbig : length.val < 2 ^ 31)
    (hbc : (Run.of t.slots (polysPerUnit t) ρ σ V).claims < 2 ^ 31) (hkb : t.slots * (Run.of t.slots (polysPerUnit t) ρ σ V).claims < 2 ^ 31) :
    packed.claims.first_part I s r factors slots a length ⦃ fp =>
      Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fp.x).val length.val ((Run.of t.slots (polysPerUnit t) ρ σ V).x' (polysPerUnit t)) ∧
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from fp.y).val length.val (Run.of t.slots (polysPerUnit t) ρ σ V).y' ∧
      fp.at.val = (Run.of t.slots (polysPerUnit t) ρ σ V).y.length + 1 ∧
      Check.Tab Check.Is4 fp.tail.val (polysPerUnit t) (fun i => mixWeight t ρ σ i x) ∧
      Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fp.z).val 1 (fun _ => (Run.of t.slots (polysPerUnit t) ρ σ V).z) ∧
      Check.Is4 fp.top (ρ ^ (Run.of t.slots (polysPerUnit t) ρ σ V).claims) ⦄ := by
  have hfl := hf.len
  have hK : factors.len.val = t.slots := by simp [hfl]
  have hS256 : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  have hxy := run_len (k := t.slots) (c := polysPerUnit t) (ρ := ρ) (σ := σ) V
  have hbig' := Audit.usize_big
  have z0 := zF_is
  unfold packed.claims.first_part
  step as ⟨c, ec⟩
  have hc : c.val = polysPerUnit t := by rw [ec, hK, hS256]; rfl
  have hcpos : 0 < polysPerUnit t := c_pos hk0
  simp only [secret.Secret.new, zero_eq, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ zF c clone_zF as ⟨v2, ev2, _⟩
  step with matrix_of_spec hr as ⟨mx, hmx⟩
  obtain ⟨nsh, ensh, hnsh⟩ := spec_imp_exists hS.shows
  simp only [ensh, bind_tc_ok]
  set q := Run.of t.slots (polysPerUnit t) ρ σ V with hq
  have h0 : RunIs c.val ρ Run.init (alloc.vec.Vec.with_capacity Kp length) (alloc.vec.Vec.with_capacity U64 length)
      zF r zF 0#u64 v2 0#usize := by
    refine ⟨by simpa [alloc.vec.Vec.with_capacity, Run.init] using Check.Tab.nil (R := Check.Is4) _,
      by simpa [alloc.vec.Vec.with_capacity, Run.init] using Check.Tab.nil (R := Check.IsP) _, ⟨z0.1, by simp [z0.2, Run.init]⟩,
      ⟨hr.1, by simp [hr.2, Run.init]⟩, rfl, ?_, rfl, ⟨z0.1, by simp [z0.2, Run.init]⟩⟩
    rw [show (show alloc.vec.Vec Kp from v2).val = List.replicate c.val zF from ev2]
    exact Check.Tab.replicate fun i _ => ⟨z0.1, by simp [z0.2, Run.init]⟩
  have hcU : c.val = polysPerUnit t := hc
  obtain ⟨o, eo, ho1, ho2, ho3, ho4, ho5, ho6⟩ := spec_imp_exists (shows_loop (σ := σ) hS hr hk0 hf hK (by omega) hmx hsq
    (by rw [hcU, ← hq]; omega) (by rw [hcU, ← hq, ← hxy]; omega) (by rw [hcU, ← hq]; exact hbc) (by rw [hcU, ← hq]; exact hkb)
    ⟨z0.1, z0.2⟩ h0 hnsh)
  rw [hcU, ← hq] at ho1 ho2 ho3 ho4 ho5 ho6
  simp only [eo, bind_tc_ok]
  obtain ⟨x1, y1, rest, z, cl, mixes1⟩ := o
  dsimp only at ho1 ho2 ho3 ho4 ho5 ho6 ⊢
  have hx1l : x1.val.length = q.x.length := ho1.len
  have hy1l : y1.val.length = q.y.length := ho2.len
  step with Audit.secret_push _ x1 rest (by omega) as ⟨x2, ex2⟩
  step with Audit.secret_push _ y1 field.Fp.ONE (by omega) as ⟨y2, ey2⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have one := fp_one
  have hx2 : Check.Tab Check.Is4 (show alloc.vec.Vec Kp from x2).val (q.x.length + 1) (q.x' (polysPerUnit t)) := by
    rw [show (show alloc.vec.Vec Kp from x2).val = x1.val ++ [rest] from ex2]
    refine (ho1.congr fun e he => ?_).push ⟨ho3.1, ?_⟩
    · unfold Run.x'; rw [if_pos he]
    · unfold Run.x'; rw [if_neg (lt_irrefl _), if_pos rfl, ho3.2]
  have hy2 : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from y2).val (q.y.length + 1) q.y' := by
    rw [show (show alloc.vec.Vec field.Fp from y2).val = y1.val ++ [field.Fp.ONE] from ey2]
    refine (ho2.congr fun e he => ?_).push ⟨one.1, ?_⟩
    · unfold Run.y'; rw [if_pos he]
    · unfold Run.y'; rw [if_neg (lt_irrefl _), if_pos rfl, one.2]
  have hm6 : Check.Tab Check.Is4 (show alloc.vec.Vec Kp from mixes1).val c.val q.mixes := by rw [hcU]; exact ho6
  step with tail_loop hm6 hx2 hy2
    (fun i hi => by unfold Run.x'; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega)
    (fun i hi => by unfold Run.y'; rw [if_neg (by omega), if_neg (by omega)]) (by omega) (by omega) as ⟨x3, y3, hx3, hy3⟩
  have hx3l : x3.val.length = q.x.length + 1 + c.val := hx3.len
  have hy3l : y3.val.length = q.y.length + 1 + c.val := hy3.len
  have hle : alloc.vec.Vec.len x3 ≤ length := (UScalar.le_equiv _ _).2 (by simp [hx3l]; omega)
  simp only [massert, secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
  rw [if_pos hle, bind_tc_ok]
  step with alloc.vec.Vec.resize_spec _ x3 length zF clone_zF as ⟨v6, hv6⟩
  step with alloc.vec.Vec.resize_spec field.Fp.Insts.CoreCloneClone y3 length field.Fp.ZERO rfl as ⟨v8, hv8⟩
  step with omega_spec t hk0 hk hr hf hs hsl ha hax as ⟨v9, hv9⟩
  simp only [lift, bind_tc_ok]
  step with power_spec r hr.1 cl as ⟨f, hf1, ef⟩
  have hcP : c.val = polysPerUnit t := hcU
  refine ⟨?_, ?_, ?_, hv9, ?_, ⟨hf1, by rw [ef, hr.2, ho5]⟩⟩
  · have e6 : v6.val = x3.val ++ List.replicate (length.val - x3.val.length) zF := by
      rw [hv6]; simp [List.resize]; rw [hx3l]; omega
    rw [e6, hx3l]
    have h := hx3.append (Check.Tab.replicate (R := Check.Is4) (n := length.val - (q.x.length + 1 + c.val))
      (f := fun i => q.x' (polysPerUnit t) (q.x.length + 1 + c.val + i)) (x := zF) fun i _ =>
        ⟨z0.1, by rw [z0.2]; unfold Run.x'; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩)
    rwa [show q.x.length + 1 + c.val + (length.val - (q.x.length + 1 + c.val)) = length.val by omega] at h
  · have e8 : v8.val = y3.val ++ List.replicate (length.val - y3.val.length) field.Fp.ZERO := by
      rw [hv8]; simp [List.resize]; rw [hy3l]; omega
    rw [e8, hy3l]
    have h := hy3.append (Check.Tab.replicate (R := Check.IsP) (n := length.val - (q.y.length + 1 + c.val))
      (f := fun i => q.y' (q.y.length + 1 + c.val + i)) (x := field.Fp.ZERO) fun i _ =>
        ⟨fp_zero.1, by rw [fp_zero.2]; unfold Run.y'; rw [if_neg (by omega), if_neg (by omega)]⟩)
    rwa [show q.y.length + 1 + c.val + (length.val - (q.y.length + 1 + c.val)) = length.val by omega] at h
  · simp [ey2, hy1l]
  · show Check.Tab Check.Is4 (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [z] (by simp)))).val 1 fun _ => q.z
    have hzv : (alloc.slice.Slice.into_vec (Array.to_slice (Array.make 1#usize [z] (by simp)))).val = [z] := rfl
    rw [hzv]
    refine ⟨rfl, fun i hi => ?_⟩
    have : i = 0 := by simpa using hi
    subst this
    exact ho4
end Refine.MoulinMajorityFull.Packed
