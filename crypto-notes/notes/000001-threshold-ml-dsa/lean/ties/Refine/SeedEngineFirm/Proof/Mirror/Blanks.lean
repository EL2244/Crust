import Refine.SeedEngineFirm.Statement.Mirror
import Refine.SeedEngineFirm.Proof.Loops
import Refine.SeedEngine.Proof.Plan.Vecs
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Zeros, copies and empty lists -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
namespace Mirror

theorem blank {T : Type} (N : Usize) (inst : core.default.Default T) (z : T) (h : inst.default = ok z) :
    core.default.DefaultArray.default N inst = ok (Array.repeat N z) := by
  simp [core.default.DefaultArray.default, h]
theorem nats_zero {ty : UScalarTy} {z : UScalar ty} (h : z.val = 0) (n i : ℕ) : (nats (List.replicate n z))[i]! = 0 := by
  simp only [nats, List.map_replicate, h, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl
theorem under_zero (h n : ℕ) : Under h (List.replicate n 0#u64) := fun x hx => by rw [List.eq_of_mem_replicate hx]; simp
theorem zero_wide {d m c h : ℕ} {n : Usize} {l : alloc.vec.Vec U64} (e : l.val = List.replicate (m * c) 0#u64) (h1 : 1 ≤ n.val) (h2 : n.val ≤ h)
    (h3 : h ≤ 41) (h4 : m = 1 → h = n.val) : IsVec d m (.Z n) c (.Wide l) (.two h (List.replicate c 0)) := by
  refine ⟨⟨n, rfl, h1, h2, h3, h4⟩, by simp [e], e ▸ under_zero _ _, ?_⟩
  simp only [pointsZ, e, nats_zero (z := 0#u64) rfl, along, Nat.cast_zero, zero_mul, Finset.sum_const_zero, List.map_const', List.length_range]
/-- Zeros of a ring. Those modulo 2^n read as zeros in all widths. -/
theorem zeros_spec (W : Words64) (ring : Ring) (count m : Usize) (d : ℕ) (hm : m.val ≤ 8) (h : RingOk ring) (hs : Served ring)
    (hc : count.val < 2 ^ 48) : firm.mirror.zeros ring count m ⦃ r => IsVec d m.val ring count.val r (.zero ring count.val) ∧
      ∀ n, ring = .Z n → ∃ l, r = .Wide l ∧ l.val = List.replicate (m.val * count.val) 0#u64 ⦄ := by
  have := umax W
  have := Nat.mul_le_mul_right count.val hm
  rcases h.cases with rfl | rfl | rfl | rfl | ⟨n, rfl, h1, h2⟩ | ⟨n, rfl, h1, h2⟩ | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [firm.mirror.zeros, Vec.zero, reduceCtorEq, false_imp_iff, implies_true, and_true, k.K.Insts.CoreDefaultDefault.default,
      fq.F.Insts.CoreDefaultDefault.default, lam.Lam.Insts.CoreDefaultDefault.default, large.Six.Insts.CoreDefaultDefault.default,
      fp.P.Insts.CoreDefaultDefault.default, blank _ core.default.DefaultU32 0#u32 rfl, blank _ core.default.DefaultU64 0#u64 rfl, bind_tc_ok]
  · step as ⟨i, hi⟩
    have hi : i.val = (count.val + 63) / 64 := hi
    have := Nat.mul_le_mul hm (show i.val ≤ 2 ^ 48 by omega)
    step as ⟨j, hj⟩
    refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, ?_⟩
    rw [hv, hj, hi]; exact Planes.zero ..
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], fun x hx => ?_, by simp [hv, res]⟩
    rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], ?_⟩
    simp [hv, elsK, elK, wide, nats, Nat.ofDigits, digits]
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], fun x hx y hy => ?_, ?_⟩
    · rw [hv] at hx; rw [List.eq_of_mem_replicate hx, Array.repeat_val] at hy; rw [List.eq_of_mem_replicate hy]; decide
    · simp [hv, elsF, elF, fOf, nats]
  · step as ⟨j, hj⟩
    refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ?_
    rw [hj] at hv
    exact ⟨zero_wide hv h1 le_rfl h2 fun _ => rfl, fun _ _ => ⟨v, rfl, hv⟩⟩
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨⟨n, rfl, rfl, h1, h2⟩, by simp [hv], fun x hx => ?_, ?_⟩
    · rw [hv] at hx; rw [List.eq_of_mem_replicate hx, lam.Lam.ZERO, Array.repeat_val]; exact under_zero _ _
    · simp only [hv, List.map_replicate, elL, lam.Lam.ZERO, Array.repeat_val, nats_zero (z := 0#u64) rfl, along, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero]
  · exact absurd rfl hs.1
  · exact absurd rfl hs.2
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], fun x hx => ?_, by simp [hv, Large.resP]⟩
    rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], fun x hx y hy => ?_, ?_⟩
    · rw [hv] at hx; rw [List.eq_of_mem_replicate hx, Array.repeat_val] at hy; rw [List.eq_of_mem_replicate hy]; decide
    · simp only [hv, Large.elsSix, List.map_replicate, Large.elSix, Large.sixFrom, Array.repeat_val, nats_zero (z := 0#u64) rfl, Nat.cast_zero,
        zero_mul, Finset.sum_const_zero]
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], fun x hx => ?_, by simp [hv, resS]⟩
    rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; decide
  · refine spec_bind (fromElem_spec _ _ rfl _) fun v hv => (spec_ok _).2 ⟨rfl, by simp [hv], fun x hx y hy => ?_, ?_⟩
    · rw [hv] at hx; rw [List.eq_of_mem_replicate hx, Array.repeat_val] at hy; rw [List.eq_of_mem_replicate hy]; decide
    · simp [hv, elsP, elP, pOf, nats]
theorem copy_eq (d : store.Data) : firm.mirror.copy d = ok (match d with | .Six _ => .None | d => d) := by
  cases d <;> simp only [firm.mirror.copy] <;> rw [vecClone_eq _ fun _ => rfl, bind_tc_ok]
theorem copy_same {d : store.Data} (h : ∀ l, d ≠ .Six l) : firm.mirror.copy d = ok d := by
  rw [copy_eq]; cases d <;> first | rfl | exact absurd rfl (h _)
theorem nothing_spec (n : Usize) : firm.probe.nothing n ⦃ r => r.val = List.replicate n.val .None ⦄ := by
  unfold firm.probe.nothing firm.probe.nothing_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec store.Data) => v.val = List.replicate k .None) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have : v.val.length = i.val := by simp [hv]
    simp only [firm.probe.nothing_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    exact ⟨_, rfl, by rw [hw, hv, List.replicate_succ']⟩
  · intro it it' v e hv
    simp only [firm.probe.nothing_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

end Mirror

theorem blanks_holds : Blanks := fun W => ⟨fun ring count m hm h hs hc d _ _ =>
  spec_mono (Mirror.zeros_spec W ring count m d (by rcases hm with (h | h | h) | h <;> omega) h hs hc) fun _ h => h.1, Mirror.copy_eq, Mirror.nothing_spec⟩

end Refine.SeedEngineFirm.Proof
