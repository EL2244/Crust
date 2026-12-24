import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.ProgramBase
import Refine.MoulinMajorityFull.Proof.ProgramRoundBase
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

theorem times_spec (a b : field.Fp) : field.Fp.times a b ⦃ r => r.val = a.val * b.val ⦄ := by
  unfold field.Fp.times
  simp only [Std.lift, bind_tc_ok]
  have ha : a.val < 2 ^ 64 := by scalar_tac
  have hb : b.val < 2 ^ 64 := by scalar_tac
  have e1 : (UScalar.cast UScalarTy.U128 a).val = a.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (UScalar.cast UScalarTy.U128 b).val = b.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
  have : a.val * b.val < 2 ^ 128 := by
    calc a.val * b.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by norm_num
  step*

def Reads (lists : List ℕ) (w : program.Wires) (a b n : ℕ) : Prop :=
  ∀ t, a ≤ t → t < b → t < w.len.val ∧ (w.listed.val = 0 → w.at.val + w.step.val * t < 2 ^ 32) ∧
    (w.listed.val ≠ 0 → w.at.val + t < lists.length) ∧ (wv w).get lists t < n
def prodSum (p : List field.Fp) (lists : List ℕ) (x y : program.Wires) (a b : ℕ) : ℕ :=
  ∑ t ∈ Ico a b, (p.getD ((wv x).get lists t) 0#u64).val * (p.getD ((wv y).get lists t) 0#u64).val
theorem prodSum_le (p : List field.Fp) (lists : List ℕ) (x y : program.Wires) (a b : ℕ) (hp : ∀ z ∈ p, z.val < P) :
    prodSum p lists x y a b ≤ (b - a) * (P * P) := by
  have h (i : ℕ) : (p.getD i 0#u64).val ≤ P := by
    rw [List.getD_eq_getElem?_getD]
    cases e : p[i]? with
    | none => simp
    | some z => exact (hp z (List.mem_of_getElem? e)).le
  unfold prodSum
  calc _ ≤ ∑ t ∈ Ico a b, P * P := sum_le_sum fun t _ => Nat.mul_le_mul (h _) (h _)
    _ = (b - a) * (P * P) := by simp

@[simp] theorem deref_eq {T : Type} (W : secret.Wipe T) (s : secret.Secret T) :
    secret.Secret.Insts.CoreOpsDerefDeref.deref W s = ok s := rfl
@[simp] theorem secret_new_eq {T : Type} (W : secret.Wipe T) (x : T) : secret.Secret.new W x = ok x := rfl

theorem inner_spec (p : secret.Secret (alloc.vec.Vec field.Fp)) (lists : alloc.vec.Vec Wire) (x y : program.Wires)
    (a b : Usize) (sum : U128) (hab : a.val ≤ b.val)
    (hx : Reads (lists.val.map (·.val)) x a.val b.val (p : alloc.vec.Vec field.Fp).val.length)
    (hy : Reads (lists.val.map (·.val)) y a.val b.val (p : alloc.vec.Vec field.Fp).val.length)
    (hp : ∀ z ∈ (p : alloc.vec.Vec field.Fp).val, z.val < P) (hs : sum.val + (b.val - a.val) * (P * P) < 2 ^ 128) :
    Program.outbound_loop0_loop0_loop0 ⟨a, b⟩ p lists x y sum ⦃ s =>
      s.val = sum.val + prodSum (p : alloc.vec.Vec field.Fp).val (lists.val.map (·.val)) x y a.val b.val ⦄ := by
  unfold Program.outbound_loop0_loop0_loop0
  refine Loop.range_loop _ b.val (fun j s => a.val ≤ j ∧ s.val = sum.val + prodSum (p : alloc.vec.Vec field.Fp).val (lists.val.map (·.val)) x y a.val j)
    _ _ _ rfl hab ⟨le_rfl, by simp [prodSum]⟩ ?_ ?_
  · intro i it it' s hi e ⟨ha, hI⟩
    unfold Program.outbound_loop0_loop0_loop0.body
    simp only [Loop.next] at e
    dsimp only
    rw [e]
    simp only [bind_tc_ok]
    obtain ⟨x1, x2, x3, x4⟩ := hx i.val ha hi
    obtain ⟨y1, y2, y3, y4⟩ := hy i.val ha hi
    have hdl : (alloc.vec.Vec.deref lists).val = lists.val := by simp [alloc.vec.Vec.deref]
    have x3' : x.listed.val ≠ 0 → x.at.val + i.val < (alloc.vec.Vec.deref lists).val.length := fun e => by simpa [hdl] using x3 e
    have y3' : y.listed.val ≠ 0 → y.at.val + i.val < (alloc.vec.Vec.deref lists).val.length := fun e => by simpa [hdl] using y3 e
    step with wire_spec as ⟨wx, hwx⟩
    step with wire_spec as ⟨wy, hwy⟩
    simp only [hdl] at hwx hwy
    simp only [deref_eq, bind_tc_ok]
    have hx' : wx.val < (p : alloc.vec.Vec field.Fp).val.length := by rw [hwx]; exact x4
    have hy' : wy.val < (p : alloc.vec.Vec field.Fp).val.length := by rw [hwy]; exact y4
    step with alloc.vec.Vec.index_usize_spec as ⟨f, hf⟩
    step with alloc.vec.Vec.index_usize_spec as ⟨f1, hf1⟩
    step with times_spec as ⟨t, ht⟩
    have bf : f.val < P := hp f (by rw [hf]; exact List.getElem_mem _)
    have bf1 : f1.val < P := hp f1 (by rw [hf1]; exact List.getElem_mem _)
    have hle := prodSum_le (p : alloc.vec.Vec field.Fp).val (lists.val.map (·.val)) x y a.val i.val hp
    have hfm : f.val * f1.val ≤ P * P := Nat.mul_le_mul bf.le bf1.le
    have hib : (i.val - a.val) * (P * P) + P * P ≤ (b.val - a.val) * (P * P) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hlt : s.val + t.val < 2 ^ 128 := by rw [hI, ht]; omega
    simp only [Std.lift, bind_tc_ok, WP.spec_ok]
    refine ⟨_, rfl, by omega, ?_⟩
    have gf : f.val = ((p : alloc.vec.Vec field.Fp).val.getD ((wv x).get (lists.val.map (·.val)) i.val) 0#u64).val := by
      rw [hf, ← hwx, List.getD_eq_getElem _ _ hx']
    have gf1 : f1.val = ((p : alloc.vec.Vec field.Fp).val.getD ((wv y).get (lists.val.map (·.val)) i.val) 0#u64).val := by
      rw [hf1, ← hwy, List.getD_eq_getElem _ _ hy']
    have sz : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
    rw [core.num.U128.wrapping_add_val_eq, Nat.mod_eq_of_lt (by rw [sz]; exact hlt), hI, ht, prodSum, prodSum,
      Finset.sum_Ico_succ_top ha, gf, gf1, add_assoc]
  · intro it s e ⟨ha, hI⟩
    unfold Program.outbound_loop0_loop0_loop0.body
    simp only [Loop.next] at e
    dsimp only
    rw [e]
    simp [hI]

def addVal (p : List field.Fp) (lists : List ℕ) (r : program.Claims) (k : ℕ) : Fp :=
  if r.v.len.val = 0 then 0 else
    let x := fpOf (p.getD ((wv r.v).get lists k) 0#u64)
    if r.less.val = 1 then -x else x

theorem added_spec (c : program.Program) (r : program.Claims) (k : Usize) (hless : r.less.val ≤ 1)
    (hr : Reads (c.lists.val.map (·.val)) r.v k.val (k.val + 1) (pts c).length ∨ r.v.len.val = 0)
    (hp : ∀ z ∈ pts c, FpOk z) :
    c.added r k ⦃ f => FpOk f ∧ fpOf f = addVal (pts c) (c.lists.val.map (·.val)) r k.val ⦄ := by
  unfold program.Program.added
  by_cases e0 : r.v.len.val = 0
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [e0]; rfl))]
    simp [addVal, e0, fpOf, FpOk, field.Fp.ZERO]
  · have e0' : ¬ r.v.len = 0#u32 := fun x => e0 (by rw [x]; rfl)
    rw [if_neg e0']
    have hR := hr.resolve_right e0
    obtain ⟨a1, a2, a3, a4⟩ := hR k.val le_rfl (Nat.lt_succ_self _)
    have hdl : (alloc.vec.Vec.deref c.lists).val = c.lists.val := by simp [alloc.vec.Vec.deref]
    have a3' : r.v.listed.val ≠ 0 → r.v.at.val + k.val < (alloc.vec.Vec.deref c.lists).val.length := fun e => by simpa [hdl] using a3 e
    by_cases e1 : r.less.val = 0
    · rw [if_pos (UScalar.eq_of_val_eq (by rw [e1]; rfl))]
      simp only [deref_eq, bind_tc_ok]
      step with wire_spec as ⟨w, hw⟩
      simp only [hdl] at hw
      have hw' : w.val < (pts c).length := by rw [hw]; exact a4
      have hw'' : w.val < alloc.vec.Vec.length (c.points : alloc.vec.Vec field.Fp) := hw'
      step with alloc.vec.Vec.index_usize_spec as ⟨f, hf⟩
      have gf : f = (pts c).getD w.val 0#u64 := by rw [hf, List.getD_eq_getElem _ _ hw']; rfl
      refine ⟨hp f (by rw [gf, List.getD_eq_getElem _ _ hw']; exact List.getElem_mem _), ?_⟩
      simp only [addVal, e0, if_false, e1, zero_ne_one, gf, hw]
    · have e1' : ¬ r.less = 0#u32 := fun x => e1 (by rw [x]; rfl)
      have e2 : r.less.val = 1 := by omega
      rw [if_neg e1']
      simp only [deref_eq, bind_tc_ok]
      step with wire_spec as ⟨w, hw⟩
      simp only [hdl] at hw
      have hw' : w.val < (pts c).length := by rw [hw]; exact a4
      have hw'' : w.val < alloc.vec.Vec.length (c.points : alloc.vec.Vec field.Fp) := hw'
      step with alloc.vec.Vec.index_usize_spec as ⟨f, hf⟩
      have gf : f = (pts c).getD w.val 0#u64 := by rw [hf, List.getD_eq_getElem _ _ hw']; rfl
      have hf' : FpOk f := hp f (by rw [gf, List.getD_eq_getElem _ _ hw']; exact List.getElem_mem _)
      step with fp_neg_spec as ⟨g, hg1, hg2⟩
      refine ⟨hg1, ?_⟩
      simp only [addVal, e0, if_false, e2, if_true, hg2, gf, hw]

end Refine.MoulinMajorityFull.Prog.Round
