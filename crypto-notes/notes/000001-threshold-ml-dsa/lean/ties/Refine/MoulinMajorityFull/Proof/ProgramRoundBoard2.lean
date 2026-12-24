import Refine.MoulinMajorityFull.Proof.ProgramRoundBoard
open Moulin
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

def claimVal (p : List field.Fp) (lists : List ℕ) (r : program.Claims) (k : ℕ) : Fp :=
  ((prodSum p lists r.x r.y (r.per.val * k) (r.per.val * (k + 1)) : ℕ) : Fp) + addVal p lists r k

theorem pm_sq : P * P < 2 ^ 88 := by norm_num [P]

theorem middle_spec (c : program.Program) (r : program.Claims) (boarding : secret.Secret (alloc.vec.Vec field.Fp))
    (e per : Usize) (he : e.val = r.len.val) (hper : per.val = r.per.val) (hless : r.less.val ≤ 1)
    (hx : Reads (c.lists.val.map (·.val)) r.x 0 (r.per.val * r.len.val) (pts c).length)
    (hy : Reads (c.lists.val.map (·.val)) r.y 0 (r.per.val * r.len.val) (pts c).length)
    (hv : Reads (c.lists.val.map (·.val)) r.v 0 r.len.val (pts c).length ∨ r.v.len.val = 0)
    (hp : ∀ z ∈ pts c, FpOk z) (hb : ∀ z ∈ (boarding : alloc.vec.Vec field.Fp).val, FpOk z)
    (hroom : (boarding : alloc.vec.Vec field.Fp).val.length + r.len.val ≤ Usize.max) :
    Program.outbound_loop0_loop0 ⟨0#usize, e⟩ c.points c.follows c.received c.signs c.dealt c.taken c.wires c.nodes
      c.terms c.inputs c.maps c.floor c.lists c.bounds c.kept c.claims c.count c.products c.values c.used boarding r.x r.y r.v
      r.len r.per r.less per ⦃ b => (∀ z ∈ (b : alloc.vec.Vec field.Fp).val, FpOk z) ∧
        (b : alloc.vec.Vec field.Fp).val.map fpOf = (boarding : alloc.vec.Vec field.Fp).val.map fpOf ++
          (List.range r.len.val).map (claimVal (pts c) (c.lists.val.map (·.val)) r) ⦄ := by
  unfold Program.outbound_loop0_loop0
  refine Loop.range_loop _ r.len.val (fun j (b : secret.Secret (alloc.vec.Vec field.Fp)) =>
      (b : alloc.vec.Vec field.Fp).val.length = (boarding : alloc.vec.Vec field.Fp).val.length + j ∧
      (∀ z ∈ (b : alloc.vec.Vec field.Fp).val, FpOk z) ∧
      (b : alloc.vec.Vec field.Fp).val.map fpOf = (boarding : alloc.vec.Vec field.Fp).val.map fpOf ++
        (List.range j).map (claimVal (pts c) (c.lists.val.map (·.val)) r)) _ _ _ he (by simp) ⟨by simp, hb, by simp⟩ ?_ ?_
  · intro k it it' b hk e ⟨h1, h2, h3⟩
    unfold Program.outbound_loop0_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp only [bind_tc_ok]
    have hper32 : per.val < 2 ^ 32 := by rw [hper]; scalar_tac
    have hk32 : k.val + 1 < 2 ^ 32 := by have := r.len.hBounds; scalar_tac
    have hpk : per.val * (k.val + 1) ≤ r.per.val * r.len.val := by rw [hper]; exact Nat.mul_le_mul_left _ hk
    have hbig : per.val * (k.val + 1) < 2 ^ 64 := by
      calc per.val * (k.val + 1) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hper32 hk32
        _ = 2 ^ 64 := by norm_num
    have hpl : r.per.val * r.len.val < 2 ^ 32 := by
      rcases Nat.eq_zero_or_pos (r.per.val * r.len.val) with z | z
      · rw [z]; norm_num
      · have := (hx (r.per.val * r.len.val - 1) (Nat.zero_le _) (by omega)).1
        have := r.x.len.hBounds
        simp only [UScalarTy.numBits] at this
        omega
    have umax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have hm0 : per.val * k.val ≤ Usize.max := by
      have : per.val * k.val ≤ per.val * (k.val + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hm1 : per.val * (k.val + 1) ≤ Usize.max := by omega
    step as ⟨i10, h10⟩
    step as ⟨i11, h11⟩
    step as ⟨i12, h12⟩
    have hab : i10.val ≤ i12.val := by rw [h10, h12, h11]; exact Nat.mul_le_mul_left _ (by omega)
    have hxr : Reads (c.lists.val.map (·.val)) r.x i10.val i12.val (c.points : alloc.vec.Vec field.Fp).val.length :=
      fun t a b => hx t (Nat.zero_le _) (by rw [h12, h11] at b; omega)
    have hyr : Reads (c.lists.val.map (·.val)) r.y i10.val i12.val (c.points : alloc.vec.Vec field.Fp).val.length :=
      fun t a b => hy t (Nat.zero_le _) (by rw [h12, h11] at b; omega)
    have hper' : r.per.val < 2 ^ 32 := by rw [← hper]; exact hper32
    have hlen : i12.val - i10.val = per.val := by rw [h10, h12, h11]; rw [Nat.mul_add, Nat.mul_one]; omega
    have h120 : per.val * (P * P) < 2 ^ 120 :=
      calc per.val * (P * P) < 2 ^ 32 * 2 ^ 88 := Nat.mul_lt_mul'' hper32 pm_sq
        _ = 2 ^ 120 := by norm_num
    have z0 : (0#u128).val = 0 := rfl
    have hs0 : (0#u128).val + (i12.val - i10.val) * (P * P) < 2 ^ 128 := by rw [hlen, z0]; omega
    have hpc : ∀ z ∈ (c.points : alloc.vec.Vec field.Fp).val, z.val < P := fun z hz => hp z hz
    step with inner_spec as ⟨sm, hsm⟩
    have hle := prodSum_le (c.points : alloc.vec.Vec field.Fp).val (c.lists.val.map (·.val)) r.x r.y i10.val i12.val hpc
    have hsm120 : sm.val < 2 ^ 120 := by
      have h' := hle
      rw [hlen] at h'
      rw [hsm, Nat.zero_add]
      exact lt_of_le_of_lt h' h120
    step with fp_reduce_sum_spec as ⟨f, hf1, hf2⟩
    have hvr : Reads (c.lists.val.map (·.val)) r.v k.val (k.val + 1) (pts c).length ∨ r.v.len.val = 0 :=
      hv.imp (fun h t a b => h t (Nat.zero_le _) (by omega)) id
    step with added_spec c r k as ⟨g, hg1, hg2⟩
    step with fp_add_spec as ⟨q, hq1, hq2⟩
    simp only [secret.SecretVec.push, secret.SecretVec.room, bind_tc_ok]
    have hlb : (b : alloc.vec.Vec field.Fp).val.length < Usize.max := by rw [h1]; omega
    step with alloc.vec.Vec.push_spec as ⟨nb, hnb⟩
    refine ⟨nb, rfl, by simp [hnb, h1]; omega, fun z hz => ?_, ?_⟩
    · rw [hnb, List.mem_append] at hz
      rcases hz with hz | hz
      · exact h2 z hz
      · simp only [List.mem_singleton] at hz; rw [hz]; exact hq1
    · rw [hnb, List.map_append, h3, List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, hq2, hf2, hg2, claimVal, hsm, Nat.zero_add, h10, h12, h11, hper]
      rfl
  · intro it b e ⟨h1, h2, h3⟩
    unfold Program.outbound_loop0_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    simp [h3]
    exact h2

end Refine.MoulinMajorityFull.Prog.Round
