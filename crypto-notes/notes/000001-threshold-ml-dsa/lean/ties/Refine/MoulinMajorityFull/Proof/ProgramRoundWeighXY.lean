import Refine.MoulinMajorityFull.Proof.FieldKp
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
open Moulin MoulinMajority.Check moulin_majority_full.field moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

def ptv (P : List field.Fp) (i : ℕ) : Moulin.Fp := fpOf (P.getD i 0#u64)

theorem set_boundary {α : Type} (A : List α) (z v : α) (k : ℕ) :
    (A ++ List.replicate (k + 1) z).set A.length v = A ++ [v] ++ List.replicate k z := by
  rw [List.replicate_succ, List.set_append_right _ _ (le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc]
  rfl
theorem set_step {α β : Type} [Zero β] (g : α → β) (l : List α) (A : List β) (k : ℕ) (v : α)
    (h : l.map g = A ++ List.replicate (k + 1) 0) : (l.set A.length v).map g = A ++ [g v] ++ List.replicate k 0 := by
  rw [List.map_set, h, set_boundary]
theorem vec_set_val {α : Type} (v : alloc.vec.Vec α) (i : Usize) (x : α) : (alloc.vec.Vec.set v i x).val = v.val.set i.val x := by
  simp [alloc.vec.Vec.set]

theorem xy_inner_spec (c' : program.Program) (w w1 : program.Wires) (a b : Usize) (hab : a.val ≤ b.val)
    (hx : Reads (c'.lists.val.map (·.val)) w a.val b.val (pts c').length)
    (hy : Reads (c'.lists.val.map (·.val)) w1 a.val b.val (pts c').length)
    (hp : ∀ z ∈ pts c', FpOk z) (power : field.Kp) (hpw : KpOk power)
    (x : secret.Secret (alloc.vec.Vec field.Kp)) (y : secret.Secret (alloc.vec.Vec field.Fp))
    (place : Usize) (N : ℕ) (PX : List Check.Kp) (PY : List Moulin.Fp)
    (hPX : PX.length = place.val) (hPY : PY.length = place.val)
    (hxv : (x : alloc.vec.Vec field.Kp).val.map kpOf = PX ++ List.replicate (N - place.val) 0)
    (hyv : (y : alloc.vec.Vec field.Fp).val.map fpOf = PY ++ List.replicate (N - place.val) 0)
    (hxo : ∀ z ∈ (x : alloc.vec.Vec field.Kp).val, KpOk z) (hyo : ∀ z ∈ (y : alloc.vec.Vec field.Fp).val, FpOk z)
    (hN : place.val + (b.val - a.val) ≤ N) :
    Program.weigh_loop1_loop0_loop0 ⟨a, b⟩ c'.points c'.lists x y power place w w1 ⦃ z =>
      z.2.2.val = place.val + (b.val - a.val) ∧
      (∀ q ∈ (z.1 : alloc.vec.Vec field.Kp).val, KpOk q) ∧ (∀ q ∈ (z.2.1 : alloc.vec.Vec field.Fp).val, FpOk q) ∧
      (z.1 : alloc.vec.Vec field.Kp).val.map kpOf = PX ++ ((List.range (b.val - a.val)).map fun t =>
        ptv (pts c') ((wv w).get (c'.lists.val.map (·.val)) (a.val + t)) • kpOf power) ++
        List.replicate (N - place.val - (b.val - a.val)) 0 ∧
      (z.2.1 : alloc.vec.Vec field.Fp).val.map fpOf = PY ++ ((List.range (b.val - a.val)).map fun t =>
        ptv (pts c') ((wv w1).get (c'.lists.val.map (·.val)) (a.val + t))) ++
        List.replicate (N - place.val - (b.val - a.val)) 0 ⦄ := by
  unfold program.Program.weigh_loop1_loop0_loop0
  set φx : ℕ → Check.Kp := fun t =>
    ptv (pts c') ((wv w).get (c'.lists.val.map (·.val)) (a.val + t)) • kpOf power with hφx
  set φy : ℕ → Moulin.Fp := fun t => ptv (pts c') ((wv w1).get (c'.lists.val.map (·.val)) (a.val + t)) with hφy
  refine Loop.range_loop _ b.val (fun j (z : secret.Secret (alloc.vec.Vec field.Kp) ×
      secret.Secret (alloc.vec.Vec field.Fp) × Usize) =>
      a.val ≤ j ∧ z.2.2.val = place.val + (j - a.val) ∧
      (∀ q ∈ (z.1 : alloc.vec.Vec field.Kp).val, KpOk q) ∧ (∀ q ∈ (z.2.1 : alloc.vec.Vec field.Fp).val, FpOk q) ∧
      (z.1 : alloc.vec.Vec field.Kp).val.map kpOf = PX ++ ((List.range (j - a.val)).map φx) ++
        List.replicate (N - place.val - (j - a.val)) 0 ∧
      (z.2.1 : alloc.vec.Vec field.Fp).val.map fpOf = PY ++ ((List.range (j - a.val)).map φy) ++
        List.replicate (N - place.val - (j - a.val)) 0) _ _ _ rfl hab
      ⟨le_rfl, by simp, hxo, hyo, by simpa using hxv, by simpa using hyv⟩ ?_ ?_
  · intro j it it' z hj e ⟨ha, h1, h2, h3, h4, h5⟩
    unfold program.Program.weigh_loop1_loop0_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    simp only [deref_eq, deref_mut_eq, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    obtain ⟨x1, x2, x3, x4⟩ := hx j.val ha hj
    obtain ⟨y1, y2, y3, y4⟩ := hy j.val ha hj
    have hdl : (alloc.vec.Vec.deref c'.lists).val = c'.lists.val := by simp [alloc.vec.Vec.deref]
    have x3' : w.listed.val ≠ 0 → w.at.val + j.val < (alloc.vec.Vec.deref c'.lists).val.length := fun e => by
      simpa [hdl] using x3 e
    have y3' : w1.listed.val ≠ 0 → w1.at.val + j.val < (alloc.vec.Vec.deref c'.lists).val.length := fun e => by
      simpa [hdl] using y3 e
    step with wire_spec as ⟨wx, hwx⟩
    simp only [hdl] at hwx
    have hwx' : wx.val < alloc.vec.Vec.length c'.points := by rw [hwx]; exact x4
    step with alloc.vec.Vec.index_usize_spec as ⟨f, hf⟩
    have hfo : FpOk f := hp f (by rw [hf]; exact List.getElem_mem _)
    step with kp_scale_spec as ⟨f1, hf1a, hf1b⟩
    have hxl : (z.1 : alloc.vec.Vec field.Kp).val.length = N := by
      have := congrArg List.length h4; simp at this; omega
    have hyl : (z.2.1 : alloc.vec.Vec field.Fp).val.length = N := by
      have := congrArg List.length h5; simp at this; omega
    have hpl : z.2.2.val < alloc.vec.Vec.length (z.1 : alloc.vec.Vec field.Kp) := by
      show z.2.2.val < (z.1 : alloc.vec.Vec field.Kp).val.length
      rw [hxl, h1]; omega
    have hpl' : z.2.2.val < alloc.vec.Vec.length (z.2.1 : alloc.vec.Vec field.Fp) := by
      show z.2.2.val < (z.2.1 : alloc.vec.Vec field.Fp).val.length
      rw [hyl, h1]; omega
    step as ⟨xo, backx, hxo1, hbx⟩
    step with wire_spec as ⟨wy, hwy⟩
    simp only [hdl] at hwy
    have hwy' : wy.val < alloc.vec.Vec.length c'.points := by rw [hwy]; exact y4
    step with alloc.vec.Vec.index_usize_spec as ⟨f2, hf2⟩
    have hf2o : FpOk f2 := hp f2 (by rw [hf2]; exact List.getElem_mem _)
    step as ⟨yo, backy, hyo1, hby⟩
    step as ⟨place1, hp1⟩
    have e1 : j.val + 1 - a.val = (j.val - a.val) + 1 := by omega
    have e2 : N - place.val - (j.val - a.val) = (N - place.val - (j.val + 1 - a.val)) + 1 := by omega
    rw [e2] at h4 h5
    have hA : (PX ++ (List.range (j.val - a.val)).map φx).length = z.2.2.val := by simp [hPX, h1]
    have hB : (PY ++ (List.range (j.val - a.val)).map φy).length = z.2.2.val := by simp [hPY, h1]
    have ga : a.val + (j.val - a.val) = j.val := by omega
    refine ⟨_, rfl, by omega, by rw [hp1, h1]; omega, ?_, ?_, ?_, ?_⟩
    · intro q hq
      rw [hbx, vec_set_val] at hq
      rcases List.mem_or_eq_of_mem_set hq with hq | hq
      · exact h2 q hq
      · rw [hq]; exact hf1a
    · intro q hq
      rw [hby, vec_set_val] at hq
      rcases List.mem_or_eq_of_mem_set hq with hq | hq
      · exact h3 q hq
      · rw [hq]; exact hf2o
    · have hv : kpOf f1 = φx (j.val - a.val) := by
        rw [hf1b, hφx]
        show fpOf f • kpOf power = ptv (pts c') ((wv w).get (c'.lists.val.map (·.val)) (a.val + (j.val - a.val))) • kpOf power
        rw [ga, ptv, List.getD_eq_getElem _ _ x4, hf]
        simp only [hwx]
        rfl
      rw [hbx, vec_set_val, ← hA, set_step kpOf _ _ _ _ h4, e1, List.range_succ, List.map_append, hv]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
    · have hv : fpOf f2 = φy (j.val - a.val) := by
        rw [hφy]
        show fpOf f2 = ptv (pts c') ((wv w1).get (c'.lists.val.map (·.val)) (a.val + (j.val - a.val)))
        rw [ga, ptv, List.getD_eq_getElem _ _ y4, hf2]
        simp only [hwy]
        rfl
      rw [hby, vec_set_val, ← hB, set_step fpOf _ _ _ _ h5, e1, List.range_succ, List.map_append, hv]
      simp only [List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
  · intro it z e ⟨ha, h1, h2, h3, h4, h5⟩
    unfold program.Program.weigh_loop1_loop0_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5⟩

def segX (P : List field.Fp) (lists : List ℕ) (r : program.Claims) (ρ pw : Check.Kp)
    (k : ℕ) : List Check.Kp :=
  (List.range k).flatMap fun kk => (List.range r.per.val).map fun t => ptv P ((wv r.x).get lists (r.per.val * kk + t)) • (ρ ^ kk * pw)
def segY (P : List field.Fp) (lists : List ℕ) (r : program.Claims) (k : ℕ) : List Moulin.Fp :=
  (List.range k).flatMap fun kk => (List.range r.per.val).map fun t => ptv P ((wv r.y).get lists (r.per.val * kk + t))
theorem segX_succ (P : List field.Fp) (lists : List ℕ) (r : program.Claims) (ρ pw : Check.Kp)
    (k : ℕ) : segX P lists r ρ pw (k + 1) = segX P lists r ρ pw k ++
      (List.range r.per.val).map (fun t => ptv P ((wv r.x).get lists (r.per.val * k + t)) • (ρ ^ k * pw)) := by
  simp only [segX, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem segY_succ (P : List field.Fp) (lists : List ℕ) (r : program.Claims) (k : ℕ) :
    segY P lists r (k + 1) = segY P lists r k ++ (List.range r.per.val).map (fun t => ptv P ((wv r.y).get lists (r.per.val * k + t))) := by
  simp only [segY, List.range_succ, List.flatMap_append, List.flatMap_singleton]
theorem segX_len (P : List field.Fp) (lists : List ℕ) (r : program.Claims) (ρ pw : Check.Kp)
    (k : ℕ) : (segX P lists r ρ pw k).length = r.per.val * k := by
  induction k with
  | zero => simp [segX]
  | succ k ih => simp only [segX, List.range_succ, List.flatMap_append] at ih ⊢; simp [ih]; ring
theorem segY_len (P : List field.Fp) (lists : List ℕ) (r : program.Claims) (k : ℕ) :
    (segY P lists r k).length = r.per.val * k := by
  induction k with
  | zero => simp [segY]
  | succ k ih => simp only [segY, List.range_succ, List.flatMap_append] at ih ⊢; simp [ih]; ring

theorem under_matrix_spec (b : field.Kp) (m4 : Array (Array U64 8#usize) 8#usize) (ρ : field.Kp) (hb : KpOk b)
    (hm : ∀ c s, FpOk (cell44 m4 c s) ∧ fpOf (cell44 m4 c s) = matrixOf (Check.coords (kpOf ρ)) c s) :
    field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar b m4 ⦃ q => KpOk q ∧ kpOf q = kpOf ρ * kpOf b ⦄ := by
  refine spec_mono (kp_under_spec b m4 hb fun c s => (hm c s).1) ?_
  rintro q ⟨hq, hv⟩
  refine ⟨hq, kp_ext fun c => ?_⟩
  rw [hv c, Run.vals4_mul', ← kp_matrix_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [(hm c s).2]

theorem xy_mid_spec (c' : program.Program) (r : program.Claims) (hok : RecOk (pts c') (c'.lists.val.map (·.val)) r)
    (hp : ∀ z ∈ pts c', FpOk z) (m4 : Array (Array U64 8#usize) 8#usize) (ρ : field.Kp)
    (hm : ∀ c s, FpOk (cell44 m4 c s) ∧ fpOf (cell44 m4 c s) = matrixOf (Check.coords (kpOf ρ)) c s)
    (power : field.Kp) (hpw : KpOk power)
    (x : secret.Secret (alloc.vec.Vec field.Kp)) (y : secret.Secret (alloc.vec.Vec field.Fp))
    (place : Usize) (N : ℕ) (PX : List Check.Kp) (PY : List Moulin.Fp)
    (hPX : PX.length = place.val) (hPY : PY.length = place.val)
    (hxv : (x : alloc.vec.Vec field.Kp).val.map kpOf = PX ++ List.replicate (N - place.val) 0)
    (hyv : (y : alloc.vec.Vec field.Fp).val.map fpOf = PY ++ List.replicate (N - place.val) 0)
    (hxo : ∀ z ∈ (x : alloc.vec.Vec field.Kp).val, KpOk z) (hyo : ∀ z ∈ (y : alloc.vec.Vec field.Fp).val, FpOk z)
    (hN : place.val + r.per.val * r.len.val ≤ N) (per : Usize) (hper : per.val = r.per.val) :
    Program.weigh_loop1_loop0 ⟨0#usize, UScalar.cast UScalarTy.Usize r.len⟩ c'.points c'.lists x y m4 power place r.x r.y per
      ⦃ z => z.2.2.2.val = place.val + r.per.val * r.len.val ∧ KpOk z.2.2.1 ∧
        kpOf z.2.2.1 = kpOf ρ ^ r.len.val * kpOf power ∧
        (∀ q ∈ (z.1 : alloc.vec.Vec field.Kp).val, KpOk q) ∧ (∀ q ∈ (z.2.1 : alloc.vec.Vec field.Fp).val, FpOk q) ∧
        (z.1 : alloc.vec.Vec field.Kp).val.map kpOf = PX ++ segX (pts c') (c'.lists.val.map (·.val)) r (kpOf ρ)
          (kpOf power) r.len.val ++ List.replicate (N - place.val - r.per.val * r.len.val) 0 ∧
        (z.2.1 : alloc.vec.Vec field.Fp).val.map fpOf = PY ++ segY (pts c') (c'.lists.val.map (·.val)) r r.len.val ++
          List.replicate (N - place.val - r.per.val * r.len.val) 0 ⦄ := by
  unfold program.Program.weigh_loop1_loop0
  obtain ⟨q1, q2, q3, q4⟩ := hok
  have hlen : (UScalar.cast UScalarTy.Usize r.len).val = r.len.val := usize_of_u32 _
  refine Loop.range_loop _ r.len.val (fun k (z : secret.Secret (alloc.vec.Vec field.Kp) ×
      secret.Secret (alloc.vec.Vec field.Fp) × field.Kp × Usize) =>
      z.2.2.2.val = place.val + r.per.val * k ∧ KpOk z.2.2.1 ∧ kpOf z.2.2.1 = kpOf ρ ^ k * kpOf power ∧
      (∀ q ∈ (z.1 : alloc.vec.Vec field.Kp).val, KpOk q) ∧ (∀ q ∈ (z.2.1 : alloc.vec.Vec field.Fp).val, FpOk q) ∧
      (z.1 : alloc.vec.Vec field.Kp).val.map kpOf = PX ++ segX (pts c') (c'.lists.val.map (·.val)) r (kpOf ρ)
        (kpOf power) k ++ List.replicate (N - place.val - r.per.val * k) 0 ∧
      (z.2.1 : alloc.vec.Vec field.Fp).val.map fpOf = PY ++ segY (pts c') (c'.lists.val.map (·.val)) r k ++
        List.replicate (N - place.val - r.per.val * k) 0) _ _ _ hlen (by simp)
      ⟨by simp, hpw, by simp, hxo, hyo, by simpa [segX] using hxv, by simpa [segY] using hyv⟩ ?_ ?_
  · intro k it it' z hk e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    unfold program.Program.weigh_loop1_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    have hpl : r.per.val * r.len.val < 2 ^ 32 := by
      rcases Nat.eq_zero_or_pos (r.per.val * r.len.val) with z0 | z0
      · rw [z0]; norm_num
      · have := (q2 (r.per.val * r.len.val - 1) (Nat.zero_le _) (by omega)).1
        have := r.x.len.hBounds
        simp only [UScalarTy.numBits] at this
        omega
    have hk1 : r.per.val * (k.val + 1) ≤ r.per.val * r.len.val := Nat.mul_le_mul_left _ hk
    have hk0 : r.per.val * k.val ≤ r.per.val * (k.val + 1) := Nat.mul_le_mul_left _ (by omega)
    have umax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
    have hm0 : per.val * k.val ≤ Usize.max := by rw [hper]; omega
    step as ⟨i, hi⟩
    have hk32 : k.val + 1 ≤ Usize.max := by have := r.len.hBounds; simp only [UScalarTy.numBits] at this; omega
    step as ⟨i1, hi1⟩
    have hm1 : per.val * i1.val ≤ Usize.max := by rw [hper, hi1]; omega
    step as ⟨i2, hi2⟩
    have hii : i.val ≤ i2.val := by rw [hi, hi2, hi1]; exact Nat.mul_le_mul_left _ (by omega)
    have hkk : r.per.val * (k.val + 1) = r.per.val * k.val + r.per.val := by ring
    have hdiff : i2.val - i.val = r.per.val := by rw [hi, hi2, hi1, hper, Nat.mul_add, Nat.mul_one]; omega
    have hrx : Reads (c'.lists.val.map (·.val)) r.x i.val i2.val (pts c').length :=
      fun t a b => q2 t (Nat.zero_le _) (by rw [hi2, hi1, hper] at b; omega)
    have hry : Reads (c'.lists.val.map (·.val)) r.y i.val i2.val (pts c').length :=
      fun t a b => q3 t (Nat.zero_le _) (by rw [hi2, hi1, hper] at b; omega)
    have hl6 : (PX ++ segX (pts c') (c'.lists.val.map (·.val)) r (kpOf ρ) (kpOf power) k.val).length = z.2.2.2.val := by
      rw [List.length_append, segX_len, hPX, h1]
    have hl7 : (PY ++ segY (pts c') (c'.lists.val.map (·.val)) r k.val).length = z.2.2.2.val := by
      rw [List.length_append, segY_len, hPY, h1]
    have hNN : N - place.val - r.per.val * k.val = N - z.2.2.2.val := by rw [h1]; omega
    rw [hNN] at h6 h7
    step with xy_inner_spec c' r.x r.y i i2 hii hrx hry hp z.2.2.1 h2 z.1 z.2.1 z.2.2.2 N _ _ hl6 hl7 h6 h7 h4 h5
      (by rw [hdiff, h1]; omega) as ⟨x1, y1, pl1, hr1, hr2, hr3, hr4, hr5⟩
    step with under_matrix_spec z.2.2.1 m4 ρ h2 hm as ⟨pw1, hpw1, hpw2⟩
    refine ⟨_, rfl, by rw [hr1, hdiff, h1]; ring, hpw1, by rw [hpw2, h3]; ring, hr2, hr3, ?_, ?_⟩
    · rw [hr4, hdiff]
      have e3 : N - z.2.2.2.val - r.per.val = N - place.val - r.per.val * (k.val + 1) := by rw [h1]; ring_nf; omega
      rw [e3, segX_succ]
      simp only [List.append_assoc]
      congr 2
      congr 1
      refine List.map_congr_left fun t _ => ?_
      rw [hi, hper, h3]
    · rw [hr5, hdiff]
      have e3 : N - z.2.2.2.val - r.per.val = N - place.val - r.per.val * (k.val + 1) := by rw [h1]; ring_nf; omega
      rw [e3, segY_succ]
      simp only [List.append_assoc]
      congr 2
      congr 1
      refine List.map_congr_left fun t _ => ?_
      rw [hi, hper]
  · intro it z e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    unfold program.Program.weigh_loop1_loop0.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5, h6, h7⟩
end Refine.MoulinMajorityFull.Prog.Round
