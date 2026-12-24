import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighXY
open MoulinMajority.Check moulin_majority_full.field
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)

def xsOf (P : List field.Fp) (lists : List ℕ) (ρ : Check.Kp) :
    ℕ → List program.Claims → List Check.Kp
  | _, [] => []
  | g, r :: l => segX P lists r ρ (ρ ^ g * ρ) r.len.val ++ xsOf P lists ρ (g + r.len.val) l
def ysOf (P : List field.Fp) (lists : List ℕ) : List program.Claims → List Moulin.Fp
  | [] => []
  | r :: l => segY P lists r r.len.val ++ ysOf P lists l

theorem xsOf_snoc (P : List field.Fp) (lists : List ℕ) (ρ : Check.Kp) (r : program.Claims) :
    ∀ (l : List program.Claims) (g : ℕ), xsOf P lists ρ g (l ++ [r]) =
      xsOf P lists ρ g l ++ segX P lists r ρ (ρ ^ (g + (l.map (·.len.val)).sum) * ρ) r.len.val
  | [], g => by simp [xsOf]
  | s :: l, g => by
    simp only [List.cons_append, xsOf, List.append_assoc, xsOf_snoc P lists ρ r l, List.map_cons, List.sum_cons, Nat.add_assoc]
theorem ysOf_snoc (P : List field.Fp) (lists : List ℕ) (r : program.Claims) :
    ∀ (l : List program.Claims), ysOf P lists (l ++ [r]) = ysOf P lists l ++ segY P lists r r.len.val
  | [] => by simp [ysOf]
  | s :: l => by simp only [List.cons_append, ysOf, List.append_assoc, ysOf_snoc P lists r l]

def prods (l : List program.Claims) : ℕ := (l.map fun r => r.per.val * r.len.val).sum

theorem xsOf_len (P : List field.Fp) (lists : List ℕ) (ρ : Check.Kp) :
    ∀ (g : ℕ) (l : List program.Claims), (xsOf P lists ρ g l).length = prods l
  | _, [] => by simp [xsOf, prods]
  | g, r :: l => by simp only [xsOf, List.length_append, segX_len, xsOf_len P lists ρ _ l, prods, List.map_cons, List.sum_cons]
theorem ysOf_len (P : List field.Fp) (lists : List ℕ) :
    ∀ (l : List program.Claims), (ysOf P lists l).length = prods l
  | [] => by simp [ysOf, prods]
  | r :: l => by simp only [ysOf, List.length_append, segY_len, ysOf_len P lists l, prods, List.map_cons, List.sum_cons]
theorem prods_snoc (l : List program.Claims) (r : program.Claims) :
    prods (l ++ [r]) = prods l + r.per.val * r.len.val := by simp [prods]

theorem xy_outer_spec (c' : program.Program) (hrec : ∀ r ∈ c'.claims.val, RecOk (pts c') (c'.lists.val.map (·.val)) r)
    (hp : ∀ z ∈ pts c', FpOk z) (m4 : Array (Array U64 8#usize) 8#usize) (ρ : field.Kp) (hρ : KpOk ρ)
    (hm : ∀ c s, FpOk (cell44 m4 c s) ∧ fpOf (cell44 m4 c s) = matrixOf (coords (kpOf ρ)) c s)
    (x : secret.Secret (alloc.vec.Vec field.Kp)) (y : secret.Secret (alloc.vec.Vec field.Fp)) (N : ℕ)
    (hxv : (x : alloc.vec.Vec field.Kp).val.map kpOf = List.replicate N 0)
    (hyv : (y : alloc.vec.Vec field.Fp).val.map fpOf = List.replicate N 0)
    (hxo : ∀ z ∈ (x : alloc.vec.Vec field.Kp).val, KpOk z) (hyo : ∀ z ∈ (y : alloc.vec.Vec field.Fp).val, FpOk z)
    (hN : prods c'.claims.val ≤ N) :
    Program.weigh_loop1 ⟨0#usize, alloc.vec.Vec.len c'.claims⟩ c'.points c'.lists c'.claims x y m4 ρ 0#usize ⦃ z =>
      (∀ q ∈ (z.1 : alloc.vec.Vec field.Kp).val, KpOk q) ∧ (∀ q ∈ (z.2 : alloc.vec.Vec field.Fp).val, FpOk q) ∧
      (z.1 : alloc.vec.Vec field.Kp).val.map kpOf = xsOf (pts c') (c'.lists.val.map (·.val)) (kpOf ρ) 0 c'.claims.val ++
        List.replicate (N - prods c'.claims.val) 0 ∧
      (z.2 : alloc.vec.Vec field.Fp).val.map fpOf = ysOf (pts c') (c'.lists.val.map (·.val)) c'.claims.val ++
        List.replicate (N - prods c'.claims.val) 0 ⦄ := by
  unfold program.Program.weigh_loop1
  refine Loop.range_loop _ c'.claims.val.length (fun j (z : secret.Secret (alloc.vec.Vec field.Kp) ×
      secret.Secret (alloc.vec.Vec field.Fp) × field.Kp × Usize) =>
      z.2.2.2.val = prods (c'.claims.val.take j) ∧ KpOk z.2.2.1 ∧
      kpOf z.2.2.1 = kpOf ρ ^ ((c'.claims.val.take j).map (·.len.val)).sum * kpOf ρ ∧
      (∀ q ∈ (z.1 : alloc.vec.Vec field.Kp).val, KpOk q) ∧ (∀ q ∈ (z.2.1 : alloc.vec.Vec field.Fp).val, FpOk q) ∧
      (z.1 : alloc.vec.Vec field.Kp).val.map kpOf = xsOf (pts c') (c'.lists.val.map (·.val)) (kpOf ρ) 0
        (c'.claims.val.take j) ++ List.replicate (N - z.2.2.2.val) 0 ∧
      (z.2.1 : alloc.vec.Vec field.Fp).val.map fpOf = ysOf (pts c') (c'.lists.val.map (·.val)) (c'.claims.val.take j) ++
        List.replicate (N - z.2.2.2.val) 0) _ _ _ (by simp) (by simp)
      ⟨by simp [prods], hρ, by simp, hxo, hyo, by simpa [xsOf] using hxv, by simpa [ysOf] using hyv⟩ ?_ ?_
  · intro j it it' z hj e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    unfold program.Program.weigh_loop1.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    simp only [alloc.vec.Vec.index_slice_index]
    have hj' : j.val < alloc.vec.Vec.length c'.claims := hj
    step as ⟨rc, hrc⟩
    step as ⟨rc1, hrc1⟩
    have e1 : rc1 = rc := by rw [hrc, hrc1]
    rw [e1]
    simp only [Std.lift, bind_tc_ok]
    have hmem : rc ∈ c'.claims.val := by rw [hrc]; exact List.getElem_mem _
    have htake : c'.claims.val.take (j.val + 1) = c'.claims.val.take j.val ++ [rc] := by
      rw [hrc]; exact List.take_succ_eq_append_getElem hj
    have hpr : prods (c'.claims.val.take (j.val + 1)) ≤ prods c'.claims.val :=
      ((List.take_prefix (j.val + 1) c'.claims.val).map _).sublist.sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [htake, prods_snoc] at hpr
    have hlx : (xsOf (pts c') (c'.lists.val.map (·.val)) (kpOf ρ) 0 (c'.claims.val.take j.val)).length = z.2.2.2.val := by
      rw [xsOf_len, h1]
    have hly : (ysOf (pts c') (c'.lists.val.map (·.val)) (c'.claims.val.take j.val)).length = z.2.2.2.val := by
      rw [ysOf_len, h1]
    step with xy_mid_spec c' rc (hrec rc hmem) hp m4 ρ hm z.2.2.1 h2 z.1 z.2.1 z.2.2.2 N _ _ hlx hly h6 h7 h4 h5
      (by rw [h1]; omega) (UScalar.cast UScalarTy.Usize rc.per) (usize_of_u32 _)
      as ⟨x1, y1, pw1, pl1, k1, k2, k3, k4, k5, k6, k7⟩
    have hpl1 : pl1.val = prods (c'.claims.val.take (j.val + 1)) := by rw [k1, h1, htake, prods_snoc]
    have hNN : N - z.2.2.2.val - rc.per.val * rc.len.val = N - pl1.val := by rw [hpl1, htake, prods_snoc, h1]; omega
    refine ⟨_, rfl, hpl1, k2, ?_, k4, k5, ?_, ?_⟩
    · rw [k3, h3, htake, List.map_append, List.sum_append]; simp; ring
    · rw [k6, hNN, htake, xsOf_snoc, h3, Nat.zero_add]
    · rw [k7, hNN, htake, ysOf_snoc]
  · intro it z e ⟨h1, h2, h3, h4, h5, h6, h7⟩
    unfold program.Program.weigh_loop1.body
    simp only [Loop.next] at e
    try dsimp only
    rw [e]
    try simp only [bind_tc_ok]
    rw [List.take_length] at h1 h6 h7
    rw [h1] at h6 h7
    exact (WP.spec_ok _).2 ⟨_, rfl, h4, h5, h6, h7⟩
end Refine.MoulinMajorityFull.Prog.Round
