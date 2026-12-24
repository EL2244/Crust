import Mathlib
import AllFunctions
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Finset BigOperators

namespace RandomizedEncoding
open Matrix
section bp
variable {N : ℕ}
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) F
/-- strictly upper triangular part -/
def up (A : Mat N) : Mat N := fun i j => if i < j then A i j else 0
lemma up_add (A B : Mat N) : up (A + B) = up A + up B := by
  ext i j; simp only [up, Matrix.add_apply]; split_ifs <;> simp
lemma up_up (A : Mat N) : up (up A) = up A := by
  ext i j; simp only [up]; split_ifs <;> simp
lemma up_mul (A B : Mat N) : up (up A * up B) = up A * up B := by
  ext i j
  by_cases h : i < j
  · simp only [up, if_pos h]
  · rw [up, if_neg h, Matrix.mul_apply]
    refine (sum_eq_zero fun k _ => ?_).symm
    simp only [up]; split_ifs with a b
    · exact absurd (a.trans b) h
    all_goals simp
lemma up_det (A : Mat N) : (1 + up A).det = 1 := by
  rw [det_of_upperTriangular]
  · simp [up]
  · intro i j h
    have h : j < i := h
    simp [up, h.ne', h.le]
lemma up_unit (A : Mat N) : IsUnit (1 + up A).det := by simp [up_det]
abbrev BT (N : ℕ) := Mat N × (Fin N → F) × (Fin N → F)
/-- Schur complement m - u (1+A)⁻¹ b -/
noncomputable def sch (v : BT N × F) : F := v.2 - v.1.2.1 ⬝ᵥ (1 + up v.1.1)⁻¹ *ᵥ v.1.2.2
def bsg (v c : BT N) : BT N :=
  (c.1 + up v.1 + up c.1 * up v.1, v.2.1 + c.2.1 ᵥ* (1 + up v.1),
    (1 + up c.1) *ᵥ (v.2.2 + (1 + up v.1) *ᵥ c.2.2))
/-- the perfect degree-3 encoding (the matrix multiplied on both sides by random unitriangular matrices), in block form -/
def benc (v : BT N × F) (c : BT N) : BT N × F :=
  (bsg v.1 c, v.2 + c.2.1 ⬝ᵥ v.1.2.2 + v.1.2.1 ⬝ᵥ c.2.2 + c.2.1 ⬝ᵥ (1 + up v.1.1) *ᵥ c.2.2)
lemma bsg1 (v c : BT N) : 1 + up (bsg v c).1 = (1 + up c.1) * (1 + up v.1) := by
  simp only [bsg, up_add, up_up, up_mul]; noncomm_ring
lemma bcorrect (v : BT N × F) (c : BT N) : sch (benc v c) = sch v := by
  have e : (1 + up (bsg v.1 c).1)⁻¹ *ᵥ (bsg v.1 c).2.2 = (1 + up v.1.1)⁻¹ *ᵥ v.1.2.2 + c.2.2 := by
    rw [bsg1, Matrix.mul_inv_rev]
    simp only [bsg]
    rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (up_unit _), mulVec_add, mulVec_mulVec,
      nonsing_inv_mul _ (up_unit _), one_mulVec]
  simp only [sch, benc, e]
  simp only [bsg, add_dotProduct, dotProduct_add, ← dotProduct_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ (up_unit _), one_mulVec]
  ring
lemma bsg_bij (v : BT N) : (bsg v).Bijective := Finite.injective_iff_bijective.1 fun c c' h => by
  have u := fun A : Mat N => (isUnit_iff_isUnit_det _).2 (up_unit A)
  have a : up c.1 = up c'.1 := by
    have := bsg1 v c
    rw [h, bsg1] at this
    exact (add_left_cancel ((u _).mul_right_cancel this)).symm
  simp only [bsg, Prod.mk.injEq, a, add_left_inj, add_right_inj] at h
  exact Prod.ext h.1 (Prod.ext (vecMul_injective_of_isUnit (u _) h.2.1)
    (mulVec_injective_of_isUnit (u _) (add_left_cancel (mulVec_injective_of_isUnit (u _) h.2.2))))
theorem bpEnc : IsRE (sch (N := N)) benc 0 :=
  ⟨⟨sch, bcorrect⟩, BT N, inferInstance, inferInstance,
    fun o c => (c, o + c.2.1 ⬝ᵥ (1 + up c.1)⁻¹ *ᵥ c.2.2), fun v =>
    Close.bij _ (bsg_bij v.1) fun c => Prod.ext rfl (by
      rw [← bcorrect v c]; exact (sub_add_cancel _ _).symm)⟩

lemma cubsum {I : Type} (s : Finset I) : ∀ (X : Type) [AddCommGroup X]
    (x y z : I → X → F) (m : X → F), (∀ i, Aff (x i)) → (∀ i, Aff (y i)) → (∀ i, Aff (z i)) →
    Quad m → Made (fun v => ∑ i ∈ s, x i v * y i v * z i v + m v) #s #s 1 := by
  classical
  induction s using Finset.induction with
  | empty => intro X _ x y z m _ _ _ q; simpa using Made.self (b := 1) q (by simp)
  | insert a s ha ih =>
    intro X _ x y z m hx hy hz q
    have f : Aff (Prod.fst : X × F → X) := by fun_prop
    have g : Aff (Prod.snd : X × F → F) := by fun_prop
    have := Made.comp (a := 1) (gadd.subst fun v =>
      (x a v * y a v * z a v, ∑ i ∈ s, x i v * y i v * z i v, m v)) (by simp)
      ((Made.cub ((hx a).comp f) ((hy a).comp f) ((hz a).comp f) g.quad).concat
        (ih _ _ _ _ _ (fun i => (hx i).comp f) (fun i => (hy i).comp f) (fun i => (hz i).comp f)
          ((q.comp f).add g.quad)))
    simp only [sum_insert ha, card_insert_of_notMem ha]
    convert this using 1 <;> ring

variable {X : Type} [AddCommGroup X]
lemma up_aff {A : X → Mat N} (h : ∀ i j, Aff fun x => A x i j) (i j) : Aff fun x => up (A x) i j := by
  simp only [up]; split_ifs
  exacts [h i j, .const 0]
/-- If entry j of b + (1+A)r is a sum over I of products of two affine forms, plus an affine form,
then (N+1)·N·|I| gadgets encode the Schur complement. -/
theorem sch2 {I : Type} [Fintype I] {A : X → Mat N} {u b : X → Fin N → F} {m : X → F}
    (hA : ∀ i j, Aff fun x => A x i j) (hu : Aff u) (hm : Quad m)
    (ξ η : Fin N → I → X × (Fin N → F) → F) (ζ : Fin N → X × (Fin N → F) → F)
    (hξ : ∀ j k, Aff (ξ j k)) (hη : ∀ j k, Aff (η j k)) (hζ : ∀ j, Aff (ζ j))
    (hw : ∀ x r j, (b x + (1 + up (A x)) *ᵥ r : Fin N → F) j = ∑ k, ξ j k (x, r) * η j k (x, r) + ζ j (x, r)) :
    Made (fun x => sch ((A x, u x, b x), m x)) ((N + 1) * N * Fintype.card I)
      (N ^ 2 + 2 * N + (N + 1) * N * Fintype.card I) ((N + 1) ^ 2) := by
  have f : Aff (Prod.fst : X × BT N → X) := by fun_prop
  have π : Aff fun p : X × BT N => (p.1, p.2.2.2) := by fun_prop
  have a := up_aff (X := X × BT N) (A := fun p => A p.1) fun i j => (hA i j).comp f
  have r0 : ∀ i j, Aff fun p : X × BT N => p.2.1 i j := fun i j a b => by simp
  have r := up_aff r0
  have a1 : ∀ i j, Aff fun p : X × BT N => (1 + up (A p.1)) i j := fun i j => (Aff.const _).add (a i j)
  have r1 : ∀ i j, Aff fun p : X × BT N => (1 + up p.2.1) i j := fun i j => (Aff.const _).add (r i j)
  have h1 := Made.self (W := Fin N → Fin N → F) (b := N ^ 2) (f := fun (p : X × BT N) i j =>
    p.2.1 i j + up (A p.1) i j + ∑ k, up p.2.1 i k * up (A p.1) k j) (.pi fun i => .pi fun j =>
      .add ((r0 i j).add (a i j)).quad (.sum _ fun k => .mul (r i k) (a k j)))
    (by simp [← pow_mul, sq])
  have h2 := Made.self (b := N) (f := fun (p : X × BT N) j =>
    u p.1 j + ∑ k, p.2.2.1 k * (1 + up (A p.1)) k j) (.pi fun j =>
      .add (Aff.quad (by fun_prop)) (.sum _ fun k => .mul (by fun_prop) (a1 k j))) (by simp)
  have h3 := Made.pi N _ _ _ _ fun i => cubsum (univ : Finset (Fin N × I)) (X × BT N) _ _ _
    (fun p => ∑ k, (1 + up p.2.1) i k * ζ k (p.1, p.2.2.2)) (fun k => r1 i k.1)
    (fun k => (hξ k.1 k.2).comp π) (fun k => (hη k.1 k.2).comp π)
    (.sum _ fun k => .mul (r1 i k) ((hζ k).comp π))
  have h4 := cubsum (univ : Finset (Fin N × I)) (X × BT N) (fun k p => p.2.2.1 k.1) _ _
    (fun p => m p.1 + ∑ k, p.2.2.1 k * ζ k (p.1, p.2.2.2) + ∑ k, u p.1 k * p.2.2.2 k) (by fun_prop)
    (fun k => (hξ k.1 k.2).comp π) (fun k => (hη k.1 k.2).comp π) (.add (.add (hm.comp f)
      (.sum _ fun k => .mul (by fun_prop) ((hζ k).comp π)))
      (.sum _ fun k => .mul (by fun_prop) (by fun_prop)))
  have h := (h1.concat (h2.concat h3)).concat h4
  have c : Fintype.card (Mat N) = 2 ^ N ^ 2 := by
    rw [← Fintype.card_congr (Matrix.of (m := Fin N) (n := Fin N) (α := F))]; simp [← pow_mul, sq]
  have e : ∀ p : X × BT N, benc ((A p.1, u p.1, b p.1), m p.1) p.2 =
      ((fun i j => p.2.1 i j + up (A p.1) i j + ∑ k, up p.2.1 i k * up (A p.1) k j,
        fun j => u p.1 j + ∑ k, p.2.2.1 k * (1 + up (A p.1)) k j,
        fun i => ∑ k : Fin N × I, (1 + up p.2.1) i k.1 * ξ k.1 k.2 (p.1, p.2.2.2) *
            η k.1 k.2 (p.1, p.2.2.2) + ∑ k, (1 + up p.2.1) i k * ζ k (p.1, p.2.2.2)),
        ∑ k : Fin N × I, p.2.2.1 k.1 * ξ k.1 k.2 (p.1, p.2.2.2) * η k.1 k.2 (p.1, p.2.2.2) +
          (m p.1 + ∑ k, p.2.2.1 k * ζ k (p.1, p.2.2.2) + ∑ k, u p.1 k * p.2.2.2 k)) := fun p => by
    have w := funext (hw p.1 p.2.2.2)
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))) ?_
    · simp only [benc, bsg]
      rw [w]
      simp only [mulVec, dotProduct, mul_add, sum_add_distrib, mul_sum, Fintype.sum_prod_type,
        mul_assoc]
    · simp only [benc]
      rw [add_right_comm, add_assoc (m p.1), ← dotProduct_add, w]
      simp only [dotProduct, mul_add, sum_add_distrib, mul_sum, Fintype.sum_prod_type, mul_assoc]
      ring
  have := Made.comp (a := N ^ 2 + 2 * N) (bpEnc.subst fun x => ((A x, u x, b x), m x))
    (by simp [c]; ring) (h.congr id id (fun p => (e p).symm) e)
  convert this using 1 <;> simp <;> ring
/-- the general case: every entry of A is affine -/
theorem sch3 {A : X → Mat N} {u b : X → Fin N → F} {m : X → F}
    (hA : ∀ i j, Aff fun x => A x i j) (hu : Aff u) (hb : Aff b) (hm : Quad m) :
    Made (fun x => sch ((A x, u x, b x), m x)) ((N + 1) * N ^ 2)
      (N ^ 2 + 2 * N + (N + 1) * N ^ 2) ((N + 1) ^ 2) := by
  have := sch2 (I := Fin N) (b := b) hA hu hm (fun j k p => (1 + up (A p.1)) j k) (fun _ k p => p.2 k)
    (fun j p => b p.1 j) (fun j k => (Aff.const _).add
      (up_aff (A := fun p : X × (Fin N → F) => A p.1) (fun i j => (hA i j).comp (by fun_prop)) j k))
    (by fun_prop) (by fun_prop) fun x r j => by simp [mulVec, dotProduct, add_comm]
  simpa [mul_assoc, sq] using this
end bp

open Matrix
section bpPaths
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
lemma pow_paths (A : Mat N) (t : Fin N) : ∀ (k : ℕ) (s : Fin N), (A ^ k) s t =
    ∑ p : Fin (k + 1) → Fin N, if p 0 = s ∧ p (Fin.last k) = t then
      ∏ i : Fin k, A (p i.castSucc) (p i.succ) else 0
  | 0, s => by
    rw [← (Equiv.funUnique (Fin 1) (Fin N)).symm.sum_comp]
    simp [one_apply, ite_and]
  | k + 1, s => by
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type, pow_succ', mul_apply]
    simp only [pow_paths A t k, Fin.consEquiv_apply, mul_sum]
    rw [sum_comm, sum_comm (f := fun (a : Fin N) (q : Fin (k + 1) → Fin N) => _)]
    refine sum_congr rfl fun q _ => ?_
    simp [ite_and, Fin.prod_univ_succ, ← Fin.succ_last, ← Fin.succ_castSucc, Fin.consEquiv]
lemma no_long {k : ℕ} (p : Fin (k + 1) → Fin N) (h : ∀ i : Fin k, p i.castSucc < p i.succ) :
    k < N := by
  simpa using Fintype.card_le_of_injective p (Fin.strictMono_iff_lt_succ.2 h).injective
lemma up_inv (A : Mat N) : (1 + up A)⁻¹ = ∑ k ∈ range N, up A ^ k := by
  have z : up A ^ N = 0 := by
    ext s t
    rw [pow_paths]
    refine sum_eq_zero fun p _ => ite_eq_right_iff.2 fun _ => ?_
    by_contra c
    exact lt_irrefl _ (no_long p fun i => by
      by_contra d; exact c (prod_eq_zero (mem_univ i) (if_neg d)))
  refine inv_eq_right_inv ?_
  rw [show 1 + up A = 1 - up A by ext; simp [CharTwo.sub_eq_add], mul_neg_geom_sum, z, sub_zero]

/-- parity branching program: a DAG on Fin N (topologically sorted, edges i<j); an edge is absent,
labelled 1, or labelled by a literal 'x_k = β' -/
structure BP (ι : Type) (N : ℕ) where
  s : Fin N
  t : Fin N
  lab : Fin N → Fin N → Option (Option (ι × ZMod 2))
def BP.on (G : BP ι N) (x : ι → ZMod 2) (i j : Fin N) : Prop :=
  i < j ∧ (G.lab i j = some none ∨ ∃ k, G.lab i j = some (some (k, x k)))
/-- s-t paths (any number k of edges) in the subgraph switched on by x -/
def BP.paths (G : BP ι N) (x : ι → ZMod 2) : Set (Σ k : ℕ, Fin (k + 1) → Fin N) :=
  {p | p.2 0 = G.s ∧ p.2 (Fin.last p.1) = G.t ∧ ∀ i : Fin p.1, G.on x (p.2 i.castSucc) (p.2 i.succ)}
noncomputable def BP.eval (G : BP ι N) (x : ι → ZMod 2) : ZMod 2 := (G.paths x).ncard
def BP.mat (G : BP ι N) (x : ι → F) : Mat N := fun i j => match G.lab i j with
  | none => 0
  | some none => 1
  | some (some l) => x l.1 + (l.2 + 1)
open Classical in
lemma BP.paths_eq (G : BP ι N) (x : ι → F) : G.paths x = ↑((range N).sigma fun k =>
    (univ : Finset (Fin (k + 1) → Fin N)).filter fun p => p 0 = G.s ∧ p (Fin.last k) = G.t ∧
      ∀ i : Fin k, G.on x (p i.castSucc) (p i.succ)) := by
  ext p
  simp only [BP.paths, Set.mem_setOf_eq, mem_coe, mem_sigma, mem_range, mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨no_long p.2 fun i => (h.2.2 i).1, h⟩, fun h => h.2⟩
theorem BP.finite (G : BP ι N) (x : ι → F) : (G.paths x).Finite := by
  rw [G.paths_eq]; exact finite_toSet _
lemma BP.eval_eq (G : BP ι N) (x : ι → F) :
    G.eval x = sch ((G.mat x, Pi.single G.s 1, Pi.single G.t 1), 0) := by
  classical
  have e : ∀ i j, up (G.mat x) i j = if G.on x i j then 1 else 0 := fun i j => by
    by_cases c : i < j <;> rcases h : G.lab i j with _ | _ | ⟨k, β⟩ <;>
      simp [up, BP.on, BP.mat, c, h, (by decide : ∀ u v : F, u + (v + 1) = if v = u then 1 else 0)]
  simp only [BP.eval, G.paths_eq, Set.ncard_coe_finset, card_sigma, card_filter, sch, up_inv]
  simp [CharTwo.neg_eq, Matrix.sum_apply, pow_paths, e, prod_boole, ite_and, -sum_boole]
lemma BP.made (G : BP ι N) :
    Made G.eval ((N + 1) * N ^ 2) (N ^ 2 + 2 * N + (N + 1) * N ^ 2) ((N + 1) ^ 2) := by
  rw [funext G.eval_eq]
  refine sch3 (fun i j => ?_) (.const _) (.const _) (Aff.const _).quad
  simp only [BP.mat]
  rcases G.lab i j with _ | _ | ⟨k, β⟩ <;> fun_prop
/-- k output bits, error 2^-s, coins and outputs polynomial in (k, N, s) -/
theorem bp_poly (s k : ℕ) (G : Fin k → BP ι N) :
    ∃ a b, Deg2RE (fun x i => (G i).eval x) (1 / 2 ^ s) a b ∧
      a + b ≤ 21 * k * (N + 1) ^ 3 * (s + 1 + Nat.clog 2 (k * (N + 1) ^ 3)) ^ 2 := by
  have hc := Nat.le_pow_clog one_lt_two (k * (N + 1) ^ 3)
  generalize Nat.clog 2 (k * (N + 1) ^ 3) = c at *
  have a1 : (N + 1) * N ^ 2 ≤ (N + 1) ^ 3 := by rw [pow_succ' _ 2]; gcongr; omega
  have h := Made.pi k _ _ _ _ fun i => (G i).made
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  obtain ⟨a, b, h, l⟩ := h.size s c ((Nat.mul_le_mul_left k a1).trans hc)
  refine ⟨a, b, h.final, l.trans ?_⟩
  have ht : 1 ≤ (s + 1 + c) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (s + 1 + c) ^ 2 = t at *
  have a2 : N ^ 2 + 2 * N + (N + 1) * N ^ 2 + (N + 1) ^ 2 ≤ 3 * (N + 1) ^ 3 * t :=
    le_trans (by nlinarith [Nat.zero_le N, sq_nonneg N]) (Nat.le_mul_of_pos_right _ ht)
  nlinarith [Nat.mul_le_mul_left k a2, Nat.mul_le_mul_left (k * t) a1]
/-- sanity: the path 0→1→2→3→4 with labels x_i = 1 computes the degree-4 monomial -/
theorem bp_example (x : Fin 4 → ZMod 2) : (⟨0, 4, fun i j => if h : j.1 = i.1 + 1 then
    some (some (⟨i.1, by omega⟩, 1)) else none⟩ : BP (Fin 4) 5).eval x = x 0 * x 1 * x 2 * x 3 := by
  rw [BP.eval_eq, sch, up_inv]; revert x; decide +kernel

/-- A deterministic branching program with inner nodes Fin N. Node j tests an affine form of the input
and moves to a larger node or to a sink, which is named by the output bit. -/
structure DBP (ι : Type) (N : ℕ) where
  test : Fin N → (ι → ZMod 2) → ZMod 2
  aff : ∀ j, Aff (test j)
  next : Fin N → ZMod 2 → Fin N ⊕ ZMod 2
  fwd : ∀ j c k, next j c = .inl k → j < k
/-- the output of the walk that starts at node j -/
def DBP.run (G : DBP ι N) (x : ι → ZMod 2) (j : Fin N) : ZMod 2 :=
  match h : G.next j (G.test j x) with
  | .inl k => G.run x k
  | .inr o => o
termination_by N - j
decreasing_by have := G.fwd _ _ _ h; have := k.2; omega
def DBP.mat (G : DBP ι N) (x : ι → F) : Mat N :=
  fun j k => if G.next j (G.test j x) = .inl k then 1 else 0
def DBP.acc (G : DBP ι N) (x : ι → F) (j : Fin N) : F := (G.next j (G.test j x)).elim 0 id
lemma DBP.row (G : DBP ι N) (x : ι → F) (r : Fin N → F) (j) :
    (G.acc x + (1 + up (G.mat x)) *ᵥ r : Fin N → F) j =
      r j + (G.next j (G.test j x)).elim r id := by
  have e : up (G.mat x) = G.mat x := by
    ext i k
    simp only [up, DBP.mat]
    split_ifs with a b c
    · rfl
    · rfl
    · exact absurd (G.fwd _ _ _ c) a
    · rfl
  rw [e, add_mulVec, one_mulVec]
  simp only [Pi.add_apply, DBP.acc, mulVec, dotProduct, DBP.mat]
  rcases G.next j (G.test j x) with k | o <;> simp [add_comm]
lemma DBP.run_eq (G : DBP ι N) (x : ι → F) (j) :
    G.run x j = sch ((G.mat x, Pi.single j 1, G.acc x), 0) := by
  have e : (1 + up (G.mat x)) *ᵥ G.run x = G.acc x := funext fun i => by
    have r := G.row x (G.run x) i
    have : G.run x i = (G.next i (G.test i x)).elim (G.run x) id := by
      rw [DBP.run]; split <;> simp [*]
    rw [← this, CharTwo.add_self_eq_zero, Pi.add_apply] at r
    exact (CharTwo.add_eq_zero.1 r).symm
  simp only [sch]
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ (up_unit _)]
  simp [CharTwo.neg_eq]
lemma sel (t : F) (v : F → F) : v t = t * (v 0 + v 1) + v 0 := by
  rcases F01 t with h | h <;> simp [h, add_right_comm, CharTwo.add_self_eq_zero]
lemma DBP.made (G : DBP ι N) (j : Fin N) :
    Made (fun x => G.run x j) ((N + 1) * N) (N ^ 2 + 2 * N + (N + 1) * N) ((N + 1) ^ 2) := by
  have v : ∀ i c, Aff fun p : (ι → F) × (Fin N → F) => (G.next i c).elim p.2 id := fun i c => by
    rcases G.next i c with k | o <;> simp <;> fun_prop
  have := sch2 (I := Unit) (A := G.mat) (u := fun _ => Pi.single j 1) (b := G.acc) (m := fun _ => 0)
    (fun i k => by
      rw [show (fun x => G.mat x i k) = _ from funext fun x =>
        sel (G.test i x) fun c => if G.next i c = .inl k then 1 else 0]
      intro a b
      linear_combination (G.aff i a b) * ((if G.next i 0 = .inl k then 1 else 0) +
        if G.next i 1 = .inl k then 1 else 0))
    (.const _) (Aff.const _).quad (fun i _ p => G.test i p.1)
    (fun i _ p => (G.next i 0).elim p.2 id + (G.next i 1).elim p.2 id)
    (fun i p => (G.next i 0).elim p.2 id + p.2 i) (fun i _ => (G.aff i).comp (by fun_prop))
    (fun i _ => (v i 0).add (v i 1)) (fun i => (v i 0).add (by fun_prop)) fun x r i => by
      rw [G.row, sel (G.test i x) fun c => (G.next i c).elim r id]; simp; ring
  simpa [← G.run_eq] using this
/-- Corollary D4(b): a deterministic program with l + 1 ≥ 1 inner nodes, started at node 0 -/
theorem dbp_poly (s l : ℕ) (G : DBP ι (l + 1)) :
    ∃ a b, Deg2RE (fun x => G.run x 0) (1 / 2 ^ s) a b ∧
      a + b ≤ 21 * (l + 2) ^ 2 * (s + 1 + Nat.clog 2 ((l + 2) ^ 2)) ^ 2 := by
  have hc := Nat.le_pow_clog one_lt_two ((l + 2) ^ 2)
  generalize Nat.clog 2 ((l + 2) ^ 2) = c at *
  obtain ⟨a, b, h, k⟩ := (G.made 0).size s c (le_trans (by nlinarith) hc)
  refine ⟨a, b, h.final, k.trans ?_⟩
  have ht : 1 ≤ (s + 1 + c) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize (s + 1 + c) ^ 2 = t at *
  have a2 : (l + 1) ^ 2 + 2 * (l + 1) + (l + 1 + 1) * (l + 1) + (l + 1 + 1) ^ 2 ≤ 3 * (l + 2) ^ 2 * t :=
    le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ ht)
  nlinarith [Nat.zero_le (t * (l + 2))]
/-- sanity: the chain that tests x_0, ..., x_3 in turn computes their product -/
theorem dbp_example (x : Fin 4 → ZMod 2) : (⟨fun j x => x j, fun j => .apply j, fun j c =>
    if c = 0 then .inr 0 else if h : j.1 + 1 < 4 then .inl ⟨_, h⟩ else .inr 1, by decide⟩ :
    DBP (Fin 4) 4).run x 0 = x 0 * x 1 * x 2 * x 3 := by
  rw [DBP.run_eq, sch, up_inv]; revert x; decide +kernel
end bpPaths
end RandomizedEncoding
#print axioms RandomizedEncoding.bpEnc
#print axioms RandomizedEncoding.sch2
#print axioms RandomizedEncoding.BP.finite
#print axioms RandomizedEncoding.bp_poly
#print axioms RandomizedEncoding.bp_example
#print axioms RandomizedEncoding.dbp_poly
#print axioms RandomizedEncoding.dbp_example
