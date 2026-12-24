import Refine.GlazeProof.Proof.Poly
import Mathlib.LinearAlgebra.Vandermonde
/-! # The inverse of the matrix of powers -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)
open ControlFlow

/-- The rows v hold the square matrix M. -/
def IsSquare {n : ℕ} (v : List Fps) (M : Matrix (Fin n) (Fin n) F) : Prop := Rows v (List.ofFn fun i => List.ofFn (M i))

section
variable {n : ℕ} {v : List Fps} {M : Matrix (Fin n) (Fin n) F}
theorem IsSquare.length (h : IsSquare v M) : v.length = n := by simpa using List.Forall₂.length_eq h
theorem IsSquare.row (h : IsSquare v M) (i : Fin n) (hi : i.val < v.length) : Holds v[i.val].val (List.ofFn (M i)) := by
  have := List.Forall₂.get h hi (by simp)
  simpa using this
theorem IsSquare.of (hl : v.length = n) (h : ∀ (i : Fin n) (hi : i.val < v.length), Holds v[i.val].val (List.ofFn (M i))) :
    IsSquare v M :=
  List.forall₂_of_length_eq_of_get (by simpa using hl) fun i h1 h2 => by simpa using h ⟨i, hl ▸ h1⟩ h1
theorem getD_ofFn (f : Fin n → F) (j : Fin n) : (List.ofFn f).getD j.val 0 = f j := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp
theorem range_ofFn (f : Fin n → F) (g : ℕ → F) (h : ∀ j : Fin n, g j.val = f j) : (List.range n).map g = List.ofFn f :=
  List.ext_getElem (by simp) fun i h1 h2 => by simpa using h ⟨i, by simpa using h1⟩
end

/-- A loop that pushes row i of a matrix in turn i. -/
theorem rows_loop {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (body : Span × alloc.vec.Vec Fps → Result (ControlFlow (Span × alloc.vec.Vec Fps) (alloc.vec.Vec Fps))) (N : Usize)
    (hN : N.val = n) (v : alloc.vec.Vec Fps) (hv : v.val = [])
    (hs : ∀ (i : Usize) (hi : i.val < n) it it' (w : alloc.vec.Vec Fps), nextOf it = ok (some i, it') → w.val.length = i.val →
      body (it, w) ⦃ r => ∃ x : Fps, ∃ w' : alloc.vec.Vec Fps, Holds x.val (List.ofFn (M ⟨i.val, hi⟩)) ∧ w'.val = w.val ++ [x] ∧
        r = cont (it', w') ⦄)
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) ⦃ r => r = done w ⦄) :
    loop body (⟨0#usize, N⟩, v) ⦃ r => IsSquare r.val M ⦄ := by
  refine index_loop body (fun k w => w.val.length = k ∧
    ∀ (i : Fin n) (hi : i.val < w.val.length), Holds w.val[i.val].val (List.ofFn (M i))) _ _ _ _ (by simp) (by simp [hv]) ?_ ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    refine spec_mono (hs i (by omega) it it' w e h1) ?_
    rintro r ⟨x, w', hx, ew, rfl⟩
    refine ⟨w', rfl, by simp [ew, h1], fun j hj => ?_⟩
    simp only [ew, List.getElem_append]
    split
    · exact h2 j _
    · have q : (⟨i.val, by omega⟩ : Fin n) = j := Fin.ext (by simp [ew] at hj; simp; omega)
      rw [q] at hx
      simpa using hx
  · rintro it it' w e ⟨h1, h2⟩
    exact spec_mono (hd it it' w e) fun r hr => ⟨w, hr, .of (by omega) h2⟩

theorem identity_spec (N : Usize) : pcs.identity N ⦃ v => IsSquare v.val (1 : Matrix (Fin N.val) (Fin N.val) F) ⦄ := by
  unfold pcs.identity pcs.identity_loop
  refine rows_loop _ _ N rfl _ rfl ?_ ?_
  · intro i hi it it' w e hw
    have := N.hBounds
    simp only [pcs.identity_loop.body, e, bind_tc_ok]
    step with alloc.vec.from_elem_spec field.Fp.Insts.CoreCloneClone field.Fp.ZERO N rfl as ⟨row, hr, lr⟩
    step as ⟨y, back, hy, hb⟩
    step as ⟨w', hw'⟩
    refine ⟨_, w', ?_, hw', rfl⟩
    have := (Holds.replicate N.val zero_canon zero_fp).set i.val one_canon one_fp
    rw [hb, alloc.vec.Vec.set_val_eq, hr]
    convert this using 1
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp [List.getElem_set, Matrix.one_apply, Fin.ext_iff]
  · intro it it' w e
    simp [pcs.identity_loop.body, e]

theorem less_spec {n : ℕ} (a b : Slice field.Fp) (f : field.Fp) (A B : Fin n → F) (ha : Holds a.val (List.ofFn A))
    (hb : Holds b.val (List.ofFn B)) (hf : Canon f) : pcs.less a f b ⦃ r => Holds r.val (List.ofFn fun j => A j - fp f * B j) ⦄ := by
  unfold pcs.less pcs.less_loop
  have la : a.val.length = n := by simpa using ha.length
  have lb : b.val.length = n := by simpa using hb.length
  rw [← range_ofFn _ (fun j => (List.ofFn A).getD j 0 - fp f * (List.ofFn B).getD j 0) fun j => by rw [getD_ofFn, getD_ofFn],
    show List.range n = List.range a.len.val by simp [la]]
  refine push_loop _ _ _ _ rfl ?_ ?_
  · intro i it it' w hi e hw
    have l1 : i.val < a.val.length := by simpa using hi
    have := a.len.hBounds
    simp only [pcs.less_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have c1 : Canon x := hx ▸ ha.canon l1
    have c2 : Canon y := hy ▸ hb.canon (by omega)
    step as ⟨m, cm, em⟩
    step as ⟨d, cd, ed⟩
    step as ⟨w', hw'⟩
    exact ⟨d, w', cd, by rw [ed, em, hx, hy, ha.get l1, hb.get (by omega)], hw', rfl⟩
  · intro it it' w e
    simp [pcs.less_loop.body, e]

/-- Row c becomes T, and each other row i loses A i c times T. -/
def clear {n : ℕ} (M A : Matrix (Fin n) (Fin n) F) (c : Fin n) (T : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  fun i j => if i = c then T j else M i j - A i c * T j

theorem cleared_spec {n : ℕ} (m a : Slice Fps) (c : Usize) (hc : c.val < n) (top : Slice field.Fp) (M A : Matrix (Fin n) (Fin n) F)
    (T : Fin n → F) (hm : IsSquare m.val M) (ha : IsSquare a.val A) (ht : Holds top.val (List.ofFn T)) :
    pcs.cleared m a c top ⦃ v => IsSquare v.val (clear M A ⟨c.val, hc⟩ T) ⦄ := by
  unfold pcs.cleared pcs.cleared_loop
  have lm := hm.length
  have la := ha.length
  refine rows_loop _ _ _ (by simp [lm]) _ rfl ?_ ?_
  · intro i hi it it' w e hw
    have := m.len.hBounds
    have ml : m.len.val = n := by simp [lm]
    simp only [pcs.cleared_loop.body, e, bind_tc_ok]
    show (if i = c then _ else _ : Result _) ⦃ _ ⦄
    split
    · rename_i h
      subst h
      step with alloc.slice.Slice.to_vec_spec field.Fp.Insts.CoreCloneClone top (fun _ _ => rfl) as ⟨x, hx⟩
      step as ⟨w', hw'⟩
      refine ⟨x, w', ?_, hw', rfl⟩
      rw [hx] at ht
      rw [show clear M A ⟨i.val, hc⟩ T ⟨i.val, hi⟩ = T from funext fun j => if_pos rfl]
      exact ht
    · rename_i h
      have ne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨c.val, hc⟩ := fun q => h (UScalar.eq_of_val_eq (by simpa using q))
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have ry := ha.row ⟨i.val, hi⟩ (by simp; omega)
      have rx := hm.row ⟨i.val, hi⟩ (by simp; omega)
      dsimp only at rx ry
      rw [← hy] at ry
      rw [← hx] at rx
      have ly : y.val.length = n := by simpa using ry.length
      step as ⟨f, hf⟩
      have cf : Canon f := hf ▸ ry.canon (by omega)
      have ef : fp f = A ⟨i.val, hi⟩ ⟨c.val, hc⟩ := by rw [hf, ry.get (by omega)]; exact getD_ofFn _ ⟨c.val, hc⟩
      step with less_spec x.deref top f _ T (by simpa using rx) ht cf as ⟨z, hz⟩
      step as ⟨w', hw'⟩
      refine ⟨z, w', ?_, hw', rfl⟩
      rw [ef] at hz
      rw [show clear M A ⟨c.val, hc⟩ T ⟨i.val, hi⟩ = _ from funext fun j => if_neg ne]
      exact hz
  · intro it it' w e
    simp [pcs.cleared_loop.body, e]

theorem swap_square {n : ℕ} (a : Slice Fps) (A : Matrix (Fin n) (Fin n) F) (h : IsSquare a.val A) (c r : Usize) (hc : c.val < n)
    (hr : r.val < n) : core.slice.Slice.swap a c r ⦃ s =>
      IsSquare s.val (A.submatrix (Equiv.swap (⟨c.val, hc⟩ : Fin n) ⟨r.val, hr⟩) id) ⦄ := by
  have la := h.length
  refine spec_mono (core.slice.Slice.swap_spec a c r (by simp; omega) (by simp; omega)) ?_
  rintro s ⟨s1, s2, s3, s4⟩
  have ls : s.val.length = n := by simp at s1; omega
  refine .of ls fun i hi => ?_
  have key : s.val[i.val] = a.val[(Equiv.swap (⟨c.val, hc⟩ : Fin n) ⟨r.val, hr⟩ i).val]'(by omega) := by
    rw [← getElem!_pos s.val i.val hi, ← getElem!_pos a.val _ (by omega), Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact s2
    · subst h2; exact s3
    · exact s4 _ (fun q => h1 (Fin.ext q)) fun q => h2 (Fin.ext q)
  rw [key]
  exact h.row _ _

/-- One step of the elimination on M, led by A. -/
def elim {n : ℕ} (M A : Matrix (Fin n) (Fin n) F) (c r : Fin n) : Matrix (Fin n) (Fin n) F :=
  clear (M.submatrix (Equiv.swap c r) id) (A.submatrix (Equiv.swap c r) id) c fun j => M r j * (A r c)⁻¹

theorem eliminate_spec {n : ℕ} (a inv : alloc.vec.Vec Fps) (A I : Matrix (Fin n) (Fin n) F) (ha : IsSquare a.val A)
    (hi : IsSquare inv.val I) (c r : Usize) (hc : c.val < n) (hr : r.val < n) : pcs.eliminate a inv c r ⦃ x y =>
      IsSquare x.val (elim A A ⟨c.val, hc⟩ ⟨r.val, hr⟩) ∧ IsSquare y.val (elim I A ⟨c.val, hc⟩ ⟨r.val, hr⟩) ⦄ := by
  unfold pcs.eliminate
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with swap_square a.slice A ha c r hc hr as ⟨s1, h1⟩
  step with swap_square inv.slice I hi c r hc hr as ⟨s3, h3⟩
  have g1 : IsSquare (⟨s1⟩ : alloc.vec.Vec Fps).val _ := h1
  have g3 : IsSquare (⟨s3⟩ : alloc.vec.Vec Fps).val _ := h3
  generalize (⟨s1⟩ : alloc.vec.Vec Fps) = a1 at *
  generalize (⟨s3⟩ : alloc.vec.Vec Fps) = i1 at *
  have l1 := g1.length
  have l3 := g3.length
  have r1 := g1.row ⟨c.val, hc⟩ (by simp; omega)
  have r3 := g3.row ⟨c.val, hc⟩ (by simp; omega)
  dsimp only at r1 r3
  step as ⟨v, hv⟩
  rw [← hv] at r1
  have lv : v.val.length = n := by simpa using r1.length
  step as ⟨f, hf⟩
  have cf : Canon f := hf ▸ r1.canon (by omega)
  have ef : fp f = A ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
    rw [hf, r1.get (by omega)]; exact (getD_ofFn _ ⟨c.val, hc⟩).trans (by simp)
  step as ⟨s, cs, es⟩
  step as ⟨v1, hv1⟩
  have : v1 = v := by rw [hv1, hv]
  subst this
  step with scaled_spec v1.deref s _ (by simpa using r1) cs as ⟨t, ht⟩
  rw [List.map_ofFn] at ht
  step with cleared_spec a1.deref a1.deref c hc t.deref _ _ _ (by simpa using g1) (by simpa using g1) (by simpa using ht) as ⟨x, hx⟩
  step as ⟨v4, hv4⟩
  rw [← hv4] at r3
  step with scaled_spec v4.deref s _ (by simpa using r3) cs as ⟨u, hu⟩
  rw [List.map_ofFn] at hu
  step with cleared_spec i1.deref a1.deref c hc u.deref _ _ _ (by simpa using g3) (by simpa using g1) (by simpa using hu) as ⟨y, hy⟩
  rw [es, ef] at hx hy
  constructor
  · unfold elim; convert hx using 2; ext j; simp
  · unfold elim; convert hy using 2; ext j; simp

section
variable {n : ℕ} (M A I : Matrix (Fin n) (Fin n) F) (c r : Fin n)
theorem elim_mul : elim I A c r * M = elim (I * M) A c r := by
  ext i k
  simp only [elim, clear, Matrix.mul_apply, Matrix.submatrix_apply, id]
  split
  · rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  · rw [sum_mul, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
/-- The first k columns are those of the identity. -/
def Unit (k : ℕ) : Prop := ∀ i j : Fin n, j.val < k → A i j = if i = j then 1 else 0
/-- The kernel is zero. -/
def Regular : Prop := ∀ v : Fin n → F, A.mulVec v = 0 → v = 0
variable {A c r}
theorem elim_unit (h : Unit A c.val) (hr : c ≤ r) (h0 : A r c ≠ 0) : Unit (elim A A c r) (c.val + 1) := by
  intro i j hj
  simp only [elim, clear, Matrix.submatrix_apply, id]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · have jc : j ≠ c := fun q => by simp [q] at hj
    have jr : j ≠ r := fun q => by have : r.val < c.val := q ▸ hj; omega
    rw [h r j hj, if_neg jr.symm, h _ j hj]
    by_cases ic : i = c
    · simp [ic, jc.symm]
    · simp only [ic, if_false, zero_mul, mul_zero, sub_zero, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne jc jr]
  · obtain rfl : j = c := Fin.ext hj
    split
    · exact mul_inv_cancel₀ h0
    · rw [mul_inv_cancel₀ h0, mul_one, sub_self]
theorem elim_regular (h : Regular A) (h0 : A r c ≠ 0) : Regular (elim A A c r) := by
  intro v hv
  have row : ∀ i, ∑ j, elim A A c r i j * v j = 0 := fun i => congrFun hv i
  have top : ∑ j, A r j * v j = 0 := by
    have := row c
    simp only [elim, clear, if_true] at this
    rw [sum_congr rfl fun j _ => show A r j * (A r c)⁻¹ * v j = (A r c)⁻¹ * (A r j * v j) by ring, ← mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero h0)
  refine h v (funext fun i => ?_)
  show ∑ j, A i j * v j = 0
  by_cases ir : i = r
  · rw [ir, top]
  · have := row (Equiv.swap c r i)
    have ne : Equiv.swap c r i ≠ c := fun q => ir (by simpa [Equiv.swap_apply_eq_iff] using q)
    simp only [elim, clear, if_neg ne, Matrix.submatrix_apply, id, Equiv.swap_apply_self] at this
    rw [sum_congr rfl fun j _ => show (A i j - A i c * (A r j * (A r c)⁻¹)) * v j =
      A i j * v j - A i c * (A r c)⁻¹ * (A r j * v j) by ring, sum_sub_distrib, ← mul_sum, top] at this
    simpa using this
theorem pivot_exists (h : Unit A c.val) (g : Regular A) : ∃ r, c ≤ r ∧ A r c ≠ 0 := by
  by_contra no
  push Not at no
  have := congrFun (g (fun j => if j < c then -A j c else if j = c then 1 else 0) (funext fun i => ?_)) c
  · simp at this
  show ∑ j, A i j * _ = 0
  rw [sum_congr rfl fun j _ => show A i j * (if j < c then -A j c else if j = c then 1 else 0) =
    (if i = j then (if i < c then -A i c else 0) else 0) + if j = c then A i c else 0 from ?_]
  · rw [sum_add_distrib, sum_ite_eq, sum_ite_eq']
    by_cases ic : i < c
    · simp [ic]
    · simp [ic, no i (not_lt.1 ic)]
  · by_cases jc : j < c
    · rw [h i j jc, if_pos jc, if_neg jc.ne]
      by_cases ij : i = j
      · subst ij; simp [jc]
      · simp [ij]
    · by_cases e : j = c
      · subst e; by_cases ij : i = j <;> simp [ij]
      · by_cases ij : i = j
        · subst ij; simp [jc, e]
        · simp [jc, e, ij]
end

theorem pivot_spec {n : ℕ} (a : Slice Fps) (A : Matrix (Fin n) (Fin n) F) (h : IsSquare a.val A) (c : Usize) (hc : c.val < n)
    (r₀ : Fin n) (h1 : ⟨c.val, hc⟩ ≤ r₀) (h2 : A r₀ ⟨c.val, hc⟩ ≠ 0) :
    pcs.pivot a c ⦃ r => c.val ≤ r.val ∧ ∃ hr : r.val < n, A ⟨r.val, hr⟩ ⟨c.val, hc⟩ ≠ 0 ⦄ := by
  unfold pcs.pivot pcs.pivot_loop
  have la := h.length
  have lt := r₀.isLt
  apply loop.spec_decr_nat (fun r => n - r.val) (fun r => c.val ≤ r.val ∧ r.val ≤ r₀.val)
  · rintro r ⟨g1, g2⟩
    unfold pcs.pivot_loop.body
    have rn : r.val < n := by omega
    have := a.len.hBounds
    have al : a.len.val = n := by simp [la]
    rw [if_pos (by scalar_tac)]
    step as ⟨v, hv⟩
    have rv := h.row ⟨r.val, rn⟩ (by simp; omega)
    dsimp only at rv
    rw [← hv] at rv
    have lv : v.val.length = n := by simpa using rv.length
    step as ⟨f, hf⟩
    have cf : Canon f := hf ▸ rv.canon (by omega)
    have ef : fp f = A ⟨r.val, rn⟩ ⟨c.val, hc⟩ := by rw [hf, rv.get (by omega)]; exact getD_ofFn _ ⟨c.val, hc⟩
    step with eq_spec f _ cf zero_canon as ⟨b, hb⟩
    rw [ef, zero_fp] at hb
    split
    · rename_i hb'
      have : r.val ≠ r₀.val := fun q => h2 (by rw [← hb.1 hb']; congr 1; exact Fin.ext q.symm)
      step as ⟨r1, e1⟩
      omega
    · rename_i hb'
      exact (spec_ok _).2 ⟨g1, rn, fun q => hb' (hb.2 q)⟩
  · exact ⟨le_rfl, h1⟩

@[step] theorem invert_spec {n : ℕ} (m : Slice Fps) (M : Matrix (Fin n) (Fin n) F) (h : IsSquare m.val M) (hd : M.det ≠ 0) :
    pcs.invert m ⦃ r => ∃ v, r = some v ∧ IsSquare v.val M⁻¹ ⦄ := by
  unfold pcs.invert
  have ml : m.len.val = n := by simp [h.length]
  subst ml
  have cl : ∀ x ∈ m.val, (core.clone.CloneallocvecVec field.Fp.Insts.CoreCloneClone).clone x = ok x := fun x _ => by
    obtain ⟨s', e, q⟩ := spec_imp_exists
      (Slice.clone_spec (clone := field.Fp.Insts.CoreCloneClone.clone) (s := x.slice) fun _ _ => rfl)
    simp [alloc.vec.CloneVec.clone, e, ← q]
  step with alloc.slice.Slice.to_vec_spec _ m cl as ⟨a, ha⟩
  step with identity_spec m.len as ⟨inv, hi⟩
  have ha' : IsSquare a.val M := (show a.val = m.val from congrArg (·.val) ha.symm) ▸ h
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec Fps × Bool => IsSquare r.1.val M⁻¹ ∧ r.2 = true) ?_ ?_
  · unfold pcs.invert_loop
    refine index_loop _ (fun k (s : alloc.vec.Vec Fps × alloc.vec.Vec Fps × Bool) => ∃ A I, IsSquare s.1.val A ∧
      IsSquare s.2.1.val I ∧ s.2.2 = true ∧ I * M = A ∧ Unit A k ∧ Regular A) _ _ _ _ (by simp)
      ⟨M, 1, ha', hi, rfl, Matrix.one_mul _, fun _ _ q => by simp at q, fun v q => Matrix.eq_zero_of_mulVec_eq_zero hd q⟩ ?_ ?_
    · rintro c it it' ⟨x, y, b⟩ hc e ⟨A, I, g1, g2, g3, g4, g5, g6⟩
      dsimp only at g1 g2 g3
      simp only [pcs.invert_loop.body, e, bind_tc_ok]
      obtain ⟨r₀, p1, p2⟩ := pivot_exists (c := ⟨c.val, hc⟩) g5 g6
      refine spec_bind (pivot_spec x.deref A (by simpa using g1) c hc r₀ p1 p2) ?_
      rintro r ⟨q1, hr, q2⟩
      rw [if_pos (by scalar_tac)]
      step with eliminate_spec x y A I g1 g2 c r hc hr as ⟨x', y', f1, f2⟩
      exact ⟨(x', y', b), rfl, _, _, f1, f2, g3, by rw [elim_mul, g4], elim_unit (c := ⟨c.val, hc⟩) g5 q1 q2, elim_regular g6 q2⟩
    · rintro it it' ⟨x, y, b⟩ e ⟨A, I, g1, g2, g3, g4, g5, g6⟩
      simp only [pcs.invert_loop.body, e, bind_tc_ok]
      have : A = 1 := Matrix.ext fun i j => by rw [g5 i j j.isLt, Matrix.one_apply]
      rw [Matrix.inv_eq_left_inv (g4.trans this)]
      exact (spec_ok _).2 ⟨_, rfl, g2, g3⟩
  · rintro ⟨y, b⟩ ⟨g1, rfl⟩
    exact (spec_ok _).2 ⟨y, rfl, g1⟩

theorem powers_spec (e : field.Fp) (he : Canon e) (a n : Usize) :
    pcs.powers e a n ⦃ v => Holds v.val ((List.range n.val).map fun j => fp e ^ (a.val + j)) ⦄ := by
  unfold pcs.powers pcs.powers_loop
  step as ⟨i, hi⟩
  have vi : i.val = a.val := by rw [hi]; exact usize_cast_u64 _
  step as ⟨t, ct, et⟩
  refine index_loop _ (fun k (s : Fps × field.Fp) => Holds s.1.val ((List.range k).map fun j => fp e ^ (a.val + j)) ∧
    Canon s.2 ∧ fp s.2 = fp e ^ (a.val + k)) _ _ _ _ (by simp) ⟨by simpa using Holds.nil, ct, by simp [et, vi]⟩ ?_ ?_
  · rintro j it it' ⟨w, x⟩ hj ne ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3
    have lw : w.val.length = j.val := by simpa using g1.length
    have := n.hBounds
    simp only [pcs.powers_loop.body, ne, bind_tc_ok]
    step as ⟨w', hw'⟩
    step as ⟨y, cy, ey⟩
    refine ⟨(w', y), rfl, ?_, cy, by rw [ey, g3, ← add_assoc, pow_succ]⟩
    dsimp only
    rw [hw', List.range_succ, List.map_append]
    exact g1.push g2 g3
  · rintro it it' ⟨w, x⟩ ne g
    simp only [pcs.powers_loop.body, ne, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.1⟩

@[step] theorem power_rows_spec (L : Level) (hL : Small L) (points : Slice field.Fp) (e : List F) (a n : Usize)
    (h : Holds points.val e) (he : e.length = L.points) (ha : a.val = 16) (hn : n.val = L.points) :
    pcs.power_rows points a n ⦃ v => IsSquare v.val (powers L e) ⦄ := by
  unfold pcs.power_rows pcs.power_rows_loop
  have lp := h.length
  have b := hL.points
  have big := usize_big
  refine rows_loop _ _ _ (by simp [lp, he]) _ rfl ?_ ?_
  · intro i hi it it' w ne hw
    simp only [pcs.power_rows_loop.body, ne, bind_tc_ok]
    step as ⟨f, hf⟩
    step with powers_spec f (hf ▸ h.canon (by omega)) a n as ⟨v, hv⟩
    step as ⟨w', hw'⟩
    refine ⟨v, w', ?_, hw', rfl⟩
    rwa [hn, range_ofFn (powers L e ⟨i.val, hi⟩) _ fun j => by rw [hf, h.get (by omega), ha]; rfl] at hv
  · intro it it' w ne
    simp [pcs.power_rows_loop.body, ne]

theorem powers_det (L : Level) (e : List F) (h : Points L e) : (powers L e).det ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have get : ∀ i : Fin L.points, e.getD i.val 0 = e[i.val]'(by omega) := fun i => List.getD_eq_getElem _ _ _
  have : powers L e = Matrix.diagonal (fun i : Fin L.points => e.getD i.val 0 ^ 16) *
      Matrix.vandermonde fun i : Fin L.points => e.getD i.val 0 := by
    ext i j; rw [Matrix.diagonal_mul, Matrix.vandermonde_apply, powers, pow_add]
  rw [this, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ fun q => ?_) (Matrix.det_vandermonde_ne_zero_iff.2 fun i j q => ?_)
  · have := h3 _ (List.getElem_mem (show i.val < e.length by omega))
    rw [← get, q] at this
    simp at this
  · simp only [get] at q
    exact Fin.ext ((List.Nodup.getElem_inj_iff h2).1 q)

end Refine.Glaze.Argument
