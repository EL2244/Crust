import MoulinUnaided.Proof.Box.AlgSpec
import MoulinUnaided.Proof.Box.BasePlus
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Waves
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
variable {ι α : Type} [Fintype ι]

theorem elem_vals (a : F) : elem (coords a) = a := coords.symm_apply_apply a
theorem vals_elem (a : Fin 3 → Fp) : coords (elem a) = a := coords.apply_symm_apply a
theorem inF3_eq (c : Fp) : inF3 c = c • (1 : F) := Algebra.algebraMap_eq_smul_one c
theorem vals_inF3 (c : Fp) : coords (inF3 c) 0 = c := by
  have e : inF3 c = elem ![c, 0, 0] := by rw [inF3_eq]; simp [elem_eq, Fin.sum_univ_three]
  rw [e, vals_elem]; rfl
theorem line_base (r : Row ι Fp) (co : ι → F) (c0 : F) : (r.line co c0).base = c0 + ∑ k, r.tie k • co k := rfl
theorem line_put (r : Row ι Fp) (a v : ι → Fp) (k : F) (co : ι → F) (c0 : F) : (r.put a v k).line co c0 =
    ⟨(r.line co c0).base, (r.line co c0).comb + ∑ p, a p • co p, (r.line co c0).key + k,
      (r.line co c0).prod + k * ∑ p, v p • co p⟩ := by
  have e (p : ι) : elem (fun l => r.prod l p + coords k l * v p) = elem (r.prod · p) + v p • k := by
    rw [← elem_vals k, ← map_smul, ← map_add, vals_elem]
    exact congrArg elem (funext fun l => by simp [mul_comm])
  simp only [Row.line, Row.put, e, map_add, elem_vals, Pi.add_apply, add_smul, sum_add_distrib, mul_add, sum_mul,
    mul_smul_comm, smul_mul_assoc, mul_comm k]
theorem sigma_put (r : Row ι Fp) (a v : ι → Fp) (k : F) (co : ι → F) (c0 y : F) :
    ((r.put a (v - r.tie) k).line co c0).sigma y = (r.line co c0).sigma y + k * (c0 + ∑ p, v p • co p - y) := by
  rw [line_put]
  simp only [Line.sigma, Row.line, Pi.sub_apply, sub_smul, sum_sub_distrib]
  ring
theorem line_plus (r : Row ι Fp) (v : ι → Fp) (k : F) (co : ι → F) (c0 : F) : (r.plus v k).line co c0 =
    (r.line co c0).put (c0 + ∑ p, v p • co p - (r.line co c0).base) (c0 + ∑ p, v p • co p) k := by
  rw [Row.plus, line_put]
  simp only [Line.put, Row.line, Pi.sub_apply, sub_smul, sum_sub_distrib, add_sub_add_left_eq_sub]
theorem sigma_line (x : Line) (a y k y' : F) : (x.put a y k).sigma y' = x.sigma y' + k * (y - y') := by
  simp only [Line.put, Line.sigma]; ring

theorem flat_unflat (x : Fin 768 → α) : flat (unflat x) = x :=
  funext fun i => congrArg x ((finProdFinEquiv (m := 256) (n := 3)).apply_symm_apply i)
theorem unflat_flat (x : Fin 256 → Fin 3 → α) : unflat (flat x) = x :=
  funext₂ fun g a => congrArg (uncurry x) ((finProdFinEquiv (m := 256) (n := 3)).symm_apply_apply (g, a))
theorem flat_iff (y : Fin 256 → F) (V : Fin 768 → Fp) :
    flat (fun g => coords (y g)) = V ↔ (fun g => elem (unflat V g) - y g) = 0 := by
  refine ⟨fun h => funext fun g => ?_, fun h => ?_⟩
  · rw [← h, unflat_flat, elem_vals]; exact sub_self _
  · rw [← flat_unflat V]
    exact congrArg flat (funext fun g => by rw [← sub_eq_zero.1 (congrFun h g), vals_elem])
theorem sigma_digit (x : Row (Fin 3) Fp) (a : Fin 3 → Fp) (p dw : Fin 768 → Fp) (k y : F) (g : Fin 256) :
    (digitLine (x.put a (unflat p g - x.tie) k) dw g).sigma y =
      (digitLine x dw g).sigma y + k * (elem (unflat (dw + p) g) - y) := by
  have e : elem (unflat (dw + p) g) = elem (unflat dw g) + ∑ l, unflat p g l • thirds l :=
    (map_add elem (unflat dw g) (unflat p g)).trans (congrArg _ (elem_eq _))
  rw [e]; exact sigma_put ..

theorem masks_v (K : Known) : K.masks.v = plain K.row K.s - K.t.d.v := rfl
theorem gate_plus (hg : Gates) (K : Known) (hr : ∃ n : ℕ, K.row.sc2 = n * K.row.sc1) (x : Row TestMask Fp) (i : Tn) (c : Chal) (k : F) {d : KeyVec Fp} (hd : d = K.t.d.v) :
    testLine (x.plus (gateOn K.row K.masks.v (K.τ i).x (K.τ i).gn (K.τ i).gr) k) K.row c d =
      (testLine x K.row c d).put (inF3 (K.gv i c) - (testLine x K.row c d).base) (inF3 (K.gv i c)) k := by
  have e := congrArg inF3 (hg K.row c (K.τ i).x K.s (K.τ i).gn (K.τ i).gr K.masks.v d hr (by rw [masks_v, hd, sub_add_cancel]))
  rw [testLine, line_plus, Known.gv, ← e]
  simp only [testLine, map_add, map_sum, map_mul, comp_apply, Algebra.smul_def, mul_comm]
theorem sigma_cell (hc : Cells) (x : Row (Fin 120) Fp) (r : Proof.Row) (gv gr : Fp) (k : F) :
    (cellLine (x.plus (hots gr) k) r gv).sigma 0 = (cellLine x r gv).sigma 0 + k * if Accepts r gv gr then 0 else -1 := by
  have e : ∑ j : Fin 120, hots gr j • (if Admitted r gv j.val then (1 : F) else 0) =
      inF3 (if Accepts r gv gr then 1 else 0) := by
    rw [← hc r gv gr, map_sum, sum_filter]
    exact sum_congr rfl fun j _ => by split_ifs; exacts [(inF3_eq _).symm, smul_zero _]
  rw [cellLine, Row.plus, sigma_put, e, cellLine]
  split_ifs <;> simp
theorem veil_covers (hv : Covers) {c : Fin 429 → Row Unit Fp} (hc : Untie c) (vl : F) (k : Fin 429 → F) :
    phi (covers c vl k) = phi c + vl := by
  rw [phi, phi, ← elem_vals vl, ← map_add, elem_vals]
  refine congrArg elem (funext fun l => ?_)
  have e := hv.2.1 (coords vl) l
  simp only [covers, Row.plus, Row.put, Pi.add_apply, Pi.sub_apply, hc l, Pi.zero_apply, sub_zero, Fin.val_castLE, e]
theorem sigma_congr {x x' : Row ι Fp} (h1 : x.tie = x'.tie) (h2 : x.key = x'.key) (h3 : x.prod = x'.prod) (co : ι → F)
    (c0 y : F) : (x.line co c0).sigma y = (x'.line co c0).sigma y := by
  obtain ⟨_, _, _, _⟩ := x
  obtain ⟨_, _, _, _⟩ := x'
  cases h1; cases h2; cases h3
  simp only [Line.sigma, Row.line]
theorem sigma_unmasked (x : Row ι Fp) (co : ι → F) (c0 y : F) :
    (x.unmasked.line co c0).sigma y = (x.line co c0).sigma y := sigma_congr (x := x.unmasked) (x' := x) rfl rfl rfl ..
theorem sigma_cover (x : Row Unit Fp) (a b : Fp) (k : F) :
    ((x.plus (fun _ => a) k).unmasked.line 1 (inF3 b)).sigma 0 = (x.line 1 (inF3 b)).sigma 0 + (a + b) • k := by
  rw [sigma_unmasked, Row.plus, sigma_put, Fintype.sum_unique, Pi.one_apply, inF3_eq, ← add_smul, sub_zero, mul_smul_comm,
    mul_one, add_comm b]
theorem coverOn_covers (hv : Covers) (c : Fin 429 → Row Unit Fp) (vl sm : F) (k : Fin 429 → F) :
    coverOn (fun g => (covers c vl k g).unmasked) sm = coverOn c sm + cov (vl + sm) k := by
  rw [coverOn, coverOn, cov, ← hv.2.2.1]
  refine congrArg lay (funext fun i => ?_)
  have e := hv.1 1 (coords vl) (coords sm) (spot i)
  rw [one_smul, one_mul, ← map_add] at e
  rw [Pi.add_apply, e, covers, sigma_cover]

theorem answered_plus (y1 ks : Vec 5 Fq) (y s : Vec 5 ℤ) (c : Chal) :
    answered (y1 + modq y) (ks + modq s) c = answered (y1 + modq (y + scale c s)) ks c := by
  have e : y1 + modq y + scale c (ks + modq s) = y1 + modq (y + scale c s) + scale c ks := funext fun i => by
    simp only [scale, ringMul, modq, Pi.add_apply, mul_add, sum_add_distrib, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Int.cast_ite, Int.cast_neg, Int.cast_id]
    ring
  exact congrArg (fun (v : Vec 5 Fq) i => (((v i).val : ℕ) : Fp)) e
end MoulinUnaided.Box.Waves
