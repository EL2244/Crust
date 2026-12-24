import MoulinUnaided.Proof.Box.AlgSpec
import MoulinUnaided.Proof.Box.BasePlus
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
variable {G : Setup} {ι : Type} [Fintype ι]

theorem sum_thirds (x : Fin 3 → Fp) : ∑ a, x a • thirds a = elem x := (elem_eq x).symm
@[simp] theorem elem_vals (y : Moulin.F) : elem (coords y) = y := coords.symm_apply_apply y
@[simp] theorem vals_elem (x : Fin 3 → Fp) : coords (elem x) = x := coords.apply_symm_apply x
theorem elem_inj {x y : Fin 3 → Fp} : elem x = elem y ↔ x = y := elem.injective.eq_iff
theorem elem_scaled (α : Moulin.F) (c : Fp) : elem (fun l => coords α l * c) = c • α := by
  rw [show (fun l => coords α l * c) = c • coords α from funext fun l => mul_comm _ _, map_smul, elem_vals]
theorem sum_elem (v : ι → Fp) (c : ι → Fin 3 → Fp) : ∑ k, v k • elem (c k) = elem fun a => ∑ k, c k a * v k := by
  simp only [← map_smul, ← map_sum]
  congr 1; funext a; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
theorem Row.line_base (x : Row ι Fp) (co : ι → Moulin.F) (c0 : Moulin.F) : (x.line co c0).base = c0 + ∑ k, x.tie k • co k := rfl
theorem Row.line_put (x : Row ι Fp) (a v : ι → Fp) (α : Moulin.F) (co : ι → Moulin.F) (c0 : Moulin.F) {a' y : Moulin.F}
    (ha : ∑ k, a k • co k = a') (hy : ∑ k, v k • co k = y - (x.line co c0).base) :
    (x.put a v α).line co c0 = (x.line co c0).put a' y α := by
  unfold Line.put
  rw [← ha, ← hy]
  simp only [Row.line, Row.put, Pi.add_apply, add_smul, sum_add_distrib, map_add, elem_vals, mul_sum, Line.mk.injEq, true_and]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show (fun l => x.prod l k + coords α l * v k) = (x.prod · k) + fun l => coords α l * v k from rfl, map_add, elem_scaled]
  simp only [mul_add, mul_smul_comm, mul_comm]
theorem Row.line_plus (x : Row ι Fp) (v : ι → Fp) (α : Moulin.F) (co : ι → Moulin.F) (c0 : Moulin.F) : (x.plus v α).line co c0 =
    (x.line co c0).put (∑ k, (v - x.tie) k • co k) (c0 + ∑ k, v k • co k) α :=
  x.line_put _ _ α co c0 rfl (by simp only [Row.line_base, Pi.sub_apply, sub_smul, sum_sub_distrib]; ring)
@[simp] theorem Line.put_base (x : Line) (a y α : Moulin.F) : (x.put a y α).base = x.base := rfl
theorem Line.put_sent (x : Line) (a y α : Moulin.F) (p : Prop) : (x.put a y α).sent p = x.sent p + a := by
  simp only [Line.sent, Line.put]; ring
theorem Line.put_sigma (x : Line) (a y α z : Moulin.F) : (x.put a y α).sigma z = x.sigma z + α * (y - z) := by
  simp only [Line.sigma, Line.put]; ring
section
variable {F : Type} [CommRing F] (g : Weights) (x y : Vec 5 F)
theorem weighed_add : weighed g (x + y) = weighed g x + weighed g y := funext fun l => by
  simp only [weighed, Pi.add_apply, mul_add, sum_add_distrib]
theorem weighed_sub : weighed g (x - y) = weighed g x - weighed g y := funext fun l => by
  simp only [weighed, Pi.sub_apply, mul_sub, sum_sub_distrib]
end
theorem listed_add (g : Weights) (x : Mv Fq) (φ : Vec 5 Fq) : listed g (x + (φ, -weighed g φ)) = listed g x := by
  simp only [listed, Prod.fst_add, Prod.snd_add, weighed_add]; ring
theorem KeyVec.zero_s : (0 : KeyVec Fp).s = 0 := by
  have (i : ℕ) : (0 : KeyVec Fp).at i = 0 := by unfold «at» nth; split_ifs <;> rfl
  exact Prod.ext (funext fun _ => this _) (funext fun _ => this _)

variable (K : Known) (n : Noise)
def Known.lines (db : Fin 21 → Fp) (ls : Lines) : Lines := fun x => (ls x).map (·.put 0 (K.t.value db x) (n.α x))
theorem Known.lines_sent (db) (ls : Lines) (j : Party G) (u) : (K.lines n db ls).sent j u = ls.sent j u := funext fun x => by
  simp only [Lines.sent, Known.lines, Option.map_map, comp_def, Line.put_sent, add_zero]
def Told.err (t : Told) (db : Fin 21 → Fp) (ls : Lines) (y : Ln → Moulin.F) (x : Ln) : Moulin.F :=
  if (ls x).isSome then t.value db x - y x else 0
theorem Known.lines_sigma (db) (ls : Lines) (y) :
    (K.lines n db ls).sigma y = ls.sigma y + ∑ x, n.α x * K.t.err db ls y x := by
  simp only [Lines.sigma, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold Known.lines Told.err
  cases ls x <;> simp [Line.put_sigma]
theorem Known.omega_lines (db) (x : Conversion Fp) : omegaLines (K.move n x).ω = K.lines n db (omegaLines x.ω) := by
  funext l
  rcases l with i | l
  · refine congrArg some (Row.line_put _ _ _ _ _ _ (by simp) ?_)
    simp only [Row.line_base, sum_thirds, Told.value, zero_add, ← map_sub]; rfl
  · rfl
theorem Known.tie_opens (db) (x : Fin 7 → TieRow) (i) :
    (K.ties n x i).opens i K.g K.t.d.v.s.1 db =
      ((x i).opens i K.g K.t.d.v.s.1 db).put 0 (K.t.value db (.inr (.inl i))) (n.α (.inr (.inl i))) := by
  have w (v : Vec 5 Fp) : ∑ k, v k • elem (fun a => (((K.g (third i a) k).val - 128 : ℤ) : Fp)) =
      elem fun a => weighed K.g v (third i a) := sum_elem v _
  refine Row.line_put _ _ _ _ _ _ ?_ ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w, sum_thirds, ← map_add]
    exact elem.map_eq_zero_iff.2 (funext fun a => by simp only [Pi.add_apply, add_neg_cancel, Pi.zero_apply])
  · simp only [Row.line_base, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w, sum_thirds, ← map_add, ← map_sub,
      Told.value, Known.base, weighed_sub]
    refine elem_inj.2 (funext fun a => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
theorem Known.tie_lines (db) (x : Fin 7 → TieRow) :
    tieLines (K.ties n x) K.g K.t.d.v.s.1 db = K.lines n db (tieLines x K.g K.t.d.v.s.1 db) := by
  funext l
  rcases l with i | i | l
  · rfl
  · exact congrArg some (K.tie_opens n db x i)
  · rfl
theorem Known.bits_line (hb : K.t.bits = elem ![bitVals (Proof.bits K.row K.s) 0, bitVals (Proof.bits K.row K.s) 1, 0])
    (z : Image Fp) : (K.tee n z).bits.line ![1, Y] 0 = (z.bits.line ![1, Y] 0).put 0 K.t.bits (n.α (.inr (.inr (.inl ())))) := by
  refine Row.line_put _ _ _ _ _ _ (by simp) ?_
  rw [hb]
  generalize bitVals _ = b
  simp only [Row.line_base, elem_eq, Fin.sum_univ_three, Fin.sum_univ_two, Pi.sub_apply, sub_smul]
  simp; ring
theorem tee_sum (A : Mat) (y : Fin 256 × Fin 2) (v : Fin 5 ⊕ Fin 3 → Fp) : ∑ p, v p • teeCo A y p =
    elem fun a => ∑ e, coords (teeCo A y (.inl e)) a * v (.inl e) + v (.inr a) := by
  rw [Fintype.sum_sum_type, show (fun a => ∑ e, coords (teeCo A y (.inl e)) a * v (.inl e) + v (.inr a)) =
    (fun a => ∑ e, coords (teeCo A y (.inl e)) a * v (.inl e)) + fun a => v (.inr a) from rfl, map_add, ← sum_elem, ← sum_thirds]
  simp only [elem_vals]
  rfl
theorem meet_inl (s1 : Vec 5 Fp) (r : Vec 6 Fp) (y e) : meet s1 r y (.inl e) = ntt (poly s1 e) y.1 :=
  Sum.elim_inl (fun e => ntt (poly s1 e) y.1) _ e
theorem meet_inr (s1 : Vec 5 Fp) (r : Vec 6 Fp) (y a) : meet s1 r y (.inr a) = ntt (poly r (finProdFinEquiv (y.2, a))) y.1 :=
  Sum.elim_inr _ (fun a : Fin 3 => ntt (poly r (finProdFinEquiv (y.2, a))) y.1) a
theorem vals_teeCo (A : Mat) (y e a) : coords (teeCo A y (.inl e)) a = ntt (entryP A (finProdFinEquiv (y.2, a)) e) y.1 :=
  congrFun (vals_elem _) a
theorem tee_masks (A : Mat) (y) (v : Fin 5 ⊕ Fin 3 → Fp) : ∑ p, (Sum.elim (fun e => v (.inl e))
    fun a => -∑ e, coords (teeCo A y (.inl e)) a * v (.inl e)) p • teeCo A y p = 0 := by
  rw [tee_sum]
  exact elem.map_eq_zero_iff.2 (funext fun a => by simp only [Sum.elim_inl, Sum.elim_inr, add_neg_cancel, Pi.zero_apply])
theorem Row.sub_tie (z : Row ι Fp) (v : ι → Fp) (co) (y : Moulin.F) (h : ∑ p, v p • co p = y) :
    ∑ p, (v - z.tie) p • co p = y - (z.line co 0).base := by
  simp only [Row.line_base, Pi.sub_apply, sub_smul, sum_sub_distrib, zero_add, h]
theorem Known.meet_value (meets : Meets) (hT : K.t.Tz = opened K.A K.s K.qm) (db) (y) :
    ∑ p, meet (modP K.s).1 (rest K.s K.qm) y p • teeCo K.A y p = K.t.value db (.inr (.inr (.inr y))) := by
  rw [tee_sum, Told.value, hT]
  refine elem_inj.2 (funext fun a => ?_)
  rw [meets K.A K.s K.qm, meet_inr]
  exact congrArg (· + _) (sum_congr rfl fun e _ => by rw [vals_teeCo, meet_inl])
theorem Known.tz_line (meets : Meets) (hT : K.t.Tz = opened K.A K.s K.qm) (db) (z : Image Fp) (y) :
    ((K.tee n z).tz y).line (teeCo K.A y) 0 =
      ((z.tz y).line (teeCo K.A y) 0).put 0 (K.t.value db (.inr (.inr (.inr y)))) (n.α (.inr (.inr (.inr y)))) :=
  Row.line_put _ _ _ _ _ _ (tee_masks ..) (Row.sub_tie _ _ _ _ (K.meet_value meets hT db y))
theorem Known.tee_lines (meets : Meets) (hd : K.t.d = 0) (hT : K.t.Tz = opened K.A K.s K.qm)
    (hb : K.t.bits = elem ![bitVals (Proof.bits K.row K.s) 0, bitVals (Proof.bits K.row K.s) 1, 0]) (db) (x : Fin 7 → TieRow)
    (z : Image Fp) : teeLines (K.ties n x) (K.tee n z) K.A K.g db = K.lines n db (teeLines x z K.A K.g db) := by
  have h0 : K.t.d.v.s.1 = 0 := by rw [hd]; exact congrArg Prod.fst KeyVec.zero_s
  funext l
  rcases l with i | i | _ | y
  · rfl
  · have := K.tie_opens n db x i
    rw [h0] at this
    exact congrArg some this
  · exact congrArg some (K.bits_line n hb z)
  · exact congrArg some (K.tz_line n meets hT db z y)

theorem Auth.add_v (k x : Auth Fp) : (k + x).v = k.v + x.v := rfl
theorem Auth.add_tk (k x : Auth Fp) : (k + x).tk = k.tk + x.tk := rfl
theorem Auth.add_tg (k x : Auth Fp) : (k + x).tg = k.tg + x.tg := rfl
theorem Known.keyRows_sigma (x : KeyRows) (d : Auth Fp) :
    (K.keyRows n x).sigma d = x.sigma d + ∑ b, n.β b * (K.key + (d - K.t.d)).miss b := by
  simp only [KeyRows.sigma, Known.keyRows, Row.line_plus, Line.put_sigma, sum_add_distrib, add_right_inj]
  refine sum_congr rfl fun b _ => congrArg _ ?_
  rw [show K.key + (d - K.t.d) = K.masks + d by rw [Known.masks]; ring]
  simp only [Auth.miss, Auth.rowed, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← smul_mul_assoc, ← sum_mul, sum_thirds,
    Auth.add_v, Auth.add_tk, Auth.add_tg, Pi.add_apply, map_add, map_sub, tagged, elem_vals]
  ring
theorem valid_iff {row : Proof.Row} {s : Pair} {t : Told} {d : Auth Fp} (h : (d - t.d).v = 0) (tk : Fin 3 → Fp) :
    Valid row s t d ↔ ∀ b, (whole row s tk + (d - t.d)).miss b = 0 := by
  have e (b) : (whole row s tk + (d - t.d)).miss b = elem (tagged (d - t.d).tk (plain row s) b) - elem ((d - t.d).tg b) := by
    rw [Auth.miss, Auth.add_v, Auth.add_tk, Auth.add_tg, h]
    show elem (tk + _) * elem (plain row s b + 0) - elem (tagged tk (plain row s) b + _) = _
    simp only [tagged, map_add, elem_vals, add_zero]; ring
  simp only [Valid, h, true_and, e, sub_eq_zero, elem_inj]
  exact ⟨fun x b => congrFun x.symm b, fun x => (funext x).symm⟩
theorem not_valid (shifts : Shifts) {row : Proof.Row} {s : Pair} {t : Told} {d : Auth Fp} (h : ¬ Valid row s t d) :
    ∃ tk₀, ∀ tk, (whole row s tk + (d - t.d)).miss = 0 → tk = tk₀ := by
  by_cases hv : (d - t.d).v = 0
  · exact ⟨0, fun tk e => absurd ((valid_iff hv tk).2 (congrFun e)) h⟩
  · by_cases hx : ∃ tk, (whole row s tk + (d - t.d)).miss = 0
    · obtain ⟨tk₀, e₀⟩ := hx
      exact ⟨tk₀, fun tk e => (shifts (plain row s) (d - t.d)).2.2 hv tk tk₀ (congrFun e) (congrFun e₀)⟩
    · exact ⟨0, fun tk e => absurd ⟨tk, e⟩ hx⟩
end MoulinUnaided.Box
