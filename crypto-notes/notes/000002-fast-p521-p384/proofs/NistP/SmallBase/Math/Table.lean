import NistP.SmallBase.Math.Sum
import NistP.Formulas.Doubling.PlaneEntry6m5s
import NistP.Formulas.Doubling.PlaneDbl4m4s
import NistP.Formulas.Doubling.PlaneExitPoint7m4s
/-! # Doubling in the slope plane, teeth and tables -/
namespace NistP.SmallBase
open Finset

variable {K : Type} [Field K] [DecidableEq K] {a b : K}

/-- `p` holds `P` as in the catalogue's formulas. -/
def InPlane (P : Pt a b) (p : Plane K) : Prop := p.w = p.e + p.t ∧ ∃ k, Rep.planeEta P p.e p.t p.σ p.η k

/-- No multiple of `P` by `2 ^ i` or `3 * 2 ^ i` is the point at infinity. -/
def Long (P : Pt a b) : Prop := ∀ i : ℕ, (3 * 2 ^ i : ℤ) • P ≠ 0

theorem Long.of {P : Pt a b} (h : Long P) (i : ℕ) {k : ℤ} (hk : k ∣ 3 * 2 ^ i) : k • P ≠ 0 := fun e => by
  obtain ⟨m, hm⟩ := hk
  exact h i (by rw [hm, mul_comm, mul_smul, e, smul_zero])

theorem Long.pow {P : Pt a b} (h : Long P) (k : ℕ) : Long (2 ^ k • P) := fun i => by
  rw [← natCast_zsmul, smul_smul]; push_cast; rw [mul_assoc, ← pow_add]; exact h _

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

theorem InPlane.enter {P : Pt (-3 : K) b} {x y : K} (h : IsAff P x y) (H : Long P) : InPlane P ((ringOps K).enter 3 x (y + y)) := by
  obtain ⟨e, t, s, η, D, ε⟩ := Formulas.plane_entry_6m5s.shape x (y + y) 1 ((x * x - 1) * 3)
  have := Formulas.plane_entry_6m5s.correct h2 h3 (P := P) ⟨x, y, h, one_ne_zero, by ring, by ring, by ring⟩ ε rfl
    (H.of 1 (by decide)) (H.of 0 (by decide)) (H.of 2 (by decide))
  refine Formulas.plane_entry_6m5s.lines ε fun g m n e1 e2 e3 e4 e5 e6 e7 e8 => ⟨by simp [Ops.enter, ringOps], η * D, ?_⟩
  convert this using 1 <;> simp only [Ops.enter, ringOps, *] <;> ring

theorem InPlane.double {P : Pt a b} {p} (h : InPlane P p) (H : Long P) : InPlane (2 ^ 1 • P) ((ringOps K).double p) := by
  obtain ⟨w, k, h⟩ := h
  obtain ⟨e, t, s, η, F, ε⟩ := Formulas.plane_dbl_4m4s.shape p.e p.t p.σ p.η
  have := Formulas.plane_dbl_4m4s.correct h2 h3 h ε rfl (H.of 1 (by decide)) (H.of 3 (by decide))
  refine Formulas.plane_dbl_4m4s.lines ε fun G u tt ee H e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 => ⟨by simp [Ops.double, ringOps], k * p.e * F, ?_⟩
  rw [pow_one, ← natCast_zsmul]
  convert this using 1 <;> simp only [Ops.double, ringOps, *] <;> ring

theorem InPlane.leave {P : Pt (-3 : K) b} {p} (h : InPlane P p) :
    ((ringOps K).leave 3 216 p).2 ≠ 0 ∧ Over ((ringOps K).leave 3 216 p).2 P ((ringOps K).leave 3 216 p).1 := by
  obtain ⟨-, k, h⟩ := h
  obtain ⟨X, Y, Z, q, ε⟩ := Formulas.plane_exit_point_7m4s.shape p.e p.t p.σ p.η
  obtain ⟨x, y, i, hz, ex, ey⟩ := (Formulas.plane_exit_point_7m4s.correct h2 h3 h ε).1
  refine Formulas.plane_exit_point_7m4s.lines ε fun l ll st hh hs X XX Y lY ZZ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 => ?_
  have z : ((ringOps K).leave 3 216 p).2 = Z := by simp only [Ops.leave, ringOps, e9, e4, e5]; ring
  refine ⟨z ▸ hz, x, y, i, ?_⟩
  rw [z, ← ex, mul_assoc, ← ey]
  clear ex ey z
  simp only [Ops.leave, ringOps, Prod.mk.injEq, *]
  constructor <;> ring

theorem InPlane.doubles : ∀ (k : ℕ) {P : Pt a b} {p}, InPlane P p → Long P → InPlane (2 ^ k • P) ((ringOps K).doubles k p)
  | 0, _, _, h, _ => by simpa [Ops.doubles] using h
  | k + 1, P, p, h, H => by
    have := InPlane.doubles k (h.double h2 h3 H) (H.pow 1)
    rwa [smul_smul, ← pow_add] at this

theorem InPlane.chain (c : ℕ) : ∀ (t : ℕ) {P : Pt a b} {p}, InPlane P p → Long P →
    ((ringOps K).chain c t p).length = t ∧ ∀ v (h : v < ((ringOps K).chain c t p).length), InPlane (2 ^ (c * v) • P) ((ringOps K).chain c t p)[v]
  | 0, _, _, _, _ => by simp [Ops.chain]
  | t + 1, P, p, h, H => by
    obtain ⟨l, k⟩ := InPlane.chain c t (h.doubles h2 h3 c H) (H.pow c)
    refine ⟨by simp [Ops.chain, l], fun v hv => ?_⟩
    match v, hv with
    | 0, _ => simpa [Ops.chain] using h
    | v + 1, hv =>
      have := k v (by simpa [Ops.chain] using hv)
      rw [smul_smul, ← pow_add] at this
      simpa [Ops.chain, mul_add] using this

theorem teeth_spec {s : Shape} (hs : 2 ≤ s.teeth) {P : Pt (-3 : K) b} {x y : K} (h : IsAff P x y) (H : Long P) :
    ∃ F, F ≠ 0 ∧ ((ringOps K).teeth 3 216 s x y).2 = (F ^ 2, F ^ 3) ∧
      Holds F (fun v => 2 ^ (s.columns * v) • P) s.teeth ((ringOps K).teeth 3 216 s x y).1 := by
  obtain ⟨l, k⟩ := InPlane.chain h2 h3 s.columns s.teeth (.enter h2 h3 h H) H
  simp only [Ops.teeth, show (ringOps K).add = (· + ·) from rfl]
  generalize (ringOps K).chain _ _ _ = ts at l k
  obtain ⟨e, -, f⟩ := common_spec (a := -3) (b := b) (ps := (ts.map ((ringOps K).leave 3 216)).map (·.1))
    (zs := (ts.map ((ringOps K).leave 3 216)).map (·.2)) (by simpa [l] using hs) (by simp)
  refine ⟨_, ?_, e, ?_⟩
  · rw [Ne, List.prod_eq_zero_iff, List.mem_iff_getElem]
    rintro ⟨i, hi, e⟩
    exact ((k i (by simpa using hi)).leave h2 h3).1 (by simpa using e)
  · have := f (fun v => 2 ^ (s.columns * v) • P) fun v hv => by simpa using ((k v (by simpa using hv)).leave h2 h3).2
    simpa only [List.length_map, l] using this

omit h2 h3

theorem Holds.affine {F : K} (hF : F ≠ 0) {f : ℕ → Pt a b} {n ps} (h : Holds F f n ps) :
    Holds 1 f n ((ringOps K).affine (ps, F ^ 2, F ^ 3) (F ^ 3)⁻¹) := by
  refine ⟨by simp [Ops.affine, h.1], fun i hi => ?_⟩
  have := (h.2 i (by simpa [Ops.affine] using hi)).raise (D := F⁻¹)
  rw [mul_inv_cancel₀ hF] at this
  simp only [Ops.affine, List.getElem_map]
  convert this using 3 <;> (try simp only [ringOps]) <;> field_simp

def sg (b : Bool) : ℤ := if b then 1 else -1

/-- The top tooth and the first `i` teeth, with the signs that the bits of `e` give. -/
def tableF {G : Type} [AddCommGroup G] (T : ℕ → G) (top : G) (i e : ℕ) : G := top + ∑ v ∈ range i, sg (e.testBit v) • T v

theorem Holds.append {F : K} {f g : ℕ → Pt a b} {n m p q} (h : Holds F f n p) (h' : Holds F g m q) :
    Holds F (fun i => if i < n then f i else g (i - n)) (n + m) (p ++ q) := by
  refine ⟨by simp [h.1, h'.1], fun i hi => ?_⟩
  obtain ⟨rfl, h⟩ := h
  rw [List.getElem_append]
  dsimp only
  split
  · exact h i _
  · exact h'.2 _ _

theorem Holds.congr {F : K} {f g : ℕ → Pt a b} {n p} (h : Holds F f n p) (e : ∀ i < n, g i = f i) : Holds F g n p :=
  ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩

theorem Holds.replicate {F : K} {P : Pt a b} {p} (h : Over F P p) (n : ℕ) : Holds F (fun _ => P) n (.replicate n p) :=
  ⟨by simp, fun i hi => by simpa using h⟩

theorem spreads_spec (h2 : (2 : K) ≠ 0) {F : K} (hF : F ≠ 0) {T : ℕ → Pt a b} {top : Pt a b} {g : ℕ → K × K} {p : K × K} (hp : Over F top p) :
    ∀ i : ℕ, (∀ v < i, Over F (T v) (g v) ∧ ∀ e, Fine (tableF T top v e) (T v)) →
      ∃ E, E ≠ 0 ∧ (((List.range i).map g).foldl (ringOps K).spread ([p], 1, 1)).2 = (E ^ 2, E ^ 3) ∧
        Holds (F * E) (tableF T top i) (2 ^ i) (((List.range i).map g).foldl (ringOps K).spread ([p], 1, 1)).1
  | 0, _ => ⟨1, one_ne_zero, by simp, by simpa using (holds_one.2 hp).congr fun _ _ => by simp [tableF]⟩
  | i + 1, H => by
    obtain ⟨E, hE, e, h⟩ := spreads_spec h2 hF hp i fun v hv => H v (by omega)
    simp only [List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ _ = st at e h
    have ht := (H i (by omega)).1.raise (D := E)
    have pos : 0 < 2 ^ i := by positivity
    simp only [Ops.spread, e, h.1]
    obtain ⟨D, e', -, k⟩ := level_spec (a := a) (b := b) h2 (p := st.1 ++ st.1)
      (q := .replicate (2 ^ i) ((ringOps K).neg ((ringOps K).raise (g i) (E ^ 2, E ^ 3))) ++ .replicate (2 ^ i) ((ringOps K).raise (g i) (E ^ 2, E ^ 3)))
      (by simp [h.1]; omega) (by simp [h.1]) (E ^ 2, E ^ 3)
    obtain ⟨k1, k2⟩ := k _ _ _ _ (mul_ne_zero hF hE) (h.append h) ((Holds.replicate ht.neg _).append (.replicate ht _))
    have hD : D ≠ 0 := k1.2 fun j _ => by
      have f := (H i (by omega)).2
      split
      · exact ⟨by simpa using (f j).2, by simpa [← sub_eq_add_neg] using (f j).1⟩
      · exact f _
    refine ⟨E * D, mul_ne_zero hE hD, by rw [e']; simp only [mul_pow], by rw [List.length_map, (k2 hD).1, pow_succ 2, mul_two], fun j hj => ?_⟩
    have hj' : j < 2 ^ i + 2 ^ i := by simpa [(k2 hD).1] using hj
    have := ((k2 hD).2 j (by simpa using hj)).neg
    rw [List.getElem_map, ← mul_assoc]
    convert this using 1
    rw [neg_neg, tableF, sum_range_succ, ← add_assoc]
    split
    · rw [Nat.testBit_lt_two_pow ‹_›]; simp [tableF, sg]
    · obtain ⟨j, rfl⟩ : ∃ k, j = 2 ^ i + k := ⟨j - 2 ^ i, by omega⟩
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega : j < 2 ^ i), Nat.add_sub_cancel_left, tableF,
        sum_congr rfl fun v hv => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hv)]]
      simp [sg]

/-- From `t + 1` teeth over one denominator, `Ops.newTable` makes the `2 ^ t` affine points with the top tooth positive. -/
theorem newTable_spec (h2 : (2 : K) ≠ 0) {F : K} (hF : F ≠ 0) {T : ℕ → Pt a b} {t : ℕ} {ts} (h : Holds F T (t + 1) ts)
    (H : ∀ v < t, ∀ e, Fine (tableF T (T t) v e) (T v)) :
    Holds 1 (tableF T (T t) t) (2 ^ t) ((ringOps K).newTable (·⁻¹) ts (F ^ 2, F ^ 3)) := by
  let g (v : ℕ) := ts.getD v (0, 0)
  have at' (v : ℕ) (hv : v < t + 1) : Over F (T v) (g v) := by
    simp only [g]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h.1 ▸ hv)]; exact h.2 v _
  have e1 : ts.dropLast = (List.range t).map g := by
    apply List.ext_getElem
    · simp [h.1]
    · intro i h1 h3
      have : i < ts.length := by simp at h1; omega
      simp [g, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
  have e2 : ts.drop (ts.length - 1) = [g t] := by
    apply List.ext_getElem
    · simp [h.1]
    · intro i h1 h3
      obtain rfl : i = 0 := by simpa using h3
      simp [g, h.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < ts.length by rw [h.1]; omega)]
  obtain ⟨E, hE, e, k⟩ := spreads_spec h2 hF (at' t (by omega)) t fun v hv => ⟨at' v (by omega), H v hv⟩
  have := k.affine (mul_ne_zero hF hE)
  simp only [Ops.newTable, Ops.tableOver, e1, e2, show (ringOps K).one = 1 from rfl, e]
  convert this using 3 <;> simp only [Ops.raise, ringOps, Prod.mk.injEq] <;> (try constructor) <;> ring

end NistP.SmallBase
