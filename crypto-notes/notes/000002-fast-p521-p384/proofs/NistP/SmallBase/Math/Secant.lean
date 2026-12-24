import NistP.SmallBase.Check.Rows
import NistP.SmallBase.Math.Table
/-! # Levels that add -/
namespace NistP.SmallBase
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

omit [DecidableEq K] in
theorem others_spec {h : List K} (hn : h ≠ []) : Cofactors h ((ringOps K).others h).1 ((ringOps K).others h).2 := by
  match h, hn with
  | [q], _ => simp [Ops.others, Cofactors, ringOps]
  | x :: y :: t, _ => exact cofactors_spec (h := x :: y :: t) (by simp)

theorem Over.secant (h2 : (2 : K) ≠ 0) {F l Q : K} (hF : F ≠ 0) (hQ : Q ≠ 0) {P P' : Pt a b} {p q} (hp : Over F P p) (hq : Over F P' q) (hl : l * (p.1 - q.1) = Q) :
    Over (F * (Q + Q)) (P + P') ((ringOps K).secant ((Q + Q) * (Q + Q)) (Q * ((Q + Q) * (Q + Q))) ((q.2 - p.2) * l) (p.1 + q.1, p.2 + q.2)) := by
  have := (hp.chord h2 hF hQ hq (l := -l) (by rw [← hl]; ring)).neg
  rw [neg_neg] at this
  convert this using 1
  simp only [Ops.secant, Ops.chord, Ops.neg, ringOps, Prod.mk.injEq]
  constructor <;> ring

theorem Holds.of_map {α : Type} {F : K} {f : ℕ → Pt a b} {n} {l : List α} {φ} (h : Holds F f n (l.map φ)) {i} (hi : i < l.length) : Over F (f i) (φ l[i]) :=
  List.getElem_map φ ▸ h.2 i (by rwa [List.length_map])

theorem secants_spec (h2 : (2 : K) ≠ 0) {F Q : K} (hF : F ≠ 0) (hQ : Q ≠ 0) {f g : ℕ → Pt a b} {ps : List ((K × K) × (K × K))} {l : List K}
    (c : List.Forall₂ (fun a b => b * a = Q) (ps.map fun p => p.1.1 - p.2.1) l) (hp : Holds F f ps.length (ps.map (·.1))) (hq : Holds F g ps.length (ps.map (·.2))) :
    Holds (F * (Q + Q)) (fun i => f i + g i) ps.length ((ringOps K).secants ((Q + Q) * (Q + Q)) (Q * ((Q + Q) * (Q + Q))) l ps) := by
  have hl : l.length = ps.length := by simpa using c.length_eq.symm
  refine ⟨by simp [Ops.secants, hl], fun i hi => ?_⟩
  have hi' : i < ps.length := by simpa [Ops.secants, hl] using hi
  simp only [Ops.secants, List.getElem_zipWith]
  exact Over.secant h2 hF hQ (hp.of_map hi') (hq.of_map hi') (by simpa using c.get (i := i) (by simpa) (hl ▸ hi'))

theorem fine_all {F : K} (hF : F ≠ 0) {f g : ℕ → Pt a b} {ps : List ((K × K) × (K × K))} (hp : Holds F f ps.length (ps.map (·.1))) (hq : Holds F g ps.length (ps.map (·.2))) :
    (ps.map fun p => p.1.1 - p.2.1).prod ≠ 0 ↔ ∀ i < ps.length, Fine (f i) (g i) := by
  have k (i) (hi : i < ps.length) : ps[i].1.1 - ps[i].2.1 ≠ 0 ↔ Fine (f i) (g i) := by
    rw [← neg_sub, neg_ne_zero]; exact (hp.of_map hi).fine_iff hF (hq.of_map hi)
  simp only [Ne, List.prod_eq_zero_iff, List.mem_iff_getElem, List.length_map, List.getElem_map, not_exists]
  exact forall₂_congr k

/-- STATUS: for pairs at scale F ≠ 0, the factor D of a level is not zero exactly if all pairs are fine, and then the results are the sums (and the differences), at scale F·D. -/
theorem adds_spec (h2 : (2 : K) ≠ 0) (both : Bool) {ps : List ((K × K) × (K × K))} (hn : ps ≠ []) (more : List (K × K)) :
    let r := (ringOps K).adds both ps more
    r.2.1 = more.map ((ringOps K).raise · (r.2.2 ^ 2, r.2.2 ^ 3)) ∧ r.1.length = (if both then 2 else 1) * ps.length ∧
      ∀ (F : K) (f g : ℕ → Pt a b), F ≠ 0 → Holds F f ps.length (ps.map (·.1)) → Holds F g ps.length (ps.map (·.2)) →
        (r.2.2 ≠ 0 ↔ ∀ i < ps.length, Fine (f i) (g i)) ∧
        (r.2.2 ≠ 0 → Holds (F * r.2.2) (fun i => if i < ps.length then f i + g i else f (i - ps.length) - g (i - ps.length)) r.1.length r.1) := by
  obtain ⟨e, c⟩ := others_spec (h := ps.map fun p => p.1.1 - p.2.1) (by simpa)
  simp only [Ops.adds, Ops.dbl, show (ringOps K).sub = (· - ·) from rfl, show (ringOps K).add = (· + ·) from rfl, show (ringOps K).mul = (· * ·) from rfl]
  generalize (ringOps K).others _ = o at e c
  have hl : o.1.length = ps.length := by simpa using c.length_eq.symm
  refine ⟨List.map_congr_left fun z _ => by simp only [Ops.raise, ringOps, Prod.mk.injEq]; constructor <;> ring, by cases both <;> simp [Ops.secants, hl, two_mul], fun F f g hF hp hq => ?_⟩
  have d : o.2 + o.2 ≠ 0 ↔ o.2 ≠ 0 := by rw [← two_mul]; simp [h2]
  refine ⟨d.trans (e ▸ fine_all hF hp hq), fun hD => ?_⟩
  have s := secants_spec h2 hF (d.1 hD) c hp hq
  cases both
  · simpa [s.1] using s.congr fun i hi => if_pos hi
  have t := secants_spec h2 hF (d.1 hD) (ps := ps.map fun p => (p.1, (ringOps K).neg p.2)) (f := f) (g := fun i => -g i) (l := o.1) (by simpa [Function.comp_def, Ops.neg] using c)
    (by simpa [Function.comp_def] using hp) ⟨by simp, fun i hi => by simpa using (hq.of_map (by simpa using hi)).neg⟩
  have := s.append t
  simpa [s.1, t.1, sub_eq_add_neg] using this

end NistP.SmallBase
