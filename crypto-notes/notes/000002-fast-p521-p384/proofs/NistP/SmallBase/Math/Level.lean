import NistP.SmallBase.Check.Model
import NistP.Spec.Short
import Mathlib.Tactic
/-! # Cofactors and levels -/
namespace NistP.SmallBase

def ringOps (R : Type) [CommRing R] : Ops R := ⟨0, 1, (· + ·), (· - ·), (· * ·)⟩

section ring
variable {R : Type} [CommRing R]

/-- `q` is the product of `h`, and each `l i` times `h i` is `q`. -/
def Cofactors (h l : List R) (q : R) : Prop := q = h.prod ∧ List.Forall₂ (fun a b => b * a = q) h l

theorem prod_zipWith_mul : ∀ a b : List R, a.length = b.length → (List.zipWith (· * ·) a b).prod = a.prod * b.prod
  | [], [], _ => by simp
  | x :: a, y :: b, h => by
    simp only [List.zipWith_cons_cons, List.prod_cons, prod_zipWith_mul a b (by simpa using h)]; ring

theorem forall₂_pairs {q : R} : ∀ (lo hi o : List R), lo.length = hi.length →
    List.Forall₂ (fun a b => b * a = q) (List.zipWith (· * ·) lo hi) o →
    List.Forall₂ (fun a b => b * a = q) lo (List.zipWith (· * ·) o hi) ∧
      List.Forall₂ (fun a b => b * a = q) hi (List.zipWith (· * ·) o lo)
  | [], [], _, _, h => by cases h; simp
  | x :: lo, y :: hi, _, e, h => by
    cases h with
    | cons h t =>
      have := forall₂_pairs lo hi _ (by simpa using e) t
      exact ⟨.cons (by rw [← h]; ring) this.1, .cons (by rw [← h]; ring) this.2⟩

theorem cofactors_spec {h : List R} (h2 : 2 ≤ h.length) :
    Cofactors h ((ringOps R).cofactors h).1 ((ringOps R).cofactors h).2 := by
  induction hn : h.length using Nat.strongRecOn generalizing h with
  | _ n ih =>
    subst hn
    by_cases e : ∃ a b, h = [a, b]
    · obtain ⟨a, b, rfl⟩ := e; rw [Ops.cofactors.eq_def]; simp [Cofactors, ringOps, mul_comm]
    have h4 : 3 ≤ h.length := by
      match h, h2, e with
      | [a, b], _, e => exact absurd ⟨a, b, rfl⟩ e
      | _ :: _ :: _ :: _, _, _ => simp
    rw [Ops.cofactors.eq_def, if_pos h4]
    dsimp only
    obtain ⟨k, hk⟩ : ∃ k, k = h.length / 2 := ⟨_, rfl⟩
    rw [← hk]
    obtain ⟨rest, hr⟩ : ∃ r, r = h.length - k := ⟨_, rfl⟩
    rw [← hr]
    set lo := h.take k
    set hi := h.drop rest
    set mid := (h.take rest).drop k
    have hl : lo.length = k := by simp [lo]; omega
    have hh : hi.length = k := by simp [hi]; omega
    have hm : mid.length = rest - k := by simp [mid]; omega
    have split : h = lo ++ mid ++ hi := by
      have : lo = (h.take rest).take k := by rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [this, List.take_append_drop, List.take_append_drop]
    have hz : (List.zipWith (ringOps R).mul lo hi).length = k := by simp [hl, hh]
    obtain ⟨p, f⟩ := ih _ (by rw [List.length_append, hz, hm]; omega) (h := List.zipWith (ringOps R).mul lo hi ++ mid) (by rw [List.length_append, hz, hm]; omega) rfl
    generalize (ringOps R).cofactors _ = r at p f
    have f1 := List.forall₂_take k f
    have f2 := List.forall₂_drop k f
    rw [List.take_left' hz] at f1
    rw [List.drop_left' hz] at f2
    have := forall₂_pairs lo hi _ (hl.trans hh.symm) f1
    refine ⟨?_, ?_⟩
    · rw [p, split]
      simp only [List.prod_append, ringOps, prod_zipWith_mul lo hi (hl.trans hh.symm)]; ring
    · conv => enter [2]; rw [split]
      exact List.rel_append (List.rel_append this.1 f2) this.2

theorem slopes_spec {h e : List R} (h1 : 1 ≤ h.length) (he : e.length = h.length) :
    ∃ l, Cofactors h l h.prod ∧ (ringOps R).slopes h e = (List.zipWith (· * ·) e l, h.prod) := by
  match h, e, h1, he with
  | [q], [x], _, _ => exact ⟨[1], ⟨rfl, by simp⟩, by simp [Ops.slopes]⟩
  | a :: b :: t, e, _, _ =>
    have := cofactors_spec (h := a :: b :: t) (by simp)
    exact ⟨_, ⟨rfl, this.1 ▸ this.2⟩, by rw [← this.1]; rfl⟩

end ring

variable {K : Type} [Field K] [DecidableEq K] {a b : K}

/-- `p` holds the finite point `P` over the denominator `F`. -/
def Over (F : K) (P : Pt a b) (p : K × K) : Prop := ∃ x y, IsAff P x y ∧ p = (x * F ^ 2, 2 * y * F ^ 3)

/-- The chord through `P` and `Q` is neither a tangent nor vertical. -/
def Fine {G : Type} [AddGroup G] (P Q : G) : Prop := P - Q ≠ 0 ∧ P + Q ≠ 0

theorem Over.fine_iff {F : K} (hF : F ≠ 0) {P Q : Pt a b} {p q} (hp : Over F P p) (hq : Over F Q q) :
    q.1 - p.1 ≠ 0 ↔ Fine P Q := by
  obtain ⟨x, y, h, rfl⟩ := hp
  obtain ⟨x', y', h', rfl⟩ := hq
  rw [Fine, sub_ne_zero, sub_ne_zero, Ne, Ne, Ne, add_eq_zero_iff_eq_neg, ← not_or, ← h.x_eq_iff h',
    mul_left_inj' (pow_ne_zero 2 hF), eq_comm]

theorem Over.chord (h2 : (2 : K) ≠ 0) {F l Q : K} (hF : F ≠ 0) (hQ : Q ≠ 0) {P P' : Pt a b} {p q} (hp : Over F P p) (hq : Over F P' q)
    (hl : l * (q.1 - p.1) = Q) :
    Over (F * (Q + Q)) (-(P + P')) ((ringOps K).chord ((Q + Q) * (Q + Q)) ((Q + Q) * (Q + Q) * Q) ((q.2 - p.2) * l) (p.1 + q.1, p.2 + q.2)) := by
  obtain ⟨x, y, h, rfl⟩ := hp
  obtain ⟨x', y', h', rfl⟩ := hq
  have hx : x - x' ≠ 0 := fun e => hQ (by rw [← hl]; simp only; rw [← sub_mul, ← neg_sub, e]; simp)
  have := (h.add h' (sub_ne_zero.1 hx) (l := (y - y') / (x - x')) (by field_simp)).neg
  refine ⟨_, _, this, ?_⟩
  subst hl
  simp only [Ops.chord, ringOps, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

/-- The first `n` values of `f` lie in the list, over `F`. -/
def Holds (F : K) (f : ℕ → Pt a b) (n : ℕ) (ps : List (K × K)) : Prop :=
  ps.length = n ∧ ∀ i (h : i < ps.length), Over F (f i) ps[i]

/-- STATUS: for points at scale `F ≠ 0`, the new factor `D` of a level is not zero exactly if all pairs are fine, and then the results are
minus the sums, at scale `F * D`. -/
theorem sums_spec (h2 : (2 : K) ≠ 0) {p q : List (K × K)} (hn : 1 ≤ p.length) (hq : q.length = p.length) {D : K}
    (hD : D = ((ringOps K).sums p q).2 + ((ringOps K).sums p q).2) :
    ((ringOps K).sums p q).1.length = p.length ∧
      ∀ (F : K) (f g : ℕ → Pt a b) (n : ℕ), F ≠ 0 → Holds F f n p → Holds F g n q →
        (D ≠ 0 ↔ ∀ i < n, Fine (f i) (g i)) ∧
        (D ≠ 0 → Holds (F * D) (fun i => -(f i + g i)) n ((ringOps K).sums p q).1) := by
  set h := List.zipWith (fun a b : K × K => b.1 - a.1) p q with hh
  obtain ⟨l, ⟨-, c⟩, e⟩ := slopes_spec (h := h) (e := List.zipWith (fun a b : K × K => b.2 - a.2) p q) (by simp [hh, hq, hn]) (by simp [hh])
  have hl : l.length = p.length := by rw [← c.length_eq]; simp [hh, hq]
  have e' : (ringOps K).sums p q = (List.zipWith ((ringOps K).chord ((h.prod + h.prod) * (h.prod + h.prod)) ((h.prod + h.prod) * (h.prod + h.prod) * h.prod))
      (List.zipWith (· * ·) (List.zipWith (fun a b : K × K => b.2 - a.2) p q) l) (List.zipWith (fun a b => (a.1 + b.1, a.2 + b.2)) p q), h.prod) := by
    unfold Ops.sums
    simp only [show (ringOps K).sub = (· - ·) from rfl, ← hh, e]
    rfl
  obtain rfl : D = h.prod + h.prod := by rw [hD, e']
  refine ⟨by simp [e', hl, hq], fun F f g n hF hp hg => ?_⟩
  have d : h.prod + h.prod ≠ 0 ↔ h.prod ≠ 0 := by rw [← two_mul]; simp [h2]
  refine ⟨?_, fun hD => ⟨by simp [e', hl, hq, hp.1], fun i hi => ?_⟩⟩
  · rw [d, Ne, List.prod_eq_zero_iff, List.mem_iff_getElem]
    constructor
    · intro H i hi
      refine ((hp.2 i (hp.1 ▸ hi)).fine_iff hF (hg.2 i (hg.1 ▸ hi))).1 fun e => H ⟨i, by simp [hh, hq, hp.1, hi], by simpa [hh] using e⟩
    · rintro H ⟨i, hi, e⟩
      have hi' : i < p.length := by simpa [hh, hq] using hi
      exact ((hp.2 i hi').fine_iff hF (hg.2 i (hq ▸ hi'))).2 (H i (hp.1 ▸ hi')) (by simpa [hh] using e)
  · have hi' : i < p.length := by simpa [e', hl, hq] using hi
    simp only [e', List.getElem_zipWith]
    refine Over.chord h2 hF (d.1 hD) (hp.2 i hi') (hg.2 i (hq ▸ hi')) ?_
    have := List.Forall₂.get c (i := i) (by simp [hh, hq, hi']) (hl ▸ hi')
    simpa [hh] using this

theorem level_spec (h2 : (2 : K) ≠ 0) {p q : List (K × K)} (hn : 1 ≤ p.length) (hq : q.length = p.length) (z : K × K) :
    ∃ D, ((ringOps K).level p q z).2 = (z.1 * D ^ 2, z.2 * D ^ 3) ∧ ((ringOps K).level p q z).1.length = p.length ∧
      ∀ (F : K) (f g : ℕ → Pt a b) (n : ℕ), F ≠ 0 → Holds F f n p → Holds F g n q →
        (D ≠ 0 ↔ ∀ i < n, Fine (f i) (g i)) ∧
        (D ≠ 0 → Holds (F * D) (fun i => -(f i + g i)) n ((ringOps K).level p q z).1) :=
  ⟨_, by simp only [Ops.level, ringOps, Prod.mk.injEq]; constructor <;> ring, sums_spec h2 hn hq rfl⟩

theorem common_spec {ps : List (K × K)} {zs : List K} (h2 : 2 ≤ zs.length) (hl : ps.length = zs.length) :
    ((ringOps K).common ps zs).2 = (zs.prod ^ 2, zs.prod ^ 3) ∧ ((ringOps K).common ps zs).1.length = zs.length ∧
      ∀ f : ℕ → Pt a b, (∀ i (h : i < zs.length), Over zs[i] (f i) ps[i]) → Holds zs.prod f zs.length ((ringOps K).common ps zs).1 := by
  obtain ⟨e, k⟩ := cofactors_spec h2
  have l : ((ringOps K).common ps zs).1.length = zs.length := by simp [Ops.common, hl, ← k.length_eq]
  refine ⟨by simp only [Ops.common, e, show (ringOps K).mul = (· * ·) from rfl, Prod.mk.injEq]; constructor <;> ring, l, fun f H => ⟨l, fun i hi => ?_⟩⟩
  obtain ⟨x, y, o, e'⟩ := H i (l ▸ hi)
  have := List.Forall₂.get k (i := i) (l ▸ hi) (k.length_eq ▸ l ▸ hi)
  simp only [List.get_eq_getElem, e] at this
  refine ⟨x, y, o, ?_⟩
  simp only [Ops.common, List.getElem_zipWith, e', ← this, show (ringOps K).mul = (· * ·) from rfl, Prod.mk.injEq]
  constructor <;> ring

end NistP.SmallBase
