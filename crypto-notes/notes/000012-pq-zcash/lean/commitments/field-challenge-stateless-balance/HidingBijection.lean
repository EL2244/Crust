import Mathlib
import BalanceAlgebra
/-! Hiding: word-level bijections. F any commutative ring. -/
open Finset
namespace HidingBijections
variable {F : Type*} [CommRing F]

/-- advert: (w, μ_v, μ_w) ↦ (tag, offsets) is a bijection for every v and every x0 = H(offsets) -/
theorem adv_bij (v : F) (H : F → F → F) : Function.Bijective fun a : F × F × F =>
    (a.1 + H (v - a.2.1) (a.1 - a.2.2) * v, v - a.2.1, a.1 - a.2.2) := by
  constructor
  · rintro ⟨w, m, n⟩ ⟨w', m', n'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    rw [h2, h3] at h1
    obtain rfl := add_right_cancel h1
    exact ⟨rfl, sub_right_injective h2, sub_right_injective h3⟩
  · rintro ⟨t, o, o'⟩
    exact ⟨(t - H o o' * v, v - o, t - H o o' * v - o'), by simp⟩

/-- k=2 form: (ν1,ν2) ↦ (Nu,y1) bijective for every v1, and y2 is a function of (Nu,y1,v1+v2) -/
theorem k2 (H : F → F) (v1 v2 : F) :
    Function.Bijective (fun a : F × F => (a.1 + a.2, a.1 + H (a.1 + a.2) * v1)) ∧
    ∀ a : F × F, a.2 + H (a.1 + a.2) * v2
      = (a.1 + a.2) + H (a.1 + a.2) * (v1 + v2) - (a.1 + H (a.1 + a.2) * v1) := by
  refine ⟨⟨?_, ?_⟩, fun a => by ring⟩
  · rintro ⟨p, q⟩ ⟨p', q'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    obtain rfl := add_right_cancel h2
    exact ⟨rfl, add_left_cancel h1⟩
  · rintro ⟨N, y⟩
    exact ⟨(y - H N * v1, N - (y - H N * v1)), by simp⟩

variable {k : ℕ}
abbrev Sec (k : ℕ) (F : Type*) := (Fin k → Fin k → F) × (Fin k → Fin k → F)
def Pv (a : Sec k F) (i j : Fin k) : F := a.1 i j + a.1 j i
def Nv (a : Sec k F) (i j : Fin k) : F := a.2 i j + a.2 j i
def xv (H : Fin k → Fin k → F → F → F) (a : Sec k F) (i j : Fin k) : F :=
  H (min i j) (max i j) (Pv a i j) (Nv a i j)
def yv (H : Fin k → Fin k → F → F → F) (a : Sec k F) (i j : Fin k) : F :=
  a.2 i j + xv H a i j * a.1 i j
def zv (v : Fin k → F) (a : Sec k F) (i : Fin k) : F := v i + ∑ j with j ≠ i, a.1 i j
def Phi (H : Fin k → Fin k → F → F → F) (t : Fin k → Fin k → F) (a : Sec k F) : Sec k F :=
  (fun i j => a.1 i j + t i j, fun i j => a.2 i j - xv H a i j * t i j)

/-- One lab. Honest set S ∋ h; v, v' agree off S. An edge-local bijection of all pads and masks keeps
(P,Nu,x,y), all words on edges with a corrupt end and every z_i, except that z_h moves by Σv'-Σv
(0 if admissible and complete; h is any honest member, so take a silent one otherwise). -/
theorem shift (H : Fin k → Fin k → F → F → F) (S : Finset (Fin k)) (v v' : Fin k → F)
    (hoff : ∀ i ∉ S, v i = v' i) (h : Fin k) (hh : h ∈ S) :
    ∃ Φ : Sec k F → Sec k F, Function.Bijective Φ ∧
      (∀ a b i j, a.1 i j = b.1 i j → a.1 j i = b.1 j i → a.2 i j = b.2 i j → a.2 j i = b.2 j i →
        (Φ a).1 i j = (Φ b).1 i j ∧ (Φ a).2 i j = (Φ b).2 i j) ∧ ∀ a,
      Pv (Φ a) = Pv a ∧ Nv (Φ a) = Nv a ∧ xv H (Φ a) = xv H a ∧ yv H (Φ a) = yv H a ∧
      (∀ i, zv v' (Φ a) i = zv v a i + if i = h then ∑ j, v' j - ∑ j, v j else 0) ∧
      ∀ i j, (i ∉ S ∨ j ∉ S) → (Φ a).1 i j = a.1 i j ∧ (Φ a).2 i j = a.2 i j := by
  set t : Fin k → Fin k → F :=
    fun i j => (if j = h then v i - v' i else 0) - (if i = h then v j - v' j else 0) with ht
  have xsym : ∀ (a : Sec k F) i j, xv H a j i = xv H a i j := by
    intro a i j; simp only [xv, min_comm j i, max_comm j i, Pv, Nv, add_comm (a.1 j i), add_comm (a.2 j i)]
  have inv : ∀ t : Fin k → Fin k → F, (∀ i j, t j i = -t i j) → ∀ a,
      Pv (Phi H t a) = Pv a ∧ Nv (Phi H t a) = Nv a ∧ xv H (Phi H t a) = xv H a := by
    intro t at' a
    have hs : Pv (Phi H t a) = Pv a := by funext i j; simp only [Pv, Phi, at' i j]; ring
    have hN : Nv (Phi H t a) = Nv a := by
      funext i j; simp only [Nv, Phi, at' i j, xsym a i j]; ring
    exact ⟨hs, hN, by funext i j; simp only [xv, hs, hN]⟩
  have can : ∀ t : Fin k → Fin k → F, (∀ i j, t j i = -t i j) → ∀ a, Phi H (-t) (Phi H t a) = a := by
    intro t at' a
    rw [Phi, (inv t at' a).2.2]; ext i j <;> simp [Phi]
  have at' : ∀ i j, t j i = -t i j := fun i j => by simp only [ht]; ring
  refine ⟨Phi H t, Function.bijective_iff_has_inverse.2 ⟨Phi H (-t), can t at', fun a => ?_⟩, ?_,
    fun a => ⟨(inv t at' a).1, (inv t at' a).2.1, (inv t at' a).2.2, ?_, ?_, ?_⟩⟩
  · simpa using can (-t) (fun i j => by simp [at' i j]) a
  · intro a b i j h1 h2 h3 h4
    simp only [Phi, xv, Pv, Nv, h1, h2, h3, h4, and_self]
  · funext i j; simp only [yv, (inv t at' a).2.2]; simp only [Phi]; ring
  · intro i
    have e : ∑ j with j ≠ i, t i j = ∑ j, t i j :=
      sum_filter_of_ne fun j _ c e => c (by simp [ht, e])
    simp only [zv, Phi, sum_add_distrib, e]
    by_cases c : i = h <;> simp [ht, c, sum_sub_distrib] <;> ring
  · intro i j hij
    have : t i j = 0 := by
      rcases hij with c | c
      · have : i ≠ h := fun e => c (e ▸ hh)
        simp [ht, this, hoff i c]
      · have : j ≠ h := fun e => c (e ▸ hh)
        simp [ht, this, hoff j c]
    simp [Phi, this]

/-- the whole opened view of one lab -/
def view (H : Fin k → Fin k → F → F → F) (S : Finset (Fin k)) (v : Fin k → F) (a : Sec k F) :=
  (Pv a, Nv a, xv H a, yv H a, zv v a,
    fun i j => if i ∉ S ∨ j ∉ S then (a.1 i j, a.2 i j) else (0, 0))

/-- equal laws: any real test of the view, uniform pads, equal sums -/
theorem law [Fintype F] (H : Fin k → Fin k → F → F → F) (S : Finset (Fin k)) (v v' : Fin k → F)
    (hoff : ∀ i ∉ S, v i = v' i) (hsum : ∑ i, v i = ∑ i, v' i) (D : _ → ℝ) :
    ∑ a, D (view H S v a) = ∑ a, D (view H S v' a) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨h, hh⟩
  · rw [show v = v' from funext fun i => hoff i (by simp)]
  obtain ⟨Φ, b, -, c⟩ := shift H S v v' hoff h hh
  refine b.sum_comp (fun a => D (view H S v' a)) ▸ sum_congr rfl fun a _ => ?_
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c a
  have c5' : zv v' (Φ a) = zv v a := funext fun i => by simp [c5, hsum]
  simp only [view, c1, c2, c3, c4, c5']
  congr 6; funext i j
  split_ifs with q
  · rw [(c6 i j q).1, (c6 i j q).2]
  · rfl

/-- what the advert and tag of party i show of its words (w, μ_v, μ_w): the tag and the two offsets -/
def advView (x0 : F → F → F) (v : F) (b : F × F × F) : F × F × F :=
  (b.1 + x0 (v - b.2.1) (b.1 - b.2.2) * v, v - b.2.1, b.1 - b.2.2)

/-- The last step of Theorem 2, with the adverts. The view holds all tags and offsets, the words of the corrupt
members, and the opened view of one lab, whose challenges x may depend on all tags and offsets. Its law is the same
for two value vectors that agree outside the honest set S and have the same sum. -/
theorem law_adverts [Fintype F] (x0 : Fin k → F → F → F) (H : (Fin k → F × F × F) → Fin k → Fin k → F → F → F)
    (S : Finset (Fin k)) (v v' : Fin k → F) (hoff : ∀ i ∉ S, v i = v' i) (hsum : ∑ i, v i = ∑ i, v' i)
    (D : _ → ℝ) :
    ∑ b : Fin k → F × F × F, ∑ a, D (fun i => advView (x0 i) (v i) (b i), fun i => if i ∈ S then 0 else b i,
      view (H fun i => advView (x0 i) (v i) (b i)) S v a) =
    ∑ b : Fin k → F × F × F, ∑ a, D (fun i => advView (x0 i) (v' i) (b i), fun i => if i ∈ S then 0 else b i,
      view (H fun i => advView (x0 i) (v' i) (b i)) S v' a) := by
  let e := fun (v : Fin k → F) i => Equiv.ofBijective _ (adv_bij (v i) (x0 i))
  refine Fintype.sum_equiv (Equiv.piCongrRight fun i => (e v i).trans (e v' i).symm) _ _ fun b => ?_
  have h1 : (fun i => advView (x0 i) (v' i) ((e v' i).symm (e v i (b i)))) = fun i => advView (x0 i) (v i) (b i) :=
    funext fun i => (e v' i).apply_symm_apply _
  have h2 : (fun i => if i ∈ S then 0 else (e v' i).symm (e v i (b i))) = fun i => if i ∈ S then 0 else b i :=
    funext fun i => by
      split_ifs with c
      · rfl
      · rw [Equiv.symm_apply_eq]; simp [e, hoff i c]
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.trans_apply, h1, h2]
  exact law _ S v v' hoff hsum fun t => D (_, _, t)

/-- the two-party form: the law of (Υ, Y₁, Y₂) depends only on v₁ + v₂ -/
theorem law_k2 [Fintype F] (H : F → F) (v1 v2 v1' v2' : F) (h : v1 + v2 = v1' + v2') (D : F × F × F → ℝ) :
    ∑ a : F × F, D (a.1 + a.2, a.1 + H (a.1 + a.2) * v1, a.2 + H (a.1 + a.2) * v2) =
    ∑ a : F × F, D (a.1 + a.2, a.1 + H (a.1 + a.2) * v1', a.2 + H (a.1 + a.2) * v2') := by
  simp only [(k2 H v1 v2).2, (k2 H v1' v2').2, h]
  exact ((k2 H v1 v2).1.sum_comp fun t => D (t.1, t.2, t.1 + H t.1 * (v1' + v2') - t.2)).trans
    ((k2 H v1' v2').1.sum_comp fun t => D (t.1, t.2, t.1 + H t.1 * (v1' + v2') - t.2)).symm

/-- different values meet the hypotheses: three honest members of four, with the same sum -/
example [Nontrivial F] : ∃ (S : Finset (Fin 4)) (v v' : Fin 4 → F), v ≠ v' ∧ (∀ i ∉ S, v i = v' i) ∧
    ∑ i, v i = ∑ i, v' i :=
  ⟨{0, 1, 2}, ![1, 0, 0, 1], ![0, 1, 0, 1], fun h => by simpa using congrFun h 0,
    fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_four]⟩

/-- The view shows the sum, so the hypothesis on the sums is needed; and with one honest member h it shows that
member's value. -/
theorem view_shows_sum {H : Fin k → Fin k → F → F → F} {S v v' a a'} (e : view H S v a = view H S v' a') :
    ∑ i, v i = ∑ i, v' i ∧ ∀ h, S = {h} → v h = v' h := by
  have s : ∀ (v : Fin k → F) a, ∑ i, zv v a i - ∑ i, ∑ j with i < j, Pv a i j = ∑ i, v i := fun v a => by
    simp only [zv, Pv, sum_add_distrib (s := univ), BalanceAlgebra.telescope, add_sub_cancel_right]
  simp only [view, Prod.mk.injEq] at e
  obtain ⟨e1, -, -, -, e2, e3⟩ := e
  refine ⟨by rw [← s v a, e1, e2, s], fun h hS => ?_⟩
  have := congrFun e2 h
  rwa [zv, zv, sum_congr rfl fun j hj => show a.1 h j = a'.1 h j by
    have := congrFun₂ e3 h j
    simp_all, add_left_inj] at this

/-- Words must not meet two challenges: two views of the same pads and blinders show (x - x') p_ij, and two tags
for the same w show (x₀ - x₀') v. -/
theorem two_challenges (H H' : Fin k → Fin k → F → F → F) (S v a i j) (x x' u : F) (b) :
    (view H S v a).2.2.2.1 i j - (view H' S v a).2.2.2.1 i j =
      ((view H S v a).2.2.1 i j - (view H' S v a).2.2.1 i j) * a.1 i j ∧
    (advView (fun _ _ => x) u b).1 - (advView (fun _ _ => x') u b).1 = (x - x') * u := by
  simp only [view, yv, advView]; constructor <;> ring
end HidingBijections
#print axioms HidingBijections.adv_bij
#print axioms HidingBijections.k2
#print axioms HidingBijections.shift
#print axioms HidingBijections.law
#print axioms HidingBijections.law_adverts
#print axioms HidingBijections.law_k2
#print axioms HidingBijections.view_shows_sum
#print axioms HidingBijections.two_challenges
