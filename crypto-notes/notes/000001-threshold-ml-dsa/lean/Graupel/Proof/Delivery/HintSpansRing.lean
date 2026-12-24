import Common.Tools.EntropyClash
import Graupel.Proof.Delivery.HintPlan
open Common
/-! # Graupel: when two vectors span, and the chance of a given value at a root

At each root of X ^ 256 + 1, two vectors span if some minor of their last three elements is not zero. A root to the
power 128 is a square root of -1, so two short coefficients that lie 128 places apart are fixed by the value at the
root and the other coefficients. -/
noncomputable section
namespace Graupel.Luck.Hint.Span
open Classical Finset Function Common
open Common (mean mean_mono mean_unif_congr)
open Common.Slots (ev elt rt rt_pow evE evE_apply ext_ev ev_elt_app)
open Common.Negacyclic (pair_div_mod divNat_pair modNat_pair)
open Common.Entropy (each_events)
open Common (unif_pi)
open scoped ENNReal

/-! ## The span -/
/-- The value at root i of element j + 2. -/
def last (v : Vec 5 Fq) (i : Fin 256) (j : Fin 3) : Fq := ev (rt i) (elt v j.succ.succ)

theorem solve {y s : Fin 3 → Fq} (h : ∃ j j', y j * s j' ≠ y j' * s j) (a b : Fq) :
    ∃ z : Fin 3 → Fq, ∑ j, z j * y j = a ∧ ∑ j, z j * s j = b := by
  obtain ⟨j, j', h⟩ := h
  have d := sub_ne_zero.2 h
  refine ⟨Pi.single j ((a * s j' - b * y j') / (y j * s j' - y j' * s j)) +
    Pi.single j' ((b * y j - a * s j) / (y j * s j' - y j' * s j)), ?_, ?_⟩ <;>
  · simp only [Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d]
    ring

theorem spans {y s : Vec 5 Fq} (h : ∀ i, ∃ j j', last y i j * last s i j' ≠ last y i j' * last s i j) : Spans y s := by
  rintro ⟨c0, c1, ty, ts⟩
  let left (t : Vec 6 Fq) (v : Vec 5 Fq) (r : Fin 6) (i : Fin 256) : Fq := ev (rt i) (elt t r) -
    (ev (rt i) (elt c0 r) * ev (rt i) (elt v 0) + ev (rt i) (elt c1 r) * ev (rt i) (elt v 1))
  choose z hy hs using fun r i => solve (h i) (left ty y r i) (left ts s r i)
  let A : Mat := fun r => Fin.cons (elt c0 r) (Fin.cons (elt c1 r) fun j => evE.symm fun i => z r i j)
  have e (r i) (j : Fin 3) : ev (rt i) (A r j.succ.succ) = z r i j :=
    (evE_apply _ i).symm.trans (congrFun (evE.apply_symm_apply fun i => z r i j) i)
  have app (v t) (hz : ∀ r i, ∑ j, z r i j * last v i j = left t v r i) : A.app v = t := ext_ev fun r i => by
    rw [ev_elt_app (rt_pow i), Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [e]
    have := hz r i
    simp only [last, left] at this
    rw [this]
    show ev (rt i) (elt c0 r) * _ + (ev (rt i) (elt c1 r) * ev (rt i) (elt v 1) + _) = _
    ring
  refine ⟨A, Prod.ext ?_ (Prod.ext ?_ (Prod.ext (app y ty hy) (app s ts hs)))⟩
  · funext c; show elt c0 c.divNat c.modNat = c0 c; rw [elt, pair_div_mod]
  · funext c; show elt c1 c.divNat c.modNat = c1 c; rw [elt, pair_div_mod]

/-! ## Two short coefficients -/
theorem pair_eq {x : Fq} (hx : x ^ 2 = -1) {a b a' b' : ℤ} (ha : |a| ≤ 1000) (hb : |b| ≤ 1000) (ha' : |a'| ≤ 1000)
    (hb' : |b'| ≤ 1000) (h : (a : Fq) + b * x = a' + b' * x) : a = a' ∧ b = b' := by
  have z : (((a - a') ^ 2 + (b - b') ^ 2 : ℤ) : Fq) = 0 := by
    push_cast
    linear_combination ((a : Fq) - a' - (b - b') * x) * h + ((b : Fq) - b') ^ 2 * hx
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 z
  rw [abs_le] at ha hb ha' hb'
  have u : (a - a') ^ 2 ≤ 2000 ^ 2 := by nlinarith
  have v : (b - b') ^ 2 ≤ 2000 ^ 2 := by nlinarith
  have u0 := sq_nonneg (a - a')
  have v0 := sq_nonneg (b - b')
  have : k = 0 := by simp only [q] at hk; omega
  subst this
  constructor <;> nlinarith

/-- Each place of Q must meet an event that the places outside Q choose, over any finite set of places. -/
theorem events {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (Q : Finset ι) (E : (ι → α) → ι → α → Prop) (c : ℝ≥0∞)
    (hE : ∀ v v', (∀ k ∉ Q, v k = v' k) → E v = E v') (hc : ∀ v k, mean (unif α) (fun a => _root_.Common.ind (E v k a)) ≤ c) :
    mean (unif (ι → α)) (fun v => _root_.Common.ind (∀ k ∈ Q, E v k (v k))) ≤ c ^ #Q := by
  let e := Fintype.equivFin ι
  rw [← mean_unif_congr (Equiv.arrowCongr e.symm (Equiv.refl α)), unif_pi, ← card_map e.toEmbedding]
  refine le_trans (mean_mono _ fun w _ => ind_mono fun h k hk => ?_)
    (each_events _ (Q.map e.toEmbedding) (fun w k a => E (fun i => w (e i)) (e.symm k) a) c
      (fun w w' h => ?_) fun w k => hc _ _)
  · obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
    show E (fun i => w (e i)) (e.symm (e i)) (w (e i))
    rw [e.symm_apply_apply]
    exact h i hi
  · rw [hE (fun i => w (e i)) (fun i => w' (e i)) fun i hi => h _ (by simpa using hi)]

/-- The place of the first coefficient of an element, or of the one 128 places on. -/
def spot (j : Fin 5) (b : Bool) : Fin (5 * 256) := finProdFinEquiv (j, if b then 128 else 0)
theorem spot_inj {j j' b b'} (h : spot j b = spot j' b') : j = j' ∧ b = b' := by
  have := finProdFinEquiv.injective h
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, by cases b <;> cases b' <;> simp_all⟩
theorem ev_two (x : Fq) (d : Vec 5 Fq) (j : Fin 5) (h : ∀ k, k ≠ 0 → k ≠ 128 → elt d j k = 0) :
    ev x (elt d j) = d (spot j false) + d (spot j true) * x ^ 128 := by
  rw [ev, ← sum_subset (subset_univ {0, 128}) fun k _ hk => by
    rw [h k (fun e => hk (by simp [e])) (fun e => hk (by simp [e])), zero_mul], sum_pair (by decide)]
  simp [elt, spot]
theorem ev_add (x : Fq) (a b : Fin 256 → Fq) : ev x (a + b) = ev x a + ev x b := by
  simp only [ev, Pi.add_apply, add_mul, sum_add_distrib]

/-- Each coefficient of W reads one place of its own, as w times a short value whose atoms are at most c. Then the chance
that some elements take, at a root, values which the other elements fix is at most c ^ 2 for each of them. -/
theorem slot {ι α J : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Fintype J] (W : (ι → α) → Vec 5 Fq)
    (π : Fin (5 * 256) → ι) (hπ : Injective π) {w : Fq} (hw : w ≠ 0) (val : α → ℤ) (short : ∀ a, |val a| ≤ 1000) {c : ℝ≥0∞}
    (atom : ∀ z, mean (unif α) (fun a => _root_.Common.ind (val a = z)) ≤ c)
    (reads : ∀ v v', (∀ k ∉ Set.range π, v k = v' k) → ∀ m, W v m = W v' m + w * (val (v (π m)) - val (v' (π m))))
    (col : J → Fin 5) (hcol : Injective col) (τ : J → Vec 5 Fq → Fq)
    (hτ : ∀ j y y', (∀ r ∉ Set.range col, elt y r = elt y' r) → τ j y = τ j y') (i : Fin 256) :
    mean (unif (ι → α)) (fun v => _root_.Common.ind (∀ j, ev (rt i) (elt (W v) (col j)) = τ j (W v))) ≤
      c ^ (2 * Fintype.card J) := by
  let P : J × Bool ↪ ι := ⟨fun x => π (spot (col x.1) x.2), fun x y h =>
    Prod.ext (hcol (spot_inj (hπ h)).1) (spot_inj (hπ h)).2⟩
  let Q := univ.map P
  let b0 : α := Classical.arbitrary α
  let Z (v : ι → α) : ι → α := fun k => if k ∈ Q then b0 else v k
  let x := rt i ^ 128
  have hx : x ^ 2 = -1 := by rw [← pow_mul]; exact rt_pow i
  let R (j : J) (v : ι → α) : Fq := w⁻¹ * (τ j (W (Z v)) - ev (rt i) (elt (W (Z v)) (col j))) + val b0 * (1 + x)
  let E (v : ι → α) (k : ι) (a : α) : Prop := ∃ j s, P (j, s) = k ∧ ∃ b : ℤ, |b| ≤ 1000 ∧
    (if s then (b : Fq) + val a * x else val a + b * x) = R j v
  have card : #Q = 2 * Fintype.card J := by rw [card_map, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [← card]
  refine le_trans (mean_mono _ fun v _ => ind_mono fun h k hk => ?_) (events Q E c (fun v v' h => ?_) fun v k => ?_)
  · obtain ⟨⟨j, s⟩, -, rfl⟩ := mem_map.1 hk
    let d : Vec 5 Fq := fun m => w * (val (v (π m)) - val (Z v (π m)))
    have split : W v = W (Z v) + d := funext (reads v (Z v) fun k hk => by
      rw [show Z v k = v k from if_neg fun hq => by
        obtain ⟨y, -, rfl⟩ := mem_map.1 hq
        exact hk ⟨_, rfl⟩])
    have zero (r : Fin 5) (k : Fin 256) (h : ∀ j s, spot (col j) s ≠ finProdFinEquiv (r, k)) : elt d r k = 0 := by
      have : Z v (π (finProdFinEquiv (r, k))) = v (π (finProdFinEquiv (r, k))) := if_neg fun hq => by
        obtain ⟨y, -, e⟩ := mem_map.1 hq
        exact h _ _ (hπ e)
      simp only [elt, d, this, sub_self, mul_zero]
    have same : τ j (W v) = τ j (W (Z v)) := hτ j _ _ fun r hr => funext fun k => by
      have := zero r k fun j s e => hr ⟨j, (congrArg Prod.fst (finProdFinEquiv.injective e) :)⟩
      rw [split]
      simpa [elt] using this
    have two := ev_two (rt i) d (col j) fun k h0 h1 => zero _ k fun j' s e => by
      have := congrArg Prod.snd (finProdFinEquiv.injective e)
      cases s
      · exact h0 this.symm
      · exact h1 this.symm
    have inQ (s) : Z v (π (spot (col j) s)) = b0 := if_pos (mem_map.2 ⟨(j, s), mem_univ _, rfl⟩)
    have key : (val (v (P (j, false))) : Fq) + val (v (P (j, true))) * x = R j v := by
      have hj := h j
      rw [same, show elt (W v) (col j) = elt (W (Z v)) (col j) + elt d (col j) by rw [split]; rfl, ev_add, two] at hj
      simp only [d, inQ] at hj
      simp only [R, ← hj]
      show (val (v (π (spot (col j) false))) : Fq) + val (v (π (spot (col j) true))) * rt i ^ 128 = _
      simp only [x]
      field_simp
      ring
    cases s
    · exact ⟨j, false, rfl, _, short _, key⟩
    · exact ⟨j, true, rfl, _, short _, key⟩
  · have : Z v = Z v' := funext fun k => by
      by_cases hk : k ∈ Q
      · simp only [Z, if_pos hk]
      · simp only [Z, if_neg hk, h k hk]
    simp only [E, R, this]
  · by_cases ex : ∃ a, E v k a
    · obtain ⟨a, j, s, e, b, hb, h⟩ := ex
      refine le_trans (mean_mono _ fun a' _ => ind_mono ?_) (atom (val a))
      rintro ⟨j', s', e', b', hb', h'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (P.injective (e.trans e'.symm))
      cases s
      · exact (pair_eq hx (short _) hb' (short _) hb (h'.trans h.symm)).1
      · exact (pair_eq hx hb' (short _) hb (short _) (h'.trans h.symm)).2
    · exact ((mean_ind_eq_zero _ _).2 fun a _ h => ex ⟨a, h⟩).trans_le zero_le
end Graupel.Luck.Hint.Span
