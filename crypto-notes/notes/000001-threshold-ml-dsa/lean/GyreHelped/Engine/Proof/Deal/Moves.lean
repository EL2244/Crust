import GyreHelped.Engine.Proof.Deal.Batch
/-! # Moves: a change of the extracted sharings and covers is a shift of honest streams

Fix `M - h` honest dealers `D`. To move output `o` of dealing number `u` by `Δ (u (M - h) + o)`, dealer `i` of `D` moves its dealing
`u` by `∑ₒ cᵢ,ₒ Δ (u (M - h) + o)`, with `cᵢ,ₒ` the coefficients of its Lagrange basis polynomial on `D` (`comb`): then
`∑ᵢ (i + 1)^o cᵢ,ₒ' = [o = o']`, since `∑ᵢ (i + 1)^o Lᵢ = X^o` (`vandermonde_coeff`). A dealer moves a random sharing by shifting
its seeded receivers' stream points and a cover by shifting the points outside `solved`; the pads take the opposite shift at
each sent value, so what it sends stays. -/
noncomputable section
namespace GyreHelped.Engine.Deal
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {g : Geometry}

/-! ## Solving the Vandermonde map -/

/-- Dealer `i`'s share of the moves `Δ` of the `n` outputs of dealing number `u`: `∑ₒ cᵢ,ₒ Δ (u n + o)` for `i` in `D`, and 0
for other dealers. -/
def comb {V : Type} [AddCommGroup V] [Module Fq V] {M : ℕ} (D : Finset (Fin M)) (n : ℕ) (Δ : ℕ → V) (i : Fin M) (u : ℕ) : V :=
  if i ∈ D then ∑ o ∈ range n, (Lagrange.basis D helperPt i).coeff o • Δ (u * n + o) else 0

theorem vandermonde_coeff {M : ℕ} (hM : M ≤ 1024) (D : Finset (Fin M)) {o : ℕ} (ho : o < #D) (o' : ℕ) :
    ∑ i ∈ D, helperPt i ^ o * (Lagrange.basis D helperPt i).coeff o' = if o' = o then 1 else 0 := by
  have hX : Lagrange.interpolate D helperPt (fun i => (X ^ o : Fq[X]).eval (helperPt i)) = X ^ o :=
    interpolate_eval_self D helperPt (helper_inj hM).injOn _ (by rw [degree_X_pow]; exact_mod_cast ho)
  rw [← coeff_X_pow, ← hX, Lagrange.interpolate_apply, finset_sum_coeff]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul, eval_pow, eval_X]

theorem sum_comb {V : Type} [AddCommGroup V] [Module Fq V] {M : ℕ} (hM : M ≤ 1024) (D : Finset (Fin M)) (Δ : ℕ → V) (u : ℕ)
    {o : ℕ} (ho : o < #D) : ∑ i, helperPt i ^ o • comb D #D Δ i u = Δ (u * #D + o) := by
  have e : ∀ i, helperPt i ^ o • comb D #D Δ i u =
      if i ∈ D then ∑ o' ∈ range #D, (helperPt i ^ o * (Lagrange.basis D helperPt i).coeff o') • Δ (u * #D + o') else 0 := by
    intro i; unfold comb; split_ifs
    · rw [smul_sum]; exact sum_congr rfl fun o' _ => by rw [smul_smul]
    · rw [smul_zero]
  simp_rw [e]
  rw [sum_ite_mem, univ_inter, sum_comm]
  simp_rw [← sum_smul, vandermonde_coeff hM D ho, ite_smul, one_smul, zero_smul]
  simp [ho]

theorem map_comb {V W : Type} [AddCommGroup V] [Module Fq V] [AddCommGroup W] [Module Fq W] {M : ℕ} (L : V →ₗ[Fq] W)
    (D : Finset (Fin M)) (n : ℕ) (Δ : ℕ → V) (i : Fin M) (u : ℕ) : L (comb D n Δ i u) = comb D n (fun x => L (Δ x)) i u := by
  unfold comb; split_ifs <;> simp [map_sum, map_smul]

theorem comb_eq_zero {V : Type} [AddCommGroup V] [Module Fq V] {M : ℕ} (D : Finset (Fin M)) (n : ℕ) {Δ : ℕ → V}
    (h : ∀ x, Δ x = 0) (i : Fin M) (u : ℕ) : comb D n Δ i u = 0 := by
  unfold comb; split_ifs <;> simp [h]

theorem comb_out {V : Type} [AddCommGroup V] [Module Fq V] {M : ℕ} {D : Finset (Fin M)} {i : Fin M} (hi : i ∉ D) (n : ℕ)
    (Δ : ℕ → V) (u : ℕ) : comb D n Δ i u = 0 := by
  simp [comb, hi]

theorem natDegree_comb {M : ℕ} (D : Finset (Fin M)) (n : ℕ) {Δ : ℕ → Fq[X]} {d : ℕ} (h : ∀ x, (Δ x).natDegree ≤ d) (i : Fin M)
    (u : ℕ) : (comb D n Δ i u).natDegree ≤ d := by
  unfold comb; split_ifs
  · exact natDegree_sum_le_of_forall_le _ _ fun o _ => (natDegree_smul_le _ _).trans (h _)
  · simp

theorem comb_eval {M : ℕ} (D : Finset (Fin M)) (n : ℕ) (Δ : ℕ → Fq[X]) (i : Fin M) (u : ℕ) (x : Fq) :
    (comb D n Δ i u).eval x = comb D n (fun y => (Δ y).eval x) i u :=
  map_comb (Polynomial.leval x) D n Δ i u

theorem comb_apply {M : ℕ} (D : Finset (Fin M)) (n : ℕ) (Δ : ℕ → Fin M → Fq) (i : Fin M) (u : ℕ) (j : Fin M) :
    comb D n Δ i u j = comb D n (fun y => Δ y j) i u :=
  map_comb (LinearMap.proj j) D n Δ i u

/-! ## The shift -/

section Shift
variable (g) (c : Count) (Ch D : Finset (Fin g.M)) (Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq))

/-- Where the covers' values start in what dealer `i` sends `j`. -/
def offset (i j : Fin g.M) : ℕ := if j ∈ seeded g i then 0 else dealings g c.random
/-- The move of the value at place `p` of what dealer `i` sends `j`. -/
def padMove (i j : Fin g.M) (p : ℕ) : Fq :=
  if j ∉ seeded g i ∧ p < dealings g c.random then (comb D #D Δ.1 i p).eval (helperPt j)
  else if j ∈ solved g i ∧ offset g c i j ≤ p ∧ p < offset g c i j + dealings g c.cover then
    comb D #D Δ.2 i (p - offset g c i j) j
  else 0
/-- The shift of the streams that realizes the moves `Δ`, with the dealers `D`. -/
def shift : Streams g.M := fun i j x =>
  if i ∈ Ch ∨ j ∈ Ch then 0
  else if (Nat.unpair x).1 = 0 ∧ (Nat.unpair x).2 < dealings g c.random then (comb D #D Δ.1 i (Nat.unpair x).2).eval (helperPt j)
  else if (Nat.unpair x).1 = 1 ∧ (Nat.unpair x).2 < dealings g c.cover then comb D #D Δ.2 i (Nat.unpair x).2 j
  else if (Nat.unpair x).1 = 2 ∧ (Nat.unpair x).2 < dealings g c.random + dealings g c.cover then
    -padMove g c D Δ i j (Nat.unpair x).2
  else 0
end Shift

section Facts
variable {c : Count} {Ch D : Finset (Fin g.M)} {Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)}

/-- The premises: `D` holds honest dealers, and the moves vanish at the corrupt helpers. -/
structure Good (g : Geometry) (Ch D : Finset (Fin g.M)) (Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)) : Prop where
  (honest : ∀ i ∈ D, i ∉ Ch) (deg : ∀ x, (Δ.1 x).natDegree ≤ g.D₀) (zero1 : ∀ x, ∀ j ∈ Ch, (Δ.1 x).eval (helperPt j) = 0)
  (zero2 : ∀ x, ∀ j ∈ Ch, Δ.2 x j = 0) (lanes : ∀ x, throughLanes g.κ univ (Δ.2 x) = 0)

theorem comb1_eval_bad (hG : Good g Ch D Δ) {j : Fin g.M} (hj : j ∈ Ch) (i : Fin g.M) (u : ℕ) :
    (comb D #D Δ.1 i u).eval (helperPt j) = 0 := by
  rw [comb_eval]; exact comb_eq_zero D _ (fun x => hG.zero1 x j hj) i u

theorem comb2_bad (hG : Good g Ch D Δ) {j : Fin g.M} (hj : j ∈ Ch) (i : Fin g.M) (u : ℕ) : comb D #D Δ.2 i u j = 0 := by
  rw [comb_apply]; exact comb_eq_zero D _ (fun x => hG.zero2 x j hj) i u

theorem comb_dealer_bad {V : Type} [AddCommGroup V] [Module Fq V] (hG : Good g Ch D Δ) {i : Fin g.M} (hi : i ∈ Ch) (Δ' : ℕ → V)
    (u : ℕ) : comb D #D Δ' i u = 0 :=
  comb_out (fun h => hG.honest i h hi) _ _ _

theorem comb2_lanes (hG : Good g Ch D Δ) (i : Fin g.M) (u : ℕ) : throughLanes g.κ univ (comb D #D Δ.2 i u) = 0 := by
  rw [map_comb]; exact comb_eq_zero D _ hG.lanes i u

theorem padMove_bad (hG : Good g Ch D Δ) {i j : Fin g.M} (h : i ∈ Ch ∨ j ∈ Ch) (p : ℕ) : padMove g c D Δ i j p = 0 := by
  unfold padMove
  rcases h with h | h
  · simp [comb_dealer_bad hG h]
  · simp [comb1_eval_bad hG h, comb2_bad hG h]

theorem shift_random (hG : Good g Ch D Δ) (i j : Fin g.M) {u : ℕ} (hu : u < dealings g c.random) :
    shift g c Ch D Δ i j (place .random u) = (comb D #D Δ.1 i u).eval (helperPt j) := by
  by_cases h : i ∈ Ch ∨ j ∈ Ch
  · rw [show shift g c Ch D Δ i j (place .random u) = 0 by simp [shift, h]]
    rcases h with h | h
    · rw [comb_dealer_bad hG h]; simp
    · rw [comb1_eval_bad hG h]
  · simp [shift, h, place, Use.tag, hu]

theorem shift_cover (hG : Good g Ch D Δ) (i j : Fin g.M) {u : ℕ} (hu : u < dealings g c.cover) :
    shift g c Ch D Δ i j (place .cover u) = comb D #D Δ.2 i u j := by
  by_cases h : i ∈ Ch ∨ j ∈ Ch
  · rw [show shift g c Ch D Δ i j (place .cover u) = 0 by simp [shift, h]]
    rcases h with h | h
    · rw [comb_dealer_bad hG h]; rfl
    · rw [comb2_bad hG h]
  · simp [shift, h, place, Use.tag, hu]

theorem shift_pad (hG : Good g Ch D Δ) (i j : Fin g.M) {p : ℕ} (hp : p < dealings g c.random + dealings g c.cover) :
    shift g c Ch D Δ i j (place .pad p) = -padMove g c D Δ i j p := by
  by_cases h : i ∈ Ch ∨ j ∈ Ch
  · rw [show shift g c Ch D Δ i j (place .pad p) = 0 by simp [shift, h], padMove_bad hG h, neg_zero]
  · simp [shift, h, place, Use.tag, hp]

theorem shift_support (i j : Fin g.M) (x : ℕ) (h : i ∈ Ch ∨ j ∈ Ch ∨ x ∉ batchPlaces g c) : shift g c Ch D Δ i j x = 0 := by
  unfold shift
  rcases h with h | h | h
  · simp [h]
  · simp [h]
  · have hx : x = Nat.pair (Nat.unpair x).1 (Nat.unpair x).2 := (Nat.pair_unpair x).symm
    split_ifs with h0 h1 h2 h3
    · rfl
    · exact absurd (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨_, mem_range.2 h1.2, by
        rw [place, Use.tag, ← h1.1, ← hx]⟩))) h
    · exact absurd (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨_, mem_range.2 h2.2, by
        rw [place, Use.tag, ← h2.1, ← hx]⟩))) h
    · exact absurd (mem_union_right _ (mem_image.2 ⟨_, mem_range.2 h3.2, by rw [place, Use.tag, ← h3.1, ← hx]⟩)) h
    · rfl

end Facts
/-! ## The dealing under the shift -/

section Under
variable {c : Count} {Ch D : Finset (Fin g.M)} {Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)}

theorem randomPoly_shift (hg : g.Ok) (hG : Good g Ch D Δ) (st : Streams g.M) (i : Fin g.M) {u : ℕ}
    (hu : u < dealings g c.random) :
    randomPoly g (st + shift g c Ch D Δ) i u = randomPoly g st i u + comb D #D Δ.1 i u := by
  unfold randomPoly
  rw [show (fun j => (st + shift g c Ch D Δ) i j (place .random u)) =
      (fun j => st i j (place .random u)) + (fun j => shift g c Ch D Δ i j (place .random u)) from rfl, map_add]
  congr 1
  exact interpolate_eq_of_agree _ _ (helper_inj (hM hg)).injOn _
    (degree_lt_of_natDegree_le (natDegree_comb D _ hG.deg i u) (by rw [card_seeded hg]; omega)) fun j _ => shift_random hG i j hu

theorem through_eval_helper (hg : g.Ok) (v : Fin g.M → Fq) (j : Fin g.M) :
    (Lagrange.interpolate univ helperPt v).eval (helperPt j) = v j :=
  Lagrange.eval_interpolate_at_node _ (helper_inj (hM hg)).injOn (mem_univ j)

theorem coverPoly_shift (hg : g.Ok) (hG : Good g Ch D Δ) (st : Streams g.M) (i : Fin g.M) {u : ℕ}
    (hu : u < dealings g c.cover) :
    coverPoly g (st + shift g c Ch D Δ) i u = coverPoly g st i u + Lagrange.interpolate univ helperPt (comb D #D Δ.2 i u) := by
  unfold coverPoly
  rw [show Sum.elim (fun j => (st + shift g c Ch D Δ) i j (place .cover u)) (0 : Fin g.κ → Fq) =
      Sum.elim (fun j => st i j (place .cover u)) 0 + Sum.elim (fun j => shift g c Ch D Δ i j (place .cover u)) 0 by
    funext x; rcases x with x | x <;> simp, map_add]
  congr 1
  refine interpolate_eq_of_agree _ _ (node_injective hg).injOn _ ?_ fun x _ => ?_
  · have := Lagrange.degree_interpolate_lt (comb D #D Δ.2 i u) (helper_inj (hM hg)).injOn (s := univ)
    rw [card_univ, Fintype.card_fin] at this
    rwa [card_coverNodes hg]
  · rcases x with j | s
    · simp only [Sum.elim_inl, node]
      rw [shift_cover hG i j hu, through_eval_helper hg]
    · simp only [Sum.elim_inr, Pi.zero_apply, node]
      rw [← throughLanes_eq_eval g.κ univ, comb2_lanes hG]; rfl

theorem padMove_random {i j : Fin g.M} (hj : j ∉ seeded g i) {p : ℕ} (hp : p < dealings g c.random) :
    padMove g c D Δ i j p = (comb D #D Δ.1 i p).eval (helperPt j) := by
  simp [padMove, hj, hp]

theorem padMove_cover {i j : Fin g.M} (hj : j ∈ solved g i) (u : ℕ) (hu : u < dealings g c.cover) :
    padMove g c D Δ i j (offset g c i j + u) = comb D #D Δ.2 i u j := by
  unfold padMove
  rw [if_neg, if_pos ⟨hj, by omega, by omega⟩, Nat.add_sub_cancel_left]
  rintro ⟨hs, hlt⟩
  simp [offset, hs] at hlt

theorem offset_le (i j : Fin g.M) : offset g c i j ≤ dealings g c.random := by
  unfold offset; split_ifs <;> omega

theorem takenRandom_shift (hg : g.Ok) (hG : Good g Ch D Δ) (st : Streams g.M) (i j : Fin g.M) (got : List Fq) {u : ℕ}
    (hu : u < dealings g c.random) :
    takenRandom g (st + shift g c Ch D Δ) i j got u = takenRandom g st i j got u + (comb D #D Δ.1 i u).eval (helperPt j) := by
  unfold takenRandom
  by_cases h1 : i = j
  · rw [if_pos h1, if_pos h1, randomPoly_shift hg hG st i hu, eval_add]
  by_cases h2 : j ∈ seeded g i
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
    show st i j _ + shift g c Ch D Δ i j _ = _
    rw [shift_random hG i j hu]
  · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
    show _ - (st i j _ + shift g c Ch D Δ i j _) = _
    rw [shift_pad hG i j (by omega), padMove_random h2 hu]; ring

theorem takenCover_shift (hg : g.Ok) (hG : Good g Ch D Δ) (st : Streams g.M) (i j : Fin g.M) (got : List Fq) {u : ℕ}
    (hu : u < dealings g c.cover) :
    takenCover g c (st + shift g c Ch D Δ) i j got u = takenCover g c st i j got u + comb D #D Δ.2 i u j := by
  unfold takenCover
  by_cases h1 : i = j
  · rw [if_pos h1, if_pos h1, coverPoly_shift hg hG st i hu, eval_add, through_eval_helper hg]
  by_cases h2 : j ∈ solved g i
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
    have e := padMove_cover (c := c) (D := D) (Δ := Δ) h2 u hu
    have hle := offset_le (c := c) i j
    unfold offset at e hle
    show _ - (st i j _ + shift g c Ch D Δ i j _) = _
    rw [shift_pad hG i j (by omega), e]; ring
  · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]
    show st i j _ + shift g c Ch D Δ i j _ = _
    rw [shift_cover hG i j hu]

end Under
/-! ## What is sent stays -/

section Sent
variable {c : Count} {Ch D : Finset (Fin g.M)} {Δ : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)}

/-- The value before its pad at place `n` of what dealer `i` sends `j`. -/
def sentVal (g : Geometry) (c : Count) (st : Streams g.M) (i j : Fin g.M) (n : ℕ) : Fq :=
  if j ∉ seeded g i ∧ n < dealings g c.random then (randomPoly g st i n).eval (helperPt j)
  else (coverPoly g st i (n - offset g c i j)).eval (helperPt j)
/-- How many values dealer `i` sends `j`. -/
def sentLen (g : Geometry) (c : Count) (i j : Fin g.M) : ℕ := offset g c i j + if j ∈ solved g i then dealings g c.cover else 0

theorem sent_eq_map (c : Count) (st : Streams g.M) {i j : Fin g.M} (hij : i ≠ j) :
    sent g c st i j = (List.range (sentLen g c i j)).map fun n => sentVal g c st i j n + st i j (place .pad n) := by
  apply List.ext_getElem
  · by_cases hs : j ∈ seeded g i <;> by_cases hv : j ∈ solved g i <;> simp [sent, sentLen, offset, hij, hs, hv]
  · intro n h1 h2
    by_cases hs : j ∈ seeded g i <;> by_cases hv : j ∈ solved g i <;>
      simp [sent, sentVal, offset, hij, hs, hv, List.getElem_append] at h1 ⊢
    all_goals first
      | (intro h; omega)
      | (split_ifs <;> first | rfl | omega | simp_all)

theorem sentVal_shift (hg : g.Ok) (hG : Good g Ch D Δ) (st : Streams g.M) (i j : Fin g.M) {n : ℕ} (hn : n < sentLen g c i j) :
    sentVal g c (st + shift g c Ch D Δ) i j n = sentVal g c st i j n + padMove g c D Δ i j n := by
  unfold sentVal
  by_cases h : j ∉ seeded g i ∧ n < dealings g c.random
  · rw [if_pos h, if_pos h, randomPoly_shift hg hG st i h.2, eval_add, padMove_random h.1 h.2]
  · rw [if_neg h, if_neg h]
    have hv : j ∈ solved g i := by
      by_contra hv
      simp only [sentLen, hv, if_false, add_zero] at hn
      unfold offset at hn
      split_ifs at hn with hs
      · omega
      · exact h ⟨hs, hn⟩
    have hoff : offset g c i j ≤ n := by
      unfold offset; split_ifs with hs
      · omega
      · by_contra hlt; exact h ⟨hs, by omega⟩
    have hu : n - offset g c i j < dealings g c.cover := by simp only [sentLen, hv, if_true] at hn; omega
    have e := padMove_cover (c := c) (D := D) (Δ := Δ) hv (n - offset g c i j) hu
    rw [Nat.add_sub_cancel' hoff] at e
    rw [coverPoly_shift hg hG st i hu, eval_add, through_eval_helper hg, e]

theorem sent_shift (hg : g.Ok) (hG : Good g Ch D Δ) (st : Streams g.M) (i j : Fin g.M) :
    sent g c (st + shift g c Ch D Δ) i j = sent g c st i j := by
  by_cases hij : i = j
  · simp [sent, hij]
  rw [sent_eq_map c _ hij, sent_eq_map c _ hij]
  refine List.map_congr_left fun n hn => ?_
  have hn' : n < sentLen g c i j := List.mem_range.1 hn
  have hlen : sentLen g c i j ≤ dealings g c.random + dealings g c.cover := by
    have := offset_le (c := c) i j; unfold sentLen; split_ifs <;> omega
  rw [sentVal_shift hg hG st i j hn']
  show _ + (st i j _ + shift g c Ch D Δ i j _) = _
  rw [shift_pad hG i j (by omega)]; ring

end Sent

/-! ## Moves -/

theorem comb_add {V : Type} [AddCommGroup V] [Module Fq V] {M : ℕ} (D : Finset (Fin M)) (n : ℕ) (Δ Δ' : ℕ → V) (i : Fin M)
    (u : ℕ) : comb D n (Δ + Δ') i u = comb D n Δ i u + comb D n Δ' i u := by
  unfold comb; split_ifs
  · rw [← sum_add_distrib]; exact sum_congr rfl fun o _ => by rw [Pi.add_apply, smul_add]
  · rw [add_zero]

theorem padMove_add (c : Count) (D : Finset (Fin g.M)) (Δ Δ' : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)) (i j : Fin g.M) (p : ℕ) :
    padMove g c D (Δ + Δ') i j p = padMove g c D Δ i j p + padMove g c D Δ' i j p := by
  unfold padMove
  split_ifs
  · rw [Prod.fst_add, comb_add, eval_add]
  · rw [Prod.snd_add, comb_add, Pi.add_apply]
  · rw [add_zero]

theorem shift_add (c : Count) (Ch D : Finset (Fin g.M)) (Δ Δ' : (ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)) :
    shift g c Ch D (Δ + Δ') = shift g c Ch D Δ + shift g c Ch D Δ' := by
  funext i j x
  simp only [Pi.add_apply]
  unfold shift
  split_ifs
  · rw [add_zero]
  · rw [Prod.fst_add, comb_add, eval_add]
  · rw [Prod.snd_add, comb_add, Pi.add_apply]
  · rw [padMove_add, neg_add]
  · rw [add_zero]

/-- The shift, as an additive map of the change. -/
def shiftHom (c : Count) (Ch D : Finset (Fin g.M)) : ((ℕ → Fq[X]) × (ℕ → Fin g.M → Fq)) →+ Streams g.M :=
  AddMonoidHom.mk' (shift g c Ch D) (shift_add c Ch D)


theorem sum_mul_eval_comb {M : ℕ} (hM : M ≤ 1024) (D : Finset (Fin M)) (Δ : ℕ → Fq[X]) (u : ℕ) {o : ℕ} (ho : o < #D) (y : Fq) :
    ∑ i, helperPt i ^ o * (comb D #D Δ i u).eval y = (Δ (u * #D + o)).eval y := by
  rw [← sum_comb hM D Δ u ho, eval_finset_sum]
  exact sum_congr rfl fun i _ => by rw [eval_smul, smul_eq_mul]

theorem sum_mul_comb_apply {M : ℕ} (hM : M ≤ 1024) (D : Finset (Fin M)) (Δ : ℕ → Fin M → Fq) (u : ℕ) {o : ℕ} (ho : o < #D)
    (j : Fin M) : ∑ i, helperPt i ^ o * comb D #D Δ i u j = Δ (u * #D + o) j := by
  rw [← sum_comb hM D Δ u ho, Finset.sum_apply]
  exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]

/-- **Moves.** -/
theorem moves : Moves := by
  intro g c Ch hg hCh
  have hf := ok_facts hg
  obtain ⟨D, hDsub, hDcard⟩ := exists_subset_card_eq (s := univ \ Ch) (n := g.M - g.h)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega)
  refine ⟨shiftHom c Ch D, fun Δ => ⟨fun i j x h => shift_support i j x h, fun h1 h2 => ?_⟩⟩
  have hG : Good g Ch D Δ := ⟨fun i hi => (mem_sdiff.1 (hDsub hi)).2, fun x => (h1 x).1, fun x => (h1 x).2,
    fun x => (h2 x).1, fun x => (h2 x).2⟩
  have hn : 0 < g.M - g.h := by omega
  have ho : ∀ x, x % (g.M - g.h) < #D := fun x => by rw [hDcard]; exact Nat.mod_lt _ hn
  have hx : ∀ x, x / (g.M - g.h) * #D + x % (g.M - g.h) = x := fun x => by rw [hDcard]; exact Nat.div_add_mod' x _
  show ∀ st : Streams g.M, (∀ i j, i ∉ Ch → sent g c (st + shift g c Ch D Δ) i j = sent g c st i j) ∧ _
  refine fun st => ⟨fun i j _ => sent_shift hg hG st i j, fun got j _ => ⟨fun x hxr => ?_, fun x hxc => ?_⟩⟩
  · show extract g (fun i => takenRandom g (st + shift g c Ch D Δ) i j (got i)) x =
      extract g (fun i => takenRandom g st i j (got i)) x + _
    simp only [extract_eq]
    rw [sum_congr rfl fun i _ => by rw [takenRandom_shift hg hG st i j (got i) (div_lt_of_lt_mul hxr), mul_add],
      sum_add_distrib, sum_mul_eval_comb (hM hg) D Δ.1 _ (ho x), hx x]
  · show extract g (fun i => takenCover g c (st + shift g c Ch D Δ) i j (got i)) x =
      extract g (fun i => takenCover g c st i j (got i)) x + _
    simp only [extract_eq]
    rw [sum_congr rfl fun i _ => by rw [takenCover_shift hg hG st i j (got i) (div_lt_of_lt_mul hxc), mul_add],
      sum_add_distrib, sum_mul_comb_apply (hM hg) D Δ.2 _ (ho x), hx x]

end GyreHelped.Engine.Deal
