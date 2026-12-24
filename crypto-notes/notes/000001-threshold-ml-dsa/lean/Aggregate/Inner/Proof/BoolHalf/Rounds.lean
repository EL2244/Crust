import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Inner.Statement.BoolHalf
/-! # The Boolean half of the inner proof: its rounds and the claims it hands on

This module concerns the Boolean half of the inner proof (section 8 of specs/aggregate-inner-proof.md). It shows that
each run of its sumcheck rounds keeps a false claim false, except with the error bound of a round, and lets a true
claim pass. It defines `colExt`, the extension of a table on words and bits, and uses it to rewrite two claims that
the Boolean half hands on as explicit sums. These are the claim on the slot oracle O1 at the point (zo, pj, ps), which
goes to group 0 of the opening, and the claim that leaves on the tables T and Kc of the specification. -/

open Finset Polynomial Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Circuit.Rounds.Circ
open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum
open scoped Classical

namespace Aggregate.Iop.Inner.BoolProof

section Frame
variable {S T : Type} {κ : ENNReal} {R : T → Prop}

theorem all_bind (p : Prot S) {q : S → Prot T} (h : ∀ s, Doomed κ R (q s)) :
    Doomed κ R (p.bind q) :=
  Doomed.bind (R := fun _ => False) (fun s _ => h s) (doomed_of_false κ p)

theorem all_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot T}
    (h : ∀ c, Doomed κ R (k c)) : Doomed κ R (draw C k) :=
  doomed_chal_of_bad ∅ (by simp [Pr]) fun c _ => h c

theorem nd_all {C : Type} [Fintype C] [Nonempty C] {k : C → Prot T} {δ : ℚ} (h0 : 0 ≤ δ)
    (h1 : δ < 1) (h : ∀ c, ¬ Doomed (ENNReal.ofReal δ) R (k c)) :
    ¬ Doomed (ENNReal.ofReal δ) R (draw C k) :=
  nd_draw Set.univ h0 (by rwa [chance_univ]) fun c _ => h c

end Frame

variable {E : Type} [Field E] [Fintype E]

theorem rounds_sound {M σ : Type} (step : ℕ → σ → M → E → σ) (proj : σ → E) (wt : E → Bool → E)
    (τ : ℕ → E) {Q : (ℕ → E) → E} {d : ℕ} (hQ : MDeg d Q)
    (hd : ∀ k s m, Deg d fun x => proj (step k s m x))
    (hs : ∀ k s m, wt (τ k) false * proj (step k s m 0) + wt (τ k) true * proj (step k s m 1) = proj s)
    {κ : ℚ} (hκ : (d : ℚ) / Fintype.card E ≤ κ) : ∀ {ks : List ℕ}, ks.Nodup →
    ∀ st : σ × (ℕ → E), (∀ k ∈ ks, wt (st.2 k) = wt (τ k)) → proj st.1 ≠ wSum wt Q ks st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => proj o.1 = Q o.2) (boolRounds step ks st)
  | [], _, _, _, h => h
  | k :: ks, hn, st, hw, h => by
    have hk := (List.nodup_cons.1 hn).1
    intro m
    refine doomed_draw_of
      {x | proj (step k st.1 m x) = wSum wt Q ks (Function.update st.2 k x)}
      (((hd k st.1 m).chance_eq (wSum_deg hQ hk st.2) fun e => h ?_).trans hκ) fun x hx => ?_
    · rw [← hs k st.1 m, e 0, e 1, wSum, hw k (by simp)]
    · refine rounds_sound step proj wt τ hQ hd hs hκ (List.nodup_cons.1 hn).2 _ (fun j hj => ?_) hx
      have : j ≠ k := fun e => hk (e ▸ hj)
      simp only [Function.update_of_ne this]
      exact hw j (by simp [hj])

theorem rounds_live {M σ ι : Type} (step : ℕ → σ → M → E → σ) (proj : ι → σ → E)
    (wt : ι → E → Bool → E) (τ : ℕ → E) {Q : ι → (ℕ → E) → E} {d : ℕ} (hQ : ∀ i, MDeg d (Q i))
    (hm : ∀ k s (φ : ι → E → E), (∀ i, Deg d (φ i)) →
      (∀ i, proj i s = wt i (τ k) false * φ i 0 + wt i (τ k) true * φ i 1) →
      ∃ m, ∀ i x, proj i (step k s m x) = φ i x)
    {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) : ∀ {ks : List ℕ}, ks.Nodup →
    ∀ st : σ × (ℕ → E), (∀ i, ∀ k ∈ ks, wt i (st.2 k) = wt i (τ k)) →
    (∀ i, proj i st.1 = wSum (wt i) (Q i) ks st.2) →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => ∀ i, proj i o.1 = Q i o.2) (boolRounds step ks st)
  | [], _, _, _, h => fun hn => hn h
  | k :: ks, hn, st, hw, h => by
    have hk := (List.nodup_cons.1 hn).1
    obtain ⟨m, hm'⟩ := hm k st.1 (fun i x => wSum (wt i) (Q i) ks (Function.update st.2 k x))
      (fun i => wSum_deg (hQ i) hk st.2) fun i => by rw [h i, wSum, hw i k (by simp)]
    refine nd_send m (nd_all h0 h1 fun x => ?_)
    refine rounds_live step proj wt τ hQ hm h0 h1 (List.nodup_cons.1 hn).2 _ (fun i j hj => ?_)
      fun i => hm' i x
    have : j ≠ k := fun e => hk (e ▸ hj)
    simp only [Function.update_of_ne this]
    exact hw i j (by simp [hj])

variable [CharP E 2]

omit [Fintype E] in
theorem h2 : (2 : E) = 0 := CharTwo.two_eq_zero

omit [Fintype E] [CharP E 2] in
theorem deg_eq (r : ℕ → E) (k : ℕ) (c : E) (m : E × E) : Deg 2 (eqStep r k c m) :=
  ⟨C (c + r k * m.1) + X * (C (m.1 + m.2) + X * C m.2), by compute_degree, fun t => by simp only [eqStep, eval_add, eval_mul, eval_C, eval_X]⟩
omit [Fintype E] [CharP E 2] in
theorem deg_plain (k : ℕ) (c : E) (m : E × E) : Deg 2 (plainStep k c m) :=
  ⟨C m.1 + X * (C (c + m.2) + X * C m.2), by compute_degree, fun t => by simp only [plainStep, eval_add, eval_mul, eval_C, eval_X]⟩
omit [Fintype E] [CharP E 2] in
theorem deg_lane (k : ℕ) (c : E) (m : E × E × E) : Deg 3 (laneStep k c m) :=
  ⟨C m.1 + X * (C (c + m.2.1 + m.2.2) + X * (C m.2.1 + X * C m.2.2)), by compute_degree,
    fun t => by simp only [laneStep, eval_add, eval_mul, eval_C, eval_X]⟩

omit [Fintype E] in
theorem sum_eq (r : ℕ → E) (k : ℕ) (c : E) (m : E × E) :
    wtEq (r k) false * eqStep r k c m 0 + wtEq (r k) true * eqStep r k c m 1 = c := by
  simp only [wtEq, eqStep, if_true, Bool.false_eq_true, if_false]
  linear_combination (r k * c + r k * m.1 + r k * r k * m.1 + r k * m.2) * (h2 (E := E))
omit [Fintype E] in
theorem sum_plain (a : E) (k : ℕ) (c : E) (m : E × E) :
    wtOne a false * plainStep k c m 0 + wtOne a true * plainStep k c m 1 = c := by
  simp only [wtOne, plainStep]
  linear_combination (m.1 + m.2) * (h2 (E := E))
omit [Fintype E] in
theorem sum_lane (a : E) (k : ℕ) (c : E) (m : E × E × E) :
    wtOne a false * laneStep k c m 0 + wtOne a true * laneStep k c m 1 = c := by
  simp only [wtOne, laneStep]
  linear_combination (m.1 + m.2.1 + m.2.2) * (h2 (E := E))

omit [Fintype E] in
theorem fit_eq (r : ℕ → E) (k : ℕ) (c : E) {φ : E → E} (h : Deg 2 φ)
    (e : c = wtEq (r k) false * φ 0 + wtEq (r k) true * φ 1) : ∃ m, ∀ x, eqStep r k c m x = φ x := by
  obtain ⟨a, ha⟩ := h.coeffs
  simp only [sum_range_succ, range_zero, sum_empty] at ha
  refine ⟨(a 1 + a 2, a 2), fun x => ?_⟩
  simp only [eqStep, e, wtEq, ha, if_true, Bool.false_eq_true, if_false]
  linear_combination (r k * a 0 + r k * a 1 + r k * a 2 + x * a 2) * (h2 (E := E))
omit [Fintype E] in
theorem fit_plain (w : E) (k : ℕ) (c : E) {φ : E → E} (h : Deg 2 φ)
    (e : c = wtOne w false * φ 0 + wtOne w true * φ 1) : ∃ m, ∀ x, plainStep k c m x = φ x := by
  obtain ⟨a, ha⟩ := h.coeffs
  simp only [sum_range_succ, range_zero, sum_empty] at ha
  refine ⟨(a 0, a 2), fun x => ?_⟩
  simp only [plainStep, e, wtOne, ha]
  linear_combination (x * a 0 + x * a 2) * (h2 (E := E))
omit [Fintype E] in
theorem fit_lane (w : E) (k : ℕ) (c : E) {φ : E → E} (h : Deg 3 φ)
    (e : c = wtOne w false * φ 0 + wtOne w true * φ 1) : ∃ m, ∀ x, laneStep k c m x = φ x := by
  obtain ⟨a, ha⟩ := h.coeffs
  simp only [sum_range_succ, range_zero, sum_empty] at ha
  refine ⟨(a 0, a 2, a 3), fun x => ?_⟩
  simp only [laneStep, e, wtOne, ha]
  linear_combination (x * a 0 + x * a 2 + x * a 3) * (h2 (E := E))

theorem plain_doomed {Q : (ℕ → E) → E} {n : ℕ} (hQ : MDeg 2 Q) (hr : Reads n Q) {κ : ℚ}
    (hκ : (2 : ℚ) / Fintype.card E ≤ κ) {c : E} (h : c ≠ ∑ x ∈ range (2 ^ n), Q (bitsOf x)) :
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = Q o.2) (boolRounds plainStep (List.range n) (c, 0)) :=
  rounds_sound plainStep id wtOne 0 hQ deg_plain (fun k s m => sum_plain _ k s m)
    (by exact_mod_cast hκ) List.nodup_range _ (fun _ _ => rfl)
    (by rwa [wSum_one (List.Perm.refl _) hr])

theorem plain_passes {Q : (ℕ → E) → E} {n : ℕ} (hQ : MDeg 2 Q) (hr : Reads n Q) {δ : ℚ}
    (h0 : 0 ≤ δ) (h1 : δ < 1) {c : E} (h : c = ∑ x ∈ range (2 ^ n), Q (bitsOf x)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = Q o.2) (boolRounds plainStep (List.range n) (c, 0)) :=
  fun hd => rounds_live plainStep (fun _ : PUnit => id) (fun _ => wtOne) 0 (Q := fun _ => Q)
    (fun _ => hQ) (fun k s φ hφ e => let ⟨m, hm⟩ := fit_plain ((0 : ℕ → E) k) k s (hφ ⟨⟩) (e ⟨⟩)
      ⟨m, fun _ => hm⟩) h0 h1 List.nodup_range (c, 0) (fun _ _ _ => rfl)
    (fun _ => by rw [wSum_one (List.Perm.refl _) hr]; exact h) (hd.mono le_rfl fun _ h => h ⟨⟩)

omit [Fintype E] [CharP E 2] in
/-- `colExt f p` is the multilinear extension at the point `p` of a table `f` indexed by a word `j < 2^13` and a bit `b <
64`. Coordinates 0 to 12 of `p` form the word point pj, and coordinates 13 to 18 form the bit point ps. It sums eq(pj,
j) eq(ps, b) f j b over all words and bits. -/
def colExt (f : ℕ → ℕ → E) (p : ℕ → E) : E :=
  ∑ b ∈ range (2 ^ 6), ∑ j ∈ range (2 ^ 13), eqv 13 p j * eqv 6 (drop 13 p) b * f j b

omit [Fintype E] [CharP E 2] in
theorem colExt_eq (f : ℕ → ℕ → E) (p : ℕ → E) :
    colExt f p = ∑ y ∈ range (2 ^ 19), eqv 19 p y * f (y % 2 ^ 13) (y / 2 ^ 13) := by
  rw [show (19 : ℕ) = 13 + 6 from rfl, sum_eqv_add]
  refine sum_congr rfl fun b _ => sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  rw [show (2 ^ 13 * b + j) % 2 ^ 13 = j by omega, show (2 ^ 13 * b + j) / 2 ^ 13 = b by omega]
  rfl

omit [Fintype E] [CharP E 2] in
theorem aff_colExt (f : ℕ → ℕ → E) : AffOn (Set.Iio 19) (colExt f) := by
  rw [show colExt f = _ from funext (colExt_eq f)]; exact aff_ext1 19 _

omit [Fintype E] in
theorem colExt_bits (f : ℕ → ℕ → E) {b j : ℕ} (hb : b < 2 ^ 6) (hj : j < 2 ^ 13) :
    colExt f (bitsOf (2 ^ 13 * b + j)) = f j b := by
  rw [colExt_eq, sum_eqv_bits (by omega),
    show (2 ^ 13 * b + j) % 2 ^ 13 = j by omega, show (2 ^ 13 * b + j) / 2 ^ 13 = b by omega]

omit [Fintype E] [CharP E 2] in
theorem leaving_iff (D : Data E) (c : CCirc) (h1 : D.rb 0 = 20) (h2 : D.cb 0 = 20)
    (h3 : D.tab 0 = slotTable E c) (zc p : ℕ → E) (lam v : E) :
    Leaving.Holds D ⟨0, zc, fun k => if k < 6 then p (13 + k) else if k < 19 then p (k - 6) else lam, v⟩ ↔
      (1 + lam) * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * colExt (fun j b => slotTable E c ρ (64 * j + b)) p +
        lam * eqv 19 p 0 * ∑ ρ ∈ range (2 ^ 20), eqv 20 zc ρ * slotTable E c ρ (2 ^ 19) = v := by
  unfold Leaving.Holds
  simp only [h1, h2, h3]
  refine Eq.congr_left ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ρ _ => ?_
  set q : ℕ → E := fun k => if k < 6 then p (13 + k) else if k < 19 then p (k - 6) else lam with hq
  have e6 : ∀ b, eqv 6 q b = eqv 6 (drop 13 p) b := eqv_congr fun b hb => by simp [hq, hb, drop]
  have e13 : ∀ j, eqv 13 (fun k => q (6 + k)) j = eqv 13 p j := eqv_congr fun b hb => by
    simp [hq, show 6 + b < 19 by omega]
  have e0 : eqv 19 q 0 = eqv 19 p 0 := by
    have a1 := eqv_add (E := E) (a := 6) (l := 0) (by norm_num) 13 0 q
    have a2 := eqv_add (E := E) (a := 13) (l := 0) (by norm_num) 6 0 p
    simp only [mul_zero, add_zero, Nat.reduceAdd] at a1 a2
    rw [a1, a2, e6, e13, mul_comm]; rfl
  have lo : ∑ u ∈ range (2 ^ 19), eqv 19 q u * slotTable E c ρ u =
      colExt (fun j b => slotTable E c ρ (64 * j + b)) p := by
    rw [show (19 : ℕ) = 6 + 13 from rfl, sum_eqv_add, colExt, sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
    rw [e6, e13, show 2 ^ 6 * j + b = 64 * j + b by norm_num]; ring
  have hi : ∑ u ∈ range (2 ^ 19), eqv 19 q u * slotTable E c ρ (2 ^ 19 + u) =
      eqv 19 p 0 * slotTable E c ρ (2 ^ 19) := by
    rw [sum_eq_single 0, e0, add_zero]
    · intro u _ hu
      rw [slotTable, if_neg (by omega), if_neg (fun h => by omega), mul_zero]
    · intro h; exact absurd (mem_range.2 (by positivity)) h
  have q19 : q 19 = lam := by simp [hq]
  rw [show (20 : ℕ) = 19 + 1 from rfl, sum_pow_succ, ← lo]
  have : lam * eqv 19 p 0 * (eqv (19 + 1) zc ρ * slotTable E c ρ (2 ^ 19)) =
      lam * eqv (19 + 1) zc ρ * (eqv 19 p 0 * slotTable E c ρ (2 ^ 19)) := by ring
  rw [this, ← hi, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [eqv_low (mem_range.1 hu), eqv_high (mem_range.1 hu), q19]; ring

omit [Fintype E] [CharP E 2] in
theorem point_iff {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
    (g : Group) (n lr0 : ℕ) (hl : lr0 ≤ 13) (hk : g.kappa = 13 - lr0) (hm : g.logMsg = n + lr0)
    (a : Tab K) (w : ℕ → ℕ → ℕ → E)
    (hw : ∀ i, ∀ j < 2 ^ 13, ∀ b : Fin 64, (bitE β (slot n lr0 a i j) b : E) = w i j b)
    (zo p : ℕ → E) (v : E) :
    PointClaim.Holds β g ⟨drop lr0 p, drop 13 p, fun k => if k < n then zo k else p (k - n), v⟩ a ↔
      colExt (fun j b => ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b) p = v := by
  unfold PointClaim.Holds Claim.Holds
  simp only [hk, hm]
  refine Eq.congr_left ?_
  have h13 : (13 : ℕ) = lr0 + (13 - lr0) := by omega
  have r1 : ∀ F : ℕ → E, ∑ j ∈ range (2 ^ 13), eqv 13 p j * F j = ∑ col ∈ range (2 ^ (13 - lr0)),
      ∑ l ∈ range (2 ^ lr0), eqv lr0 p l * eqv (13 - lr0) (drop lr0 p) col * F (2 ^ lr0 * col + l) :=
    fun F => by
      have := sum_eqv_add lr0 (13 - lr0) p F
      rw [← h13] at this
      exact this
  have r2 : colExt (fun j b => ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b) p =
      ∑ b : Fin 64, ∑ col ∈ range (2 ^ (13 - lr0)), ∑ l ∈ range (2 ^ lr0),
        eqv lr0 p l * eqv (13 - lr0) (drop lr0 p) col * (eqv 6 (drop 13 p) b *
          ∑ i ∈ range (2 ^ n), eqv n zo i * w i (2 ^ lr0 * col + l) b) := by
    rw [colExt, show (2 : ℕ) ^ 6 = 64 by norm_num, ← Fin.sum_univ_eq_sum_range (fun b =>
      ∑ j ∈ range (2 ^ 13), eqv 13 p j * eqv 6 (drop 13 p) b *
        ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b) 64]
    refine sum_congr rfl fun b _ => ?_
    rw [← r1 fun j => eqv 6 (drop 13 p) b * ∑ i ∈ range (2 ^ n), eqv n zo i * w i j b]
    exact sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [r2, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun col hc => ?_
  rw [sum_pow_add n lr0]
  refine sum_congr rfl fun l hl' => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hl' := mem_range.1 hl'
  have hj : 2 ^ lr0 * col + l < 2 ^ 13 := by
    have hc := mem_range.1 hc
    have : 2 ^ 13 = 2 ^ lr0 * 2 ^ (13 - lr0) := by rw [← pow_add, ← h13]
    rw [this]
    calc 2 ^ lr0 * col + l < 2 ^ lr0 * col + 2 ^ lr0 := by omega
      _ = 2 ^ lr0 * (col + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  rw [eqv_add (mem_range.1 hi), ← hw i _ hj, slot,
    show (2 ^ lr0 * col + l) / 2 ^ lr0 = col by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hl', add_zero],
    show (2 ^ lr0 * col + l) % 2 ^ lr0 = l by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl'],
    eqv_congr (p' := zo) (fun k hk => if_pos hk),
    eqv_congr (n := lr0) (p' := p) (fun k _ => by simp), add_comm i]
  ring

end Aggregate.Iop.Inner.BoolProof
