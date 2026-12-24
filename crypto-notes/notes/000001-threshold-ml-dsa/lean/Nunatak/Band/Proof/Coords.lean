import Nunatak.Band.Proof.OneLaw.Draws
import Nunatak.Proof.Hides
import Nunatak.Band.Proof.Classes
/-! # The ideal run: a shift of the commitment

Shift the hidden piece's `W_J` of the commitment by a vector `e`, and draw `e` uniformly. Then the view `(w₁, ψ', ψ)` of an
attempt is a one to one image of the hidden nonce piece in its fiber, the shift and the hidden dither, onto all views; so
the flat view is the ideal run's view. The real attempt is the ideal run at `e = 0`, where the commitment is `w = A y`. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak (fiber mem_fiber card_fiber fiber_nonempty hidden_eq at3 at3_update rnd3 unif_map_inj x'Of_inj)
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (law_bind law_pure law_sample law_map challengeOf_fixed)
open scoped BigOperators ENNReal

/-- The pieces of the commitment, with the hidden piece's `W_J` shifted by `e`. -/
def commitE (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (J : Piece) (e : Vec 6 Fq) :
    Piece → Vec 6 (ZMod (16 * q)) :=
  fun K => x'Of K (wOf A K (gOf X) (X K) (if K = J then -e else 0)) (u K)
/-- The high bits of the shifted commitment. -/
def highE (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (J : Piece) (e : Vec 6 Fq) : Vec 6 (ZMod 16) :=
  fun k => rnd 16 16 (commitE A X u J e 0 k) (commitE A X u J e 1 k) (commitE A X u J e 2 k)
/-- The view of an attempt whose hidden commitment piece is shifted by `e`. -/
def viewE (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (u : Piece → Dither)
    (J : Piece) (e : Vec 6 Fq) : View :=
  (highE A X u J e, psi'Of (commitE A X u J e) (Gyre.Online.cOf H mu (highE A X u J e)) s, psiOf X (Gyre.Online.cOf H mu (highE A X u J e)) s)

theorem commitE_zero (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (J : Piece) :
    commitE A X u J 0 = commit A X u := by
  funext K
  simp only [commitE, commit, commitPiece, neg_zero, ite_self]

theorem highE_zero (A : Mat) (X : Piece → NoncePiece) (u : Piece → Dither) (J : Piece) :
    highE A X u J 0 = highOf A X u := by
  funext k
  simp only [highE, commitE_zero, highOf, commit]

/-- The pieces of the commitment sum to `A y + e`. -/
theorem sum_wE (A : Mat) (X : Piece → NoncePiece) (J : Piece) (e : Vec 6 Fq) :
    ∑ K, wOf A K (gOf X) (X K) (if K = J then -e else 0) = A.app (nonceOf X) + e := by
  have h := sum_w A X
  have d (K : Piece) : wOf A K (gOf X) (X K) (if K = J then -e else 0) =
      wOf A K (gOf X) (X K) 0 + if K = J then e else 0 := by
    simp only [wOf]
    split_ifs <;> simp
  simp only [d, sum_add_distrib, h, sum_ite_eq', mem_univ, if_true]

/-- The hidden nonce pieces that give the rounding `g` at precision 17. -/
abbrev fib17 (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : Finset NoncePiece := fiber 8 17 J X g

theorem mem_fib17 {J : Piece} {X : Piece → NoncePiece} {g : Vec 5 (ZMod 8)} {x : NoncePiece} :
    x ∈ fib17 J X g ↔ gOf (update X J x) = g := by
  rw [fib17, mem_fiber]
  simp only [funext_iff, gOf, rnd3, at3]

theorem card_fib17 (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : #(fib17 J X g) = q ^ 1280 := by
  rw [fib17, card_fiber (k := 8) 17 (Or.inl rfl), Fintype.card_fin]

theorem fib17_nonempty (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) : (fib17 J X g).Nonempty :=
  fiber_nonempty (k := 8) 17 (Or.inl rfl) J X g

/-- The pieces of the commitment other than the hidden one read neither the shift nor the hidden dither. -/
theorem commitE_of_ne (A : Mat) (X : Piece → NoncePiece) (u0 : Piece → Dither) {J K : Piece} (hK : K ≠ J)
    (e : Vec 6 Fq) (u : Dither) : commitE A X (update u0 J u) J e K = commitE A X u0 J 0 K := by
  simp only [commitE, if_neg hK, update_of_ne hK]

/-- **The view is a one to one image of the hidden draw**: the nonce piece in its fiber, the shift and the dither. -/
theorem viewE_inj (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (g : Vec 5 (ZMod 8)) (u0 : Piece → Dither) :
    Injective fun p : {x // x ∈ fib17 J X g} × Vec 6 Fq × Dither =>
      viewE H mu A s (update X J p.1.1) (update u0 J p.2.2) J p.2.1 := by
  rintro ⟨⟨x, hx⟩, e, u⟩ ⟨⟨x', hx'⟩, e', u'⟩ h
  simp only at h
  have hw := congrArg Prod.fst h
  have hψ := congrArg (fun v : View => v.2.2) h
  have hψ' := congrArg (fun v : View => v.2.1) h
  simp only [viewE] at hw hψ hψ'
  rw [hw] at hψ hψ'
  have hxx : x = x' := by
    funext i
    have hs : ∑ K, ((update X J x K i).val : Fq) = ∑ K, ((update X J x' K i).val : Fq) := by
      have := congrFun hψ i
      simp only [psiOf] at this
      linear_combination this
    have hr : rnd3 8 17 (at3 (update X J x) i) = rnd3 8 17 (at3 (update X J x') i) := by
      have a := congrFun (mem_fib17.1 hx) i
      have b := congrFun (mem_fib17.1 hx') i
      simp only [gOf] at a b
      simp only [rnd3, at3]
      rw [a, b]
    rw [at3_update, at3_update] at hr
    have e1 : ∀ K, update X J x K i = update (at3 X i) J (x i) K := fun K => congrFun (at3_update X J x i) K
    have e2 : ∀ K, update X J x' K i = update (at3 X i) J (x' i) K := fun K => congrFun (at3_update X J x' i) K
    simp only [e1, e2] at hs
    exact hidden_eq (k := 8) 17 (Or.inl rfl) J (at3 X i) hr hs
  subst hxx
  set P := commitE A (update X J x) (update u0 J u) J e with hP
  set P' := commitE A (update X J x) (update u0 J u') J e' with hP'
  have hoff : ∀ K, K ≠ J → P' K = P K := fun K hK => by
    rw [hP, hP', commitE_of_ne A _ u0 hK, commitE_of_ne A _ u0 hK]
  have hJ : P J = P' J := by
    funext k
    have hr : rnd3 16 16 (update (at3 P k) J (P J k)) = rnd3 16 16 (update (at3 P k) J (P' J k)) := by
      have e1 : update (at3 P k) J (P J k) = at3 P k := by simp [at3]
      have e2 : update (at3 P k) J (P' J k) = at3 P' k := by
        funext K
        by_cases hK : K = J
        · subst hK; simp [at3]
        · simp [at3, update_of_ne hK, hoff K hK]
      rw [e1, e2]
      have := congrFun hw k
      simp only [highE] at this
      simp only [rnd3, at3]
      exact this
    have hs : ∑ K, ((update (at3 P k) J (P J k) K).val : Fq) = ∑ K, ((update (at3 P k) J (P' J k) K).val : Fq) := by
      have e1 : update (at3 P k) J (P J k) = at3 P k := by simp [at3]
      have e2 : update (at3 P k) J (P' J k) = at3 P' k := by
        funext K
        by_cases hK : K = J
        · subst hK; simp [at3]
        · simp [at3, update_of_ne hK, hoff K hK]
      rw [e1, e2]
      have := congrFun hψ' k
      simp only [psi'Of] at this
      simp only [at3]
      linear_combination this
    exact hidden_eq (k := 16) 16 (Or.inr rfl) J (at3 P k) hr hs
  rw [hP, hP'] at hJ
  simp only [commitE, update_self, ↓reduceIte] at hJ
  obtain ⟨hW, hU⟩ := x'Of_inj hJ
  have he : e = e' := by
    simp only [wOf] at hW
    linear_combination hW
  rw [he, hU]

theorem card_ideal (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    Fintype.card ({x // x ∈ fib17 J X g} × Vec 6 Fq × Dither) = Fintype.card View := by
  simp only [Fintype.card_prod, Fintype.card_coe, card_fib17, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- The hidden draw of the ideal run: the nonce piece in its fiber, the shift of the commitment and the dither. -/
abbrev Draw (n : Named) := {x // x ∈ fib17 n.J n.X n.g} × Vec 6 Fq × Dither

instance (n : Named) : Nonempty {x // x ∈ fib17 n.J n.X n.g} :=
  ⟨⟨(fib17_nonempty n.J n.X n.g).choose, (fib17_nonempty n.J n.X n.g).choose_spec⟩⟩

/-- The view of the ideal run at a hidden draw. -/
def idealView (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (p : Draw n) : View :=
  viewE H mu A s (update n.X n.J p.1.1) (update n.u n.J p.2.2) n.J p.2.1

theorem idealView_bij (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) :
    Bijective (idealView H mu A s n) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨viewE_inj H mu A s n.J n.X n.g n.u, card_ideal n.J n.X n.g⟩

/-- A mean over the views is a mean over the hidden draws of the ideal run. -/
theorem expect_views (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (F : View → ℝ) :
    𝔼 v : View, F v = 𝔼 p : Draw n, F (idealView H mu A s n p) :=
  (Fintype.expect_equiv (Equiv.ofBijective _ (idealView_bij H mu A s n)) _ _ fun _ => rfl).symm

/-- What the flat view shows at a view and offsets. -/
def flatSeen (H : Bytes → Out) (mu : Bytes) (A : Mat) (t : Vec 6 Fq) (n : Named) (v : View) (ζ : Offsets) : Seen :=
  (shownOf t (Gyre.Online.cOf H mu v.1) n.J (n.parts A (Gyre.Online.cOf H mu v.1) v) ζ v.1
    (if n.J = 2 then fun k => (((v.1 k).val : ℤ) + (v.2.1 k).val - ditherInt (n.u 0) k - ditherInt (n.u 1) k) % 16
      else ditherInt (n.u 2))).1

theorem flat_event (H : Bytes → Out) (mu : Bytes) (A : Mat) (t : Vec 6 Fq) (n : Named) (E : Set Seen) :
    ((law ((·.1) <$> flat (fixedHash H) A t n mu)).toOuterMeasure E).toReal =
      (mean (unif View) fun v => mean n.draw fun ζ => ind (flatSeen H mu A t n v ζ ∈ E)).toReal := by
  refine congrArg ENNReal.toReal ((mean_ind _ (· ∈ E)).symm.trans ?_)
  rw [law_map, mean_map]
  simp only [flat, law_bind, law_sample, challengeOf_fixed, pure_bind, law_pure, mean_bind, mean_pure, flatSeen]

/-- Given its rounding at precision 17, the hidden nonce piece is uniform on the fiber. -/
theorem given_fib17 (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    given (unif NoncePiece) (fun x => gOf (update X J x) = g) =
      PMF.uniformOfFinset (fib17 J X g) (fib17_nonempty J X g) := by
  have : Nonempty {x // x ∈ fib17 J X g} :=
    ⟨⟨(fib17_nonempty J X g).choose, (fib17_nonempty J X g).choose_spec⟩⟩
  have e : (fun x => gOf (update X J x) = g) = fun x => x ∈ fib17 J X g := by
    funext x
    exact propext mem_fib17.symm
  rw [e, Nunatak.given_unif_eq]
  convert Nunatak.unif_subtype_map (fib17 J X g) (fib17_nonempty J X g)

theorem mean_uniformOfFinset {α : Type} (S : Finset α) (hS : S.Nonempty) (g : α → ℝ≥0∞) :
    mean (PMF.uniformOfFinset S hS) g = (∑ a ∈ S, g a) / #S := by
  rw [mean, tsum_eq_sum (s := S) fun a ha => by simp [PMF.uniformOfFinset_apply, ha], div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  rw [PMF.uniformOfFinset_apply, if_pos ha, mul_comm]

theorem real_event (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (E : Set Seen) :
    ((law ((·.1.1) <$> attempt (fixedHash H) A s n mu)).toOuterMeasure E).toReal =
      (mean (PMF.uniformOfFinset (fib17 n.J n.X n.g) (fib17_nonempty n.J n.X n.g)) fun x =>
        mean (unif Dither) fun u => mean n.draw fun ζ => ind ((settleOut H A s n x u ζ mu).1.1 ∈ E)).toReal := by
  refine congrArg ENNReal.toReal ((mean_ind _ (· ∈ E)).symm.trans ?_)
  rw [law_map, mean_map, law_attempt, given_fib17]
  simp only [mean_bind, mean_pure]

theorem cOf_eq (H : Bytes → Out) (mu : Bytes) (w : Vec 6 (ZMod 16)) :
    Nunatak.cOf H mu w = Gyre.Online.cOf H mu w := rfl

/-- For a signer, the real view is the flat view's function at the ideal run's view with no shift. -/
theorem settle_eq_flat (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2)
    (x : NoncePiece) (u : Dither) (ζ : Offsets) :
    (settleOut H A s n x u ζ mu).1.1 =
      flatSeen H mu A (image A s) n (viewE H mu A s (update n.X n.J x) (update n.u n.J u) n.J 0) ζ := by
  have h2 : (update n.u n.J u) 2 = n.u 2 := update_of_ne (Ne.symm hJ) _ _
  simp only [settleOut, flatSeen, viewE, highE_zero, commitE_zero, if_neg hJ, h2, cOf_eq]

theorem expect_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) : 𝔼 p, f p = 𝔼 a, 𝔼 b, f (a, b) := by
  rw [← univ_product_univ, expect_product]

theorem toReal_mean_unif' {α : Type} [Fintype α] [Nonempty α] {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    (mean (unif α) g).toReal = 𝔼 a, (g a).toReal := by
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hg a),
    ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card]

theorem toReal_mean_finset {α : Type} (S : Finset α) (hS : S.Nonempty) {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) :
    (mean (PMF.uniformOfFinset S hS) g).toReal = 𝔼 a : {x // x ∈ S}, (g a).toReal := by
  rw [mean_uniformOfFinset, ENNReal.toReal_div, ENNReal.toReal_sum fun a _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hg a),
    ENNReal.toReal_natCast, Fintype.expect_eq_sum_div_card, Fintype.card_coe, ← sum_coe_sort S]

/-- The nonce of the ideal run at a hidden draw. -/
def drawY (n : Named) (p : Draw n) : Vec 5 Fq := nonceOf (update n.X n.J p.1.1)
/-- The commitment of the ideal run at a hidden draw: `A y + e`. -/
def drawW (A : Mat) (n : Named) (p : Draw n) : Vec 6 Fq := A.app (drawY n p) + p.2.1

theorem relDensity_draw (A : Mat) (n : Named) (p : Draw n) :
    relDensity A (drawY n p) (drawW A n p) = if p.2.1 = 0 then (q : ℝ) ^ 1536 else 0 := by
  rw [relDensity]
  by_cases h : p.2.1 = 0
  · rw [if_pos (by rw [drawW, h, add_zero]), if_pos h]
  · refine (if_neg fun e => h ?_).trans (if_neg h).symm
    rw [drawW] at e
    exact add_eq_left.1 e.symm

/-- There are `q ^ n` vectors of length `n`. -/
theorem card_pow_fq (n : ℕ) : (Fintype.card (Fin n → Fq) : ℝ) = (q : ℝ) ^ n := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

/-- A mean over the shift against the density at `e = 0` reads `e = 0`. -/
theorem expect_shift (f : Vec 6 Fq → ℝ) : 𝔼 e : Vec 6 Fq, (if e = 0 then (q : ℝ) ^ 1536 else 0) * f e = f 0 := by
  rw [Fintype.expect_eq_sum_div_card,
    Finset.sum_eq_single (0 : Vec 6 Fq) (fun e _ he => by rw [if_neg he, zero_mul]) (fun h => absurd (mem_univ _) h),
    if_pos rfl, card_pow_fq (6 * 256)]
  have q0 : (q : ℝ) ^ 1536 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by decide))
  exact mul_div_cancel_left₀ (f 0) q0

/-- **For a signer, the real and the flat chances of an event differ by the mean of the density less one** over the ideal
run, against the event. -/
theorem surplus_signer (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (E : Set Seen) :
    ((law ((·.1.1) <$> attempt (fixedHash H) A s n mu)).toOuterMeasure E).toReal -
      ((law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)).toOuterMeasure E).toReal =
    𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) *
      (ind (flatSeen H mu A (image A s) n (idealView H mu A s n ω.1) ω.2 ∈ E)).toReal := by
  have hd : n.draw = unif Offsets := by simp only [Named.draw, if_neg hJ]
  let F (v : View) (ζ : Offsets) : ℝ := (ind (flatSeen H mu A (image A s) n v ζ ∈ E)).toReal
  have hflat : ((law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)).toOuterMeasure E).toReal =
      𝔼 ω : Draw n × Offsets, F (idealView H mu A s n ω.1) ω.2 := by
    calc _ = 𝔼 v : View, 𝔼 ζ : Offsets, F v ζ := by
          rw [flat_event, hd, toReal_mean_unif' fun _ => mean_le_one _ fun _ => ind_le_one _]
          simp only [toReal_mean_unif' fun _ => ind_le_one _]
          rfl
      _ = 𝔼 p : Draw n, 𝔼 ζ : Offsets, F (idealView H mu A s n p) ζ := expect_views H mu A s n _
      _ = _ := (expect_prod fun ω : Draw n × Offsets => F (idealView H mu A s n ω.1) ω.2).symm
  have hreal : ((law ((·.1.1) <$> attempt (fixedHash H) A s n mu)).toOuterMeasure E).toReal =
      𝔼 ω : Draw n × Offsets, relDensity A (drawY n ω.1) (drawW A n ω.1) * F (idealView H mu A s n ω.1) ω.2 := by
    calc _ = 𝔼 x : {x // x ∈ fib17 n.J n.X n.g}, 𝔼 u : Dither, 𝔼 ζ : Offsets,
          F (idealView H mu A s n (x, 0, u)) ζ := by
          rw [real_event, hd, toReal_mean_finset _ _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _]
          simp only [toReal_mean_unif' fun _ => mean_le_one _ fun _ => ind_le_one _,
            toReal_mean_unif' fun _ => ind_le_one _]
          refine expect_congr rfl fun x _ => expect_congr rfl fun u _ => expect_congr rfl fun ζ _ => ?_
          simp only [F, idealView]
          rw [settle_eq_flat H mu A s n hJ]
      _ = 𝔼 x : {x // x ∈ fib17 n.J n.X n.g}, 𝔼 e : Vec 6 Fq, (if e = 0 then (q : ℝ) ^ 1536 else 0) *
          𝔼 u : Dither, 𝔼 ζ : Offsets, F (idealView H mu A s n (x, e, u)) ζ :=
        expect_congr rfl fun x _ => (expect_shift fun e => 𝔼 u : Dither, 𝔼 ζ : Offsets,
          F (idealView H mu A s n (x, e, u)) ζ).symm
      _ = 𝔼 x : {x // x ∈ fib17 n.J n.X n.g}, 𝔼 e : Vec 6 Fq, 𝔼 u : Dither, 𝔼 ζ : Offsets,
          (if e = 0 then (q : ℝ) ^ 1536 else 0) * F (idealView H mu A s n (x, e, u)) ζ := by
        simp only [mul_expect]
      _ = _ := by
        simp only [expect_prod, relDensity_draw]
  rw [hreal, hflat, ← expect_sub_distrib]
  exact expect_congr rfl fun ω _ => by ring

end Nunatak.Band
