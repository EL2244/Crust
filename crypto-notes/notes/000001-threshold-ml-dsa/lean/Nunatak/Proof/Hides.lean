import Nunatak.Proof.CoverFiber
import Common.Tools.Mean
import LowerBounds.Exact.Proof.Law
import Mathlib
/-! # A uniform view

The proofs of `Hides` and `UniformView` (Lemma 4). With a uniform vector in place of the hidden piece's `A m_J - m'_J`,
the hidden piece's `W_J` is uniform, and with its uniform dither `u'_J` the point `X'_J = 16 W_J + u'_J` runs once over
`ℤ/16q`. By coverage, the rounding `w₁` and the sum of the three pieces of the commitment modulo `q` then fix `X'_J`; and
`ψ'` is that sum less a shift that `w₁` fixes. So the map from the hidden draw to `(w₁, ψ')` is one to one between sets of
the same size, and a uniform draw gives a uniform pair. For the whole view the hidden nonce piece is drawn on its fiber:
there `ψ` and the rounding fix it, and the count matches again. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open scoped BigOperators ENNReal

/-- The view of an attempt under a fixed hash. -/
def viewOf (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq)
    (u : Piece → Vec 6 (Fin 16)) (mu : Bytes) : View :=
  (w1Of (x's A X b u), psi'Of (x's A X b u) (cOf H mu (w1Of (x's A X b u))) s,
    psiOf X (cOf H mu (w1Of (x's A X b u))) s)

/-- Under a fixed hash, an attempt shows its view, with `c~` and `c` from its high bits. -/
theorem law_outcome (H : Bytes → Out) (A : Mat) (s : Pair) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq)
    (u : Piece → Vec 6 (Fin 16)) (mu : Bytes) :
    LowerBounds.Exact.law (outcome (LowerBounds.Exact.fixedHash H) A s X b u mu) =
      PMF.pure (viewOf H A s X b u mu, ctOf H mu (viewOf H A s X b u mu).1, cOf H mu (viewOf H A s X b u mu).1) := by
  have : outcome (LowerBounds.Exact.fixedHash H) A s X b u mu =
      pure (viewOf H A s X b u mu, ctOf H mu (viewOf H A s X b u mu).1, cOf H mu (viewOf H A s X b u mu).1) := rfl
  rw [this, LowerBounds.Exact.law_pure]

/-- `X' = 16 W + u'` (plus a constant) fixes `W` and `u'`. -/
theorem x'Of_inj {K : Piece} {w w' : Vec 6 Fq} {u u' : Vec 6 (Fin 16)} (h : x'Of K w u = x'Of K w' u') :
    w = w' ∧ u = u' := by
  have hk : ∀ k, (w k).val = (w' k).val ∧ (u k : ℕ) = u' k := by
    intro k
    have e := congrFun h k
    simp only [x'Of] at e
    have e2 : ((16 * (w k).val + (u k : ℕ) : ℕ) : ZMod (16 * q)) = ((16 * (w' k).val + (u' k : ℕ) : ℕ) : ZMod (16 * q)) := by
      push_cast
      linear_combination e
    have v := congrArg ZMod.val e2
    have h1 := (w k).val_lt
    have h2 := (w' k).val_lt
    have h3 := (u k).isLt
    have h4 := (u' k).isLt
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at v
    omega
  exact ⟨funext fun k => ZMod.val_injective _ (hk k).1, funext fun k => Fin.ext (hk k).2⟩

/-- The pieces of the commitment other than the hidden one do not read the hidden draw. -/
theorem x's_update_of_ne (A : Mat) (X : Piece → NoncePiece) (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16))
    {J K : Piece} (hK : K ≠ J) (b' : Vec 6 Fq) (u' : Vec 6 (Fin 16)) :
    x's A X (update b J b') (update u J u') K = x's A X b u K := by
  simp only [x's, update_of_ne hK]

/-- The sum of the pieces of the commitment, read modulo `q`, is `ψ'` plus a shift that `w₁` and the key fix. -/
theorem sum_of_psi' {x' x'' : Piece → Vec 6 (ZMod (16 * q))} {c : Fin 256 → ℤ} {s : Pair}
    (h : psi'Of x' c s = psi'Of x'' c s) (k : Fin (6 * 256)) :
    ∑ K, ((x' K k).val : Fq) = ∑ K, ((x'' K k).val : Fq) := by
  have := congrFun h k
  simp only [psi'Of] at this
  linear_combination this

/-- **The hidden draw is fixed by `(w₁, ψ')`.** -/
theorem viewPart_inj (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece)
    (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16)) (e : Vec 6 Fq) (mu : Bytes) :
    Injective fun bu : Vec 6 Fq × Vec 6 (Fin 16) =>
      ((viewOf H A s X (update b J (bu.1 + e)) (update u J bu.2) mu).1,
        (viewOf H A s X (update b J (bu.1 + e)) (update u J bu.2) mu).2.1) := by
  intro bu bu' h
  simp only [viewOf, Prod.mk.injEq] at h
  obtain ⟨hw, hp⟩ := h
  rw [hw] at hp
  set x1 := x's A X (update b J (bu.1 + e)) (update u J bu.2) with hx1
  set x2 := x's A X (update b J (bu'.1 + e)) (update u J bu'.2) with hx2
  have hoff : ∀ K, K ≠ J → x2 K = x1 K := fun K hK => by
    rw [hx1, hx2, x's_update_of_ne A X b u hK, x's_update_of_ne A X b u hK]
  have hx2eq : x2 = update x1 J (x2 J) := by
    funext K
    by_cases hK : K = J
    · subst hK; simp
    · rw [update_of_ne hK, hoff K hK]
  have hJ : x1 J = x2 J := by
    funext k
    have hr : rnd3 16 14 (update (at3 x1 k) J (x1 J k)) = rnd3 16 14 (update (at3 x1 k) J (x2 J k)) := by
      have e1 : update (at3 x1 k) J (x1 J k) = at3 x1 k := by simp [at3]
      have e2 : update (at3 x1 k) J (x2 J k) = at3 x2 k := by rw [← at3_update, ← hx2eq]
      rw [e1, e2]
      exact congrFun hw k
    have hsum : ∑ K, ((update (at3 x1 k) J (x1 J k) K).val : Fq) = ∑ K, ((update (at3 x1 k) J (x2 J k) K).val : Fq) := by
      have e1 : update (at3 x1 k) J (x1 J k) = at3 x1 k := by simp [at3]
      have e2 : update (at3 x1 k) J (x2 J k) = at3 x2 k := by rw [← at3_update, ← hx2eq]
      rw [e1, e2]
      exact sum_of_psi' hp k
    exact hidden_eq (k := 16) 14 (Or.inr rfl) J (at3 x1 k) hr hsum
  rw [hx1, hx2] at hJ
  simp only [x's, update_self] at hJ
  obtain ⟨hW, hU⟩ := x'Of_inj hJ
  have hb : bu.1 = bu'.1 := by
    simp only [wOf] at hW
    linear_combination -hW
  exact Prod.ext hb hU

theorem bind_pure_eq {α β : Type} (p : PMF α) (f : α → β) : p.bind (fun a => PMF.pure (f a)) = p.map f :=
  PMF.bind_pure_comp f p

theorem card_draw : Fintype.card (Vec 6 Fq × Vec 6 (Fin 16)) = Fintype.card (Vec 6 (ZMod 16) × Vec 6 Fq) := by
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- **A uniform view** (Lemma 4, first part). -/
theorem hides : Hides := by
  intro H A s J X b u e mu
  simp only [law_outcome, PMF.pure_map]
  rw [bind_pure_eq]
  exact unif_map_inj (viewPart_inj H A s J X b u e mu) card_draw

/-- **The view fixes the hidden nonce piece and the hidden draw**, for nonce pieces of one fiber: `ψ` and the rounding
fix the nonce piece, and then `(w₁, ψ')` fix the draw. -/
theorem view_inj (H : Bytes → Out) (A : Mat) (s : Pair) (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8))
    (b : Piece → Vec 6 Fq) (u : Piece → Vec 6 (Fin 16)) (e : Vec 6 Fq) (mu : Bytes) :
    Injective fun p : {x // x ∈ nonceFiber J X g} × (Vec 6 Fq × Vec 6 (Fin 16)) =>
      viewOf H A s (update X J p.1.1) (update b J (p.2.1 + e)) (update u J p.2.2) mu := by
  rintro ⟨⟨x, hx⟩, bu⟩ ⟨⟨x', hx'⟩, bu'⟩ h
  simp only at h
  have hxx : x = x' := by
    funext i
    have hw := congrArg Prod.fst h
    have hψ := congrArg (fun v : View => v.2.2) h
    simp only [viewOf] at hψ hw
    rw [hw] at hψ
    have hs : ∑ K, ((update X J x K i).val : Fq) = ∑ K, ((update X J x' K i).val : Fq) := by
      have := congrFun hψ i
      simp only [psiOf] at this
      linear_combination this
    have hr : rnd3 8 16 (at3 (update X J x) i) = rnd3 8 16 (at3 (update X J x') i) := by
      rw [(gOf_eq_iff _ g).1 ((mem_nonceFiber J X g x).1 hx) i, (gOf_eq_iff _ g).1 ((mem_nonceFiber J X g x').1 hx') i]
    rw [at3_update, at3_update] at hr
    have e1 : ∀ K, update X J x K i = update (at3 X i) J (x i) K := fun K => congrFun (at3_update X J x i) K
    have e2 : ∀ K, update X J x' K i = update (at3 X i) J (x' i) K := fun K => congrFun (at3_update X J x' i) K
    simp only [e1, e2] at hs
    exact hidden_eq (k := 8) 16 (Or.inl rfl) J (at3 X i) hr hs
  subst hxx
  have hbu : bu = bu' := viewPart_inj H A s J (update X J x) b u e mu
    (congrArg (fun v : View => (v.1, v.2.1)) h)
  rw [hbu]

theorem card_view_draws (J : Piece) (X : Piece → NoncePiece) (g : Vec 5 (ZMod 8)) :
    Fintype.card ({x // x ∈ nonceFiber J X g} × (Vec 6 Fq × Vec 6 (Fin 16))) = Fintype.card View := by
  simp only [Fintype.card_prod, Fintype.card_coe, card_nonceFiber, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

/-- **A uniform view** (Lemma 4, second part). -/
theorem uniformView : UniformView := by
  intro H A s J X g b u e mu
  have : Nonempty {x // x ∈ nonceFiber J X g} :=
    ⟨⟨(nonceFiber_nonempty J X g).choose, (nonceFiber_nonempty J X g).choose_spec⟩⟩
  let V : {x // x ∈ nonceFiber J X g} × (Vec 6 Fq × Vec 6 (Fin 16)) → View := fun p =>
    viewOf H A s (update X J p.1.1) (update b J (p.2.1 + e)) (update u J p.2.2) mu
  let G : View → View × Bytes × (Fin 256 → ℤ) := fun v => (v, ctOf H mu v.1, cOf H mu v.1)
  rw [given_fiber, ← unif_subtype_map (nonceFiber J X g) (nonceFiber_nonempty J X g)]
  simp only [law_outcome, bind_pure_eq, PMF.bind_map]
  calc _ = (unif {x // x ∈ nonceFiber J X g}).bind (fun x => (unif (Vec 6 Fq × Vec 6 (Fin 16))).map
          fun bu => G (V (x, bu))) := rfl
    _ = ((unif ({x // x ∈ nonceFiber J X g} × (Vec 6 Fq × Vec 6 (Fin 16)))).map V).map G := by
        rw [PMF.map_comp]
        conv_rhs => rw [unif_prod (α := {x // x ∈ nonceFiber J X g}) (β := Vec 6 Fq × Vec 6 (Fin 16)), PMF.map_bind]
        congr 1
        funext x
        rw [PMF.map_comp]
        rfl
    _ = (unif View).map G := by rw [unif_map_inj (view_inj H A s J X g b u e mu) (card_view_draws J X g)]

end Nunatak
