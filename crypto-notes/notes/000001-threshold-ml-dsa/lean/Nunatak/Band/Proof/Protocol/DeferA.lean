import Nunatak.Band.Proof.Protocol.HitBound
import Common.Tools.Given
/-! # Redrawing the hidden piece of an open attempt

While an attempt is open, no step reads its hidden nonce piece `X_J` or dither `u_J`, nor the `η` of the opening that holds
`J` beyond the sum `ŵ₁` that it masks. Given what the forger sees, `X_J` is uniform among the pieces with the same rounding
`g`, `u_J` is uniform, and `ŵ₁` hides `η_J`. So the lazy parties may draw `X_J` and `u_J` when the attempt settles, and
set `η_J` (or, where `J` is `C`, `ŵ₁`) to fit them. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Kernel
variable (A : Mat) (c : Corruption)

/-- The hidden part for a drawn nonce piece `x` and dither `d`: the opening that holds `J` takes the `η` that keeps
`ŵ₁`, or where `J` is `C`, `ŵ₁` is made anew. -/
def hiddenHid (t : AttemptRec M) (x : NoncePiece) (d : Dither) : Hid M :=
  let J := t.hidden c
  let w := highOf A (update t.X J x) (update t.u J d)
  if J = 2 then (x, d, t.own 0, t.tag 0, w + (t.own 0).1 + (t.own 1).1)
  else
    let k := holder J
    let o : Eta × Omega := (t.maskedW1 - w - (t.own k.rev).1, (t.own k).2)
    (x, d, o, M.tag (t.key k) o, t.maskedW1)

/-- The pieces with the same rounding as the attempt's. -/
def fiberOf (t : AttemptRec M) : PMF NoncePiece :=
  given (unif NoncePiece) fun x => gOf (update t.X (t.hidden c) x) = t.g

/-- The kernel that redraws the hidden nonce piece and dither of an open attempt. -/
def aKernel (t : AttemptRec M) : PMF (AttemptRec M → AttemptRec M) :=
  if Open c t then (fiberOf c t).bind fun x => (unif Dither).map fun d => (·.hide c (hiddenHid A c t x d))
  else PMF.pure id

theorem aKernel_hide : HideKernel c (aKernel (M := M) A c) where
  closed t ho := by simp [aKernel, ho]
  hides t ho g hg := by
    simp only [aKernel, if_pos ho, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hg
    obtain ⟨x, -, d, -, rfl⟩ := hg
    exact Or.inr ⟨_, rfl⟩
  congr t t' hk ho := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hk
    have hh : t'.hidden c = t.hidden c := by simp only [AttemptRec.hidden, h1]
    unfold aKernel
    refine if_congr ho ?_ rfl
    simp only [fiberOf, hiddenHid, hh, h2, h3, h4, h5, h6, h7, h8]
end Kernel

/-! ## Redrawing within a fiber -/

/-- A draw splits into its image under a map and a draw given that image. -/
theorem bind_given_map {β γ : Type} (p : PMF β) (f : β → γ) :
    (p.map f).bind (fun v => given p fun x => f x = v) = p := by
  refine PMF.ext fun x => ?_
  rw [← mean_ind_eq, mean_bind, ← mean_ind_eq p]
  have e (v : γ) : p.map f v * mean (given p fun y => f y = v) (fun b => ind (b = x)) =
      mean p fun y => if f y = v then ind (y = x) else 0 := by
    have := mul_mean_given p (fun y => f y = v) (fun b => ind (b = x))
    convert this using 2
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f y) fun v hv => if_neg (Ne.symm hv), if_pos rfl]

/-- **Redrawing within the fiber of a uniform draw keeps it uniform.** -/
theorem resample {α γ : Type} [Fintype α] [Nonempty α] (f : α → γ) :
    (unif α).bind (fun x => given (unif α) fun y => f y = f x) = unif α := by
  conv_rhs => rw [← bind_given_map (unif α) f]
  rw [PMF.bind_map]; rfl

theorem mean_resample {α γ : Type} [Fintype α] [Nonempty α] (f : α → γ) (g : α → ℝ≥0∞) :
    mean (unif α) (fun x => mean (given (unif α) fun y => f y = f x) g) = mean (unif α) g := by
  rw [← mean_bind, resample]

/-! ## A prepared attempt, redrawn -/

section Prep
variable (c : Corruption) (a : Rho × Mat)

theorem sum_sub_rev {G : Type} [AddCommGroup G] (f : Signer → G) (k : Signer) : f 0 + f 1 - f k.rev = f k := by
  fin_cases k <;> simp

/-- The opening of the signer that holds the hidden piece, after a redraw that keeps `ŵ₁`. -/
def frA (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (x : NoncePiece) (d : Dither)
    (fr : Eta × Omega) (x' : NoncePiece) (d' : Dither) : Eta × Omega :=
  if lackedBy (c.role roles) = 2 then fr else
    (fr.1 + highOf a.2 (update X (lackedBy (c.role roles)) x) (update u' (lackedBy (c.role roles)) d) -
      highOf a.2 (update X (lackedBy (c.role roles)) x') (update u' (lackedBy (c.role roles)) d'), fr.2)

section Fields
variable {A : Mat} {c : Corruption} {t : AttemptRec M} {x : NoncePiece} {d : Dither}
theorem hiddenHid_1 : (hiddenHid A c t x d).1 = x := by unfold hiddenHid; dsimp only; split <;> rfl
theorem hiddenHid_2 : (hiddenHid A c t x d).2.1 = d := by unfold hiddenHid; dsimp only; split <;> rfl
theorem hiddenHid_own (hJ : t.hidden c ≠ 2) : (hiddenHid A c t x d).2.2.1 =
    (t.maskedW1 - highOf A (update t.X (t.hidden c) x) (update t.u (t.hidden c) d) - (t.own (holder (t.hidden c)).rev).1,
      (t.own (holder (t.hidden c))).2) := by unfold hiddenHid; dsimp only; rw [if_neg hJ]
theorem hiddenHid_tag (hJ : t.hidden c ≠ 2) : (hiddenHid A c t x d).2.2.2.1 =
    M.tag (t.key (holder (t.hidden c))) (hiddenHid A c t x d).2.2.1 := by
  rw [hiddenHid_own hJ]; unfold hiddenHid; dsimp only; rw [if_neg hJ]
theorem hiddenHid_mw (hJ : t.hidden c ≠ 2) : (hiddenHid A c t x d).2.2.2.2 = t.maskedW1 := by
  unfold hiddenHid; dsimp only; rw [if_neg hJ]
theorem hiddenHid_mw2 (hJ : t.hidden c = 2) : (hiddenHid A c t x d).2.2.2.2 =
    highOf A (update t.X (t.hidden c) x) (update t.u (t.hidden c) d) + (t.own 0).1 + (t.own 1).1 := by
  unfold hiddenHid; dsimp only; rw [if_pos hJ]
end Fields

theorem prepAttempt_a (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) (x' : NoncePiece) (d' : Dither)
    (hx' : gOf (update X (lackedBy (c.role roles)) x') = gOf (update X (lackedBy (c.role roles)) x)) :
    (prepAttempt c a roles X u' own keys tags x d fr ks).hide c
        (hiddenHid a.2 c (prepAttempt c a roles X u' own keys tags x d fr ks) x' d') =
      prepAttempt c a roles X u' own keys tags x' d' (frA c a roles X u' x d fr x' d') ks := by
  set J := lackedBy (c.role roles) with hJdef
  set T := prepAttempt c a roles X u' own keys tags x d fr ks with hT
  set T' := prepAttempt c a roles X u' own keys tags x' d' (frA c a roles X u' x d fr x' d') ks with hT'
  set h := hiddenHid a.2 c T x' d' with hh
  have hTh : T.hidden c = J := rfl
  have hX : T.X = update X J x := rfl
  have hU : T.u = update u' J d := rfl
  have hO : T.own = fun i => if pieceOf i = J then fr else own i := rfl
  have hM : T.maskedW1 = highOf a.2 (update X J x) (update u' J d) + (T.own 0).1 + (T.own 1).1 := rfl
  have hK : T.key = macKeys (c.role roles) keys ks := rfl
  have hTg : T.tag = fun i => if c.At roles 0 then tags i else M.tag (T.key i) (T.own i) := rfl
  have hX' : T'.X = update X J x' := rfl
  have hU' : T'.u = update u' J d' := rfl
  have hO' : T'.own = fun i => if pieceOf i = J then frA c a roles X u' x d fr x' d' else own i := rfl
  have hM' : T'.maskedW1 = highOf a.2 (update X J x') (update u' J d') + (T'.own 0).1 + (T'.own 1).1 := rfl
  have hTg' : T'.tag = fun i => if c.At roles 0 then tags i else M.tag (T.key i) (T'.own i) := rfl
  have hw : highOf a.2 (update T.X J x') (update T.u J d') = highOf a.2 (update X J x') (update u' J d') := by
    rw [hX, hU, update_idem, update_idem]
  have e1 : (T.hide c h).X = T'.X := by
    show update T.X (T.hidden c) h.1 = _; rw [hTh, hh, hiddenHid_1, hX, hX', update_idem]
  have e2 : (T.hide c h).u = T'.u := by
    show update T.u (T.hidden c) h.2.1 = _; rw [hTh, hh, hiddenHid_2, hU, hU', update_idem]
  by_cases hJ : J = 2
  · have hpo : ∀ i : Signer, pieceOf i ≠ J := fun i => by rw [hJ]; fin_cases i <;> decide
    have hown : T.own = T'.own := by
      rw [hO, hO']; funext i; rw [if_neg (hpo i), if_neg (hpo i)]
    refine attemptRec_ext rfl hx'.symm e1 e2 ?_ ?_ rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl
    · show (fun i => if pieceOf i = T.hidden c then h.2.2.1 else T.own i) = T'.own
      funext i; rw [hTh, if_neg (hpo i), hown]
    · show h.2.2.2.2 = T'.maskedW1
      rw [hh, hiddenHid_mw2 (by rw [hTh]; exact hJ), hTh, hw, hM', hown]
    · show (fun i => if pieceOf i = T.hidden c then h.2.2.2.1 else T.tag i) = T'.tag
      funext i; rw [hTh, if_neg (hpo i), hTg, hTg', hown]
  · set k := holder J
    have hk : pieceOf k = J := pieceOf_holder hJ
    have hn := not_dealer c hJ
    have hinj : Function.Injective (pieceOf : Signer → Piece) := by decide
    have hkr : pieceOf k.rev ≠ J := fun e => rev_ne k (hinj (e.trans hk.symm))
    have hTk : T.own k = fr := by show (if pieceOf k = J then fr else own k) = fr; rw [if_pos hk]
    have hTkr : T.own k.rev = own k.rev := by show (if pieceOf k.rev = J then fr else own k.rev) = _; rw [if_neg hkr]
    have hT'k : T'.own k = frA c a roles X u' x d fr x' d' := by
      show (if pieceOf k = J then frA c a roles X u' x d fr x' d' else own k) = _; rw [if_pos hk]
    have hT'kr : T'.own k.rev = own k.rev := by
      show (if pieceOf k.rev = J then frA c a roles X u' x d fr x' d' else own k.rev) = _; rw [if_neg hkr]
    have hfr : frA c a roles X u' x d fr x' d' = (fr.1 + highOf a.2 (update X J x) (update u' J d) -
        highOf a.2 (update X J x') (update u' J d'), fr.2) := by simp only [frA, ← hJdef, if_neg hJ]
    have hown1 : h.2.2.1 = frA c a roles X u' x d fr x' d' := by
      rw [hh, hiddenHid_own (by rw [hTh]; exact hJ), hTh, hw, hfr, hTk, hM]
      congr 1
      have hs := sum_sub_rev (fun i => (T.own i).1) k
      rw [hTk] at hs
      calc highOf a.2 (update X J x) (update u' J d) + (T.own 0).1 + (T.own 1).1 -
            highOf a.2 (update X J x') (update u' J d') - (T.own k.rev).1
          = highOf a.2 (update X J x) (update u' J d) - highOf a.2 (update X J x') (update u' J d') +
              ((T.own 0).1 + (T.own 1).1 - (T.own k.rev).1) := by abel
        _ = _ := by rw [hs]; abel
    have hownE : (fun i => if pieceOf i = T.hidden c then h.2.2.1 else T.own i) = T'.own := by
      funext i; rw [hTh]
      by_cases hi : pieceOf i = J
      · rw [if_pos hi, hown1]
        show _ = (if pieceOf i = J then frA c a roles X u' x d fr x' d' else own i); rw [if_pos hi]
      · rw [if_neg hi]
        show (if pieceOf i = J then fr else own i) = (if pieceOf i = J then frA c a roles X u' x d fr x' d' else own i)
        rw [if_neg hi, if_neg hi]
    refine attemptRec_ext rfl hx'.symm e1 e2 hownE ?_ rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl
    · show h.2.2.2.2 = T'.maskedW1
      rw [hh, hiddenHid_mw (by rw [hTh]; exact hJ), hM, hM']
      have hs := sum_sub_rev (fun i => (T.own i).1) k
      have hs' := sum_sub_rev (fun i => (T'.own i).1) k
      rw [hTk, hTkr] at hs; rw [hT'k, hT'kr, hfr] at hs'
      dsimp only at hs'
      calc highOf a.2 (update X J x) (update u' J d) + (T.own 0).1 + (T.own 1).1
          = highOf a.2 (update X J x) (update u' J d) + ((T.own 0).1 + (T.own 1).1 - (own k.rev).1) + (own k.rev).1 := by
            abel
        _ = highOf a.2 (update X J x') (update u' J d') +
              ((T'.own 0).1 + (T'.own 1).1 - (own k.rev).1) + (own k.rev).1 := by rw [hs, hs']; abel
        _ = _ := by abel
    · show (fun i => if pieceOf i = T.hidden c then h.2.2.2.1 else T.tag i) = T'.tag
      funext i; rw [hTh, hTg']
      simp only [if_neg hn]
      by_cases hi : pieceOf i = J
      · rw [if_pos hi, hh, hiddenHid_tag (by rw [hTh]; exact hJ), ← hh, hown1, hTh]
        have hik : i = k := (pieceOf_eq_iff hJ i).1 hi
        rw [hik, hT'k]
      · rw [if_neg hi]
        show (if c.At roles 0 then tags i else M.tag (T.key i) (if pieceOf i = J then fr else own i)) =
          M.tag (T.key i) (if pieceOf i = J then frA c a roles X u' x d fr x' d' else own i)
        rw [if_neg hn, if_neg hi, if_neg hi]

theorem prepReply_hide (A : Mat) (roles : Roles) (T : AttemptRec M) (hr : T.roles = roles) (x' : NoncePiece)
    (d' : Dither) : prepReply c roles (T.hide c (hiddenHid A c T x' d')) = prepReply c roles T := by
  have hTh : T.hidden c = lackedBy (c.role roles) := by simp only [AttemptRec.hidden, hr]
  have hg : (T.hide c (hiddenHid A c T x' d')).g = T.g := rfl
  unfold prepReply
  rw [hg]
  by_cases hJ : lackedBy (c.role roles) = 2
  · have he : ∀ f : Signer → M.F, c.entry roles f = none := fun f => by
      unfold Corruption.entry
      have h1 : ¬ c.At roles 1 := fun h => by rw [h.2] at hJ; exact absurd hJ (by decide)
      have h2 : ¬ c.At roles 2 := fun h => by rw [h.2] at hJ; exact absurd hJ (by decide)
      rw [if_neg h1, if_neg h2]
    rw [he, he, Option.map_none, Option.map_none]
  · have hmw : (T.hide c (hiddenHid A c T x' d')).maskedW1 = T.maskedW1 :=
      hiddenHid_mw (by rw [hTh]; exact hJ)
    have htag : ∀ k, pieceOf k ≠ lackedBy (c.role roles) → (T.hide c (hiddenHid A c T x' d')).tag k = T.tag k :=
      fun k hk => by
        show (if pieceOf k = T.hidden c then _ else T.tag k) = _; rw [hTh, if_neg hk]
    have hent : c.entry roles (T.hide c (hiddenHid A c T x' d')).tag = c.entry roles T.tag := by
      unfold Corruption.entry
      by_cases h1 : c.At roles 1
      · have : lackedBy (c.role roles) = 1 := by rw [h1.2]; rfl
        rw [if_pos h1, if_pos h1, htag 0 (by rw [this]; decide)]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : c.At roles 2
        · have : lackedBy (c.role roles) = 0 := by rw [h2.2]; rfl
          rw [if_pos h2, if_pos h2, htag 1 (by rw [this]; decide)]
        · rw [if_neg h2, if_neg h2]
    rw [hmw, hent]

theorem prepReply_a (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) (x' : NoncePiece) (d' : Dither)
    (hx' : gOf (update X (lackedBy (c.role roles)) x') = gOf (update X (lackedBy (c.role roles)) x)) :
    prepReply c roles (prepAttempt c a roles X u' own keys tags x' d' (frA c a roles X u' x d fr x' d') ks) =
      prepReply c roles (prepAttempt c a roles X u' own keys tags x d fr ks) := by
  rw [← prepAttempt_a c a roles X u' own keys tags x d fr ks x' d' hx']
  exact prepReply_hide c a.2 roles _ rfl x' d'
end Prep

section PrepInv
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem fiberOf_prep (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) :
    fiberOf c (prepAttempt c a roles X u' own keys tags x d fr ks) = given (unif NoncePiece) fun y =>
      gOf (update X (lackedBy (c.role roles)) y) = gOf (update X (lackedBy (c.role roles)) x) := by
  show given (unif NoncePiece) (fun y => gOf (update (update X (lackedBy (c.role roles)) x)
    (lackedBy (c.role roles)) y) = gOf (update X (lackedBy (c.role roles)) x)) = _
  simp only [update_idem]

theorem fiber_mem {X : Piece → NoncePiece} {J : Piece} {x y : NoncePiece}
    (hy : y ∈ (given (unif NoncePiece) fun y => gOf (update X J y) = gOf (update X J x)).support) :
    gOf (update X J y) = gOf (update X J x) := by
  refine given_passes (test := fun y => gOf (update X J y) = gOf (update X J x)) ?_ hy
  rw [event_ne_zero_iff]
  exact ⟨x, rfl, PMF.mem_support_uniformOfFintype x⟩

theorem frA_shift (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (x : NoncePiece) (d : Dither)
    (x' : NoncePiece) (d' : Dither) (G : Eta × Omega → ℝ≥0∞) :
    mean (unif (Eta × Omega)) (fun fr => G (frA c a roles X u' x d fr x' d')) = mean (unif (Eta × Omega)) G := by
  unfold frA
  split
  · rfl
  · set c0 := highOf a.2 (update X (lackedBy (c.role roles)) x) (update u' (lackedBy (c.role roles)) d) -
      highOf a.2 (update X (lackedBy (c.role roles)) x') (update u' (lackedBy (c.role roles)) d')
    have e := mean_unif_equiv ((Equiv.addRight c0).prodCongr (Equiv.refl Omega)) G
    refine Eq.trans ?_ e
    refine congrArg _ (funext fun fr => congrArg G ?_)
    show (fr.1 + _ - _, fr.2) = (fr.1 + c0, fr.2)
    rw [add_sub_assoc]

set_option maxRecDepth 20000 in
/-- **The law of a new attempt is the same after the hidden piece's redraw.** -/
theorem a_prepInv : PrepInv H E c a s piece (aKernel (M := M) a.2 c) := by
  intro roles X u' own keys tags u
  rw [prep_law]
  refine ext_mean fun φ => ?_
  simp only [mean_bind, mean_map, newK_append, mapAt_onlyAt_append]
  set J := lackedBy (c.role roles) with hJdef
  set T := prepAttempt c a roles X u' own keys tags with hT
  set F : NoncePiece → Dither → Eta × Omega → (Signer → M.F × M.F) → ℝ≥0∞ := fun x d fr ks =>
    φ (prepReply c roles (T x d fr ks), { u.1 with attempts := u.1.attempts ++ [T x d fr ks] },
      book c (.prepare roles X u' own keys tags) u.1 u.2) with hF
  have hopen : ∀ x d fr ks, Open c (T x d fr ks) := fun x d fr ks => ⟨not_settled_new fun _ => rfl, fun _ => rfl⟩
  -- the inner means after the redraw
  have hin : ∀ x d fr ks, mean (aKernel a.2 c (T x d fr ks)) (fun g =>
      φ (prepReply c roles (T x d fr ks), { u.1 with attempts := u.1.attempts ++ [g (T x d fr ks)] },
        book c (.prepare roles X u' own keys tags) u.1 u.2)) =
      mean (given (unif NoncePiece) fun y => gOf (update X J y) = gOf (update X J x)) (fun x' =>
        mean (unif Dither) fun d' => F x' d' (frA c a roles X u' x d fr x' d') ks) := by
    intro x d fr ks
    rw [aKernel, if_pos (hopen x d fr ks), mean_bind, fiberOf_prep]
    refine mean_congr _ fun x' hx' => ?_
    rw [mean_map]
    refine congrArg _ (funext fun d' => ?_)
    have hx'' := fiber_mem hx'
    simp only [hF, hT, prepAttempt_a c a roles X u' own keys tags x d fr ks x' d' hx'',
      prepReply_a c a roles X u' own keys tags x d fr ks x' d' hx'']
  simp only [hin]
  set Gx := fun x : NoncePiece => given (unif NoncePiece) fun y => gOf (update X J y) = gOf (update X J x) with hGx
  have step : ∀ x, mean (unif Dither) (fun d => mean (unif (Eta × Omega)) (fun fr =>
      mean (unif (Signer → M.F × M.F)) (fun ks => mean (Gx x) (fun x' =>
        mean (unif Dither) (fun d' => F x' d' (frA c a roles X u' x d fr x' d') ks))))) =
      mean (Gx x) (fun x' => mean (unif Dither) (fun d' => mean (unif (Eta × Omega)) (fun fr =>
        mean (unif (Signer → M.F × M.F)) (fun ks => F x' d' fr ks)))) := by
    intro x
    calc _ = mean (unif Dither) (fun d => mean (unif (Eta × Omega)) (fun fr => mean (Gx x) (fun x' =>
          mean (unif Dither) (fun d' => mean (unif (Signer → M.F × M.F)) (fun ks =>
            F x' d' (frA c a roles X u' x d fr x' d') ks))))) := by
          refine congrArg _ (funext fun d => congrArg _ (funext fun fr => ?_))
          rw [mean_comm]
          refine congrArg _ (funext fun x' => ?_)
          rw [mean_comm]
      _ = mean (unif Dither) (fun d => mean (Gx x) (fun x' => mean (unif Dither) (fun d' =>
          mean (unif (Eta × Omega)) (fun fr => mean (unif (Signer → M.F × M.F)) (fun ks =>
            F x' d' (frA c a roles X u' x d fr x' d') ks))))) := by
          refine congrArg _ (funext fun d => ?_)
          rw [mean_comm]
          refine congrArg _ (funext fun x' => ?_)
          rw [mean_comm]
      _ = mean (unif Dither) (fun d => mean (Gx x) (fun x' => mean (unif Dither) (fun d' =>
          mean (unif (Eta × Omega)) (fun fr => mean (unif (Signer → M.F × M.F)) (fun ks => F x' d' fr ks))))) := by
          refine congrArg _ (funext fun d => congrArg _ (funext fun x' => congrArg _ (funext fun d' => ?_)))
          exact frA_shift c a roles X u' x d x' d' (fun fr => mean (unif (Signer → M.F × M.F)) fun ks => F x' d' fr ks)
      _ = _ := mean_const _ _
  refine (congrArg (mean (unif NoncePiece)) (funext step)).trans ?_
  exact mean_resample (fun y => gOf (update X J y)) _
end PrepInv
end Nunatak.Band.Protocol
