import Nunatak.Band.Proof.Protocol.DeferLazy
/-! # Redrawing the string of the hidden opening

While an attempt whose hidden piece is not `C` is open, no step reads the string `ω` of the opening of the signer that
holds the hidden piece, and that string is uniform. So it may be drawn when the attempt is settled. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

/-- The signer that holds the piece `J`, if `J` is `A` or `B`. -/
def holder (J : Piece) : Signer := if J = 0 then 0 else 1

theorem pieceOf_holder {J : Piece} (h : J ≠ 2) : pieceOf (holder J) = J := by
  fin_cases J <;> simp_all [holder]

theorem pieceOf_eq_iff {J : Piece} (h : J ≠ 2) (k : Signer) : pieceOf k = J ↔ k = holder J := by
  fin_cases J <;> fin_cases k <;> simp_all [holder]

/-- The hidden part with the string `ω` of the hidden opening replaced. -/
def omegaHid (c : Corruption) (t : AttemptRec M) (ω : Omega) : Hid M :=
  (t.X (t.hidden c), t.u (t.hidden c), ((t.own (holder (t.hidden c))).1, ω),
    M.tag (t.key (holder (t.hidden c))) ((t.own (holder (t.hidden c))).1, ω), t.maskedW1)

/-- The kernel that redraws the string of the hidden opening of an open attempt whose hidden piece is not `C`. -/
def omegaKernel (c : Corruption) (t : AttemptRec M) : PMF (AttemptRec M → AttemptRec M) :=
  if Open c t ∧ t.hidden c ≠ 2 then (unif Omega).map fun ω => (·.hide c (omegaHid c t ω)) else PMF.pure id

theorem omegaKernel_hide (c : Corruption) : HideKernel c (omegaKernel (M := M) c) where
  closed t ho := by simp [omegaKernel, ho]
  hides t ho g hg := by
    unfold omegaKernel at hg
    split at hg
    · obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hg; exact Or.inr ⟨_, rfl⟩
    · simp at hg; exact Or.inl hg
  congr t t' hk ho := by
    obtain ⟨h1, -, h3, h4, h5, h6, h7, -, -⟩ := hk
    have hh : t'.hidden c = t.hidden c := by simp only [AttemptRec.hidden, h1]
    unfold omegaKernel
    refine if_congr (by rw [ho, hh]) ?_ rfl
    simp only [omegaHid, hh, h3, h4, h5, h6, h7]

section Prep
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

theorem not_dealer {roles : Roles} (hJ : lackedBy (c.role roles) ≠ 2) : ¬ c.At roles 0 := by
  rintro ⟨-, h⟩; rw [h] at hJ; exact hJ rfl

theorem attemptRec_ext {t t' : AttemptRec M} (h1 : t.roles = t'.roles) (h2 : t.g = t'.g) (h3 : t.X = t'.X)
    (h4 : t.u = t'.u) (h5 : t.own = t'.own) (h6 : t.maskedW1 = t'.maskedW1) (h7 : t.key = t'.key) (h8 : t.tag = t'.tag)
    (h9 : t.trueOffsets = t'.trueOffsets) (h10 : t.message = t'.message) (h11 : t.seen = t'.seen)
    (h12 : t.topHeard = t'.topHeard) (h13 : t.band = t'.band) (h14 : t.fineHeard = t'.fineHeard)
    (h15 : t.verdict = t'.verdict) (h16 : t.stopped = t'.stopped) : t = t' := by
  cases t; cases t'; simp_all

theorem prepAttempt_omega (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) (hJ : lackedBy (c.role roles) ≠ 2) (ω : Omega) :
    (prepAttempt c a roles X u' own keys tags x d fr ks).hide c
        (omegaHid c (prepAttempt c a roles X u' own keys tags x d fr ks) ω) =
      prepAttempt c a roles X u' own keys tags x d (fr.1, ω) ks := by
  have hn := not_dealer c hJ
  have hpo := pieceOf_holder hJ
  set J := lackedBy (c.role roles) with hJdef
  have hown : ∀ k, ((if pieceOf k = J then fr else own k).1 : Eta) = (if pieceOf k = J then (fr.1, ω) else own k).1 :=
    fun k => by split <;> rfl
  refine attemptRec_ext rfl rfl ?_ ?_ ?_ ?_ rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl
  · simp [AttemptRec.hide, omegaHid, AttemptRec.hidden, prepAttempt, newAttempt, ← hJdef]
  · simp [AttemptRec.hide, omegaHid, AttemptRec.hidden, prepAttempt, newAttempt, ← hJdef]
  · funext k
    simp only [AttemptRec.hide, omegaHid, AttemptRec.hidden, prepAttempt, newAttempt, ← hJdef, hpo, if_true]
    split <;> rfl
  · simp only [AttemptRec.hide, omegaHid, AttemptRec.hidden, prepAttempt, newAttempt, ← hJdef]
    rw [hown 0, hown 1]
  · funext k
    simp only [AttemptRec.hide, omegaHid, AttemptRec.hidden, prepAttempt, newAttempt, ← hJdef, hpo, if_true, hn,
      if_false]
    by_cases hk : pieceOf k = J
    · have := (pieceOf_eq_iff hJ k).1 hk
      subst this
      rw [if_pos hk, if_pos hk]
    · simp only [hk, if_false]

theorem prepReply_omega (roles : Roles) (X : Piece → NoncePiece) (u' : Piece → Dither) (own : Signer → Eta × Omega)
    (keys : Signer → M.F × M.F) (tags : Signer → M.F) (x : NoncePiece) (d : Dither) (fr : Eta × Omega)
    (ks : Signer → M.F × M.F) (_hJ : lackedBy (c.role roles) ≠ 2) (ω : Omega) :
    prepReply c roles (prepAttempt c a roles X u' own keys tags x d (fr.1, ω) ks) =
      prepReply c roles (prepAttempt c a roles X u' own keys tags x d fr ks) := by
  set J := lackedBy (c.role roles) with hJdef
  have hown : ∀ k, ((if pieceOf k = J then fr else own k).1 : Eta) = (if pieceOf k = J then (fr.1, ω) else own k).1 :=
    fun k => by split <;> rfl
  have hmw : (prepAttempt c a roles X u' own keys tags x d (fr.1, ω) ks).maskedW1 =
      (prepAttempt c a roles X u' own keys tags x d fr ks).maskedW1 := by
    simp only [prepAttempt, newAttempt, ← hJdef]; rw [hown 0, hown 1]
  have htag : ∀ k, pieceOf k ≠ J → (prepAttempt c a roles X u' own keys tags x d (fr.1, ω) ks).tag k =
      (prepAttempt c a roles X u' own keys tags x d fr ks).tag k := fun k hk => by
    simp only [prepAttempt, newAttempt, ← hJdef, if_neg hk]
  simp only [prepReply, hmw]
  congr 1
  congr 1
  unfold Corruption.entry
  by_cases h1 : c.At roles 1
  · have : J = 1 := by rw [hJdef, h1.2]; rfl
    rw [if_pos h1, if_pos h1, htag 0 (by rw [this]; decide)]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : c.At roles 2
    · have : J = 0 := by rw [hJdef, h2.2]; rfl
      rw [if_pos h2, if_pos h2, htag 1 (by rw [this]; decide)]
    · rw [if_neg h2, if_neg h2]

theorem unif_redraw_omega : (unif (Eta × Omega)).bind (fun fr => (unif Omega).map fun ω => (fr.1, ω)) =
    unif (Eta × Omega) := by
  rw [unif_prod, PMF.bind_bind]
  refine congrArg _ (funext fun η => ?_)
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  exact PMF.bind_const _ _

set_option maxRecDepth 20000 in
/-- **The law of a new attempt is the same after the string's redraw.** -/
theorem omega_prepInv : PrepInv H E c a s piece (omegaKernel (M := M) c) := by
  intro roles X u' own keys tags u
  rw [prep_law]
  simp only [PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun x => congrArg _ (funext fun d => ?_))
  simp only [Function.comp_def, newK_append, mapAt_onlyAt_append]
  set T := prepAttempt c a roles X u' own keys tags x d with hT
  by_cases hJ : lackedBy (c.role roles) = 2
  · have hk : ∀ fr ks, omegaKernel c (T fr ks) = PMF.pure id := fun fr ks => by
      simp [omegaKernel, AttemptRec.hidden, hT, prepAttempt, newAttempt, hJ]
    simp only [hk, PMF.pure_map, id]
    refine congrArg _ (funext fun fr => ?_)
    exact PMF.bind_pure_comp _ _
  · have hopen : ∀ fr ks, Open c (T fr ks) := fun fr ks =>
      ⟨not_settled_new fun _ => rfl, fun _ => rfl⟩
    have hk : ∀ fr ks, omegaKernel c (T fr ks) = (unif Omega).map fun ω =>
        (·.hide c (omegaHid c (T fr ks) ω)) := fun fr ks => by
      rw [omegaKernel, if_pos ⟨hopen fr ks, hJ⟩]
    simp only [hk, PMF.map_comp]
    conv_rhs => rw [← unif_redraw_omega, PMF.bind_bind]
    refine congrArg _ (funext fun fr => ?_)
    rw [PMF.bind_map]
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    rw [PMF.bind_comm]
    refine congrArg _ (funext fun ω => congrArg _ (funext fun ks => ?_))
    rw [hT, prepAttempt_omega c a roles X u' own keys tags x d fr ks hJ ω,
      prepReply_omega c a roles X u' own keys tags x d fr ks hJ ω]
end Prep
end Nunatak.Band.Protocol
