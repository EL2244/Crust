import GyreHelped.Engine.Proof.Check.Reads
import GyreHelped.Engine.Proof.Deal.Batch
/-! # The moves of the check's half

The data of `Hide.CheckHalf`, the folds' states of each helper along its view, the common coins of the helpers that reach the
last opening, and the moves of the check's tape and covers. The last fold's random chunks move so that `f(ρ)` and `g(ρ)` stay,
the degree test's mask so that the test stays, each kept value's mask by the lanes of its change (`Deal.lift`), and each cover
by the rest. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide

/-- The data of the check's half. -/
structure CD (g : Geometry) where
  Ch : Finset (Fin g.M)
  C' : Finset (Fin g.M)
  n : ℕ
  V : Fin g.M → List (Input g.κ)
  log : Fin g.M → List (Show Fq × (Fin g.κ → Fq))
  d : List (Show Fq[X])
  ΔT : ℕ → Fq[X]

/-- The coin at place `p` of a view, or zero. -/
def coinAt {κ : ℕ} (V : List (Input κ)) (p : ℕ) : Ext Fq := match V.getD p .dealt with | .coin r => r | _ => 0

theorem lastPos_specs (cs : ℕ) : ∀ fuel i off len, 1 ≤ fuel → len ≤ 16 ^ fuel →
    lastPos cs fuel i len = ((specs cs fuel i off len).getD ((specs cs fuel i off len).length - 1) default).i +
      16 * ((specs cs fuel i off len).getD ((specs cs fuel i off len).length - 1) default).sh + cs
  | 0, _, _, _, h, _ => by omega
  | fuel + 1, i, off, len, _, hlen => by
    by_cases h16 : 16 < len
    · have hX : len ≤ 16 * 16 ^ fuel := by rw [pow_succ] at hlen; linarith
      have hfuel : 1 ≤ fuel := by
        by_contra h0; push_neg at h0; interval_cases fuel; simp at hX; omega
      have hpos := specs_length_pos cs fuel (i + 16 * (foldShown 16 1).length + cs) (off + 16 * (foldShown 16 1).length)
        ((len + 15) / 16) hfuel
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (show (specs cs fuel (i + 16 * (foldShown 16 1).length + cs)
        (off + 16 * (foldShown 16 1).length) ((len + 15) / 16)).length ≠ 0 by omega)
      rw [lastPos, if_pos h16, specs_succ_open h16, List.length_cons, hm, Nat.add_sub_cancel, List.getD_cons_succ,
        lastPos_specs cs fuel _ (off + 16 * (foldShown 16 1).length) _ hfuel
          ((Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by omega)), hm, Nat.add_sub_cancel]
    · rw [lastPos, if_neg h16, specs_succ_last h16]
      rfl

namespace CD
variable {g : Geometry} (D : CD g)

/-- The count of pairs. -/
def pairs : ℕ := (D.d.map (·.pairs.length)).sum
/-- The folds. -/
def sp : List Spec := allSpecs (coinShares g.κ) D.pairs
/-- The count of folds. -/
def N : ℕ := D.sp.length
/-- Fold `f`. -/
def spec (f : ℕ) : Spec := D.sp.getD f default
/-- The length of a view up to the last fold's coin. -/
def L : ℕ := 6 + 4 * D.N
/-- The moved log of helper `j`. -/
def log₂ (j : Fin g.M) : List (Show Fq × (Fin g.κ → Fq)) :=
  (D.log j).zipWith (fun x s => (moveShow (helperPt j) x.1 s, x.2)) D.d
/-- The log of pairs of helper `j`. -/
def logP (j : Fin g.M) : List (Show (Fq × Fq) × (Fin g.κ → Fq)) := pairLog (D.log j) (D.log₂ j)

/-- The vectors of the first fold of helper `j` at the coin `γ`, as the check makes them. -/
def uv0 (j : Fin g.M) (γ : Ext Fq) : (ℕ → Ext (Fq × Fq)) × (ℕ → Ext (Fq × Fq)) :=
  ((((D.logP j).mapIdx fun t x => x.1.pairs.map fun p => (γ.pow (t + 1)).scale p.1).flatten.getD · 0),
    (((D.logP j).map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten.getD · 0))
/-- The vectors of fold `f` of helper `j` along its view, the random chunks of the last fold aside. -/
def uvAt (j : Fin g.M) : ℕ → (ℕ → Ext (Fq × Fq)) × (ℕ → Ext (Fq × Fq))
  | 0 => D.uv0 j (coinAt (D.V j) 5)
  | f + 1 => (atF (D.spec f).K (D.spec f).lo (D.spec f).len (uvAt j f).1 0 (coinAt (D.V j) (9 + 4 * f)),
      atF (D.spec f).K (D.spec f).lo (D.spec f).len (uvAt j f).2 0 (coinAt (D.V j) (9 + 4 * f)))

/-- An honest helper whose view has an echo after its last fold's coin and then a coin. -/
def IsRef (j : Fin g.M) : Prop := j ∉ D.Ch ∧ (D.V j).getD D.L .dealt = .echoed ∧ ∃ r, (D.V j).getD (D.L + 1) .dealt = .coin r
/-- The view of such a helper, if there is one. -/
def refV : List (Input g.κ) := if h : ∃ j, D.IsRef j then D.V h.choose else []
/-- The common coins. -/
def γs : Ext Fq := coinAt D.refV 5
def rs (f : ℕ) : Ext Fq := coinAt D.refV (9 + 4 * f)
def δs : Ext Fq := coinAt D.refV (D.L + 1)

/-- The moves of the program's log, as a log of polynomials. -/
def dLog : List (Show Fq[X] × (Fin g.κ → Fq)) := D.d.map (·, 0)
/-- The moves of the folds' vectors, along the common coins. -/
def ΔUV : ℕ → (ℕ → Ext Fq[X]) × (ℕ → Ext Fq[X])
  | 0 => ((((D.dLog.mapIdx fun t x => x.1.pairs.map fun p => (D.γs.pow (t + 1)).scale p.1).flatten.getD · 0)),
      ((D.dLog.map fun x => x.1.pairs.map fun p => Ext.of p.2).flatten.getD · 0))
  | f + 1 => (atF (D.spec f).K (D.spec f).lo (D.spec f).len (ΔUV f).1 0 (D.rs f),
      atF (D.spec f).K (D.spec f).lo (D.spec f).len (ΔUV f).2 0 (D.rs f))

/-- The inverse in the field of coins. -/
def extInv (x : Ext Fq) : Ext Fq := toF16.symm (x.ev)⁻¹
/-- The last fold's number, its spec and coin. -/
def lastF : ℕ := D.N - 1
def ρs : Ext Fq := D.rs D.lastF
/-- The move of a random chunk of the last fold that keeps the polynomial's value at the coin: the chunks at the nodes
`1, …, K` move by `w`, so the chunk at node 0 moves by minus their weighted sum over the weight of node 0. -/
def chunkMove (w : ℕ → Ext Fq[X]) : Ext Fq[X] :=
  -(extInv (nodeWeight 0 ((D.spec D.lastF).K + 1) 0 D.ρs)).act (∑ c ∈ Ico 1 ((D.spec D.lastF).K + 1),
    (nodeWeight 0 ((D.spec D.lastF).K + 1) c D.ρs).act (chunk (D.spec D.lastF).K (D.spec D.lastF).len w 0 c 0))
/-- The moves of the last fold's random chunks. -/
def Δa : Ext Fq[X] := D.chunkMove (D.ΔUV D.lastF).1
def Δb : Ext Fq[X] := D.chunkMove (D.ΔUV D.lastF).2
/-- The move of the degree test's mask. -/
def Δdeg : Ext Fq[X] := -∑ u ∈ range D.n, (D.δs.pow (u + 1)).scale (D.ΔT u)

/-! ## The moves of the masks and covers -/

/-- The check fits its eight folds. -/
def fits : Prop := D.pairs ≤ 16 ^ 8
/-- A fold's block of the tape: its masks and its coin. -/
def blk (_ : CD g) : ℕ := 16 * 30 + coinShares g.κ
/-- The place of the last fold's first random chunk. -/
def iA : ℕ := coinShares g.κ + D.lastF * D.blk
/-- The place of the degree test's mask. -/
def iDeg : ℕ := D.iA + 32 + 16 * (D.spec D.lastF).sh + coinShares g.κ

/-- Helper `j`'s pairs of random chunks at fold `f`, on its tape `t`: those of the last fold, moved by `Δa` and `Δb`. -/
def chunks (f : ℕ) (j : Fin g.M) (t : ℕ → Fq) : Ext (Fq × Fq) × Ext (Fq × Fq) :=
  if (D.spec f).last then (fun k => (t (D.iA + k), t (D.iA + k) + (D.Δa k).eval (helperPt j)),
    fun k => (t (D.iA + 16 + k), t (D.iA + 16 + k) + (D.Δb k).eval (helperPt j))) else (0, 0)
/-- The change at each honest helper of the products of fold `f`'s show `q` (zero at the corrupt ones). -/
def wv (y₁ : Fin g.M → ℕ → Fq) (f q : ℕ) : Fin g.M → Fq := fun j => if j ∈ D.Ch then 0 else
  ((foldShows (fun _ => (0 : Fq × Fq)) (D.spec f).K (D.spec f).lo (D.chunks f j (y₁ j)).1 (D.chunks f j (y₁ j)).2 0
    (D.spec f).len (D.uvAt j f).1 (D.uvAt j f).2).getD q ⟨[], 0⟩).value.2 -
  ((foldShows (fun _ => (0 : Fq × Fq)) (D.spec f).K (D.spec f).lo (D.chunks f j (y₁ j)).1 (D.chunks f j (y₁ j)).2 0
    (D.spec f).len (D.uvAt j f).1 (D.uvAt j f).2).getD q ⟨[], 0⟩).value.1
/-- The move of the mask of fold `f`'s show `q`: the low move with the lanes of the change. -/
def maskMove (y₁ : Fin g.M → ℕ → Fq) (f q : ℕ) : Fq[X] := Deal.lift D.C' (throughLanes g.κ univ (D.wv y₁ f q))
/-- The move of its cover: the rest of the change. -/
def coverMove (y₁ : Fin g.M → ℕ → Fq) (f q : ℕ) : Fin g.M → Fq := D.wv y₁ f q - toHelpers g.M (D.maskMove y₁ f q)

/-- The move of the check's tape at place `p`. -/
def tapeMove (y₁ : Fin g.M → ℕ → Fq) (p : ℕ) : Fq[X] :=
  if ¬ D.fits then 0 else
  if h : ∃ f < D.N, (D.spec f).i ≤ p ∧ p < (D.spec f).i + 16 * (D.spec f).sh then
    D.maskMove y₁ (Nat.find h) (p - (D.spec (Nat.find h)).i)
  else if h₁ : D.iA ≤ p ∧ p < D.iA + 16 then D.Δa ⟨p - D.iA, by omega⟩
  else if h₂ : D.iA + 16 ≤ p ∧ p < D.iA + 32 then D.Δb ⟨p - D.iA - 16, by omega⟩
  else if h₃ : D.iDeg ≤ p ∧ p < D.iDeg + 16 then D.Δdeg ⟨p - D.iDeg, by omega⟩
  else 0
/-- The move of the covers at place `p`. -/
def covMove (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) (p : ℕ) : Fq :=
  if ¬ D.fits then 0 else
  if h : ∃ f < D.N, (D.spec f).off ≤ p ∧ p < (D.spec f).off + 16 * (D.spec f).sh then
    D.coverMove y₁ (Nat.find h) (p - (D.spec (Nat.find h)).off) j
  else 0

/-- The moves of all helpers' tapes and covers. -/
def move₁ (y₁ : Fin g.M → ℕ → Fq) : Fin g.M → ℕ → Fq := fun j p => (D.tapeMove y₁ p).eval (helperPt j)
def move₂ (y₁ : Fin g.M → ℕ → Fq) : Fin g.M → ℕ → Fq := fun j p => D.covMove y₁ j p
/-- The moves of the random chunks, which read no tape. -/
def chunkConst : Fin g.M → ℕ → Fq := fun j p => if D.iA ≤ p ∧ p < D.iA + 32 then D.move₁ 0 j p else 0

theorem chunks_congr {f : ℕ} {j : Fin g.M} {t t' : ℕ → Fq} (h : ∀ k < 32, t (D.iA + k) = t' (D.iA + k)) :
    D.chunks f j t = D.chunks f j t' := by
  unfold chunks
  split_ifs
  · congr 1
    · funext k; rw [h k (by omega)]
    · funext k; rw [show D.iA + 16 + (k : ℕ) = D.iA + (16 + k) by ring, h (16 + k) (by omega)]
  · rfl

theorem move_congr {y₁ y₁' : Fin g.M → ℕ → Fq} (h : ∀ j, ∀ k < 32, y₁ j (D.iA + k) = y₁' j (D.iA + k)) :
    D.move₁ y₁ = D.move₁ y₁' ∧ D.move₂ y₁ = D.move₂ y₁' := by
  have hw : D.wv y₁ = D.wv y₁' := by
    funext f q j; unfold wv; rw [D.chunks_congr (h j)]
  have hm : D.maskMove y₁ = D.maskMove y₁' := by funext f q; simp only [maskMove, hw]
  have hc : D.coverMove y₁ = D.coverMove y₁' := by funext f q; simp only [coverMove, hw, hm]
  have ht : D.tapeMove y₁ = D.tapeMove y₁' := by funext p; simp only [tapeMove, hm]
  exact ⟨by funext j p; simp only [move₁, ht], by funext j p; simp only [move₂, covMove, hc]⟩

/-! ## Places -/

theorem N_pos : 1 ≤ D.N := specs_length_pos _ 8 _ _ _ (by norm_num)
theorem lastF_lt : D.lastF < D.N := by have := D.N_pos; unfold lastF; omega
theorem spec_open {f : ℕ} (hf : f + 1 < D.N) : D.spec f =
    ⟨false, 16, 1, lenIt D.pairs f, coinShares g.κ + f * D.blk, f * (16 * 30)⟩ := by
  unfold spec sp allSpecs
  rw [specs_getD _ 8 _ _ _ f (by unfold N sp allSpecs at hf; omega), if_pos (specs_open _ 8 _ _ _ f hf)]
  simp [blk]
theorem spec_last (hfits : D.fits) : D.spec D.lastF =
    ⟨true, max (lenIt D.pairs D.lastF) 1, 0, lenIt D.pairs D.lastF, D.iA + 32, D.lastF * (16 * 30)⟩ := by
  have hl := specs_last (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs (by norm_num) hfits
  unfold spec sp allSpecs
  rw [specs_getD _ 8 _ _ _ _ (by have := D.lastF_lt; unfold N sp allSpecs at this; exact this)]
  rw [if_neg (by unfold lastF N sp allSpecs; exact hl)]
  simp [iA, blk]
theorem sh_open {f : ℕ} (hf : f + 1 < D.N) : (D.spec f).sh = 30 := by
  rw [D.spec_open hf]; exact length_foldShown 16 1 (by norm_num) le_rfl
theorem sh_last (hfits : D.fits) : (D.spec D.lastF).sh = 2 * max (lenIt D.pairs D.lastF) 1 := by
  rw [D.spec_last hfits]; unfold Spec.sh; rw [length_foldShown _ 0 (le_max_right _ _) (by norm_num)]; simp
theorem spec_lt_or_last {f : ℕ} (hf : f < D.N) : f + 1 < D.N ∨ f = D.lastF := by unfold lastF; omega

/-- The masks of fold `f` lie at or after the blocks of the folds before it, and an open fold's block ends where the next
begins. -/
theorem i_ge (hfits : D.fits) {f : ℕ} (hf : f < D.N) : coinShares g.κ + f * D.blk ≤ (D.spec f).i := by
  rcases D.spec_lt_or_last hf with h | h
  · rw [D.spec_open h]
  · subst h; rw [D.spec_last hfits]; simp only [iA]; omega
theorem i_end {f : ℕ} (hf : f + 1 < D.N) :
    (D.spec f).i + 16 * (D.spec f).sh + coinShares g.κ = coinShares g.κ + (f + 1) * D.blk := by
  rw [D.sh_open hf, D.spec_open hf]; simp only [blk]; ring

/-- The places of the blocks: a fold's masks end before the masks of each later fold, and its coin's block too. -/
theorem block_before (hfits : D.fits) {f f' : ℕ} (hf : f < D.N) (hff : f' < f) :
    (D.spec f').i + 16 * (D.spec f').sh + coinShares g.κ ≤ (D.spec f).i := by
  have hopen : f' + 1 < D.N := by omega
  rw [D.i_end hopen]
  have := D.i_ge hfits hf
  have : (f' + 1) * D.blk ≤ f * D.blk := Nat.mul_le_mul_right _ (by omega)
  omega
theorem iA_eq : D.iA = coinShares g.κ + D.lastF * D.blk := rfl
theorem mask_before_iA (hfits : D.fits) {f : ℕ} (hf : f + 1 < D.N) :
    (D.spec f).i + 16 * (D.spec f).sh + coinShares g.κ ≤ D.iA := by
  rw [D.i_end hf, iA_eq]
  have : (f + 1) * D.blk ≤ D.lastF * D.blk := Nat.mul_le_mul_right _ (by unfold lastF; omega)
  omega
theorem iDeg_eq (hfits : D.fits) : D.iDeg = (D.spec D.lastF).i + 16 * (D.spec D.lastF).sh + coinShares g.κ := by
  unfold iDeg; rw [D.spec_last hfits]

/-- No mask at a place outside all folds' masks. -/
theorem tapeMove_off_masks (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {p : ℕ}
    (hp : ∀ f < D.N, p < (D.spec f).i ∨ (D.spec f).i + 16 * (D.spec f).sh ≤ p) :
    D.tapeMove y₁ p = (if h₁ : D.iA ≤ p ∧ p < D.iA + 16 then D.Δa ⟨p - D.iA, by omega⟩
      else if h₂ : D.iA + 16 ≤ p ∧ p < D.iA + 32 then D.Δb ⟨p - D.iA - 16, by omega⟩
      else if h₃ : D.iDeg ≤ p ∧ p < D.iDeg + 16 then D.Δdeg ⟨p - D.iDeg, by omega⟩ else 0) := by
  unfold tapeMove
  rw [if_neg (not_not.2 hfits), dif_neg]
  rintro ⟨f, hf, h1, h2⟩
  rcases hp f hf with h | h <;> omega

theorem tapeMove_mask (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {f q : ℕ} (hf : f < D.N) (hq : q < 16 * (D.spec f).sh) :
    D.tapeMove y₁ ((D.spec f).i + q) = D.maskMove y₁ f q := by
  have h : ∃ f' < D.N, (D.spec f').i ≤ (D.spec f).i + q ∧ (D.spec f).i + q < (D.spec f').i + 16 * (D.spec f').sh :=
    ⟨f, hf, by omega, by omega⟩
  have hfind : Nat.find h = f := by
    refine le_antisymm (Nat.find_min' h ⟨hf, by omega, by omega⟩) ?_
    by_contra hlt; push_neg at hlt
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    have := D.block_before hfits hf hlt
    omega
  unfold tapeMove
  rw [if_neg (not_not.2 hfits), dif_pos h]
  simp only [hfind, Nat.add_sub_cancel_left]

/-- The check's coins' sharings do not move: the first coin's, and each fold's after its masks. -/
theorem tapeMove_coin0 (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {p : ℕ} (hp : p < coinShares g.κ) : D.tapeMove y₁ p = 0 := by
  rw [D.tapeMove_off_masks hfits y₁ fun f hf => Or.inl (by have := D.i_ge hfits hf; nlinarith [Nat.zero_le (f * D.blk)])]
  have := D.iA_eq
  have : D.iA ≤ D.iDeg := by unfold iDeg; omega
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
theorem tapeMove_coin (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {f c : ℕ} (hf : f < D.N) (hc : c < coinShares g.κ) :
    D.tapeMove y₁ ((D.spec f).i + 16 * (D.spec f).sh + c) = 0 := by
  rw [D.tapeMove_off_masks hfits y₁ fun f' hf' => ?_]
  · rcases D.spec_lt_or_last hf with h | h
    · have := D.mask_before_iA hfits h
      have : D.iA ≤ D.iDeg := by unfold iDeg; omega
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
    · subst h
      have e := D.iDeg_eq hfits
      have : D.iA + 32 ≤ (D.spec D.lastF).i := by rw [D.spec_last hfits]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  · rcases lt_trichotomy f' f with h | rfl | h
    · right; have := D.block_before hfits hf h; omega
    · right; omega
    · left; have := D.block_before hfits hf' h; omega

theorem masks_before_iA (hfits : D.fits) {f : ℕ} (hf : f < D.N) :
    (D.spec f).i + 16 * (D.spec f).sh ≤ D.iA ∨ D.iA + 32 ≤ (D.spec f).i := by
  rcases D.spec_lt_or_last hf with h | h
  · left; have := D.mask_before_iA hfits h; omega
  · right; subst h; rw [D.spec_last hfits]
theorem masks_before_iDeg (hfits : D.fits) {f : ℕ} (hf : f < D.N) : (D.spec f).i + 16 * (D.spec f).sh ≤ D.iDeg := by
  rcases D.spec_lt_or_last hf with h | h
  · have := D.mask_before_iA hfits h; have : D.iA ≤ D.iDeg := by unfold iDeg; omega
    omega
  · subst h; rw [D.iDeg_eq hfits]; omega

theorem tapeMove_a (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (k : Fin 16) : D.tapeMove y₁ (D.iA + k) = D.Δa k := by
  rw [D.tapeMove_off_masks hfits y₁ fun f hf => by rcases D.masks_before_iA hfits hf with h | h <;> omega,
    dif_pos ⟨by omega, by omega⟩]
  congr 1; ext; simp
theorem tapeMove_b (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (k : Fin 16) :
    D.tapeMove y₁ (D.iA + 16 + k) = D.Δb k := by
  rw [D.tapeMove_off_masks hfits y₁ fun f hf => by rcases D.masks_before_iA hfits hf with h | h <;> omega,
    dif_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  congr 1; ext; simp; omega
theorem tapeMove_deg (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (k : Fin 16) : D.tapeMove y₁ (D.iDeg + k) = D.Δdeg k := by
  have : D.iA + 32 ≤ D.iDeg := by unfold iDeg; omega
  rw [D.tapeMove_off_masks hfits y₁ fun f hf => Or.inr (by have := D.masks_before_iDeg hfits hf; omega),
    dif_neg (by omega), dif_neg (by omega), dif_pos ⟨by omega, by omega⟩]
  congr 1; ext; simp
theorem tapeMove_beyond (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {p : ℕ} (hp : D.iDeg + 16 ≤ p) : D.tapeMove y₁ p = 0 := by
  have : D.iA + 32 ≤ D.iDeg := by unfold iDeg; omega
  rw [D.tapeMove_off_masks hfits y₁ fun f hf => Or.inr (by have := D.masks_before_iDeg hfits hf; omega),
    dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

/-- The covers. -/
theorem off_eq (hfits : D.fits) {f : ℕ} (hf : f < D.N) : (D.spec f).off = f * (16 * 30) := by
  rcases D.spec_lt_or_last hf with h | h
  · rw [D.spec_open h]
  · subst h; rw [D.spec_last hfits]
theorem cover_before (hfits : D.fits) {f f' : ℕ} (hf : f < D.N) (hff : f' < f) :
    (D.spec f').off + 16 * (D.spec f').sh ≤ (D.spec f).off := by
  rw [D.off_eq hfits hf, D.off_eq hfits (by omega), D.sh_open (by omega)]
  have : (f' + 1) * (16 * 30) ≤ f * (16 * 30) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem covMove_cover (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) {f q : ℕ} (hf : f < D.N)
    (hq : q < 16 * (D.spec f).sh) : D.covMove y₁ j ((D.spec f).off + q) = D.coverMove y₁ f q j := by
  have h : ∃ f' < D.N, (D.spec f').off ≤ (D.spec f).off + q ∧ (D.spec f).off + q < (D.spec f').off + 16 * (D.spec f').sh :=
    ⟨f, hf, by omega, by omega⟩
  have hfind : Nat.find h = f := by
    refine le_antisymm (Nat.find_min' h ⟨hf, by omega, by omega⟩) ?_
    by_contra hlt; push_neg at hlt
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
    have := D.cover_before hfits hf hlt
    omega
  unfold covMove
  rw [if_neg (not_not.2 hfits), dif_pos h]
  simp only [hfind, Nat.add_sub_cancel_left]
theorem covMove_beyond (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) {p : ℕ}
    (hp : (D.spec D.lastF).off + 16 * (D.spec D.lastF).sh ≤ p) : D.covMove y₁ j p = 0 := by
  unfold covMove
  rw [if_neg (not_not.2 hfits), dif_neg]
  rintro ⟨f, hf, h1, h2⟩
  rcases D.spec_lt_or_last hf with h | h
  · have := D.cover_before hfits D.lastF_lt (show f < D.lastF by unfold lastF; omega); omega
  · subst h; omega

/-- The check's counts are the ends of the tape's and the covers' moves. -/
theorem counts_eq (hfits : D.fits) : (checkCounts g.κ D.pairs).1 = D.iDeg + 16 ∧
    (checkCounts g.κ D.pairs).2 = (D.spec D.lastF).off + 16 * (D.spec D.lastF).sh := by
  have h1 := lastPos_counts g.κ D.pairs hfits
  have h2 := lastPos_eq (coinShares g.κ) 8 (coinShares g.κ) D.pairs (by norm_num) hfits
  have h3 := lastPos_specs (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs (by norm_num) hfits
  have h4 := schedule_length (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs
  have hL : (specs (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs).getD
      ((specs (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs).length - 1) default = D.spec D.lastF := rfl
  rw [hL] at h3
  have e := D.iDeg_eq hfits
  have hN : (specs (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs).length = D.N := rfl
  rw [hN] at h4
  have hoff := D.off_eq hfits D.lastF_lt
  have hi : (D.spec D.lastF).i = D.iA + 32 := by rw [D.spec_last hfits]
  refine ⟨by omega, ?_⟩
  rw [checkCounts, schedule_min]
  simp only
  rw [hoff]
  have hb : D.lastF * D.blk = D.lastF * (16 * 30) + D.lastF * coinShares g.κ := by unfold blk; ring
  have hNl : D.N = D.lastF + 1 := by have := D.N_pos; unfold lastF; omega
  rw [hNl] at h4
  unfold keptOf at h2
  unfold iA at hi
  nlinarith

/-! ## The map of tapes and covers -/

theorem tapeMove_chunk (y₁ : Fin g.M → ℕ → Fq) {k : ℕ} (hk : k < 32) :
    D.tapeMove y₁ (D.iA + k) = D.tapeMove 0 (D.iA + k) := by
  by_cases hfits : D.fits
  · by_cases hk16 : k < 16
    · rw [show D.iA + k = D.iA + ((⟨k, hk16⟩ : Fin 16) : ℕ) from rfl, D.tapeMove_a hfits, D.tapeMove_a hfits]
    · rw [show D.iA + k = D.iA + 16 + ((⟨k - 16, by omega⟩ : Fin 16) : ℕ) by simp; omega, D.tapeMove_b hfits,
        D.tapeMove_b hfits]
  · unfold tapeMove; rw [if_pos hfits, if_pos hfits]

theorem move₁_chunk (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) {k : ℕ} (hk : k < 32) :
    D.move₁ y₁ j (D.iA + k) = D.chunkConst j (D.iA + k) := by
  unfold chunkConst move₁
  rw [if_pos ⟨by omega, by omega⟩, D.tapeMove_chunk y₁ hk]

/-- The map of the honest helpers' check tapes and covers. -/
def Ψ : ((Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) ≃ ((Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) where
  toFun y := (y.1 + D.move₁ y.1, y.2 + D.move₂ y.1)
  invFun y := (y.1 - D.move₁ (y.1 - D.chunkConst), y.2 - D.move₂ (y.1 - D.chunkConst))
  left_inv y := by
    have h := D.move_congr (y₁ := y.1 + D.move₁ y.1 - D.chunkConst) (y₁' := y.1) fun j k hk => by
      simp only [Pi.add_apply, Pi.sub_apply, D.move₁_chunk y.1 j hk, add_sub_cancel_right]
    simp only [h.1, h.2, add_sub_cancel_right, Prod.mk.eta]
  right_inv y := by
    have h := D.move_congr (y₁ := y.1 - D.move₁ (y.1 - D.chunkConst)) (y₁' := y.1 - D.chunkConst) fun j k hk => by
      simp only [Pi.sub_apply, D.move₁_chunk _ j hk]
    simp only [h.1, h.2, sub_add_cancel, Prod.mk.eta]

theorem Ψ_apply (y : (Fin g.M → ℕ → Fq) × (Fin g.M → ℕ → Fq)) : D.Ψ y = (y.1 + D.move₁ y.1, y.2 + D.move₂ y.1) := rfl

/-! ## The moves are low, and the covers' moves have zero lanes -/

variable {D}
theorem lowE_getD {C' : Finset (Fin g.M)} (l : List (Ext Fq[X])) (h : ∀ x ∈ l, LowE g C' x) (i : ℕ) :
    LowE g C' (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact lowE_zero
  | some x => exact h x (List.mem_of_getElem? hi)

theorem lowE_ΔUV (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2) :
    ∀ f i, LowE g D.C' ((D.ΔUV f).1 i) ∧ LowE g D.C' ((D.ΔUV f).2 i)
  | 0, i => by
    refine ⟨lowE_getD _ (fun x hx => ?_) i, lowE_getD _ (fun x hx => ?_) i⟩
    · simp only [List.mem_flatten, List.mem_mapIdx] at hx
      obtain ⟨_, ⟨t, ht, rfl⟩, hx⟩ := hx
      simp only [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hs : (D.dLog[t]).1 ∈ D.d := by simp [dLog]
      exact lowE_scale _ ((hd _ hs).2 p hp).1
    · simp only [List.mem_flatten, List.mem_map] at hx
      obtain ⟨_, ⟨s, hs, rfl⟩, hx⟩ := hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      have hs' : s.1 ∈ D.d := by simp only [dLog, List.mem_map] at hs; obtain ⟨s', h', rfl⟩ := hs; exact h'
      exact lowE_of ((hd _ hs').2 p hp).2
  | f + 1, i => ⟨lowE_atF _ _ _ _ _ _ _ (fun i' => (lowE_ΔUV hd f i').1) lowE_zero,
      lowE_atF _ _ _ _ _ _ _ (fun i' => (lowE_ΔUV hd f i').2) lowE_zero⟩

theorem lowE_chunkMove (w : ℕ → Ext Fq[X]) (hw : ∀ i, LowE g D.C' (w i)) : LowE g D.C' (D.chunkMove w) :=
  ((lowE_sum _ _ fun c _ => (lowE_chunk _ _ w 0 c 0 hw lowE_zero).act _).act _).neg

variable (D)
theorem lowMove_tapeMove (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h)
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (hΔT : ∀ u, LowMove g D.C' (D.ΔT u)) (y₁ : Fin g.M → ℕ → Fq) (p : ℕ) : LowMove g D.C' (D.tapeMove y₁ p) := by
  unfold tapeMove
  by_cases hfits : D.fits
  · rw [if_neg (not_not.2 hfits)]
    split_ifs with h h₁ h₂ h₃
    · have := Deal.absorb g D.Ch D.C' hg hCh hC' (D.wv y₁ (Nat.find h) (p - (D.spec (Nat.find h)).i))
        fun j hj => by simp [wv, hj]
      exact ⟨this.1, this.2.1⟩
    · exact lowE_chunkMove _ (fun i => (lowE_ΔUV hd _ i).1) _
    · exact lowE_chunkMove _ (fun i => (lowE_ΔUV hd _ i).2) _
    · exact (lowE_sum _ _ fun u _ => lowE_scale _ (hΔT u)).neg _
    · exact lowMove_zero
  · rw [if_pos hfits]; exact lowMove_zero

theorem coverMove_covMove (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (y₁ : Fin g.M → ℕ → Fq) (p : ℕ) :
    CoverMove g D.Ch fun j => D.covMove y₁ j p := by
  unfold covMove
  by_cases hfits : D.fits
  · simp only [if_neg (not_not.2 hfits)]
    by_cases h : ∃ f < D.N, (D.spec f).off ≤ p ∧ p < (D.spec f).off + 16 * (D.spec f).sh
    · simp only [dif_pos h]
      have := Deal.absorb g D.Ch D.C' hg hCh hC' (D.wv y₁ (Nat.find h) (p - (D.spec (Nat.find h)).off))
        fun j hj => by simp [wv, hj]
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩
    · simp only [dif_neg h]; exact ⟨fun _ _ => rfl, map_zero _⟩
  · simp only [if_pos hfits]; exact ⟨fun _ _ => rfl, map_zero _⟩
end CD
end Hide
end GyreHelped.Engine
