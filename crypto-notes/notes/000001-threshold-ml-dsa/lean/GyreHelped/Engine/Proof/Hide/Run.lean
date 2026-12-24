import GyreHelped.Engine.Proof.Hide.Init
/-! # One helper's check of pairs along its view

Along an honest helper's view, the check of pairs before and after the moves is good at every node: each fold's round of shows
differs by the moves of its covers, each coin's sharings and the last opening's blocks are equal in both components. The
last opening needs three facts proved apart: the random chunks' moves keep `f(ρ)` and `g(ρ)`, the lanes' invariant keeps `H(ρ)`,
and the degree mask's move keeps the degree test. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide

theorem foldPos_get {K lo : ℕ} (hK : 1 ≤ K) (hlo : lo ≤ 1) (m : ℕ) (hm : m < (foldShown K lo).length) :
    foldPos K lo ((foldShown K lo)[m]) = m := by
  have e := shown_eq (nH := 2 * K + 1 - 2 * lo) (lo := lo) (K := K) (by omega) (by omega)
  simp only [foldShown] at hm ⊢
  simp only [e] at hm ⊢
  by_cases h : m < K - lo
  · rw [List.getElem_append_left (by simpa using h), List.getElem_range']
    unfold foldPos; rw [if_pos (by omega)]; omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_range']
    unfold foldPos; rw [if_neg (by simp; omega)]; simp; omega

/-- A fold's show with its mask is the show with a zero mask, less the mask. -/
theorem foldShows_value (τ' : ℕ → Fq × Fq) {K lo : ℕ} (hK : 1 ≤ K) (hlo : lo ≤ 1) (a b : Ext (Fq × Fq)) (i len : ℕ)
    (u v : ℕ → Ext (Fq × Fq)) {q : ℕ} (hq : q < 16 * (foldShown K lo).length) :
    ((foldShows τ' K lo a b i len u v).getD q ⟨[], 0⟩).value =
      ((foldShows (fun _ => (0 : Fq × Fq)) K lo a b 0 len u v).getD q ⟨[], 0⟩).value - τ' (i + q) := by
  have hq' : q / 16 < (foldShown K lo).length := by omega
  have hqe : q = 16 * (q / 16) + ((⟨q % 16, Nat.mod_lt _ (by norm_num)⟩ : Fin 16) : ℕ) := by simp; omega
  unfold foldShows
  rw [hqe, getD_flatMap_ofFn _ _ _ _ _ hq', getD_flatMap_ofFn _ _ _ _ _ hq', foldPos_get hK hlo _ hq']
  simp only [prodShow, Show.value, neg_zero, add_zero, zero_add, sub_eq_add_neg, add_assoc]

namespace CD
variable {g : Geometry} (D : CD g)

/-- The moves of a fold's kept values at node `c`. -/
def ΔHs (y₁ : Fin g.M → ℕ → Fq) (f c : ℕ) : Ext Fq[X] :=
  fun kk => D.maskMove y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk)
/-- The moves of the claims' right sides along helper `j`'s coins. -/
def ΔZj (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) : ℕ → Ext Fq[X]
  | 0 => D.ΔZ0 (coinAt (D.V j) 5)
  | f + 1 => interp (D.spec f).lo (2 * (D.spec f).K + 1 - 2 * (D.spec f).lo)
      (fun c => if c = (D.spec f).K then ΔZj y₁ j f - ∑ c' ∈ Ico 1 (D.spec f).K, D.ΔHs y₁ f c' else D.ΔHs y₁ f c)
      (coinAt (D.V j) (9 + 4 * f))

/-- Helper `j`'s public map, tapes and covers of pairs. -/
def pubP (_ : CD g) (j : Fin g.M) : (Fin g.κ → Fq) →ₗ[Fq] Fq × Fq := (At g.κ (helperPt j)).prod (At g.κ (helperPt j))
def τP (τj : ℕ → Fq) (j : Fin g.M) : ℕ → Fq × Fq := fun u => (τj u, τj u + (D.ΔT u).eval (helperPt j))
def τ'P (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) : ℕ → Fq × Fq := fun u => (y₁ j u, y₁ j u + D.move₁ y₁ j u)

theorem N_le : D.N ≤ 8 := by
  have : ∀ fuel i off len, (specs (coinShares g.κ) fuel i off len).length ≤ fuel := by
    intro fuel; induction fuel with
    | zero => intro i off len; simp [specs]
    | succ fuel ih => intro i off len; unfold specs; split_ifs <;> simp [ih]
  exact this 8 _ _ _

theorem spec_K (hfits : D.fits) {f : ℕ} (hf : f < D.N) : 1 ≤ (D.spec f).K ∧ (D.spec f).K ≤ 16 ∧ (D.spec f).lo ≤ 1 := by
  rcases D.spec_lt_or_last hf with h | h
  · rw [D.spec_open h]; norm_num
  · subst h
    have hl := specs_last (coinShares g.κ) 8 (coinShares g.κ) 0 D.pairs (by norm_num) hfits
    rw [D.spec_last hfits]
    exact ⟨le_max_right _ _, max_le (by unfold lastF N sp allSpecs; omega) (by norm_num), by norm_num⟩

theorem length_foldShows (τ' : ℕ → Fq × Fq) (K lo : ℕ) (a b : Ext (Fq × Fq)) (i len : ℕ) (u v : ℕ → Ext (Fq × Fq)) :
    (foldShows τ' K lo a b i len u v).length = 16 * (foldShown K lo).length := by
  unfold foldShows; exact length_flatMap_ofFn _ _

/-- The round of shows of fold `f` of helper `j` is good. -/
theorem show_good (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {j : Fin g.M} (hj : j ∉ D.Ch) {f : ℕ} (hf : f < D.N) :
    ∀ idx < (foldShows (D.τ'P y₁ j) (D.spec f).K (D.spec f).lo (D.chunks f j (y₁ j)).1 (D.chunks f j (y₁ j)).2
        (D.spec f).i (D.spec f).len (D.uvAt j f).1 (D.uvAt j f).2).length,
      ((foldShows (D.τ'P y₁ j) (D.spec f).K (D.spec f).lo (D.chunks f j (y₁ j)).1 (D.chunks f j (y₁ j)).2
        (D.spec f).i (D.spec f).len (D.uvAt j f).1 (D.uvAt j f).2).getD idx ⟨[], 0⟩).value.2 -
      ((foldShows (D.τ'P y₁ j) (D.spec f).K (D.spec f).lo (D.chunks f j (y₁ j)).1 (D.chunks f j (y₁ j)).2
        (D.spec f).i (D.spec f).len (D.uvAt j f).1 (D.uvAt j f).2).getD idx ⟨[], 0⟩).value.1 =
      D.covMove y₁ j ((D.spec f).off + idx) := by
  intro idx hidx
  obtain ⟨hK1, hK16, hlo⟩ := D.spec_K hfits hf
  rw [length_foldShows] at hidx
  rw [foldShows_value _ hK1 hlo _ _ _ _ _ _ hidx, D.covMove_cover hfits y₁ j hf hidx]
  simp only [coverMove, wv, if_neg hj, Pi.sub_apply, τ'P, move₁, D.tapeMove_mask hfits y₁ hf hidx, Prod.fst_sub,
    Prod.snd_sub]
  simp only [toHelpers, evalAt, LinearMap.pi_apply, Polynomial.leval_apply]
  ring

end CD

/-- The second component less the first, of sixteen pairs. -/
def dE (x : Ext (Fq × Fq)) : Ext Fq := sndE x - fstE x
@[simp] theorem dE_add (x y : Ext (Fq × Fq)) : dE (x + y) = dE x + dE y := by
  funext k; simp [dE, sndE, fstE]; ring
@[simp] theorem dE_sub (x y : Ext (Fq × Fq)) : dE (x - y) = dE x - dE y := by
  funext k; simp [dE, sndE, fstE]; ring
@[simp] theorem dE_zero : dE 0 = 0 := by funext k; simp [dE, sndE, fstE]
theorem dE_sum {ι : Type} (t : Finset ι) (x : ι → Ext (Fq × Fq)) : dE (∑ i ∈ t, x i) = ∑ i ∈ t, dE (x i) := by
  funext k; simp [dE, sndE, fstE, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, sum_sub_distrib]
theorem dE_act (r : Ext Fq) (x : Ext (Fq × Fq)) : dE (r.act x) = r.act (dE x) := by
  funext k; simp only [dE, sndE, fstE, Ext.act, Pi.sub_apply, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
    ← sum_sub_distrib, smul_sub]
theorem dE_interp (lo n : ℕ) (v : ℕ → Ext (Fq × Fq)) (r : Ext Fq) :
    dE (interp lo n v r) = interp lo n (fun c => dE (v c)) r := by
  simp [interp, dE_sum, dE_act]
theorem dE_chunk (K len : ℕ) (w : ℕ → Ext (Fq × Fq)) (mask : Ext (Fq × Fq)) (c p : ℕ) :
    dE (chunk K len w mask c p) = chunk K len (fun i => dE (w i)) (dE mask) c p := by
  unfold chunk; split_ifs <;> simp
theorem dE_atF (K lo len : ℕ) (w : ℕ → Ext (Fq × Fq)) (mask : Ext (Fq × Fq)) (r : Ext Fq) (p : ℕ) :
    dE (atF K lo len w mask r p) = atF K lo len (fun i => dE (w i)) (dE mask) r p := by
  simp only [atF, dE_interp, dE_chunk]

namespace CD
variable {g : Geometry} (D : CD g)

/-- A fold keeps the moves of the claim's right side. -/
theorem z_step (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) {f : ℕ} (hf : f < D.N) (z : Ext (Fq × Fq))
    (o : List (Fin g.κ → Fq)) (hz : dE z = evalE (helperPt j) (D.ΔZj y₁ j f)) :
    dE (interp (D.spec f).lo (2 * (D.spec f).K + 1 - 2 * (D.spec f).lo)
        (foldHv (D.pubP j) (D.τ'P y₁ j) (D.spec f).K (D.spec f).lo (D.spec f).i z o) (coinAt (D.V j) (9 + 4 * f))) =
      evalE (helperPt j) (D.ΔZj y₁ j (f + 1)) := by
  obtain ⟨hK1, hK16, hlo⟩ := D.spec_K hfits hf
  have hHs : ∀ c, (D.spec f).lo ≤ c → c < (D.spec f).lo + (2 * (D.spec f).K + 1 - 2 * (D.spec f).lo) → c ≠ (D.spec f).K →
      dE (foldHs (D.pubP j) (D.τ'P y₁ j) (D.spec f).K (D.spec f).lo (D.spec f).i o c) = evalE (helperPt j) (D.ΔHs y₁ f c) := by
    intro c h1 h2 h3
    have hpos := foldPos_lt hK1 hlo h1 h2 h3
    funext kk
    simp only [dE, sndE, fstE, foldHs, kept, Pi.sub_apply, Prod.snd_add, Prod.fst_add, τ'P, pubP, LinearMap.prod_apply,
      evalE, ΔHs, move₁]
    rw [show (D.spec f).i + 16 * foldPos (D.spec f).K (D.spec f).lo c + (kk : ℕ) =
      (D.spec f).i + (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) by ring,
      D.tapeMove_mask hfits y₁ hf (by unfold Spec.sh; omega)]
    simp [Function.prod]
  rw [dE_interp]
  simp only [ΔZj, evalE_interp]
  unfold interp
  refine sum_congr rfl fun c hc => ?_
  simp only [mem_Ico] at hc
  congr 1
  dsimp only
  unfold foldHv
  split_ifs with hcK
  · rw [dE_sub, hz, dE_sum, evalE_sub, evalE_sum]
    congr 1
    exact sum_congr rfl fun c' hc' => by simp only [mem_Ico] at hc'; exact hHs c' (by omega) (by omega) (by omega)
  · exact hHs c hc.1 hc.2 hcK

theorem coinAt_block {κ : ℕ} {V pre V'' : List (Input κ)} {e₀ e₁ e₂ : Input κ} {r : Ext Fq}
    (hV : V = pre ++ e₀ :: e₁ :: e₂ :: .coin r :: V'') : coinAt V (pre.length + 3) = r := by
  subst hV
  simp [coinAt, List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem chunks_open {f : ℕ} (h : f + 1 < D.N) (j : Fin g.M) (t : ℕ → Fq) : D.chunks f j t = (0, 0) := by
  unfold chunks; rw [D.spec_open h]; rfl

theorem coversUsed_block {κ : ℕ} (pre : List (Input κ)) (o : List (Fin κ → Fq)) (ps : List Fq[X]) (r : Ext Fq) :
    coversUsed (pre ++ [.shown o, .echoed, .listed ps, .coin r]) = coversUsed pre + o.length := by
  have e : pre ++ [Input.shown o, .echoed, .listed ps, .coin r] = (((pre ++ [.shown o]) ++ [.echoed]) ++ [.listed ps]) ++ [.coin r] :=
    by simp
  rw [e, coversUsed_append_other _ _ (by simp) (by simp), coversUsed_append_other _ _ (by simp) (by simp),
    coversUsed_append_other _ _ (by simp) (by simp), coversUsed_append_shown]

/-- The walk through the folds, from fold `f` on, given the last fold. -/
theorem walk_folds (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) {j : Fin g.M} (hj : j ∉ D.Ch) {α : Type}
    (last : ℕ → Ext (Fq × Fq) → Ext (Fq × Fq) → Ext (Fq × Fq) → Plan g.κ (Fq × Fq) α)
    (hlast : ∀ pre V' z, pre.length = 6 + 4 * D.lastF → D.V j = pre ++ V' → coversUsed pre = (D.spec D.lastF).off →
      dE z = evalE (helperPt j) (D.ΔZj y₁ j D.lastF) →
      Good (fun q => D.covMove y₁ j q) pre (foldsTo g (D.pubP j) (D.τ'P y₁ j) last (8 - D.lastF) D.lastF
        (coinShares g.κ + D.lastF * D.blk) (lenIt D.pairs D.lastF) (D.uvAt j D.lastF).1 (D.uvAt j D.lastF).2 z) V') :
    ∀ m f, f + m + 1 = D.N → ∀ pre V' z, pre.length = 6 + 4 * f → D.V j = pre ++ V' → coversUsed pre = (D.spec f).off →
      dE z = evalE (helperPt j) (D.ΔZj y₁ j f) →
      Good (fun q => D.covMove y₁ j q) pre (foldsTo g (D.pubP j) (D.τ'P y₁ j) last (8 - f) f
        (coinShares g.κ + f * D.blk) (lenIt D.pairs f) (D.uvAt j f).1 (D.uvAt j f).2 z) V' := by
  intro m
  induction m with
  | zero =>
    intro f hf pre V' z h1 h2 h3 h4
    have : f = D.lastF := by unfold lastF; omega
    subst this
    exact hlast pre V' z h1 h2 h3 h4
  | succ m ih =>
    intro f hf pre V' z h1 h2 h3 h4
    have hopen : f + 1 < D.N := by omega
    have hN8 := D.N_le
    have hlenf : 16 < lenIt D.pairs f := specs_open _ 8 _ _ _ f hopen
    have hsp := D.spec_open hopen
    have hK : (D.spec f).K = 16 := by rw [hsp]
    have hlo : (D.spec f).lo = 1 := by rw [hsp]
    have hi : (D.spec f).i = coinShares g.κ + f * D.blk := by rw [hsp]
    have hoff : (D.spec f).off = f * (16 * 30) := by rw [hsp]
    have hln : (D.spec f).len = lenIt D.pairs f := by rw [hsp]
    have hsh : (D.spec f).sh = 30 := D.sh_open hopen
    have h30 : (foldShown 16 1).length = 30 := length_foldShown 16 1 (by norm_num) le_rfl
    rw [show 8 - f = (7 - f) + 1 by omega]
    unfold foldsTo
    rw [if_pos hlenf]
    have hs := D.show_good hfits y₁ hj (show f < D.N by omega)
    rw [D.chunks_open hopen, hK, hlo, hi, hln, hoff] at hs
    refine good_fold g (D.pubP j) (D.τ'P y₁ j) f 16 1 0 0 _ _ _ _ z _ (fun idx hidx => ?_) (fun jj hjj => ?_)
      fun o ps r V'' hV hl hn => ?_
    · rw [h3, hoff]; exact hs idx hidx
    · have := D.tapeMove_coin hfits y₁ (show f < D.N by omega) hjj
      rw [hi, hsh] at this
      simp only [τ'P, move₁]
      rw [h30, this]
      simp
    · subst hV
      have hr : coinAt (D.V j) (9 + 4 * f) = r := by
        rw [show 9 + 4 * f = pre.length + 3 by omega]; exact coinAt_block h2
      have hz := D.z_step hfits y₁ j (show f < D.N by omega) z o h4
      rw [hK, hlo, hi, hr] at hz
      have hu : (D.uvAt j (f + 1)).1 = atF 16 1 (lenIt D.pairs f) (D.uvAt j f).1 0 r := by
        simp only [uvAt, hK, hlo, hln, hr]
      have hv : (D.uvAt j (f + 1)).2 = atF 16 1 (lenIt D.pairs f) (D.uvAt j f).2 0 r := by
        simp only [uvAt, hK, hlo, hln, hr]
      have key := ih (f + 1) (by omega) (pre ++ [.shown o, .echoed, .listed ps, .coin r]) V'' _ (by simp; omega)
        (by rw [h2]; simp) (by
          rw [coversUsed_block, h3, hl, length_foldShows, hoff, D.off_eq hfits hopen, h30]; ring) hz
      rw [show 8 - (f + 1) = 7 - f by omega, hu, hv,
        show lenIt D.pairs (f + 1) = (lenIt D.pairs f + 15) / 16 from rfl] at key
      rw [h30, show coinShares g.κ + f * D.blk + 16 * 30 + coinShares g.κ = coinShares g.κ + (f + 1) * D.blk by
        unfold blk; ring]
      exact key

end CD

theorem good_ite {κ : ℕ} {α : Type} {cd : ℕ → Fq} {pre V : List (Input κ)} {p : Prop} [Decidable p]
    {c d : Plan κ (Fq × Fq) α} (hc : Good cd pre c V) (hd : Good cd pre d V) : Good cd pre (if p then c else d) V := by
  split_ifs; exacts [hc, hd]

/-- The last opening is good if its four blocks have equal components. -/
theorem good_lastOpen (g : Geometry) (n : ℕ) (τ τ' : ℕ → Fq × Fq) (i : ℕ) (F G H : Ext (Fq × Fq)) {α : Type} (p : α)
    {cd : ℕ → Fq} {pre V : List (Input g.κ)}
    (h : ∀ δ V₃, V = .echoed :: .coin δ :: V₃ → dE F = 0 ∧ dE G = 0 ∧ dE H = 0 ∧
      dE (combine (Ext.read τ' i) τ n δ) = 0) :
    Good cd pre (lastOpen g n τ τ' i F G H (.pass p)) V := by
  unfold lastOpen
  refine good_echo fun V₁ hV₁ => good_coin fun δ V₂ hV₂ => good_list (fun x hx => ?_) fun ps V₃ _ _ =>
    good_ite (good_echo fun V₄ _ => good_pass _ _ _ _) (good_stop _ _ _)
  subst hV₁
  obtain ⟨hF, hG, hH, hC⟩ := h δ V₂ (by rw [hV₂])
  have e : ∀ X : Ext (Fq × Fq), dE X = 0 → ∀ c, (X c).1 = (X c).2 := fun X hX c => by
    have := congrFun hX c; simp only [dE, sndE, fstE, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this; exact this.symm
  simp only [List.mem_map, List.mem_append, List.mem_ofFn] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rcases hy with ((⟨c, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩
  · exact e F hF c
  · exact e G hG c
  · exact e H hH c
  · exact e _ hC c

namespace CD
variable {g : Geometry} (D : CD g)

/-- The degree test does not move at the common coin. -/
theorem deg_stays (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq) (τj : ℕ → Fq) (j : Fin g.M) :
    dE (combine (Ext.read (D.τ'P y₁ j) D.iDeg) (D.τP τj j) D.n D.δs) = 0 := by
  have hm : dE (Ext.read (D.τ'P y₁ j) D.iDeg) = evalE (helperPt j) D.Δdeg := by
    funext k
    simp only [dE, sndE, fstE, Ext.read, τ'P, move₁, Pi.sub_apply, D.tapeMove_deg hfits y₁ k, evalE]
    ring
  have ht : ∀ u, (D.τP τj j u).2 - (D.τP τj j u).1 = (D.ΔT u).eval (helperPt j) := fun u => by simp [τP]
  funext k
  simp only [combine, dE, sndE, fstE, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Prod.snd_add, Prod.fst_add,
    Prod.snd_sum, Prod.fst_sum, Pi.zero_apply]
  have hm' := congrFun hm k
  simp only [dE, sndE, fstE, Pi.sub_apply] at hm'
  simp only [Δdeg, evalE_neg, evalE_sum, evalE_scale, Pi.neg_apply, Finset.sum_apply] at hm'
  simp only [Ext.scale, Prod.smul_snd, Prod.smul_fst]
  rw [show ∀ a b c d : Fq, a + c - (b + d) = (a - b) + (c - d) by intros; ring, hm', ← sum_sub_distrib]
  simp only [← smul_sub, ht, Ext.scale]
  simp

theorem weight_ne_zero {lo n j : ℕ} (hn : lo + n ≤ q) (hj : j ∈ Ico lo (lo + n)) {r : Ext Fq}
    (hr : ∀ i ∈ Ico lo (lo + n), i ≠ j → r ≠ Ext.of (i : Fq)) : (nodeWeight lo n j r).ev ≠ 0 := by
  rw [ev_weight]
  refine Finset.prod_ne_zero_iff.2 fun i hi => mul_ne_zero (inv_ne_zero ?_) ?_
  · intro h
    simp only [mem_erase, mem_Ico] at hi hj
    exact hi.1 (cast_F16_inj (by omega) (by omega) (sub_eq_zero.1 h)).symm
  · intro h
    simp only [mem_erase] at hi
    apply hr i hi.2 hi.1
    apply Ext.ev_injective
    rw [Ext.ev_of_nat]
    exact sub_eq_zero.1 h

theorem ev_extInv (x : Ext Fq) : (extInv x).ev = x.ev⁻¹ := by
  unfold extInv; rw [← toF16_apply, Equiv.apply_symm_apply]

/-- The random chunk's move keeps the polynomial's value at the coin. -/
theorem chunk_stays (w : ℕ → Ext Fq[X])
    (hρ : ∀ i ∈ Ico 0 (0 + ((D.spec D.lastF).K + 1)), i ≠ 0 → D.ρs ≠ Ext.of (i : Fq)) (hK : (D.spec D.lastF).K ≤ 16)
    (x : Fq) : evalE x (atF (D.spec D.lastF).K 0 (D.spec D.lastF).len w (D.chunkMove w) D.ρs 0) = 0 := by
  have hw0 := weight_ne_zero (lo := 0) (n := (D.spec D.lastF).K + 1) (j := 0) (by unfold q; omega) (by simp) hρ
  unfold atF
  rw [evalE_interp]
  unfold interp
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [zero_add, Nat.sub_zero]
  have hch : ∀ c ∈ Ico 1 ((D.spec D.lastF).K + 1), evalE x (chunk (D.spec D.lastF).K (D.spec D.lastF).len w (D.chunkMove w) c 0) =
      evalE x (chunk (D.spec D.lastF).K (D.spec D.lastF).len w 0 c 0) := fun c hc => by
    simp only [mem_Ico] at hc; simp only [chunk, if_neg (show c ≠ 0 by omega)]
  rw [sum_congr rfl fun c hc => by rw [hch c hc]]
  apply Ext.ev_injective
  rw [Ext.ev_add, Ext.ev_act, Ext.ev_sum, Ext.ev_zero, show chunk (D.spec D.lastF).K (D.spec D.lastF).len w
    (D.chunkMove w) 0 0 = D.chunkMove w by simp [chunk]]
  unfold chunkMove
  rw [evalE_neg, evalE_act, evalE_sum, Ext.ev_neg, Ext.ev_act, ev_extInv, Ext.ev_sum]
  simp only [evalE_act, Ext.ev_act]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul, neg_add_cancel]

theorem getD_of_prefix {κ : ℕ} {l₁ l₂ : List (Input κ)} (h : l₁ <+: l₂) {p : ℕ} (hp : p < l₁.length) (d : Input κ) :
    l₂.getD p d = l₁.getD p d := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hp]

theorem coinAt_of_prefix {κ : ℕ} {l₁ l₂ : List (Input κ)} (h : l₁ <+: l₂) {p : ℕ} (hp : p < l₁.length) :
    coinAt l₂ p = coinAt l₁ p := by
  unfold coinAt; rw [getD_of_prefix h hp]

/-- An honest helper that passes the echo after its last fold's coin shares its coins with the reference helper, and all
honest helpers share them with it before that echo. -/
theorem coins_common (hEcho : EchoBound D.Ch D.V) (hCoin : CoinBound D.Ch D.V) {j : Fin g.M} (hj : j ∉ D.Ch)
    {W rest : List (Input g.κ)} {δ : Ext Fq} (hW : W.length = D.L) (hV : D.V j = W ++ .echoed :: .coin δ :: rest) :
    (∀ p < D.L, coinAt (D.V j) p = coinAt D.refV p) ∧ δ = D.δs ∧
      (∀ a ∉ D.Ch, ∀ p < D.L, coinAt (D.V a) p = coinAt (D.V j) p) := by
  have hgetL : (D.V j).getD D.L .dealt = .echoed := by rw [hV, List.getD_append_right _ _ _ _ (by omega)]; simp [hW]
  have hgetL1 : (D.V j).getD (D.L + 1) .dealt = .coin δ := by
    rw [hV, List.getD_append_right _ _ _ _ (by omega)]; simp [hW]
  have hex : ∃ j', D.IsRef j' := ⟨j, hj, hgetL, δ, hgetL1⟩
  obtain ⟨hr1, hr2, r, hr3⟩ := hex.choose_spec
  have hrefV : D.refV = D.V hex.choose := by unfold refV; rw [dif_pos hex]
  set j' := hex.choose
  -- the reference view up to its echo
  have hlenr : D.L + 1 < (D.V j').length := by
    by_contra h; push_neg at h; rw [List.getD_eq_default _ _ (by omega)] at hr3; cases hr3
  set W' := (D.V j').take D.L
  have hW'len : W'.length = D.L := by simp [W']; omega
  have hVr : D.V j' = W' ++ .echoed :: .coin r :: (D.V j').drop (D.L + 2) := by
    conv_lhs => rw [← List.take_append_drop D.L (D.V j')]
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    rw [List.getD_eq_getElem _ _ (by omega)] at hr2 hr3
    rw [hr2, hr3]
  have hW'W : W' = W := by
    have h1 : W' <+: D.V j := hEcho j' hr1 j hj W' (by rw [hVr]; exact ⟨.coin r :: (D.V j').drop (D.L + 2), by simp⟩)
    have h2 : W <+: D.V j := ⟨_, hV.symm⟩
    exact List.prefix_of_prefix_length_le h1 h2 (by omega) |>.eq_of_length (by omega)
  rw [hW'W] at hVr
  refine ⟨fun p hp => ?_, ?_, fun a ha p hp => ?_⟩
  · rw [hrefV, coinAt_of_prefix (l₁ := W) ⟨_, hV.symm⟩ (by omega), coinAt_of_prefix (l₁ := W) ⟨_, hVr.symm⟩ (by omega)]
  · have := hCoin j hj j' hr1 (W ++ [.echoed]) δ r (by rw [hV]; exact ⟨rest, by simp⟩)
      (by rw [hVr]; exact ⟨(D.V j').drop (D.L + 2), by simp⟩)
    rw [this]
    unfold δs
    rw [hrefV, hVr]
    simp [coinAt, hW, List.getD_append_right]
  · have h1 : W <+: D.V a := hEcho j hj a ha W (by rw [hV]; exact ⟨.coin δ :: rest, by simp⟩)
    rw [coinAt_of_prefix h1 (by omega), coinAt_of_prefix (l₁ := W) ⟨_, hV.symm⟩ (by omega)]

/-- Along the common coins, the folds' vectors of an honest helper move by the polynomials `ΔUV` read at its point. -/
theorem uv_move {a : Fin g.M} (hlen : (D.log a).map (·.1.pairs.length) = D.d.map (·.pairs.length)) :
    ∀ f, coinAt (D.V a) 5 = D.γs → (∀ f' < f, coinAt (D.V a) (9 + 4 * f') = D.rs f') →
      ∀ i, dE ((D.uvAt a f).1 i) = evalE (helperPt a) ((D.ΔUV f).1 i) ∧
        dE ((D.uvAt a f).2 i) = evalE (helperPt a) ((D.ΔUV f).2 i)
  | 0, hγ, _, i => by
    have := D.uv0_move hlen (coinAt (D.V a) 5) i
    simp only [uvAt, ΔUV, hγ] at this ⊢
    exact this
  | f + 1, hγ, hr, i => by
    have ih := uv_move hlen f hγ fun f' hf' => hr f' (by omega)
    have hrf := hr f (by omega)
    simp only [uvAt, ΔUV, hrf]
    constructor
    · rw [dE_atF, evalE_atF, dE_zero, evalE_zero]; congr 1; funext i'; exact (ih i').1
    · rw [dE_atF, evalE_atF, dE_zero, evalE_zero]; congr 1; funext i'; exact (ih i').2
end CD
end Hide
end GyreHelped.Engine
