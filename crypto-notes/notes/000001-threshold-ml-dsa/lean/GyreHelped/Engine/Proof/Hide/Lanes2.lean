import GyreHelped.Engine.Proof.Hide.Run
/-! # The lanes of the claims' moves, across all helpers

Read all helpers' values of a fold as one vector over the helpers, each component of the pairs apart. The folds act on each
helper alone, so the lanes' invariant of `LanesInv` passes from fold to fold, with the masks' moves at the lanes of the
changes of the kept values (`Deal.absorb`). At the last fold the random chunks' moves keep `f(ρ)` and `g(ρ)` at every helper, so
the claims' difference is zero and the last right side's move has zero lanes; being low, it is zero. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

namespace Hide

/-- One component of sixteen pairs: the first (`false`) or the second (`true`). -/
def comp (ι : Bool) (x : Ext (Fq × Fq)) : Ext Fq := if ι then sndE x else fstE x
@[simp] theorem comp_add (ι : Bool) (x y : Ext (Fq × Fq)) : comp ι (x + y) = comp ι x + comp ι y := by
  funext k; cases ι <;> simp [comp, sndE, fstE]
@[simp] theorem comp_zero (ι : Bool) : comp ι 0 = 0 := by funext k; cases ι <;> simp [comp, sndE, fstE]
theorem comp_sum (ι : Bool) {α : Type} (t : Finset α) (x : α → Ext (Fq × Fq)) :
    comp ι (∑ i ∈ t, x i) = ∑ i ∈ t, comp ι (x i) := by
  funext k; cases ι <;> simp [comp, sndE, fstE, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum]
theorem comp_act (ι : Bool) (r : Ext Fq) (x : Ext (Fq × Fq)) : comp ι (r.act x) = r.act (comp ι x) := by
  funext k; cases ι <;> simp only [comp, sndE, fstE, Ext.act, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst,
    Bool.false_eq_true, if_false, if_true]
theorem comp_interp (ι : Bool) (lo n : ℕ) (v : ℕ → Ext (Fq × Fq)) (r : Ext Fq) :
    comp ι (interp lo n v r) = interp lo n (fun c => comp ι (v c)) r := by
  simp [interp, comp_sum, comp_act]
theorem comp_chunk (ι : Bool) (K len : ℕ) (w : ℕ → Ext (Fq × Fq)) (mask : Ext (Fq × Fq)) (c p : ℕ) :
    comp ι (chunk K len w mask c p) = chunk K len (fun i => comp ι (w i)) (comp ι mask) c p := by
  unfold chunk; split_ifs <;> simp
theorem comp_atF (ι : Bool) (K lo len : ℕ) (w : ℕ → Ext (Fq × Fq)) (mask : Ext (Fq × Fq)) (r : Ext Fq) (p : ℕ) :
    comp ι (atF K lo len w mask r p) = atF K lo len (fun i => comp ι (w i)) (comp ι mask) r p := by
  simp only [atF, comp_interp, comp_chunk]
theorem dE_eq_comp (x : Ext (Fq × Fq)) : dE x = comp true x - comp false x := rfl

variable {M : ℕ}
theorem chunk_lane (K len : ℕ) (U : ℕ → Ext (Fin M → Fq)) (A : Ext (Fin M → Fq)) (c p : ℕ) (a : Fin M) :
    (chunk K len U A c p).lane a = chunk K len (fun i => (U i).lane a) (A.lane a) c p := by
  unfold chunk; split_ifs <;> rfl
theorem atF_lane (K lo len : ℕ) (U : ℕ → Ext (Fin M → Fq)) (A : Ext (Fin M → Fq)) (r : Ext Fq) (p : ℕ) (a : Fin M) :
    (atF K lo len U A r p).lane a = atF K lo len (fun i => (U i).lane a) (A.lane a) r p := by
  simp only [atF, lane_interp, chunk_lane]
theorem atF_zero (K lo len : ℕ) (r : Ext Fq) (p : ℕ) : atF K lo len (fun _ => (0 : Ext Fq)) 0 r p = 0 := by
  simp only [atF, interp]
  refine sum_eq_zero fun c _ => ?_
  unfold chunk; split_ifs <;> funext k <;> simp [Ext.act]

namespace CD
variable {g : Geometry} (D : CD g)

/-- All helpers' values of sixteen pairs, by one component, zero at the corrupt ones. -/
def allC (ι : Bool) (t : Fin g.M → Ext (Fq × Fq)) : Ext (Fin g.M → Fq) :=
  fun k a => if a ∈ D.Ch then 0 else if ι then (t a k).2 else (t a k).1

theorem allU_lane (ι : Bool) (w : Fin g.M → ℕ → Ext (Fq × Fq)) (i : ℕ) (a : Fin g.M) :
    (D.allU ι w i).lane a = if a ∈ D.Ch then 0 else comp ι (w a i) := by
  funext k; simp only [Ext.lane_apply, allU, comp]; split_ifs <;> rfl
theorem allC_lane (ι : Bool) (t : Fin g.M → Ext (Fq × Fq)) (a : Fin g.M) :
    (D.allC ι t).lane a = if a ∈ D.Ch then 0 else comp ι (t a) := by
  funext k; simp only [Ext.lane_apply, allC, comp]; split_ifs <;> rfl

/-- The fold acts on each helper alone. -/
theorem allU_atF (ι : Bool) (K lo len : ℕ) (w : Fin g.M → ℕ → Ext (Fq × Fq)) (t : Fin g.M → Ext (Fq × Fq)) (r : Ext Fq) :
    D.allU ι (fun a => atF K lo len (w a) (t a) r) = fun p => atF K lo len (D.allU ι w) (D.allC ι t) r p := by
  funext p
  ext1 k; funext a
  show (D.allU ι (fun a => atF K lo len (w a) (t a) r) p).lane a k = (atF K lo len (D.allU ι w) (D.allC ι t) r p).lane a k
  rw [allU_lane, atF_lane]
  simp only [allU_lane, allC_lane]
  split_ifs with ha
  · rw [atF_zero]
  · rw [comp_atF]

theorem lanes_lift (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (G : Fin g.M → Fq) (hG : ∀ a ∈ D.Ch, G a = 0)
    (s : Fin g.κ) : (Deal.lift D.C' (throughLanes g.κ univ G)).eval (lanePt s) = ∑ a, helperWeight univ a (lanePt s) * G a := by
  have h := (Deal.absorb g D.Ch D.C' hg hCh hC' G hG).2.2.1
  have := congrFun h s
  simp only [toLanes, evalAt, LinearMap.pi_apply, Polynomial.leval_apply] at this
  rw [this]
  simp [throughLanes, smul_eq_mul]

theorem chunkPoly_zero_lane {K lo len : ℕ} {U : ℕ → Ext (Fin g.M → Fq)} {A : Ext (Fin g.M → Fq)} {a : Fin g.M}
    (hU : ∀ i, (U i).lane a = 0) (hA : A.lane a = 0) (p : ℕ) : chunkPoly K lo len U A a p = 0 := by
  unfold chunkPoly
  have : (fun c => ((chunk K len U A c p).lane a).ev) = fun _ => 0 := by
    funext c; rw [chunk_lane]; unfold chunk; split_ifs <;> simp [hU, hA]
  rw [this]
  simp [Lagrange.interpolate_apply]

/-- The moves of a fold's kept values have the lanes of the changes of the products. -/
theorem hHs_holds (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq)
    {f : ℕ} (hf : f < D.N) {c : ℕ} (h1 : (D.spec f).lo ≤ c)
    (h2 : c < (D.spec f).lo + (2 * (D.spec f).K + 1 - 2 * (D.spec f).lo)) (h3 : c ≠ (D.spec f).K) (s : Fin g.κ) :
    polyLane g.κ (D.ΔHs y₁ f c) s = ∑ a, laneW g.κ s a *
      ((∑ p ∈ range (foldM (D.spec f).K (D.spec f).lo (D.spec f).len),
          chunkPoly (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU true fun a => (D.uvAt a f).1)
            (D.allC true fun a => (D.chunks f a (y₁ a)).1) a p *
          chunkPoly (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU true fun a => (D.uvAt a f).2)
            (D.allC true fun a => (D.chunks f a (y₁ a)).2) a p).eval (c : F16) -
       (∑ p ∈ range (foldM (D.spec f).K (D.spec f).lo (D.spec f).len),
          chunkPoly (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU false fun a => (D.uvAt a f).1)
            (D.allC false fun a => (D.chunks f a (y₁ a)).1) a p *
          chunkPoly (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU false fun a => (D.uvAt a f).2)
            (D.allC false fun a => (D.chunks f a (y₁ a)).2) a p).eval (c : F16)) := by
  obtain ⟨hK1, hK16, hlo⟩ := D.spec_K hfits hf
  have hpos := foldPos_lt hK1 hlo h1 h2 h3
  -- the lanes of the masks' moves
  have e1 : polyLane g.κ (D.ΔHs y₁ f c) s = Ext.ev fun kk : Fin 16 =>
      ∑ a, helperWeight univ a (lanePt s) * D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a := by
    unfold polyLane ΔHs maskMove
    congr 1; funext kk
    exact D.lanes_lift hg hCh hC' _ (fun a ha => by simp only [wv, if_pos ha]) s
  have e2 : (Ext.ev fun kk : Fin 16 => ∑ a, helperWeight univ a (lanePt s) *
      D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a) =
      ∑ a, laneW g.κ s a * Ext.ev fun kk : Fin 16 => D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a := by
    rw [show (fun kk : Fin 16 => ∑ a, helperWeight univ a (lanePt s) *
      D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a) = ∑ a, helperWeight univ a (lanePt s) •
      (fun kk : Fin 16 => D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a) by
        funext kk; simp [Finset.sum_apply, smul_eq_mul], Ext.ev_sum]
    exact sum_congr rfl fun a _ => by rw [Ext.ev_smul]; rfl
  rw [e1, e2]
  refine sum_congr rfl fun a _ => congrArg (laneW g.κ s a * ·) ?_
  by_cases ha : a ∈ D.Ch
  · have hz : (Ext.ev fun kk : Fin 16 => D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a) = 0 := by
      rw [show (fun kk : Fin 16 => D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a) = 0 from
        funext fun kk => by simp only [wv, if_pos ha]; rfl, Ext.ev_zero]
    rw [hz]
    have z1 : ∀ ι (w : Fin g.M → ℕ → Ext (Fq × Fq)) i, (D.allU ι w i).lane a = 0 := fun ι w i => by
      rw [allU_lane, if_pos ha]
    have z2 : ∀ ι (t : Fin g.M → Ext (Fq × Fq)), (D.allC ι t).lane a = 0 := fun ι t => by rw [allC_lane, if_pos ha]
    simp only [chunkPoly_zero_lane (z1 _ _) (z2 _ _), mul_zero, sum_const_zero, eval_zero, sub_zero]
  · have hsh := (shown_get (nH := 2 * (D.spec f).K + 1 - 2 * (D.spec f).lo) (by omega) (by omega) h1 h2 h3)
    obtain ⟨hidx, hget⟩ := hsh
    have hlane : ∀ (ι : Bool) (w : Fin g.M → ℕ → Ext (Fq × Fq)) (t : Fin g.M → Ext (Fq × Fq)) (p : ℕ),
        (comp ι (atF (D.spec f).K (D.spec f).lo (D.spec f).len (w a) (t a) (.of ((c : ℕ) : Fq)) p)).ev =
          (chunkPoly (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU ι w) (D.allC ι t) a p).eval (c : F16) := by
      intro ι w t p
      have e := ev_chunk_at (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU ι w) (D.allC ι t) (.of ((c : ℕ) : Fq)) p a
      rw [Ext.ev_of_nat] at e
      rw [← e]
      congr 1
      show _ = (atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU ι w) (D.allC ι t) (.of ((c : ℕ) : Fq)) p).lane a
      rw [atF_lane, comp_atF]
      congr 1
      · funext i; rw [allU_lane, if_neg ha]
      · rw [allC_lane, if_neg ha]
    have hw : ∀ kk : Fin 16, D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a =
        (((List.range (foldM (D.spec f).K (D.spec f).lo (D.spec f).len)).map fun p =>
          (sndE (atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.uvAt a f).1 (D.chunks f a (y₁ a)).1 (.of ((c : ℕ) : Fq)) p)).mul
          (sndE (atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.uvAt a f).2 (D.chunks f a (y₁ a)).2 (.of ((c : ℕ) : Fq)) p))).sum -
        ((List.range (foldM (D.spec f).K (D.spec f).lo (D.spec f).len)).map fun p =>
          (fstE (atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.uvAt a f).1 (D.chunks f a (y₁ a)).1 (.of ((c : ℕ) : Fq)) p)).mul
          (fstE (atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.uvAt a f).2 (D.chunks f a (y₁ a)).2 (.of ((c : ℕ) : Fq)) p))).sum) kk := by
      intro kk
      simp only [wv, if_neg ha]
      unfold foldShows
      have hget' : (foldShown (D.spec f).K (D.spec f).lo)[foldPos (D.spec f).K (D.spec f).lo c]'hpos = c := hget
      rw [getD_flatMap_ofFn _ _ kk _ _ hpos, hget', prodShow_value_pair]
      simp only [List.map_map, Function.comp_def, Pi.sub_apply, Prod.fst_zero, Prod.snd_zero, sub_zero]
      try rfl
    rw [show (fun kk : Fin 16 => D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk) a) = _ from funext hw,
      Ext.ev_sub, ev_list_sum, ev_list_sum, List.map_map, List.map_map, list_sum_range, list_sum_range, eval_finset_sum,
      eval_finset_sum]
    congr 1 <;> refine sum_congr rfl fun p _ => ?_ <;> simp only [Function.comp_apply, Ext.ev_mul, eval_mul]
    · rw [show sndE = comp true from rfl, hlane true (fun a => (D.uvAt a f).1) (fun a => (D.chunks f a (y₁ a)).1) p,
        hlane true (fun a => (D.uvAt a f).2) (fun a => (D.chunks f a (y₁ a)).2) p]
    · rw [show fstE = comp false from rfl, hlane false (fun a => (D.uvAt a f).1) (fun a => (D.chunks f a (y₁ a)).1) p,
        hlane false (fun a => (D.uvAt a f).2) (fun a => (D.chunks f a (y₁ a)).2) p]

/-- A fold keeps the lanes' invariant along helper `j`'s coins. -/
theorem lanes_step (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (hfits : D.fits) (y₁ : Fin g.M → ℕ → Fq)
    (j : Fin g.M) {f : ℕ} (hf : f < D.N)
    (hinv : LanesInv g.κ (D.spec f).len (D.allU false fun a => (D.uvAt a f).1) (D.allU false fun a => (D.uvAt a f).2)
      (D.allU true fun a => (D.uvAt a f).1) (D.allU true fun a => (D.uvAt a f).2) (D.ΔZj y₁ j f)) :
    LanesInv g.κ (foldM (D.spec f).K (D.spec f).lo (D.spec f).len)
      (fun p => atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU false fun a => (D.uvAt a f).1)
        (D.allC false fun a => (D.chunks f a (y₁ a)).1) (coinAt (D.V j) (9 + 4 * f)) p)
      (fun p => atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU false fun a => (D.uvAt a f).2)
        (D.allC false fun a => (D.chunks f a (y₁ a)).2) (coinAt (D.V j) (9 + 4 * f)) p)
      (fun p => atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU true fun a => (D.uvAt a f).1)
        (D.allC true fun a => (D.chunks f a (y₁ a)).1) (coinAt (D.V j) (9 + 4 * f)) p)
      (fun p => atF (D.spec f).K (D.spec f).lo (D.spec f).len (D.allU true fun a => (D.uvAt a f).2)
        (D.allC true fun a => (D.chunks f a (y₁ a)).2) (coinAt (D.V j) (9 + 4 * f)) p)
      (D.ΔZj y₁ j (f + 1)) := by
  obtain ⟨hK1, hK16, hlo⟩ := D.spec_K hfits hf
  have hlen : (D.spec f).len ≤ foldM (D.spec f).K (D.spec f).lo (D.spec f).len * (D.spec f).K := by
    rcases D.spec_lt_or_last hf with h | h
    · rw [D.spec_open h]; unfold foldM; simp only [one_ne_zero, if_false]; omega
    · subst h; rw [D.spec_last hfits]; unfold foldM; simp
  exact lanesInv_step (D.spec f).K (D.spec f).lo (D.spec f).len _ hK1 hK16 hlo hlen _ _ _ _ _ _ _ _ _ (D.ΔHs y₁ f) _
    (fun c h1 h2 h3 s => D.hHs_holds hg hCh hC' hfits y₁ hf h1 h2 h3 s) hinv

theorem allU_congr (ι : Bool) {w w' : Fin g.M → ℕ → Ext (Fq × Fq)} (h : ∀ a ∉ D.Ch, w a = w' a) : D.allU ι w = D.allU ι w' := by
  funext i k a; unfold allU
  by_cases ha : a ∈ D.Ch
  · simp [ha]
  · simp [ha, h a ha]

theorem allU_succ (ι : Bool) (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) {f : ℕ} (hf : f + 1 < D.N)
    (hall : ∀ a ∉ D.Ch, ∀ p < D.L, coinAt (D.V a) p = coinAt (D.V j) p) :
    D.allU ι (fun a => (D.uvAt a (f + 1)).1) = (fun p => atF (D.spec f).K (D.spec f).lo (D.spec f).len
      (D.allU ι fun a => (D.uvAt a f).1) (D.allC ι fun a => (D.chunks f a (y₁ a)).1) (coinAt (D.V j) (9 + 4 * f)) p) ∧
    D.allU ι (fun a => (D.uvAt a (f + 1)).2) = (fun p => atF (D.spec f).K (D.spec f).lo (D.spec f).len
      (D.allU ι fun a => (D.uvAt a f).2) (D.allC ι fun a => (D.chunks f a (y₁ a)).2) (coinAt (D.V j) (9 + 4 * f)) p) := by
  rw [← allU_atF, ← allU_atF]
  have hL : 9 + 4 * f < D.L := by unfold L; omega
  constructor <;> refine D.allU_congr ι fun a ha => ?_ <;> simp only [uvAt, D.chunks_open hf, hall a ha _ hL]

theorem spec_len (hfits : D.fits) {f : ℕ} (hf : f < D.N) : (D.spec f).len = lenIt D.pairs f := by
  rcases D.spec_lt_or_last hf with h | h
  · rw [D.spec_open h]
  · subst h; rw [D.spec_last hfits]

/-- The lanes' invariant at every fold, along the coins of a helper that all honest helpers share. -/
theorem lanes_all (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (hfits : D.fits)
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (hlen : ∀ j ∉ D.Ch, (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length))
    (hlanes : ∀ t < D.d.length, throughLanes g.κ univ (fun j => if j ∈ D.Ch then 0 else
      (moveShow (helperPt j) ((D.log j).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
        ((D.log j).getD t (⟨[], 0⟩, 0)).1.value) = 0)
    (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) (hall : ∀ a ∉ D.Ch, ∀ p < D.L, coinAt (D.V a) p = coinAt (D.V j) p) :
    ∀ f < D.N, LanesInv g.κ (D.spec f).len (D.allU false fun a => (D.uvAt a f).1) (D.allU false fun a => (D.uvAt a f).2)
      (D.allU true fun a => (D.uvAt a f).1) (D.allU true fun a => (D.uvAt a f).2) (D.ΔZj y₁ j f) := by
  intro f
  induction f with
  | zero =>
    intro hf
    have h := D.lanesInv_init hg hCh hd hlen hlanes (coinAt (D.V j) 5)
    have hL : 5 < D.L := by unfold L; omega
    have e : ∀ ι, D.allU ι (fun a => (D.uvAt a 0).1) = D.allU ι (fun a => (D.uv0 a (coinAt (D.V j) 5)).1) ∧
        D.allU ι (fun a => (D.uvAt a 0).2) = D.allU ι (fun a => (D.uv0 a (coinAt (D.V j) 5)).2) := fun ι =>
      ⟨D.allU_congr ι fun a ha => by simp only [uvAt, hall a ha 5 hL],
        D.allU_congr ι fun a ha => by simp only [uvAt, hall a ha 5 hL]⟩
    rw [D.spec_len hfits hf, (e false).1, (e false).2, (e true).1, (e true).2]
    exact h
  | succ f ih =>
    intro hf
    have := D.lanes_step hg hCh hC' hfits y₁ j (show f < D.N by omega) (ih (by omega))
    rw [← (D.allU_succ false y₁ j hf hall).1, ← (D.allU_succ false y₁ j hf hall).2, ← (D.allU_succ true y₁ j hf hall).1,
      ← (D.allU_succ true y₁ j hf hall).2] at this
    rwa [show foldM (D.spec f).K (D.spec f).lo (D.spec f).len = (D.spec (f + 1)).len by
      rw [D.spec_open hf, D.spec_len hfits hf]; unfold foldM; simp only [one_ne_zero, if_false]; rfl] at this

theorem lowE_ΔZj (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h)
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (y₁ : Fin g.M → ℕ → Fq) (j : Fin g.M) : ∀ f, LowE g D.C' (D.ΔZj y₁ j f)
  | 0 => by
    refine (lowE_sum _ _ fun t ht => lowE_scale _ ?_).neg
    rw [List.getD_eq_getElem?_getD]
    cases h : D.d[t]? with
    | none => exact lowMove_zero
    | some s => exact (hd s (List.mem_of_getElem? h)).1
  | f + 1 => by
    have hHs : ∀ c, LowE g D.C' (D.ΔHs y₁ f c) := fun c kk => by
      have := Deal.absorb g D.Ch D.C' hg hCh hC'
        (D.wv y₁ f (16 * foldPos (D.spec f).K (D.spec f).lo c + kk)) fun a ha => by simp only [wv, if_pos ha]
      exact ⟨this.1, this.2.1⟩
    refine lowE_interp _ _ _ _ fun c => ?_
    split_ifs
    · exact (lowE_ΔZj hg hCh hC' hd y₁ j f).sub (lowE_sum _ _ fun c' _ => hHs c')
    · exact hHs c

theorem dE_chunks_last (hfits : D.fits) (a : Fin g.M) (t : ℕ → Fq) :
    dE (D.chunks D.lastF a t).1 = evalE (helperPt a) D.Δa ∧ dE (D.chunks D.lastF a t).2 = evalE (helperPt a) D.Δb := by
  unfold chunks; rw [D.spec_last hfits]
  constructor <;> funext k <;> simp [dE, sndE, fstE, evalE]

/-- The last fold's right side does not move, when the honest helpers share the common coins. -/
theorem ΔZ_last_zero (hg : g.Ok) (hCh : D.Ch ⊆ D.C') (hC' : #D.C' = g.h) (hfits : D.fits)
    (hd : ∀ s ∈ D.d, LowMove g D.C' s.lin ∧ ∀ p ∈ s.pairs, LowMove g D.C' p.1 ∧ LowMove g D.C' p.2)
    (hlen : ∀ j ∉ D.Ch, (D.log j).map (·.1.pairs.length) = D.d.map (·.pairs.length))
    (hlanes : ∀ t < D.d.length, throughLanes g.κ univ (fun j => if j ∈ D.Ch then 0 else
      (moveShow (helperPt j) ((D.log j).getD t (⟨[], 0⟩, 0)).1 (D.d.getD t ⟨[], 0⟩)).value -
        ((D.log j).getD t (⟨[], 0⟩, 0)).1.value) = 0)
    (y₁ : Fin g.M → ℕ → Fq) {j : Fin g.M} (hj : j ∉ D.Ch)
    (hall : ∀ a ∉ D.Ch, ∀ p < D.L, coinAt (D.V a) p = coinAt (D.V j) p)
    (href : ∀ p < D.L, coinAt (D.V j) p = coinAt D.refV p)
    (hρ : ¬ IsNode 0 (2 * (D.spec D.lastF).K + 1) (coinAt (D.V j) (9 + 4 * D.lastF))) :
    D.ΔZj y₁ j (D.lastF + 1) = 0 := by
  have hLf := D.lastF_lt
  have hLL : 9 + 4 * D.lastF < D.L := by unfold L lastF; have := D.N_pos; omega
  have hinv := D.lanes_step hg hCh hC' hfits y₁ j hLf (D.lanes_all hg hCh hC' hfits hd hlen hlanes y₁ j hall D.lastF hLf)
  have hm : foldM (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len = 1 := by
    rw [D.spec_last hfits]; rfl
  rw [hm] at hinv
  have hρs : coinAt (D.V j) (9 + 4 * D.lastF) = D.ρs := href _ hLL
  -- the first entries do not move at any helper
  have hF : ∀ a, ∀ ι₁ ι₂ : Bool, ∀ (sel : (ℕ → Ext (Fq × Fq)) × (ℕ → Ext (Fq × Fq)) → (ℕ → Ext (Fq × Fq)))
      (selc : Ext (Fq × Fq) × Ext (Fq × Fq) → Ext (Fq × Fq)),
      (∀ a ∉ D.Ch, dE (atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len (sel (D.uvAt a D.lastF))
        (selc (D.chunks D.lastF a (y₁ a))) (coinAt (D.V j) (9 + 4 * D.lastF)) 0) = 0) →
      ((atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len (D.allU true fun a => sel (D.uvAt a D.lastF))
        (D.allC true fun a => selc (D.chunks D.lastF a (y₁ a))) (coinAt (D.V j) (9 + 4 * D.lastF)) 0).lane a) =
      ((atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len (D.allU false fun a => sel (D.uvAt a D.lastF))
        (D.allC false fun a => selc (D.chunks D.lastF a (y₁ a))) (coinAt (D.V j) (9 + 4 * D.lastF)) 0).lane a) := by
    intro a _ _ sel selc hz
    rw [atF_lane, atF_lane]
    simp only [allU_lane, allC_lane]
    by_cases ha : a ∈ D.Ch
    · simp only [if_pos ha]
    · simp only [if_neg ha]
      rw [← comp_atF, ← comp_atF]
      have := hz a ha
      rw [dE_eq_comp, sub_eq_zero] at this
      exact this
  have hcoin : ∀ a ∉ D.Ch, coinAt (D.V a) 5 = D.γs ∧ ∀ f' < D.lastF, coinAt (D.V a) (9 + 4 * f') = D.rs f' :=
    fun a ha => ⟨by rw [hall a ha 5 (by unfold L; omega), href 5 (by unfold L; omega)]; rfl,
      fun f' hf' => by rw [hall a ha _ (by unfold L lastF at *; omega), href _ (by unfold L lastF at *; omega)]; rfl⟩
  have hlo : (D.spec D.lastF).lo = 0 := by rw [D.spec_last hfits]
  have hρ' : ∀ i ∈ Ico 0 (0 + ((D.spec D.lastF).K + 1)), i ≠ 0 → D.ρs ≠ Ext.of (i : Fq) := by
    intro i hi _ h
    apply hρ
    refine ⟨i, ?_, by rw [hρs, h]⟩
    simp only [mem_Ico] at hi ⊢; omega
  have hzU : ∀ a ∉ D.Ch, dE (atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len
      (fun i => ((D.uvAt a D.lastF).1 i)) (D.chunks D.lastF a (y₁ a)).1 (coinAt (D.V j) (9 + 4 * D.lastF)) 0) = 0 := by
    intro a ha
    have hu := D.uv_move (hlen a ha) D.lastF (hcoin a ha).1 (hcoin a ha).2
    rw [dE_atF, (D.dE_chunks_last hfits a (y₁ a)).1, show (fun i => dE ((D.uvAt a D.lastF).1 i)) =
      fun i => evalE (helperPt a) ((D.ΔUV D.lastF).1 i) from funext fun i => (hu i).1, ← evalE_atF, hρs, hlo]
    exact D.chunk_stays _ hρ' (D.spec_K hfits hLf).2.1 _
  have hzV : ∀ a ∉ D.Ch, dE (atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len
      (fun i => ((D.uvAt a D.lastF).2 i)) (D.chunks D.lastF a (y₁ a)).2 (coinAt (D.V j) (9 + 4 * D.lastF)) 0) = 0 := by
    intro a ha
    have hu := D.uv_move (hlen a ha) D.lastF (hcoin a ha).1 (hcoin a ha).2
    rw [dE_atF, (D.dE_chunks_last hfits a (y₁ a)).2, show (fun i => dE ((D.uvAt a D.lastF).2 i)) =
      fun i => evalE (helperPt a) ((D.ΔUV D.lastF).2 i) from funext fun i => (hu i).2, ← evalE_atF, hρs, hlo]
    exact D.chunk_stays _ hρ' (D.spec_K hfits hLf).2.1 _
  have hzero : ∀ s : Fin g.κ, polyLane g.κ (D.ΔZj y₁ j (D.lastF + 1)) s = 0 := by
    intro s
    rw [hinv s]
    refine sum_eq_zero fun a _ => ?_
    rw [claimDiff, sum_range_one, hF a true false (fun uv => uv.1) (fun c => c.1) hzU,
      hF a true false (fun uv => uv.2) (fun c => c.2) hzV, sub_self, mul_zero]
  funext k
  have hlow := D.lowE_ΔZj hg hCh hC' hd y₁ j (D.lastF + 1) k
  refine lowMove_eq_zero hg hC' hlow fun s => ?_
  have := Ext.ev_eq_zero (hzero s)
  exact congrFun this k

/-- The last fold's two values at the coin do not move at an honest helper that shares the common coins. -/
theorem FG_stay (hfits : D.fits) {a : Fin g.M}
    (hlen : (D.log a).map (·.1.pairs.length) = D.d.map (·.pairs.length))
    (hcoin : ∀ p < D.L, coinAt (D.V a) p = coinAt D.refV p) (y₁ : Fin g.M → ℕ → Fq)
    (hρ : ¬ IsNode 0 (2 * (D.spec D.lastF).K + 1) D.ρs) :
    dE (atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len (D.uvAt a D.lastF).1
        (D.chunks D.lastF a (y₁ a)).1 D.ρs 0) = 0 ∧
    dE (atF (D.spec D.lastF).K (D.spec D.lastF).lo (D.spec D.lastF).len (D.uvAt a D.lastF).2
        (D.chunks D.lastF a (y₁ a)).2 D.ρs 0) = 0 := by
  have hLf := D.lastF_lt
  have hu := D.uv_move hlen D.lastF (by rw [hcoin 5 (by unfold L; omega)]; rfl)
    (fun f' hf' => by rw [hcoin _ (by unfold L lastF at *; omega)]; rfl)
  have hlo : (D.spec D.lastF).lo = 0 := by rw [D.spec_last hfits]
  have hρ' : ∀ i ∈ Ico 0 (0 + ((D.spec D.lastF).K + 1)), i ≠ 0 → D.ρs ≠ Ext.of (i : Fq) := by
    intro i hi _ h
    apply hρ
    refine ⟨i, ?_, h⟩
    simp only [mem_Ico] at hi ⊢; omega
  constructor
  · rw [dE_atF, (D.dE_chunks_last hfits a (y₁ a)).1, show (fun i => dE ((D.uvAt a D.lastF).1 i)) =
      fun i => evalE (helperPt a) ((D.ΔUV D.lastF).1 i) from funext fun i => (hu i).1, ← evalE_atF, hlo]
    exact D.chunk_stays _ hρ' (D.spec_K hfits hLf).2.1 _
  · rw [dE_atF, (D.dE_chunks_last hfits a (y₁ a)).2, show (fun i => dE ((D.uvAt a D.lastF).2 i)) =
      fun i => evalE (helperPt a) ((D.ΔUV D.lastF).2 i) from funext fun i => (hu i).2, ← evalE_atF, hlo]
    exact D.chunk_stays _ hρ' (D.spec_K hfits hLf).2.1 _
end CD
end Hide
end GyreHelped.Engine
