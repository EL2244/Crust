import AllLive.Proof.Box.LateSupport
/-! # A bind, on one content -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime.Core.Late (mean_each_put mean_each_fibre mean_each_swap pmf_ext)
open Rime.Core (each_pmf_map each_pmf_pure)
variable {r : Row} {C : Finset r.Party} {β : Type} {A : Mat} {x : r.Party → Pair} {c : Held.Content r} {i : r.Party}

def put (c : Held.Content r) (i : r.Party) (y : Fin r.K → Pair) : Held.Content r := { c with y := update c.y i (some y) }
def putW (c : Inner.Content r) (i : r.Party) (w : Fin r.K → Vec 6 Fq) : Inner.Content r := { c with w := update c.w i (some w) }
def pin (c : Held.Content r) (p : Fin r.K → Option Pick) : Held.Content r := { c with picks := some p }
abbrev nonces (r : Row) : PMF (Fin r.K → Pair) := each r.K fun _ => nonceLaw r
abbrev images (r : Row) (A : Mat) : PMF (Fin r.K → Vec 6 Fq) := each r.K fun _ => (nonceLaw r).map (image A)
theorem Ok.unflagged (ok : Ok C c) (hy : c.y i = none) : c.flags i = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by simpa [hy] using ok.flagged i h
theorem Ok.unpicked (ok : Ok C c) (hi : i ∉ C) (hy : c.y i = none) : c.picks = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by simpa [hy] using ok.done h i hi
theorem Ok.closed (ok : Ok C c) (hi : i ∉ C) (hf : c.flags i = none) (k) : ¬ c.Released C k := fun h => by
  obtain ⟨w, hw, -⟩ := h i hi; obtain ⟨f, e, -⟩ := ok.asked i w hw; simp [hf] at e
theorem Ok.put (ok : Ok C c) (hi : i ∉ C) (y) : Ok C (put c i y) := by
  have up (j) (h : (c.y j).isSome) : ((Late.put c i y).y j).isSome := by
    by_cases e : j = i
    · subst e; simp [Late.put]
    · simpa [Late.put, update_of_ne e] using h
  refine ⟨fun j h => ?_, fun j h => up j (ok.flagged j h), fun h j hj => up j (ok.done h j hj), ok.clean, ok.asked⟩
  by_cases e : j = i
  · exact e ▸ hi
  · exact ok.honest j (by simpa [Late.put, update_of_ne e] using h)
theorem bare_put (y) : bare A (put c i y) = putW (bare A c) i (imgs A y) := by
  simp only [bare, put, putW]; congr 1; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [update_of_ne e]
theorem ys_put (y) : ys (put c i y) i = y := by simp [ys, put]
theorem ys_put_ne {j} (e : j ≠ i) (y) : ys (put c i y) j = ys c j := by simp [ys, put, update_of_ne e]
theorem entry_put_ne {j} (e : j ≠ i) (y) : entry C A x (put c i y) j = entry C A x c j := by
  funext k; simp only [entry, live, ys_put_ne e]; rfl
theorem again_put (y Y a) : again (put c i y) (update Y i a) = put (again c Y) i a := by
  simp only [again, put]; congr 1; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [update_of_ne e]
theorem mean_images (G : (Fin r.K → Vec 6 Fq) → ℝ≥0∞) : mean (nonces r) (fun y => G (imgs A y)) = mean (images r A) G := by
  rw [images, each_pmf_map, mean_map]; rfl
/-- A new nonce is a nonce on the coset of its image. -/
theorem put_mean (ok : Ok C c) (hi : i ∉ C) (hy : c.y i = none) (Ψ : (Fin r.K → Vec 6 Fq) → Held.Content r → ℝ≥0∞) :
    mean (leftLaw C A x c) (fun b => mean (nonces r) fun y => Ψ (imgs A y) (put b i y)) =
    mean (nonces r) fun y => mean (leftLaw C A x (put c i y)) (Ψ (imgs A y)) := by
  have g (y) : grid C A x (put c i y) = each r.N (update (fun j => each r.K (entry C A x c j)) i (each r.K fun k => coset r A (y k))) := by
    refine congrArg _ (funext fun j => ?_)
    by_cases e : j = i
    · subst e
      rw [update_self]; refine congrArg _ (funext fun k => ?_)
      have nd : ¬ Dead C (put c j y) j k := fun d => d.elim (fun d => by simpa [put, ok.unflagged hy] using d.2)
        (ok.closed hi (ok.unflagged hy) k)
      rw [entry, if_neg nd, live, show (put c j y).picks = none from ok.unpicked hi hy, ys_put]
    · rw [update_of_ne e, entry_put_ne e]
  simp only [leftLaw, mean_map, g, mean_each_put, again_put]
  rw [Common.mean_comm]
  exact (mean_each_fibre (nonceLaw r) (image A) fun w y => mean (grid C A x c) fun Y => Ψ w (put (again c Y) i y)).trans
    (mean_images (A := A) fun w => mean (each r.K fun k => given (nonceLaw r) (image A · = w k)) fun y =>
      mean (grid C A x c) fun Y => Ψ w (put (again c Y) i y)).symm
theorem right_open (h : c.picks = none) : rightLaw C A x c = PMF.pure (bare A c) := by rw [rightLaw, h]; rfl
theorem core_some (ok : Ok C c) (hi : i ∉ C) (hy : c.y i = none) (re : (Fin r.K → Vec 6 Fq) → β) (T : Inner.Cover) :
    Core C A x c (fun b => (nonces r).map fun y => (re (imgs A y), put b i y, T))
      fun b => (images r A).map fun w => (re w, putW b i w, T) := by
  intro Φ Φ' H
  simp only [mean_map, right_open (ok.unpicked hi hy), mean_pure]
  rw [put_mean ok hi hy fun w b => Φ (re w, b, T), ← mean_images fun w => Φ' (re w, putW (bare A c) i w, T)]
  refine mean_mono _ fun y _ => (H _ _ T (ok.put hi y)).trans_eq ?_
  rw [right_open (c := put c i y) (ok.unpicked hi hy), mean_pure, bare_put]
/-- The plan that the staged game draws at a completion. -/
def planLaw (C : Finset r.Party) (A : Mat) (x : r.Party → Pair) (c : Inner.Content r) (p : Fin r.K → Option Pick) :
    PMF (Fin r.K → Inner.Plan r) :=
  each r.K fun k => (p k).elim (pure ⟨none, fun _ => false, none⟩) fun q => (fun b => (⟨some q, b, none⟩ : Inner.Plan r)) <$>
    each r.N fun j => if j ∈ C then pure true else bit (r := r) .real A (x j) q.c ((c.w j).elim 0 (· k))
theorem plan_law {p} (full : ∀ j ∉ C, (c.y j).isSome) (nf : ∀ j, c.flags j = none) :
    (each r.N (bits C A x c p)).map (planOf p) = planLaw C A x (bare A c) p := by
  let b (j : r.Party) (k : Fin r.K) : PMF Bool :=
    if j ∈ C then PMF.pure true else (coset r A (ys c j k)).bind (flagAt r (x j) ((p k).map (·.c)))
  have e : bits C A x c p = fun j => each r.K (b j) := by
    funext j; simp only [bits, b, nf j, Option.elim]; split_ifs
    · exact (each_pmf_pure _).symm
    · rfl
  let col (k : Fin r.K) (u : r.Party → Bool) : Inner.Plan r := (p k).elim ⟨none, fun _ => false, none⟩ fun q => ⟨some q, u, none⟩
  refine pmf_ext fun G => ?_
  rw [mean_map, e, mean_each_swap]
  refine Eq.trans (mean_map _ (fun (v : Fin r.K → r.Party → Bool) k => col k (v k)) G).symm (congrArg (mean · G) ?_)
  rw [← each_pmf_map]
  refine congrArg _ (funext fun k => ?_)
  rcases hp : p k with _ | q
  · simp only [col, hp, Option.elim]; exact PMF.map_const _ _
  · simp only [col, hp, Option.elim]
    refine congrArg (PMF.map _) (congrArg _ (funext fun j => ?_))
    simp only [b, hp]; split_ifs with hj
    · rfl
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (full j hj)
      simp only [bare, ys, hy, Option.map_some, Option.elim, Option.getD_some, bit, if_true]; rfl
theorem core_last (ok : Ok C c) (hi : i ∉ C) (hy : c.y i = none) (hs : c.spoilt = false) (last : ∀ j ∉ C, j ≠ i → (c.y j).isSome)
    {O : Type} (o : PMF O) (re : (Fin r.K → Vec 6 Fq) → β) (pk : (Fin r.K → Vec 6 Fq) → O → Fin r.K → Option Pick)
    (T : (Fin r.K → Vec 6 Fq) → O → Inner.Cover) :
    Core C A x c (fun b => (nonces r).bind fun y => o.map fun u => (re (imgs A y), pin (put b i y) (pk (imgs A y) u), T (imgs A y) u))
      fun b => (images r A).bind fun w => o.bind fun u => (planLaw C A x (putW b i w) (pk w u)).map fun pl =>
        (re w, { putW b i w with plan := some pl }, T w u) := by
  intro Φ Φ' H
  have np := ok.unpicked hi hy
  have nf := ok.clean hs np
  simp only [mean_map, mean_bind, right_open np, mean_pure]
  rw [put_mean ok hi hy fun w b => mean o fun u => Φ (re w, pin b (pk w u), T w u), ← mean_images fun w => mean o fun u =>
    mean (planLaw C A x (putW (bare A c) i w) (pk w u)) fun pl => Φ' (re w, { putW (bare A c) i w with plan := some pl }, T w u)]
  refine mean_mono _ fun y _ => ?_
  rw [Common.mean_comm]
  refine mean_mono _ fun u _ => ?_
  have full : ∀ j ∉ C, ((put c i y).y j).isSome := fun j hj => by
    by_cases e : j = i
    · subst e; simp [put]
    · simpa [put, update_of_ne e] using last j hj e
  have okd := ok.put hi y
  have okp : Ok C (pin (put c i y) (pk (imgs A y) u)) :=
    ⟨okd.honest, okd.flagged, fun _ => full, fun _ h => by simp [pin] at h, okd.asked⟩
  have g : grid C A x (pin (put c i y) (pk (imgs A y) u)) = grid C A x (put c i y) := by
    unfold grid
    refine congrArg _ (funext fun j => congrArg _ (funext fun k => ?_))
    have n1 : ¬ Dead C (put c i y) j k := fun d => d.elim (fun d => by simpa [put, nf j] using d.2) (ok.closed hi (nf i) k)
    have n2 : ¬ Dead C (pin (put c i y) (pk (imgs A y) u)) j k := fun d => d.elim (fun d => by simpa [pin] using d.1) (ok.closed hi (nf i) k)
    rw [entry, entry, if_neg n1, if_neg n2, live, live, show (put c i y).picks = none from np,
      show (pin (put c i y) (pk (imgs A y) u)).flags j = none from nf j]
    rfl
  refine le_trans (Eq.le ?_) ((H (re (imgs A y)) _ (T (imgs A y) u) okp).trans_eq ?_)
  · simp only [leftLaw, mean_map, g]; rfl
  · rw [← bare_put, ← plan_law full nf, mean_map]
    exact mean_map ..
end AllLive.Proof.Late
