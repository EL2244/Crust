import Rime.Mldsa87.Masked.Proof.Box.ManyLateDefs
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Many
open Rime.Mldsa87.Constants (wide onCoset)
open Rime.Mldsa87.MaskedForm.Constants (flagLaw acceptCut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {A : Mat} {sh : Fin ρ.n → Option (Pieces ρ W)} {c : Box ρ W} {i : Fin ρ.n} {β : Type}
def put (c : Box ρ W) (i : Fin ρ.n) (x : Fin ρ.K → Pair) : Box ρ W := { c with x := update c.x i (some x) }
def putW (c : Content ρ W) (i : Fin ρ.n) (w : Fin ρ.K → Vec 8 Fq) : Content ρ W := { c with w := update c.w i (some w) }
theorem Ok.unpicked (ok : Ok c) (hi : i ∈ c.honest) (hx : c.x i = none) : c.picks = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by simpa [hx] using ok.done h i hi
theorem Ok.unsigned (ok : Ok c) (hx : c.x i = none) : c.flags i = none :=
  Option.not_isSome_iff_eq_none.1 fun h => by simpa [hx] using ok.signed i h
theorem Ok.put (ok : Ok c) (hi : i ∈ c.honest) {x : Fin ρ.K → Pair} (hx : ∀ k, law ρ (x k) ≠ 0) : Ok (Late.put c i x) := by
  have mono (j) (h : (c.x j).isSome) : ((Late.put c i x).x j).isSome := by
    by_cases e : j = i
    · subst e; simp [Late.put]
    · simpa [Late.put, update_of_ne e] using h
  refine ⟨fun j y h => ?_, fun j h => mono j (ok.signed j h), fun h j hj => mono j (ok.done h j hj), ok.clean⟩
  by_cases e : j = i
  · subst e; simp only [Late.put, update_self, Option.some.injEq] at h; exact h ▸ ⟨hi, hx⟩
  · exact ok.bound j y (by simpa [Late.put, update_of_ne e] using h)
theorem bare_put (x : Fin ρ.K → Pair) : bare A (put c i x) = putW (bare A c) i (imgs A x) := by
  simp only [bare, put, putW]; congr 1; funext j
  by_cases e : j = i
  · subst e; simp
  · simp [update_of_ne e]
theorem cosets_put (x : Fin ρ.K → Pair) : (fun j => cosets A (imgs A (xs (put c i x) j))) =
    update (fun j => cosets A (imgs A (xs c j))) i (cosets A (imgs A x)) := by
  funext j; by_cases e : j = i
  · subst e; simp [xs, put]
  · simp [xs, put, update_of_ne e]
theorem open_put {j : Fin ρ.n} (e : j ≠ i) (x) : Open (put c i x) j ↔ Open c j := by simp [Open, put, update_of_ne e]
def pin (c : Content ρ W) (p : Fin ρ.K → Plan) : Content ρ W := { c with plan := some p }
def planned (sh : Fin ρ.n → Option (Pieces ρ W)) (c : Box ρ W) (p : Fin ρ.K → Option Pick) (Y : Fin ρ.K → Fin #c.honest → Pair)
    (U : Fin ρ.K → Fin #c.honest → Fin 64 → B 8) (k : Fin ρ.K) : Plan :=
  planOf ρ (p k) (fun ch r => acceptCut ρ ch (shareAt sh c (member c r)) (Y k r) (U k r)) (Y k) fun r => shareAt sh c (member c r)
theorem fibre (G : (Fin ρ.K → Vec 8 Fq) → (Fin ρ.K → Pair) → ℝ≥0∞) : mean (each ρ.K fun _ => law ρ) (fun x => G (imgs A x) x) =
    mean (each ρ.K fun _ => (law ρ).map (image A)) fun w => mean (cosets A w) (G w) := mean_each_fibre _ _ G
theorem images (G : (Fin ρ.K → Vec 8 Fq) → ℝ≥0∞) : mean (each ρ.K fun _ => law ρ) (fun x => G (imgs A x)) =
    mean (each ρ.K fun _ => (law ρ).map (image A)) G := by rw [each_pmf_map, mean_map]; rfl
theorem bind_some (ok : Ok c) (hi : i ∈ c.honest) (hx : c.x i = none) (Φ : (Fin ρ.K → Vec 8 Fq) → Box ρ W → ℝ≥0∞)
    (Φ' : (Fin ρ.K → Vec 8 Fq) → Content ρ W → ℝ≥0∞) (H : ∀ w c', Ok c' → mean (left A c') (Φ w) ≤ mean (right A sh c') (Φ' w)) :
    mean (left A c) (fun b => mean (each ρ.K fun _ => law ρ) fun x => Φ (imgs A x) (put b i x)) ≤
    mean (each ρ.K fun _ => (law ρ).map (image A)) fun w => Φ' w (putW (bare A c) i w) := by
  have e (x y X) : again (put c i x) (update X i y) = put (again c X) i y := by
    refine congrArg (fun z => { c with x := z }) (funext fun j => ?_)
    by_cases e : j = i
    · subst e; rw [if_pos ⟨ok.unpicked hi hx, ok.unsigned hx, by simp [put]⟩, update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact if_congr (open_put e x) rfl (update_of_ne e ..)
  calc _ = mean (each ρ.K fun _ => law ρ) fun x => mean (left A (put c i x)) (Φ (imgs A x)) := by
        simp only [left, mean_map, cosets_put, mean_each_put, e]
        rw [mean_comm, fibre fun w y => mean _ fun X => Φ w (put (again c X) i y),
          images fun w => mean (cosets A w) fun y => mean _ fun X => Φ w (put (again c X) i y)]
    _ ≤ _ := by
        rw [← images]
        refine mean_mono _ fun x hx' => (H _ _ (ok.put hi (mem_support_each hx'))).trans (le_of_eq ?_)
        rw [right_open (c := put c i x) (ok.unpicked hi hx), bare_put]
theorem bind_last (ok : Ok c) (hi : i ∈ c.honest) (hx : c.x i = none) (hs : c.spoilt = false)
    (all : ∀ j ∈ c.honest, j ≠ i → (c.x j).isSome) (o : PMF β) (pick : (Fin ρ.K → Vec 8 Fq) → β → Fin ρ.K → Option Pick)
    (Φ : (Fin ρ.K → Vec 8 Fq) → β → Box ρ W → ℝ≥0∞) (Φ' : (Fin ρ.K → Vec 8 Fq) → β → Content ρ W → ℝ≥0∞)
    (H : ∀ w v c', Ok c' → mean (left A c') (Φ w v) ≤ mean (right A sh c') (Φ' w v)) :
    mean (left A c) (fun b => mean (each ρ.K fun _ => law ρ) fun x => mean o fun v =>
      Φ (imgs A x) v { put b i x with picks := some (pick (imgs A x) v) }) ≤
    mean (each ρ.K fun _ => (law ρ).map (image A)) fun w => mean o fun v =>
      mean (each ρ.K fun k => (pick w v k).elim (pure (none, [], none)) fun p => (some p, ·) <$> planLaw (ρ := ρ) .real A p.c
        (fun r => shareAt sh c (member c r)) fun r => ((putW (bare A c) i w).w (member c r)).elim 0 (· k)) fun plan =>
      Φ' w v (pin (putW (bare A c) i w) plan) := by
  have np := ok.unpicked hi hx
  have nf := ok.clean hs np
  let T (w v) (Y : Fin ρ.n → Fin ρ.K → Pair) := mean (each ρ.n fun _ => unif (Coins ρ)) fun U =>
    Φ' w v (pin (putW (bare A c) i w) (planned sh c (pick w v) (fun k r => Y (member c r) k) fun k r => U (member c r) k))
  calc _ ≤ mean (each ρ.n fun j => cosets A (imgs A (xs c j))) fun X => mean (each ρ.K fun _ => law ρ) fun x => mean o fun v =>
          T (imgs A x) v (update X i x) := by
        rw [left, mean_map]
        refine mean_mono _ fun X hX => mean_mono _ fun x hx' => mean_mono _ fun v _ => ?_
        obtain ⟨ok', e⟩ := again_facts ok hX
        have ok'' := ok'.put (i := i) hi (mem_support_each hx')
        have full (j) (hj : j ∈ c.honest) : (put (again c X) i x).x j = some (update X i x j) := by
          by_cases k : j = i
          · subst k; simp [put]
          · simp [put, again, update_of_ne k, Open, np, nf, all j hj k]
        have := H (imgs A x) v { put (again c X) i x with picks := some (pick (imgs A x) v) }
          ⟨ok''.bound, ok''.signed, fun _ j hj => by rw [show _ = _ from full j hj]; rfl, fun _ h => by cases h⟩
        rw [left_done rfl, right, mean_map] at this
        refine this.trans (le_of_eq (mean_congr _ fun U _ => congrArg _ ?_))
        have y (r) : xs { put (again c X) i x with picks := some (pick (imgs A x) v) } (member c r) = update X i x (member c r) :=
          congrArg (Option.getD · 0) (full _ (orderEmbOfFin_mem _ _ _))
        rw [← e, ← bare_put]
        refine congrArg (pin (bare A (put (again c X) i x))) (funext fun k => ?_)
        refine congrArg₂ (planOf ρ _ · · _) (funext fun ch => funext fun r => ?_) (funext fun r => congrFun (y r) k)
        change flagAt sh _ U k ch (member c r) = _
        unfold flagAt
        rw [y r]; change (c.flags (member c r)).elim _ _ = _
        rw [nf, Option.elim_none]; rfl
    _ = _ := by
        rw [mean_comm, fibre fun w y => mean _ fun X => mean o fun v => T w v (update X i y)]
        refine mean_congr _ fun w _ => ?_
        rw [← mean_each_put _ i _ fun Y => mean o fun v => T w v Y, mean_comm]
        refine mean_congr _ fun v _ => ?_
        have ws (r) : update (fun j => cosets A (imgs A (xs c j))) i (cosets A w) (member c r) =
            each ρ.K fun k => onCoset A (law ρ) (((putW (bare A c) i w).w (member c r)).elim 0 (· k)) := by
          by_cases k : member c r = i
          · simp [k, putW, cosets]
          · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (all _ (orderEmbOfFin_mem _ _ r) k)
            simp [update_of_ne k, putW, cosets, bare, xs, show c.x (member c r) = some z from hz]
        simp only [← plan_law]
        rw [mean_each_two]
        refine (mean_each_comp _ (member c) (member c).injective fun Y : Fin #c.honest → Fin ρ.K → Pair => mean (each ρ.n fun _ => unif (Coins ρ)) fun U =>
          Φ' w v (pin (putW (bare A c) i w) (planned sh c (pick w v) (fun k r => Y r k) fun k r => U (member c r) k))).trans ?_
        simp only [ws]
        rw [mean_each_swap]
        refine mean_congr _ fun Y _ => ?_
        refine (mean_each_comp _ (member c) (member c).injective fun U : Fin #c.honest → Coins ρ =>
          Φ' w v (pin (putW (bare A c) i w) (planned sh c (pick w v) Y fun k r => U r k))).trans ?_
        simp only [unif_each ρ.K]
        rw [mean_each_swap]; rfl
end Rime.Mldsa87.MaskedForm.Core.Late
