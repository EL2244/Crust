import Rime.Mldsa87.Proof.Stamped.Even
import Rime.Mldsa87.Proof.Stamped.FlatCell
import Rime.Proof.Functions
open Common
noncomputable section
namespace Rime.Mldsa87.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type}
abbrev run (p : L ρ W α) (T : Tb ρ W) : PMF (α × Tb ρ W) := lazyT (Low.law true) p T
theorem avg_map (p : PMF α) (f : α → β) (F : β → ℝ≥0∞) : avg (p.map f) F = avg p fun a => F (f a) := by
  rw [PMF.map, avg_bind]; simp only [Function.comp_def, avg_pure]; rfl
theorem avg_bind' (p : PMF α) (f : α → PMF β) (F : β → ℝ≥0∞) : avg (p.bind f) F = avg p fun a => avg (f a) F := avg_bind ..
theorem calls_less {c c' : Low ρ W → Bool} (l : ∀ z, c' z → c z) {p : L ρ W α} (h : Law.Calls c p 0) : Law.Calls c' p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih =>
    have hz : c' z = false := by
      have : c z = false := by simpa using h.1
      exact Bool.eq_false_iff.2 fun x => by simp [l z x] at this
    exact ⟨by simp [hz], fun v => by simpa using ih v (by simpa using h.2 v)⟩
theorem at_keeps {p : L ρ W α} (h : Law.Calls isMk p 0) {T} : ∀ r ∈ (run p T).support, ∀ x, Tb.at r.2 x = T.at x :=
  fun r hr x => avoid_keeps (z₀ := cell x) (calls_less (fun z e => by rw [of_decide_eq_true e]; rfl) h) r hr
theorem run_strip {p : L ρ W α} (h : Law.Calls isMk p 0) (T) : run p (strip T) = (run p T).map fun r => (r.1, strip r.2) := by
  induction p generalizing T with
  | ret a => simp [run, lazyT_ret, PMF.pure_map]
  | draw q k ih => rw [run, run, lazyT_draw, lazyT_draw, PMF.map_bind]; exact bind_congr_on fun b hb => ih b (h b hb) T
  | ask z k ih =>
    have hz : isMk z = false := by simpa using h.1
    have hk (v) : Law.Calls isMk (k v) 0 := by simpa using h.2 v
    have s : strip T z = T z := by simp [strip, hz]
    cases e : T z with
    | some v => rw [run, run, lazyT_ask_some k e, lazyT_ask_some k (s.trans e)]; exact ih v (hk v) T
    | none =>
      rw [run, run, lazyT_ask_none k e, lazyT_ask_none k (s.trans e), PMF.map_bind]
      refine congrArg _ (funext fun v => .trans (congrArg _ (funext fun y => ?_)) (ih v (hk v) _))
      by_cases c : y = z
      · subst c; simp [strip, hz]
      · simp [strip, update_of_ne c]
theorem quiet_le {p : L ρ W α} (h : Law.Calls isMk p 0) (f : α → β) (T) {F F'}
    (l : ∀ r ∈ (run p T).support, F r ≤ F' (f r.1, strip r.2)) : avg (run p T) F ≤ avg (run (f <$> p) (strip T)) F' := by
  rw [run, run, lazyT_map, show lazyT _ p (strip T) = _ from run_strip h T, avg_map, avg_map]; exact avg_le_avg _ l
theorem calm_le {p : LK ρ W α} (h : Calm p) (K T σ) {F F'}
    (l : ∀ r ∈ (run (p K) T).support, F r ≤ F' ((r.1.1, r.1.2.put σ), strip r.2)) :
    avg (run (p K) T) F ≤ avg (run (p (K.put σ)) (strip T)) F' := by rw [h.frame]; exact quiet_le (h.calls K) _ T l
variable (G : Group (Gs ρ W))
def Doomed (K : Kept ρ W) (T : Tb ρ W) : Prop :=
  ∀ (s : State ρ W) T', Later K s.kept → Common.Ext T T' → s.base.group = some G → InvT s T' → ¬ s.kept.Good
abbrev Cond (ρ : Row) (W : World ρ.n) := Kept ρ W → Tb ρ W → Sent ρ → Prop
def Judge (P : Cond ρ W) (p p' : LK ρ W α) (Q : α → Cond ρ W) : Prop := ∀ K T σ (F F' : (α × Kept ρ W) × Tb ρ W → ℝ≥0∞),
  P K T σ → (∀ r, Doomed G r.1.2 r.2 → F r = 0) → (∀ a K T σ, Q a K T σ → F ((a, K), T) ≤ F' ((a, K.put σ), strip T)) →
  avg (run (p K) T) F ≤ avg (run (p' (K.put σ)) (strip T)) F'
variable {G} {P P' : Cond ρ W} {p p' : LK ρ W α} {Q Q' : α → Cond ρ W}
theorem doomed_zero {b} (h : Reads b p) {K T} (d : Doomed G K T) {F : (α × Kept ρ W) × Tb ρ W → ℝ≥0∞}
    (z : ∀ r, Doomed G r.1.2 r.2 → F r = 0) : avg (run (p K) T) F = 0 :=
  avg_zero _ fun r hr => z r fun s T' l x => d s T' ((leaves_of_path (h.later K) r hr).trans l) ((grows _ _ r hr).trans x)
theorem Judge.pure (a : α) (h : ∀ K T σ, P K T σ → Q a K T σ) : Judge G P (Pure.pure a) (Pure.pure a) Q := fun K T σ F F' x _ l => by
  simp only [run, run_pure, lazyT_pure, avg_pure]; exact l a K T σ (h K T σ x)
theorem Judge.bind {b} {f f' : α → LK ρ W β} {S : β → Cond ρ W} (h : Judge G P p p' Q) (h' : ∀ a, Judge G (Q a) (f a) (f' a) S)
    (r : ∀ a, Reads b (f a)) : Judge G P (p >>= f) (p' >>= f') S := fun K T σ F F' x z l => by
  simp only [run, run_bind, lazyT_bind, avg_bind']
  exact h K T σ _ _ x (fun y d => doomed_zero (r _) d z) fun a K T σ q => h' a K T σ F F' q z l
theorem Judge.calm (h : Calm p) (l : ∀ K T σ, P K T σ → ∀ r ∈ (run (p K) T).support, Q r.1.1 r.1.2 r.2 σ) : Judge G P p p Q :=
  fun K T σ _ _ x _ l' => calm_le h K T σ fun r hr => l' _ _ _ σ (l K T σ x r hr)
theorem Judge.ite {c : Prop} [Decidable c] {q q' : LK ρ W α} (h : Judge G P p p' Q) (h' : Judge G P q q' Q) :
    Judge G P (if c then p else q) (if c then p' else q') Q := by split_ifs; exacts [h, h']
theorem Judge.alive {b} (r : Reads b p) (h : Judge G (fun K T σ => P K T σ ∧ ¬ Doomed G K T) p p' Q) : Judge G P p p' Q :=
  fun K T σ F F' x z l => by
    by_cases d : Doomed G K T
    · rw [doomed_zero r d z]; exact bot_le
    · exact h K T σ F F' ⟨x, d⟩ z l
theorem Judge.each {b n : ℕ} {f f' : Fin n → LK ρ W α} (I : ℕ → Cond ρ W) (r : ∀ j, Reads b (f j))
    (h : ∀ j : Fin n, Judge G (I j) (f j) (f' j) fun _ => I (j + 1)) : Judge G (I 0) (Common.each n f) (Common.each n f') fun _ => I n := by
  induction n generalizing I with
  | zero => exact .pure _ fun _ _ _ x => x
  | succ n ih =>
    exact (h 0).bind (fun _ => (ih (fun m => I (m + 1)) (fun j => r j.succ) fun j => h j.succ).bind (b := 0)
      (fun _ => .pure _ fun _ _ _ x => x) fun _ => .pure _ _) fun _ => (Reads.each fun j => r j.succ).bind (b' := 0) fun _ => .pure _ _

theorem avg_shift (i j : Fin ρ.n) (c : Vec 7 Fq) (F : Vec 7 Fq → ℝ≥0∞) :
    avg (unif _) (fun u => F (c + sgn i j u)) = avg (unif _) F := by
  let e : Vec 7 Fq ≃ Vec 7 Fq := (if i < j then .refl _ else .neg _ : Vec 7 Fq ≃ Vec 7 Fq).trans (.addLeft c)
  conv_rhs => rw [← unif_map_equiv e, avg_map]
  congr 1; funext u; simp only [e, sgn]; split_ifs <;> rfl
theorem mask_le {T : Tb ρ W} {σ : Sent ρ} {Λ : Labels ρ} {i : Fin ρ.n} {S : SignerSet (Gs ρ W)} {a lab} (v) (K : Kept ρ W)
    (t : Tie T σ Λ) (f : Fit σ Λ i a lab (S.1 \ W.C)) {F F'}
    (l : ∀ z T', Common.Ext T T' → Tie T' (update σ a (update (σ a) i (some (z, v)))) (update Λ a (some (lab, S.1 \ W.C))) →
      F ((z, K), T') ≤ F' ((z, K.put (update σ a (update (σ a) i (some (z, v))))), strip T')) :
    avg (run (inner i S a lab v K) T) F ≤ avg (run (summed i S a lab v (K.put σ)) (strip T)) F' := by
  set H := S.1 \ W.C
  let c (j : Fin ρ.n) : Prop := j ∈ S.1.erase i ∧ j ∉ W.C
  have cH (j) : c j ↔ j ∈ H.erase i := by simp only [c, H, mem_erase, mem_sdiff, and_assoc]
  let r (j : Fin ρ.n) : L ρ W (Vec 7 Fq) := if j ∈ S.1.erase i ∧ j ∉ W.C then readCell (pairAt i j lab) else pure 0
  have hr (j) : (c j ∧ r j = readCell (pairAt i j lab)) ∨ (¬ c j ∧ r j = pure 0) := by
    by_cases x : c j
    exacts [.inl ⟨x, if_pos x⟩, .inr ⟨x, if_neg x⟩]
  let G' (z) := F' ((z, K.put (update σ a (update (σ a) i (some (z, v))))), strip T)
  have key (m : Fin ρ.n → Vec 7 Fq) (T' : Tb ρ W) (x : Common.Ext T T') (one : ∀ j, c j → T'.at (pairAt i j lab) = some (m j))
      (two : ∀ j, ¬ c j → m j = 0) (new : ∀ z, T' z ≠ T z → ∃ j, z = cell (pairAt i j lab)) :
      ∑ j, sgn i j (m j) = ∑ j ∈ H.erase i, sgn i j ((T'.at (pairAt i j lab)).getD 0) ∧
      F ((v + ∑ j, sgn i j (m j), K), T') ≤ G' (v + ∑ j, sgn i j (m j)) := by
    have e : ∑ j, sgn i j (m j) = ∑ j ∈ H.erase i, sgn i j ((T'.at (pairAt i j lab)).getD 0) := by
      rw [← sum_subset (subset_univ (H.erase i)) fun j _ hj => by simp [sgn, two j fun y => hj ((cH j).1 y)]]
      exact sum_congr rfl fun j hj => by rw [one j ((cH j).2 hj)]; rfl
    have s : strip T = strip T' := funext fun z => by
      by_cases y : T' z = T z
      · simp only [strip, y]
      · obtain ⟨j, rfl⟩ := new z y; rfl
    refine ⟨e, ?_⟩
    simp only [G', s]
    refine l _ T' x (e ▸ t.step f x (fun y hy => ?_) (fun j hj => by rw [one j ((cH j).2 hj)]; rfl) v)
    obtain ⟨j, h⟩ := new _ hy
    exact ⟨j, by simp only [cell, Low.mk.injEq] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)⟩
  have left : avg (run (inner i S a lab v K) T) F =
      avg (run (each ρ.n r) T) fun y => F ((v + ∑ j, sgn i j (y.1 j), K), y.2) := by rw [run, inner, lazyT_map, avg_map]; rfl
  rw [left, run, run, summed, lazyT_map, avg_map]
  split_ifs with all
  · rw [lazyT_pure, avg_pure]
    refine avg_le_const _ fun y hy => ?_
    obtain ⟨one, two, new⟩ := each_cells r c _ hr T y hy
    obtain ⟨e, le⟩ := key y.1 y.2 (grows _ _ y hy) one two fun z x => (new z x).imp fun _ h => h.2
    obtain ⟨d, e'⟩ := t.last f all v
    refine le.trans (le_of_eq (congrArg G' (.trans ?_ e')))
    rw [e]
    exact congrArg _ (sum_congr rfl fun j hj => by
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (d j hj)
      rw [hu, show Tb.at y.2 _ = some u from grows _ _ y hy (Low.mk _ _ _) u hu])
  · push Not at all
    obtain ⟨j₀, h₀, n₀⟩ := all
    have ne (j) (hj : j ≠ j₀) (x : c j) : cell (W := W) (pairAt i j lab) ≠ cell (pairAt i j₀ lab) := fun e => by
      simp only [cell, pairAt, Low.mk.injEq, and_true] at e
      have := (min_add_max (i : ℕ) j).symm.trans ((congrArg₂ (fun a b : Fin ρ.n => a.val + b.val) e.1 e.2).trans
        (min_add_max (i : ℕ) j₀) |> fun h => by simpa only [Fin.coe_min, Fin.coe_max, min_add_max] using h)
      exact hj (Fin.ext (by omega))
    have T₀ := t.unread f (j := j₀) (by simpa [Kept.put] using n₀)
    have av (j) (hj : j ≠ j₀) : Law.Calls (· = cell (pairAt i j₀ lab)) (r j) 0 := by
      obtain ⟨x, e⟩ | ⟨-, e⟩ := hr j <;> rw [e]
      exacts [Hop.calls_call _ (by simpa using ne j hj x), trivial]
    rw [draw_last r j₀ _ (if_pos ((cH j₀).2 h₀)) av T T₀, avg_bind',
      show lazyT _ (sample (unif (Vec 7 Fq))) (strip T) = (unif _).map (·, strip T) from rfl, avg_map]
    refine avg_le_const _ fun y hy => ?_
    obtain ⟨one, two, new⟩ := each_cells _ (fun j => c j ∧ j ≠ j₀) (fun j => pairAt i j lab) (fun j => by
      by_cases e : j = j₀
      · exact .inr ⟨fun x => x.2 e, by rw [e, update_self]⟩
      · rw [update_of_ne e]; exact (hr j).imp (fun x => ⟨⟨x.1, e⟩, x.2⟩) fun x => ⟨fun y => x.1 y.1, x.2⟩) T y hy
    have y₀ : y.2 (cell (pairAt i j₀ lab)) = none := by
      by_contra x
      obtain ⟨j, h, e⟩ := new _ fun e => x (e.trans T₀)
      exact ne j h.2 h.1 e.symm
    rw [avg_map]
    refine le_trans (avg_le_avg _ fun u _ => ?_) (avg_shift i j₀ (v + ∑ j ∈ univ \ {j₀}, sgn i j (y.1 j)) G').le
    refine (key (update y.1 j₀ u) (Tb.set y.2 (pairAt i j₀ lab) u) ((grows _ _ y hy).trans (ext_update y₀ u)) (fun j x => ?_) (fun j x => ?_) fun z x => ?_).2.trans (le_of_eq ?_)
    · by_cases e : j = j₀
      · rw [e, update_self]; simp only [Tb.at, Tb.set, update_self]
      · rw [update_of_ne e]; exact (update_of_ne (ne j e x) ..).trans (one j ⟨x, e⟩)
    · rw [update_of_ne fun (e : j = j₀) => x (e ▸ (cH j₀).2 h₀)]; exact two j fun y => x y.1
    · by_cases e : z = cell (pairAt i j₀ lab)
      · exact ⟨j₀, e⟩
      · exact (new z fun y => x ((update_of_ne e ..).trans y)).imp fun _ h => h.2
    · rw [show (∑ j, sgn i j (update y.1 j₀ u j)) = ∑ j, update (fun j => sgn i j (y.1 j)) j₀ (sgn i j₀ u) j from
        sum_congr rfl fun j _ => apply_update (fun j m => sgn i j m) y.1 j₀ u j, sum_update_of_mem (mem_univ _), add_comm (sgn i j₀ u), add_assoc]
end Rime.Mldsa87.Share.Mk
