import Graupel.Adaptive.Keygen.Proof.Back.Gathers.Ties
/-! # The cells of all uploaders lie inside the run that makes no guess: the sum -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Gather
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Made Draw Point Padded Halves Public Stream lead)
open Graupel.Keygen.Whole.Early (mean_indep_update)
open scoped ENNReal
theorem offset_check (P δ) : (offset P δ).2.2.2 = 0 := rfl
attribute [local irreducible] exact publics offset
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} (U : Under T N F)
  (κ : Made) (t : Table) (u : U.σ) (A : Pads.Adversary T N D F)

/-- The choice of the run on dummy secrets. -/
def choice : Below T N F (Option Halves) := (rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inr x))
theorem choice_fallen {r} (hr : r ∈ (lawWith (low U) (choice κ) (fun _ => none, u)).support) : U.fallen r.2.2 = U.fallen u := by
  unfold choice at hr
  cases e : rounding κ.s <;> rw [e] at hr
  · rw [mem_lawWith_pure.1 hr]
  · rw [Option.elim_some, lawWith_call, low_left] at hr
    obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact U.keeps _ _ (fun _ e => by cases e) q hq
theorem worth_aside (p : Below T N F (Forgery types)) : U.worth (aside Stream.dist p) u =
    mean (lawWith (low U) p (fun _ => none, u)) fun r => U.wins r.1 r.2.2 :=
  (mean_lawWith_map ..).trans (mean_lawWith_serve ..)
/-- A run under the pads, over a host H. -/
theorem mean_padded {τ : Type} (fell) (k : Pads.Cover) (H : (x : Call T N F ⊕ Names) → τ → PMF (Ans T N D F x × τ)) (s : τ)
    (φ : Forgery types → τ → ℝ≥0∞) :
    mean (lawWith H (aside (fun _ => unif Padded) (Prod.fst <$> (A ()).serve (Pads.answer T N D F fell) k)) s) (fun r => φ r.1 r.2) =
      mean (lawWith (padded D fell H) (A ()) (k, fun _ => none, s)) fun r => φ r.1 r.2.2.2 :=
  (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..)))
variable (loads) in
/-- The mean of φ at the end of the run with carried pads. -/
def carried (φ : Forgery types → Finset Party → U.σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (publics t) fun P => mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' =>
    mean (lawWith (low U) (choice κ) (fun _ => none, u)) fun r => mean (fitted D) fun y => mean (unif _) fun x =>
      let o := offset P (moved t.A t.t κ.s)
      mean (lawWith (padded D (carry N o) (under (low U) (acting T N loads D F P ⟨κ, β, P.coin, k, k'⟩ (r.1.getD 0)))) (A ())
        (.start (carrier N o), fun _ => none, (false, desk D y x), r.2)) fun r => φ r.1 r.2.2.2.1.2.fallen r.2.2.2.2.2
theorem dummy_eq : U.worth (dummy T N loads D F κ A (t, fun _ => none)) u = carried loads U κ t u A fun f _ v => U.wins f v := by
  refine (worth_aside ..).trans ((mean_lawWith_map ..).trans ?_)
  iterate 4 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun r => ?_))
  iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  exact (mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans (mean_padded A _ _ _ _ fun f (s : (Bool × Desk D) × Low U) => U.wins f s.2.2))
omit A in
theorem guess_served (A : Keygen.Adversary T N loads D F c) (P d b o) (s : Lone) (l : Low U) (φ : Forgery types → U.σ → ℝ≥0∞) :
    mean (lawWith (low U) ((guess T N loads D F c h A ()).serve (one h P d b o) s) l) (fun r => φ r.1.1 r.2.2) =
      mean (fitted D) fun y => mean (unif _) fun x =>
        mean (lawWith (under (low U) (both h loads D P d b o)) (A ()) (((False, false, bare h D y x), s), l)) fun r =>
          φ (if r.2.1.1.1 then { r.1 with sig := ⟨[], 0, fun _ => false⟩ } else kept N h r.2.1.1.2.2.fallen r.1) r.2.2.2 := by
  iterate 2 refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  rename_i y x
  have e := serve_serve_pair (flagged h loads D) (one h P d b o) (A ()) (False, false, bare h D y x) s
  refine (congrArg (fun p => mean (lawWith (low U) p _) _) ((serve_map ..).trans (congrArg _ e))).trans ?_
  exact (mean_lawWith_map ..).trans ((mean_lawWith_map ..).trans (mean_lawWith_serve ..))
theorem cell_le (carries : Carries) (room : T ≤ N) (most : N ≤ 128) (lt : h.val < T) (none : U.fallen u = ∅) :
    U.worth (trueAll T N h F c (guess T N loads D F c h (Pads.padding T N loads D F c A)) κ (t, fun _ => .none)) u ≤
      carried loads U κ t u A (inCell h U) := by
  iterate 4 refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun _ _ => ?_)
  rename_i P _ β _ k _ k' _
  let o := offset P (moved t.A t.t κ.s)
  let d : Keygen.Whole.Drawn := ⟨κ, β, P.coin, k, k'⟩
  let ψ (r : Option Halves × Low U) (y : Party → Draw × D.Ω) (x : Party → Party → Point) :=
    mean (lawWith (padded D (carry N o) (under (low U) (acting T N loads D F P d (r.1.getD 0)))) (A ())
      (.start (carrier N o), fun _ => .none, (false, desk D y x), r.2)) fun r => inCell h U r.1 r.2.2.2.1.2.fallen r.2.2.2.2.2
  have one (a : Draw × D.Ω) (z : Party → Point) : U.worth (trueRun T N h F c
      (guess T N loads D F c h (Pads.padding T N loads D F c A)) t P κ d a.1 z) u ≤ mean (lawWith (low U) (choice κ) (fun _ => .none, u))
        fun r => mean (fitted D) fun y => mean (unif _) fun x => ψ r (update y h a) (update x h z) := by
    refine (worth_aside ..).trans_le ((mean_lawWith_seq ..).trans_le (mean_mono _ fun r hr => (mean_lawWith_map ..).trans_le ?_))
    simp only [if_true]
    refine (guess_served U (Pads.padding T N loads D F c A) P d (r.1.getD 0) o _ r.2 U.wins).trans_le
      (mean_mono _ fun y _ => mean_mono _ fun x _ => ?_)
    have fell := (choice_fallen U κ u hr).trans none
    exact (ties T N h loads D E F U P d (r.1.getD 0) o y x a z r.2 (Pads.padding T N loads D F c A ())
      room most lt (offset_check ..) fell).trans ((mean_padded A _ _ _ _ fun f (s : (Bool × Desk D) × Low U) => inCell h U f s.1.2.fallen s.2.2).trans_le
        (carries T N h loads D E F U P d _ o _ _ r.2 (A ()) room most lt (offset_check ..) fell))
  have lift (φ : Draw → ℝ≥0∞) : mean exact φ = mean (exact.bind fun f => (given D.law (D.read · = f)).map (f, ·)) fun a => φ a.1 := by
    simp only [mean_bind, mean_map, mean_const]
  refine (mean_lawWith_sample_seq ..).trans_le ?_
  rw [lift]
  refine (mean_mono _ fun a _ => (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun z _ => one a z)).trans (le_of_eq ?_)
  simp only [mean_comm _ (lawWith (low U) (choice κ) (fun _ => .none, u))]
  refine congrArg _ (funext fun r => ?_)
  rw [fitted, mean_indep_update _ h]
  refine congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun y => ?_)))
  rw [unif_pi (α := Party → Point), mean_each_update _ h, ← unif_pi]
theorem gathers_of (carries : Carries) : Gathers := fun T N loads D E F c A κ U u t _ room most none => by
  rw [dummy_eq]
  refine (sum_le_sum fun h m => cell_le U κ t u A carries room most (mem_filter.1 m).2 none).trans ?_
  simp only [carried, ← mean_sum]
  iterate 8 refine mean_mono _ fun _ _ => ?_
  rename_i r _
  simp only [inCell, ← sum_mul]
  refine mul_le_of_le_one_left' ((sum_le_sum_of_subset (subset_univ _)).trans_eq ?_)
  rw [sum_eq_single (lead N r.2.2.2.1.2.fallen) (fun j _ e => ind_neg e.symm) fun m => absurd (mem_univ _) m, ind_pos rfl]
end Graupel.Adaptive.Keygen.Back.Gather
