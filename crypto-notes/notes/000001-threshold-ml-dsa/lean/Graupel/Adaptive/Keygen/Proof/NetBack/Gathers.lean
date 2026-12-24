import Graupel.Adaptive.Keygen.Proof.NetBack.Ties
/-! # Part (b) on the lattice engine: one cell lies inside the run on dummy secrets -/
noncomputable section
namespace Graupel.Adaptive.Keygen.NetBack
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo Coins)
open Graupel.Keygen.Whole (Made Draw Point Padded Halves Public Stream lead)
open Graupel.Keygen.Whole.Early (mean_indep_update)
open Graupel.Keygen.Program (reduce)
open Net (Seat Base rivals)
open Back (exact publics offset moved fitted)
open Back.Gather
open scoped ENNReal

/-- A first draw of the caller may come before the layer's first step. -/
theorem run_draw {I Q α I' Q' α' γ σ : Type} {R : Q → Type} {R' : Q' → Type} (L : Common.Layer I R α I' R' α')
    (g : (x : Q') → σ → PMF (R' x × σ)) (μ : PMF γ) (B : γ → I → Prog Q R α) (i t) (ψ : α' × σ → ℝ≥0∞) :
    mean (lawWith g (L.run (fun y => sample μ >>= fun a => B a y) i) t) ψ = mean μ fun a => mean (lawWith g (L.run (B a) i) t) ψ := by
  simp only [Common.Layer.run, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_seq _ _ (L.first i)]
  exact (congrArg _ (funext fun y => mean_bind ..)).trans (mean_comm ..)
attribute [local irreducible] exact publics offset
variable {T N : ℕ} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count} {n : ℕ} {h : Seat N}
  (U : Back.Under T N F) (κ : Made) (t : Table) (u : U.σ) (A : Net.Padded.Adversary T N D F)

/-- The draws of the cell come first. -/
theorem cell_draws {σ : Type} (g) (s : σ) (ψ : Forgery types × σ → ℝ≥0∞) :
    mean (lawWith g (reduce (Net.alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A) ()) s) ψ =
      mean (fitted D) fun y => mean (unif _) fun x => mean (lawWith g (reduce (Net.alone T N F c h) N N (rivals N h) 0 n
        (around T N loads D F c n h (Net.Padded.padding T N D F A) (bare h.party D y x)) ()) s) ψ := by
  simp only [reduce, Keygen.Program.translate, mean_lawWith_map, mean_lawWith_serve]
  exact (run_draw _ _ (fitted D) (fun y i => sample (unif _) >>= fun x =>
    around T N loads D F c n h (Net.Padded.padding T N D F A) (bare h.party D y x) i) ..).trans (congrArg _ (funext fun y => run_draw ..))
variable {U} in
/-- The host below, with one table for pads and tosses. -/
abbrev wide := under (low U) (keeps (laws (fun _ : Pads.Edge => unif Padded) fun _ : Echo × Net.Digest N => unif (Coins (Base N))))
theorem wide_choice : lawWith (wide (U := U)) ((Back.rounding κ.s).elim (pure none) fun x => call (Sum.inl (Sum.inl (Sum.inr x))) : Under T N F _)
    (fun _ => none, fun _ => none, u) = (lawWith (low U) (choice κ) (fun _ => none, u)).map fun r => (r.1, fun _ => none, r.2) := by
  unfold Back.Gather.choice
  cases Back.rounding κ.s
  · simp only [Option.elim_none, lawWith_pure, PMF.pure_map]
  · simp only [Option.elim_some, lawWith_call, wide, under, keeps, lawWith_map, PMF.map_comp]; rfl
variable (loads n h) in
/-- The chance of a win in the cell of h, in the run on dummy secrets from fixed draws. -/
def closing (s : Crs (Base N)) (π : Trapdoor (Base N)) (P : Public) (d : Keygen.Whole.Drawn) (r : Option Halves × Low U)
    (y : Party → Draw × D.Ω) (x : Party → Party → Point) : ℝ≥0∞ := let o := offset P (moved t.A t.t κ.s)
  mean (lawWith (wide (U := U)) ((A s).serve (answer T N loads D F n P d (r.1.getD 0) o s π (· = h))
    ⟨empty N, fun _ => [], .start (Back.carrier N o), 0, 0, desk D y x, false⟩) (fun _ => none, r.2)) fun r =>
      ind (¬ r.1.2.lost) * inCell h.party U r.1.1 r.1.2.desk.fallen r.2.2.2
theorem dummy_eq (s π) : U.worth (dummy T N loads D F n s π (· = h) (lead N · = h.party) κ A (t, fun _ => none)) u =
    mean (publics t) fun P => mean (unif _) fun β => mean (unif _) fun k => mean (unif _) fun k' =>
      mean (lawWith (low U) (choice κ) (fun _ => none, u)) fun r => mean (fitted D) fun y => mean (unif _) fun x =>
        closing loads n h U κ t A s π P ⟨κ, β, P.coin, k, k'⟩ r y x := by
  refine (worth_aside ..).trans ((mean_lawWith_map ..).trans ((mean_lawWith_serve ..).trans ?_))
  iterate 4 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans ((congrArg (mean · _) (wide_choice U κ u)).trans ((mean_map ..).trans (congrArg _ (funext fun r => ?_))))
  iterate 2 refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun _ => ?_))
  refine (mean_lawWith_seq ..).trans (congrArg _ (funext fun r => (mean_lawWith_pure ..).trans ?_))
  dsimp only [inCell]
  split_ifs with e
  · rw [ind_pos e.1, ind_pos e.2, one_mul, one_mul]
  · rw [U.spoilt, ← mul_assoc, ← ind_and, ind_neg e, zero_mul]
theorem gathers_of (natives : Natives) (ties : Ties) (carries : Carries) : Gathers :=
  fun T N loads D E F c n h A κ U u t once room most lt none => by
  simp only [dummy_eq]
  iterate 4
    rw [mean_comm (strings N h), ← mean_add_const]
    refine (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun _ _ => ?_)
  rename_i P _ β _ k _ k' _
  let d : Keygen.Whole.Drawn := ⟨κ, β, P.coin, k, k'⟩
  let ψ (r y x) := mean (strings N h) fun s => closing loads n h U κ t A s.1 s.2 P d r y x
  have one (a : Draw × D.Ω) (z : Party → Point) : U.worth (Back.trueRun T N h.party F c
      (reduce (Net.alone T N F c h) N N (rivals N h) 0 n (cell T N loads D F c n h A)) t P κ d a.1 z) u ≤
        (mean (lawWith (low U) (choice κ) (fun _ => .none, u)) fun r => mean (fitted D) fun y => mean (unif _) fun x =>
          ψ r (update y h.party a) (update x h.party z)) + .ofReal (n * 2 ^ (-200 : ℝ)) := by
    rw [← mean_add_const]
    refine (worth_aside ..).trans_le ((mean_lawWith_seq ..).trans_le (mean_mono _ fun r hr => (mean_lawWith_map ..).trans_le ?_))
    simp only [if_true]
    rw [← mean_add_const]
    refine ((mean_lawWith_serve ..).trans (cell_draws A ..)).trans_le (mean_mono _ fun y _ => ?_)
    rw [← mean_add_const]
    refine mean_mono _ fun x _ => ?_
    have fell := (choice_fallen U κ u hr).trans none
    have first := natives T N loads D E F c n h U P d (r.1.getD 0) _ r.2 room most lt (offset_check P (moved t.A t.t κ.s)) fell once
      (Net.Padded.padding T N D F A) (bare h.party D y x) (.start a.1 z 0) rfl rfl (fun _ => rfl) rfl nofun
    refine ((mean_lawWith_serve ..).symm.trans_le first).trans (add_le_add_left (mean_mono _ fun s _ => ?_) _)
    exact (ties T N loads D E F c n h U P d _ _ r.2 room most lt (offset_check ..) fell s.1 s.2 y x a z _).trans
      (carries T N loads D E F c n h U P d _ _ r.2 room most lt (offset_check ..) fell s.1 s.2 _ _ A)
  have lift (φ : Draw → ℝ≥0∞) : mean exact φ = mean (exact.bind fun f => (given D.law (D.read · = f)).map (f, ·)) fun a => φ a.1 := by
    simp only [mean_bind, mean_map, mean_const]
  refine (mean_lawWith_sample_seq ..).trans_le ?_
  rw [lift]
  refine (mean_mono _ fun a _ => (mean_lawWith_sample_seq ..).trans_le (mean_mono _ fun z _ => one a z)).trans (le_of_eq ?_)
  simp only [mean_add_const]
  refine congrArg (· + _) ?_
  rw [mean_comm (strings N h)]
  simp only [mean_comm _ (lawWith (low U) (choice κ) (fun _ => .none, u))]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_comm (strings N h)]
  simp only [mean_comm (strings N h) (unif _)]
  rw [fitted, mean_indep_update _ h.party]
  refine congrArg _ (funext fun a => (mean_comm ..).trans (congrArg _ (funext fun y => ?_)))
  rw [unif_pi (α := Party → Point), mean_each_update _ h.party, ← unif_pi]
end Graupel.Adaptive.Keygen.NetBack
