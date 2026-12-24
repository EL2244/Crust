import MoulinHelped.Proof.Findings.UnionBase
import MoulinHelped.Proof.Findings.UnionMine
import MoulinHelped.Proof.Packed.BoundWiden
open Common.Hop Shared.Gauss
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Packed.Bound
open scoped ENNReal
variable {G : Setup}

theorem few_widen (q : Selector G) (W : List (Party G)) (key : KeyInfo) (K : ℕ) (T : Finset ℕ) :
    Few (.batch (q.widen key.committee W).1.toFinset key ⟨K, (q.widen key.committee W).2.1, (q.widen key.committee W).2.2, T⟩ : Task G) := by
  unfold Selector.widen; dsimp only
  split_ifs with hc
  · exact few_plain rfl
  · exact few_of (by omega)

theorem chosen_in (hG : G.Ok) {ρ : ℕ} {l W : List (Party G)} (pre : W <+: l) (on : ∀ i ∈ l, i ∈ G.members ρ) (T : Finset (Party G)) :
    ∀ j ∈ l, G.point j ∈ chosenSigners ρ W T → j ∈ W := by
  intro j hj h
  obtain ⟨i, hi, e⟩ := Finset.mem_image.1 h
  have iW : i ∈ W := by
    split_ifs at hi with c
    exacts [List.mem_toFinset.1 (c.1 hi), List.mem_of_mem_take (List.mem_toFinset.1 hi)]
  rwa [← (hG.2 ρ).1.injOn (on i (pre.subset iW)) (on j hj) e]

theorem life_le (batch : FindBatch) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (g : Oracles) (B : Cheaters G) (key : KeyInfo) (K : ℕ) :
    ∀ (n : ℕ) (p : Selector G), (∀ e ∈ p.disputes, #e ≤ 2) → ∀ (m : CoordRuns G) (b : B.σ) (z : St (later G g)),
      Reaches g (.empty, GameState.init.2, false) z → MineOk m z.1 →
      hubChance g B (lifetime key K n p) m b (fun y => ∃ x ∈ y.2, ¬ x.2.Nonempty) z ≤ n * eps := by
  intro n
  induction n with
  | zero =>
    intro p _ m b z hz _
    simp only [hubChance, runsBeside, lifetime, StateT.run_pure]
    show Hop.val _ _ (pure (((p, []), m), b)) z ≤ _
    rw [Tool.Hyb.val_pure]
    simp
  | succ n ih =>
    have ih' : ∀ (p : Selector G), (∀ e ∈ p.disputes, #e ≤ 2) → ∀ (m : CoordRuns G) (b : B.σ) (z : St (later G g)),
        Reaches g (.empty, GameState.init.2, false) z → MineOk m z.1 →
        Hop.val (step Task.plan (realMode G g))
          (fun (r3 : ((Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
            if ∃ x ∈ r3.1.1.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (runsBeside B (lifetime key K n p) m b) z ≤ n * eps := by
      intro p hp m b z hz hm
      have := ih p hp m b z hz hm
      unfold hubChance at this
      convert this
    intro p hp m b z hz hm
    simp only [hubChance, runsBeside, lifetime, StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    refine val_le_supp g _ _ z _ fun rr hrr => ?_
    obtain ⟨r, z'⟩ := rr
    have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ z hz _ hrr
    have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) m b z (reaches_sane' hG hρ g hz) hm _ hrr
    dsimp only
    split
    · rename_i x' p' i S hpk
      have hp' : ∀ e ∈ p'.disputes, #e ≤ 2 := by
        have := pick_pairs key.committee p r.1.1.search
        rw [hpk] at this
        rw [this]; exact hp
      simp only [StateT.run_bind]
      rw [serve_bind', Tool.Hyb.val_bind]
      have ind_app : ∀ (y : Option (Finding G)) (l : List (List (Party G) × Finding G)),
          (if ∃ x ∈ (Option.map (fun x => (if x.misfit.isSome then i :: S else (p'.widen key.committee (i :: S)).1, x)) y).toList ++ l, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) ≤
            (if ∃ f ∈ y, ¬ f.Nonempty then 1 else 0) + (if ∃ x ∈ l, ¬ x.2.Nonempty then 1 else 0) := by
        intro y l
        by_cases h1 : ∃ f ∈ y, ¬ f.Nonempty
        · rw [if_pos h1]; exact le_trans (by split_ifs <;> simp) le_self_add
        · rw [if_neg h1, zero_add]
          split_ifs with h2 h3
          · exact le_rfl
          · exfalso
            obtain ⟨x, hx, hx'⟩ := h2
            rcases List.mem_append.1 hx with hx | hx
            · cases y with
              | none => simp at hx
              | some f => simp at hx; subst hx; exact h1 ⟨f, rfl, hx'⟩
            · exact h3 ⟨x, hx, hx'⟩
          · exact bot_le
          · exact le_rfl
      refine (val_mono_supp g _ (fun (r2 : ((Option (Finding G) × Bool) × CoordRuns G) × B.σ) _ =>
          ((if ∃ f ∈ r2.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) + n * eps) +
            (if ∃ f ∈ r2.1.1.1, ∃ e ∈ f.disputes, 2 < #e then 1 else 0)) _ z' fun rr2 hrr2 => ?_).trans ?_
      · obtain ⟨r2, z2⟩ := rr2
        have hz2 : Reaches g (.empty, GameState.init.2, false) z2 := supp_reaches g _ z' hz' _ hrr2
        have hm2 : MineOk r2.1.2 z2.1 :=
          supp_mine g B (keepsMine_batch hG hρ _ _ _ _ _) _ _ z' (reaches_sane' hG hρ g hz') hm' _ hrr2
        dsimp only
        rw [serve_bind', Tool.Hyb.val_bind]
        refine (val_mono_reach g (fin' := fun (r3 : ((Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
            (if ∃ f ∈ r2.1.1.1, ¬ f.Nonempty then (1 : ℝ≥0∞) else 0) + (if ∃ x ∈ r3.1.1.2, ¬ x.2.Nonempty then 1 else 0))
            (fun r3 t3 _ => ?_) _ z2 hz2).trans ?_
        · show Hop.val _ _ (pure _) _ ≤ _
          rw [Tool.Hyb.val_pure]
          convert ind_app r2.1.1.1 r3.1.1.2 using 2
        · rw [val_add', val_const']
          by_cases hbad : ∃ f ∈ r2.1.1.1, ∃ e ∈ f.disputes, 2 < #e
          · rw [if_pos hbad]
            refine le_trans (add_le_add_right (Tool.Hyb.val_le_one _ _ (fun _ _ => by split_ifs <;> simp) _ _) _) ?_
            rw [add_assoc]
            exact add_le_add_right (le_add_self) _
          · rw [if_neg hbad, add_zero]
            refine add_le_add_right (ih' _ ?_ _ _ _ hz2 hm2) _
            have hp'' : ∀ e ∈ (if r2.1.1.2 = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by
              split_ifs <;> exact hp'
            cases hy : r2.1.1.1 with
            | none => exact hp''
            | some f =>
              refine note_pairs _ _ _ f hp'' fun e he => ?_
              by_contra hc
              exact hbad ⟨f, by rw [hy]; rfl, e, he, by omega⟩
      · rw [val_add', val_add', val_const']
        obtain ⟨pre, nd, pw, on⟩ := pick_prefix (ρ := key.committee) (p := p) (z := r.1.1.search) (W := i :: S) (by rw [hpk])
        rw [hpk] at pre nd pw on
        obtain ⟨j, hj, hC⟩ := pick_honest hG key.committee p hp r.1.1.search (l := i :: S) (by rw [hpk]) (by simp)
        have hb' := batch G g B (p'.widen key.committee (i :: S)).1 i key
          ⟨if p'.failed = true then 4 else K, (p'.widen key.committee (i :: S)).2.1, (p'.widen key.committee (i :: S)).2.2,
            chosenSigners key.committee (i :: S) r.1.1.signers⟩ n r.1.2 r.2 z' hG
          (few_widen p' (i :: S) key _ _) (by rw [widen_holders _ key _ _ pre nd pw (chosen_in hG pre on _)]; simp)
          ⟨j, (widen_between _ pre).1.subset hj, hC⟩ hz' hm'
        unfold hubChance at hb'
        have hz0 := batch_pairs g B (p'.widen key.committee (i :: S)).1 i key
          ⟨if p'.failed = true then 4 else K, (p'.widen key.committee (i :: S)).2.1, (p'.widen key.committee (i :: S)).2.2,
            chosenSigners key.committee (i :: S) r.1.1.signers⟩ n r.1.2 r.2 z'
        unfold hubChance at hz0
        calc _ ≤ eps + n * eps + 0 := by
              refine add_le_add (add_le_add_left ?_ _) (le_of_eq ?_)
              · convert hb'
                all_goals rfl
              · convert hz0
                all_goals rfl
          _ = (n + 1 : ℕ) * eps := by push_cast; ring
    · show Hop.val _ _ (pure (((p, []), r.1.2), r.2)) z' ≤ _
      rw [Tool.Hyb.val_pure]
      simp

theorem worth_le (batch : FindBatch) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (g : Oracles) (B : Cheaters G) (n : ℕ) (last : RunSummary G → State G → Box.X Bool)
    (hl : ∀ a s, fixed g (last a s) true ≤ if ∃ x ∈ a.2.2.1, ¬ x.2.Nonempty then 1 else 0) :
    worth Task.plan (realMode G g) (paid g last) (B.withCoordinator n ()) (GameState.init.2, false) ≤ n * eps := by
  unfold worth Cheaters.withCoordinator
  rw [Tool.Hyb.val_map]
  refine le_trans (val_mono_reach g (fin' := fun (r : ((KeyInfo × Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
    if ∃ x ∈ r.1.1.2.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (fun r z _ => ?_) _ _ .refl) ?_
  · unfold paid
    by_cases h1 : z.2.2 = true
    · rw [if_pos h1]; exact bot_le
    · rw [if_neg h1]; exact hl _ _
  · simp only [StateT.run_bind]
    rw [serve_bind', Tool.Hyb.val_bind]
    refine val_le_supp g _ _ _ _ fun rr hrr => ?_
    obtain ⟨r, z'⟩ := rr
    have hz' : Reaches g (.empty, GameState.init.2, false) z' := supp_reaches g _ _ .refl _ hrr
    have hm' : MineOk r.1.2 z'.1 := supp_mine g B (keepsMine_hear hG hρ {}) {} _ _
      (reaches_sane' hG hρ g .refl) (fun c hc => by simp at hc) _ hrr
    dsimp only
    rw [serve_bind', Tool.Hyb.val_bind]
    refine le_trans (val_mono_reach g (fin' := fun (r3 : ((Selector G × List (List (Party G) × Finding G)) × CoordRuns G) × B.σ) _ =>
      if ∃ x ∈ r3.1.1.2, ¬ x.2.Nonempty then (1 : ℝ≥0∞) else 0) (fun r3 t3 _ => ?_) _ z' hz') ?_
    · show Hop.val _ _ (pure _) _ ≤ _
      rw [Tool.Hyb.val_pure]
    · have := life_le batch hG hρ g B r.1.1.key (if r.1.1.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then r.1.1.attempts else 4) n {}
        (by simp) r.1.2 r.2 z' hz' hm'
      unfold hubChance at this
      convert this
      all_goals rfl

theorem finds_of (ends : MoulinHelped.Ends) (planned : Planned) (batch : FindBatch) : FailureGivesFinding := by
  intro G B n hG
  have hD : (n : ℝ≥0∞) * eps ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) ENNReal.ofReal_ne_top
  refine le_trans (chance_le_of_fixed _ _ _ hD fun g => ?_) ?_
  · refine le_trans (le_of_eq (ends G (RunSummary G) g _ (B.withCoordinator n) hG ?_).2) ?_
    · intro a s runs
      rfl
    · refine worth_le batch hG (planned G hG) g B n _ fun a s => ?_
      show (PMF.pure _ : PMF Bool) true ≤ _
      by_cases hb : ∃ x ∈ a.2.2.1, ¬ x.2.Nonempty
      · rw [if_pos hb]; exact PMF.coe_le_one _ _
      · rw [if_neg hb]; simp [hb]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)]
    have hr : 0 ≤ blameError G := by unfold blameError checkError; positivity
    have e2 : (2 : ℝ) ^ (-22.88 : ℝ) = 1 / 2 ^ (22.88 : ℝ) := by rw [Real.rpow_neg (by norm_num), one_div]
    rw [e2, mul_one_div]
    linarith

end MoulinHelped.Find
