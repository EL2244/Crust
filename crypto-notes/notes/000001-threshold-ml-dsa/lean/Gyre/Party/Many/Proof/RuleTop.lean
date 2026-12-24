import Gyre.Party.Many.Proof.RuleWorlds
import Gyre.Party.Many.Proof.SeedTop
/-! # Seeds against quantum queries, from its steps -/
noncomputable section
namespace Gyre.Party.Many.Seeds.Lifted
open Common Classical Finset Function
open Gyre.Party.Seeds hiding Fresh All Dealt
open Gyre.Party.Seeds.Lifted (Point real_ratio turn level Tbl Fresh New only P₂ Hedged)
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet inset)
open Gyre.Party.Many.Drawn (reply Clash guessed)
open Gyre.Keyed.Typed.Lifted (near_avg)
open scoped ENNReal
variable {Ω α : Type} {p : Setup} {K : ℕ}

/-- One level: the game below is world `true` on the mixed table, and world `false` is the game above. -/
theorem level_near [Fintype Ω] [Nonempty Ω] {𝒜 : Run p α} {μ x e : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x) (he : 0 ≤ e) (res : Hide.ResistsBy (· matches .hash _) 𝒜 1 0 μ x e)
    (P : Ω → Set Pt) (rd : Ω → Tbl → Tbl → Bool → St p K → (y : Point) → y.1.Out) (mv : Ω → Tbl → Tbl → Move p → St p K → PMF (Except Abort Bytes × St p K))
    (u : Ω → Tbl → St p K) (φ : α × St p K → Prop) (low high : Ω → Tbl → ℝ≥0∞)
    (mixes : ∀ ω s t, low ω ((P ω).piecewise t s) ≤ mean (lawWith (world (rd · s t) (mv · s t) ω true) 𝒜 (u ω t)) fun r => ind (φ r))
    (draws : ∀ ω s, (mean (unif Tbl) fun t => mean (lawWith (world (rd · s t) (mv · s t) ω false) 𝒜 (u ω t)) fun r => ind (φ r)) ≤ high ω s)
    (one : ∀ ω s, high ω s ≤ 1)
    (hid : ∀ s (𝒩 : Run p (Option Point)), (mean (unif Ω) fun ω => mean (unif Tbl) fun t => mean (lawWith (world (rd · s t) (mv · s t) ω false) 𝒩 (u ω t))
      fun r => ind (∃ y ∈ r.1, rd ω s t true r.2 y ≠ rd ω s t false r.2 y)) ≤ .ofReal μ) :
    Near (mean (unif Ω) fun ω => mean (unif Tbl) (low ω)).toReal (mean (unif Ω) fun ω => mean (unif Tbl) (high ω)).toReal x e := by
  let X (b : Bool) (s : Tbl) := mean (unif Ω) fun ω => mean (unif Tbl) fun t => mean (lawWith (world (rd · s t) (mv · s t) ω b) 𝒜 (u ω t)) fun r => ind (φ r)
  have X1 (b s) : X b s ≤ 1 := mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one ..
  have near := near_avg (unif Tbl) (X true) (X false) (X1 _) (X1 _) hx he fun s => by
    have := hide_near ((unif (Ω × Tbl)).map fun w => (w, u w.1 w.2)) (fun w => rd w.1 s w.2) (fun w => mv w.1 s w.2) hμ res (fun 𝒩 => ?_) φ
    · simp only [mean_map, mean_unif_prod] at this; exact this
    · simp only [mean_map, mean_unif_prod]; exact hid s 𝒩
  have a : (mean (unif Ω) fun ω => mean (unif Tbl) (low ω)) ≤ mean (unif Tbl) (X true) := by
    rw [mean_comm (unif Tbl)]
    refine mean_mono _ fun ω _ => ?_
    rw [Gyre.Links.mean_piecewise (P ω), mean_comm]
    exact mean_mono _ fun s _ => mean_mono _ fun t _ => mixes ω s t
  have b : mean (unif Tbl) (X false) ≤ mean (unif Ω) fun ω => mean (unif Tbl) (high ω) := by
    rw [mean_comm (unif Tbl)]
    exact mean_mono _ fun ω _ => mean_mono _ fun s _ => draws ω s
  refine (Real.sqrt_le_sqrt (ENNReal.toReal_mono (mean_ne_top _ (X1 _)) a)).trans (near.trans ?_)
  gcongr
  exact mean_ne_top _ fun _ => mean_le_one _ (one _)
theorem seedsBy_of (h₀ : Begins) (h₁ : Mixes) (h₂ : Draws) (h₃ : Ahead) (h₄ : Hidden) (h₅ : Closes) : Drawn.SeedsByEach := by
  intro p κ K H E Ends dec wide NG N 𝒜 a x e hN ha pos hides
  let F (g ids) := fun r : _ × St p K => ind (Over κ g H E ids NG N r)
  let V (L : ℕ) (g ids links kem s) (base : Eff p K) := mean (lawWith (D κ g H E Ends dec wide ids links a L base s) (𝒜 (keys κ ids)) (start links kem)) (F g ids)
  have V1 (L g ids links kem s base) : V L g ids links kem s base ≤ 1 := mean_ind_le_one ..
  let S := Fin p.N → Seed
  let G (L : ℕ) := mean (unif Table) fun g => mean (unif S) fun ids => mean (unif (Fin K → Seed)) fun links => mean (unif Tbl) fun s => mean (unif (Vault K)) fun kem =>
    V L g ids links kem s same
  have one {β : Type} (l : PMF β) {f : β → ℝ≥0∞} (h : ∀ b, f b ≤ 1) : mean l f ≤ 1 := mean_le_one _ h
  have n₁ : Near (mean (unif Table) fun g => mean (unif S) fun ids => mean (unif (Fin K → Seed)) fun links => mean (unif Tbl) fun s =>
      V 0 g ids links (vaultOf links s) s same).toReal (G 1).toReal (x 0) (e 0) := by
    refine near_avg _ _ _ (fun _ => one _ fun _ => one _ fun _ => one _ fun _ => V1 ..) (fun _ => one _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => V1 ..)
      (pos 0).1 (pos 0).2 fun g => near_avg _ _ _ (fun _ => one _ fun _ => one _ fun _ => V1 ..) (fun _ => one _ fun _ => one _ fun _ => one _ fun _ => V1 ..)
      (pos 0).1 (pos 0).2 fun ids => ?_
    refine level_near (μ := K / 2 ^ 512) (by positivity) (pos 0).1 (pos 0).2 (hides _).2.1 P₁ (fun links s t => seenW κ g ids 1 (P₁ links) s t) _ (fun links t => start links (vaultOf links t))
      (Over κ g H E ids NG N) _ _ (fun links s t => (h₁ p K κ g H E Ends dec wide ids links a hN s t NG N _).1) (fun links s => ?_) (fun _ _ => one _ fun _ => V1 ..)
      fun s 𝒩 => ((h₄ p K κ g H E Ends dec wide a 𝒩 hN).1 ids s).trans_eq (real_ratio _ _ _ (by simp))
    by_cases i : Injective links
    · exact ((h₂ p K κ g H E Ends dec wide ids links a hN 1 same _ s _ _ (F g ids) (fun _ _ _ _ a b => ⟨a, b⟩) fun _ _ _ _ _ => rfl).2 i).le
    · refine (one _ fun _ => mean_ind_le_one ..).trans (le_mean _ fun kem _ => le_mean _ fun r hr => (ind_pos (.inr (.inr ?_))).ge)
      refine lawWith_inv (Inv := fun u : St p K => u.dead) (fun y u hu r hr => ?_) _ i r hr
      cases y
      case hash => rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hu
      all_goals
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        unfold step; split; exacts [hu, .inl hu]
  have swap (L) : G L = mean (unif Table) fun g => mean (unif S) fun ids => mean (unif (Fin K → Seed)) fun links => mean (unif (Vault K)) fun kem => mean (unif Tbl) fun s =>
      V L g ids links kem s same := mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_comm ..
  have n₂ : Near (G 1).toReal (G 2).toReal (x 1) (e 1) := by
    rw [swap 1, swap 2]
    iterate 4
      refine near_avg _ _ _ ?_ ?_ (pos 1).1 (pos 1).2 fun _ => ?_
      iterate 2 (intro _; repeat first | exact V1 .. | refine one _ fun _ => ?_)
    rename_i g ids links kem
    have A (L) : (mean (unif Tbl) fun s => V L g ids links kem s same) = mean (unif (Early p a)) fun k => mean (unif Tbl) fun s => V L g ids links kem s (early k) :=
      (mean_congr _ fun s _ => (h₃ p K κ g H E Ends dec wide ids links a hN L s _ _ (F g ids) kem).1).trans (mean_comm ..)
    rw [A 1, A 2]
    refine level_near (μ := 2 * a / 2 ^ 512) (by positivity) (pos 1).1 (pos 1).2 (hides _).2.2.1 P₂ (fun k s t => seenW κ g ids 2 (P₂ k) s t) _ (fun _ _ => start links kem)
      (Over κ g H E ids NG N) _ _ (fun k s t => (h₁ p K κ g H E Ends dec wide ids links a hN s t NG N _).2.1 k kem) (fun k s => ?_) (fun _ _ => V1 ..)
      fun s 𝒩 => ((h₄ p K κ g H E Ends dec wide a 𝒩 hN).2.1 ids links kem s).trans_eq (real_ratio _ _ _ (by simp))
    refine ((h₂ p K κ g H E Ends dec wide ids links a hN 2 (early k) _ s _ _ (F g ids) (fun _ u w w' a b => ⟨a, fun j hj => ?_⟩) fun _ _ _ j hj => ?_).1 _).le
    · cases j <;> first | exact b _ hj | (simp only [early, timed]; split; exacts [rfl, b _ hj])
    · cases j <;> first | rfl | cases hj
  have n₃ : Near (G 2).toReal (G 3).toReal (x 2) (e 2) := by
    rw [swap 2, swap 3]
    iterate 4
      refine near_avg _ _ _ ?_ ?_ (pos 2).1 (pos 2).2 fun _ => ?_
      iterate 2 (intro _; repeat first | exact V1 .. | refine one _ fun _ => ?_)
    rename_i g ids links kem
    have A (L) : (mean (unif Tbl) fun s => V L g ids links kem s same) = mean (unif (Early p a × Sessions)) fun ω => mean (unif Tbl) fun s =>
        V L g ids links kem s (hedged κ g ω.1 ω.2) := by
      refine Eq.trans (mean_congr _ fun s _ => ?_) (mean_comm ..)
      have h := h₃ p K κ g H E Ends dec wide ids links a hN L s _ (𝒜 (keys κ ids)) (F g ids) kem
      rw [mean_unif_prod, mean_comm]
      exact h.2.1.trans (mean_congr _ fun A _ => h.2.2 A)
    rw [A 2, A 3]
    refine level_near (μ := 2 * a / 2 ^ 512 + 128 / 2 ^ 256) (by positivity) (pos 2).1 (pos 2).2 (hides _).2.2.2 (fun ω : Early p a × Sessions => P₃ ω.1 ω.2)
      (fun ω s t => seenW κ g ids 3 (P₃ ω.1 ω.2) s t) _ (fun _ _ => start links kem)
      (Over κ g H E ids NG N) _ _ (fun ω s t => (h₁ p K κ g H E Ends dec wide ids links a hN s t NG N _).2.2 ω.1 ω.2 kem) (fun ω s => ?_) (fun _ _ => V1 ..)
      fun s 𝒩 => ((mean_unif_prod _).trans_le ((h₄ p K κ g H E Ends dec wide a 𝒩 hN).2.2 ids links kem s)).trans_eq ?_
    · exact ((h₂ p K κ g H E Ends dec wide ids links a hN 3 (hedged κ g ω.1 ω.2) _ s _ _ (F g ids) (hedged_off κ g ω.1 ω.2)
        fun _ _ _ j hj => by cases j <;> first | rfl | cases hj).1 _).le
    · show _ = ENNReal.ofReal (2 * a / 2 ^ 512 + 128 / 2 ^ 256)
      rw [ENNReal.ofReal_add (by positivity) (by positivity), real_ratio _ (2 * a) _ (by simp), real_ratio _ 128 _ (by simp)]
  have n := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg (pos 2).2) (add_nonneg (pos 0).2 (pos 1).2) (pos 2).1
    (chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg (pos 1).2) (pos 0).2 (pos 1).1 n₁ n₂) n₃
  have last : (G 3).toReal ≤ Drawn.game p κ K H E Ends dec wide NG N 𝒜 + guessed p K 0 a := by
    rw [drawn_eq]
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => one _ fun _ => one _ fun _ => one _ fun _ => mean_ind_le_one ..) (by unfold guessed; positivity) ?_
    rw [mean_merge (fun g => mean (unif S) fun ids => _), ← mean_add_const]
    refine mean_mono _ fun g _ => ?_
    refine (turn _ _ _ _ fun ids links s kem => V 3 g ids links kem s same).trans_le ?_
    rw [← mean_add_const]
    refine mean_mono _ fun s _ => ?_
    refine le_trans (mean_mono _ fun kem _ => h₅ p K κ g H E Ends dec wide a s NG N 𝒜 kem hN ha fun k => (hides k).1) ?_
    rw [mean_add_const]
    refine add_le_add ((mean_comm ..).trans (mean_congr _ fun ids _ => ?_)).le le_rfl
    rw [← mean_unif_congr (vaultParts K), mean_unif_prod]; rfl
  refine le_trans (Real.sqrt_le_sqrt ?_) (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl n)
  rw [real_eq, mean_merge]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => by repeat first | exact V1 .. | refine one _ fun _ => ?_) (mean_mono _ fun g _ => ?_)
  rw [mean_comm]
  refine mean_mono _ fun ids _ => ?_
  rw [mean_comm]
  exact mean_mono _ fun links _ => mean_mono _ fun s _ => h₀ p K κ g H E Ends dec wide ids links a hN s NG N _ (hides _).1
end Gyre.Party.Many.Seeds.Lifted
