import MoulinHelped.Fallback.Firm.Proof.Narrow
import MoulinHelped.Fallback.Proof.TrueVerdicts
import MoulinHelped.Fallback.Witness.BesideHelper
/-! True verdicts and responses in six rounds, for the firm coordinator, and the run that passes the limit by reach. -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Firm
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
open Correct
open _root_.MoulinHelped.Fallback.Link hiding beside_kept none_of sixRoundsTrue verdictsTrue
set_option exponentiation.threshold 400
variable {G : Setup} {g : Oracles}

theorem beside_kept (hG : G.Ok) (B : Cheaters G) (n : ℕ) (N) : ∀ r ∈ (lawWith (step Task.plan (strict G g)) (beside B n N ()) (.empty, GameState.init.2, false)).support,
    ∀ v ∈ r.1.2.ended, ∃ (b : BatchSeen G) (m : CoordRuns G), b.key = r.1.1.1 ∧ Link.Kept b v.1 m r.2 ∧ v.2 ∈ (fixed g (validSignatures v.1)).support := by
  intro r hr
  rw [beside, lawWith_map, PMF.mem_support_map_iff] at hr
  obtain ⟨y, hy, rfl⟩ := hr
  have start : Reached g ((.empty, GameState.init.2, false) : St (later G g)) := .refl
  have rule : Gives (strict G g) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit := N })) {}
      (.empty, GameState.init.2, false) fun y m' z' => Link.Grown y.1 { limit := N } y.2.2 m' z' :=
    Gives.bind (Gives.hear fun a z hf => Gives.bind ((gives (life_narrows _ _ _ _ _) (life_ruleL hG a.key _ n (reached_steady.free hf start) fun _ h => by cases h)).mono fun _ _ _ h => Gives.pure h))
  intro v hv
  obtain ⟨b, hb, k⟩ := (Wp.sound B rule B.first y hy v hv).resolve_left nofun
  exact ⟨b, _, hb, k⟩
theorem sixRoundsTrue : SixRoundsTrue := fun G B n N hG => by
  refine (chance_le' hG _ _ true fun g r hr kept whole => ?_).trans_eq (by simp only [if_true, Tight.blameError]; ring)
  have hz := reached_ends _ _ .refl r hr
  by_cases rep : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports
  swap
  · exact fixed_never g _ (Find.always_bind _ _ (Find.always_true _) fun _ _ => decide_eq_false fun h => rep h.2)
  rw [fixed_bind, fixed_mapM (y := fun _ => false) _ fun v hv => Up.fixed_each_pure g fun τ => ?_, PMF.pure_bind, fixed_pure, PMF.pure_apply, if_neg (by simp)]
  obtain ⟨b, m, hb, k, -⟩ := beside_kept hG B n N r hr v hv
  obtain ⟨v, s⟩ := v
  obtain ⟨ok, acc, e⟩ := untrue_eq (g := g) (drop r.2) (v τ)
  dsimp only at k ⊢
  rw [e]
  refine congrArg PMF.pure (decide_eq_false fun ⟨p, hp, wt, hw, tk, bad⟩ => bad ?_)
  obtain ⟨vt, vk⟩ : (v τ).τ = τ ∧ (v τ).key = b.key := by obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := k; exact ⟨rfl, rfl⟩
  obtain ⟨no, a, o, H⟩ := completed_of hG hz kept k (hb ▸ rep) (vt ▸ tk)
  obtain ⟨ds, W, L, -⟩ := inv hG logged_carried hz kept
  rw [← vk] at H
  exact ⟨no, a, o, H, signs_of (v := { v τ with no := no }) hG W L (glob hG (planned G hG) hz).single (whole rfl) H hp hw tk (acc p wt)⟩
/-- A claim on each kept phase bounds the event. -/
theorem none_of (B : Cheaters G) (n N) (bad : GameState G → (ℕ → Phase G) × ℕ → ℕ → X Bool) (hG : G.Ok) (key : Bool)
    (h : ∀ g (z : St (later G g)) b v m, Reached g z → z.2.2 = false → (key → ¬ z.2.1.BrokenAt g) → Link.Kept b v.1 m z → v.2 ∈ (fixed g (validSignatures v.1)).support →
      (∃ j, (j, b.key) ∈ z.2.1.reports) → ∀ τ < 32, fixed g (bad (drop z) v τ) = .pure false) :
    (watched fun (y : RunSummary G × Memory G) z => do
      let l ← y.2.ended.mapM fun v => each 32 fun τ => bad z v τ
      pure (decide ((∃ f ∈ l, ∃ τ, f τ = true) ∧ ∃ j, (j, y.1.1) ∈ z.2.reports))).chance (beside B n N) ≤
      (G.maxRuns / 2 ^ 329 : ℝ) + if key then (G.maxRuns / 2 ^ 329 : ℝ) + G.maxKeys / 2 ^ 146 else 0 := by
  refine chance_le' hG _ _ key fun g r hr kept whole => ?_
  by_cases rep : ∃ j, (j, r.1.1.1) ∈ r.2.2.1.reports
  swap
  · exact fixed_never g _ (Find.always_bind _ _ (Find.always_true _) fun _ _ => decide_eq_false fun h => rep h.2)
  rw [fixed_bind, fixed_mapM (y := fun _ => false) _ fun v hv => Up.fixed_each_pure g fun τ => ?_, PMF.pure_bind, fixed_pure, PMF.pure_apply, if_neg (by simp)]
  obtain ⟨b, m, hb, k, hs⟩ := beside_kept hG B n N r hr v hv
  exact h g r.2 b v m (reached_ends _ _ .refl r hr) kept whole k hs (hb ▸ rep) τ τ.2
theorem verdictsTrue : VerdictsTrue := fun G B n N hG => by
  refine (none_of B n N (fun z v τ => misjudged z (v.1 τ)) hG false fun g z b v m hz kept _ k _ rep τ _ => ?_).trans_eq (by simp)
  obtain ⟨l, pk, e⟩ := picks_eq (g := g) (v.1 τ) fun A l => pure (decide ¬ ∃ no a o, ({ v.1 τ with no := no } : Phase G).Ready (drop z) A a ∧
    TrueVerdicts { v.1 τ with no := no } (drop z) A (fun τ => if h : τ < 32 then l ⟨τ, h⟩ else none) o)
  have vk : (v.1 τ).key = b.key := by obtain ⟨_, _, _, _, _, _, _, e, -⟩ := k; rw [e]; rfl
  refine e.trans ?_
  rw [pk, vk]
  exact congrArg PMF.pure (decide_eq_false (not_not.2 (verdicts_of hG hz kept k rep τ)))
theorem reachPasses : ReachPasses := by
  obtain ⟨G, B, n, g, y, z, -, -, -, ok, c, -, -, w, e, -⟩ := MoulinHelped.Witness.Beside.fourPastTheLimit
  exact ⟨G, B, n, g, y, z, ok, c, w, fun h => ((e ▸ h :) _ [] List.suffix_rfl).2 (Nat.zero_le _) rfl, _, e.symm ▸ List.mem_cons_self, rfl, Bool.false_ne_true, rfl⟩
end MoulinHelped.Fallback.Firm
