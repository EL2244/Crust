import Glaze.Committees.Proof.Core.Plan
/-! # Game 7: exact draws, in one step of order 2^14 -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Ogive
open Finset hiding image
open scoped ENNReal
open Ogive.Three (Kind Known hiddenSet)
open Ogive.Core (State Stage Start start base ro Picked)
open Ogive.Core.Exact (order one_lt Step cost left weigh weigh_set weigh_split steer_picked renyi_hidden)
open Rime.Core (xp xp_add xp_mono xp_pow xp_zero)
open Rime.Constants (Good)
variable {Γ : Setting} {τ : Test} {Λ Λ' : Laws} {χ : PMF Pair} {δp δn δv : ℝ} {w : Start} {σ : State (model Γ τ)}

/-- The laws Λ lie near the laws Λ', whose piece has the law χ. -/
structure Nearby (Γ : Setting) (Λ Λ' : Laws) (χ : PMF Pair) (δp δn δv : ℝ) : Prop where
  piece : Close δp (RimeCapped.sure Λ.piece) χ
  nonce : 0 ≤ δn ∧ ∀ A, Good A → Close δn (Λ.nonce A) (Λ'.nonce A)
  opens : 0 ≤ δv ∧ ∀ A r s (k : Kind Γ) x c y, Good A → (Three.model Γ).check r s → Picked Γ.ρ .three c →
    (∀ i ∈ hiddenSet k.1, y i ∈ (Λ.nonce A).support) → Close δv (opens Λ A s r k x c y) (opens Λ' A s r k x c y)
structure Kept (w : Start) (σ : State (model Γ τ)) : Prop where
  key : ∀ r ∈ σ.key, Fine w r
  cap : σ.attempts.length ≤ Γ.Qa
theorem Kept.one_le (i : Kept w σ) {n v : ℝ} (n0 : 0 ≤ n) (v0 : 0 ≤ v) : 1 ≤ weigh n v σ := by
  have : (σ.attempts.length : ℝ) ≤ Γ.Qa := by exact_mod_cast i.cap
  refine xp_zero ▸ xp_mono (mul_nonneg (by linarith [one_lt]) (add_nonneg (List.sum_nonneg fun x hx => ?_) (mul_nonneg (by linarith) (by linarith))))
  obtain ⟨⟨k, x, s⟩, -, rfl⟩ := List.mem_map.1 hx
  cases s <;> simp only [cost] <;> linarith
theorem exact_step (near : Nearby Γ Λ Λ' χ δp δn δv) (c : Call Γ) (i : Kept w σ) (fair : Fair w σ.key.isSome c) :
    Step order (host τ Λ w c σ) (host τ Λ' w c σ) (fun y => Kept w y.2) (fun y => weigh (3 * δn) δv y.2) (weigh (3 * δn) δv σ) := by
  have stay (r : c.Reply) : Step order (pure (r, σ)) (pure (r, σ)) (fun y => Kept w y.2) (fun y => weigh (3 * δn) δv y.2)
      (weigh (3 * δn) δv σ) := Step.pure one_lt i le_rfl
  cases c with
  | hash y =>
    simp only [host, answer, map_eq_bind, Common.via_bind, Common.via_pure]
    exact Step.first one_lt _ stay
  | deal r =>
    simp only [host, answer, Common.via_pure]
    split_ifs with k
    · exact stay _
    · exact Step.pure one_lt ⟨fun r' e => by cases e; exact fair.resolve_left k, i.cap⟩ le_rfl
  | toss k =>
    simp only [host, answer, Common.via_ite, Common.via_pure, Common.via_bind, map_eq_bind]
    split_ifs with room
    · refine Step.first one_lt _ fun x => Step.pure one_lt ⟨i.key, by simpa using room.2⟩ (le_of_eq ?_)
      simp only [weigh, left, List.map_append, List.sum_append, List.length_append, List.map_singleton, List.sum_singleton, cost,
        List.length_singleton]
      congr 2; push_cast; ring
    · exact stay _
  | complete j off mu =>
    simp only [host, answer]
    rcases hr : σ.key with _ | r
    · exact stay _
    rcases e : σ.attempts[j]? with _ | ⟨k, x, _ | _ | _ | _⟩ <;> try exact stay _
    simp only [Common.via_ite, Common.via_bind, Common.via_sample, Common.via_pure]
    split_ifs
    swap
    · exact stay _
    obtain ⟨good, -, ck⟩ := i.key r hr
    have big : xp ((order - 1) * δn) ^ #(hiddenSet k.1) ≤ xp ((order - 1) * (3 * δn)) := by
      have : (#(hiddenSet k.1) : ℝ) ≤ 3 := by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin 3)
      rw [xp_pow]; refine xp_mono ?_
      have : 0 ≤ (order - 1) * δn := mul_nonneg (by linarith [one_lt]) near.nonce.1
      nlinarith
    rw [← weigh_split (3 * δn)]
    refine (Step.draw one_lt ((renyi_hidden one_lt _ (near.nonce.2 _ good).2).trans big) _).bind one_lt fun y hy =>
      (steer_picked one_lt _ _ _ _ _ _ _ _ _).bind one_lt fun p hp => ?_
    have cl : renyi order (p.elim (pure none) fun p => opens Λ w.a.2 w.s r k x p.c y) (p.elim (pure none) fun p => opens Λ' w.a.2 w.s r k x p.c y) ≤
        xp ((order - 1) * δv) := by
      cases p with
      | none => exact (renyi_self one_lt _).trans_le (xp_zero ▸ xp_mono (mul_nonneg (by linarith [one_lt]) near.opens.1))
      | some p => exact (near.opens.2 _ r _ k x _ y good ck (hp p rfl) fun g hg => by simpa only [if_pos hg] using Ladder.each_support hy g).2
    rw [show xp ((order - 1) * (left (3 * δn) δv σ - 3 * δn)) = xp ((order - 1) * δv) * xp ((order - 1) * (left (3 * δn) δv σ - (3 * δn + δv))) by
      rw [← xp_add]; congr 1; ring]
    refine (Step.draw one_lt cl _).bind one_lt fun b _ => Step.pure one_lt ⟨by rw [← hr]; exact i.key, by simpa using i.cap⟩ ?_
    rw [← hr]
    refine (weigh_set e _ _ _ ?_).le
    split_ifs <;> cases p <;> simp only [cost, zero_add, Option.elim]
  | release j => simp only [host, answer, Common.via_pure]; exact stay _
theorem exact_runs (near : Nearby Γ Λ Λ' χ δp δn δv) (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) (i : Kept w σ) :
    Step order (strictRun τ Λ w p σ) (strictRun τ Λ' w p σ) (fun _ => True) (fun _ => 1) (weigh (3 * δn) δv σ) := by
  have one {σ : State (model Γ τ)} (i : Kept w σ) : 1 ≤ weigh (3 * δn) δv σ := i.one_le (by linarith [near.nonce.1]) near.opens.1
  induction p generalizing σ with
  | ret o => exact (Step.same one_lt _ 1).mono (one i)
  | draw q k ih => exact Step.first one_lt (sample q) fun b => ih b i
  | ask c k ih =>
    simp only [run]
    split_ifs with f
    · exact (exact_step near c i f).bind one_lt fun y hy => ih y.1 hy
    · exact Step.pure one_lt trivial (one i)
theorem exacts (near : Nearby Γ Λ Λ' χ δp δn δv) (B : Caller Γ) : (strict τ Λ (RimeCapped.sure Λ.piece) B).toReal ≤
    Real.exp (δp + Γ.Qa * (3 * δn + δv)) * (strict τ Λ' χ B).toReal ^ (1 - 1 / 2 ^ 14 : ℝ) := by
  have n0 := near.nonce.1
  have v0 := near.opens.1
  have p0 := near.piece.1
  have first : renyi order (start (RimeCapped.sure Λ.piece)) (start χ) ≤ xp ((order - 1) * δp) :=
    renyi_bind_right one_lt _ fun _ _ => renyi_bind_right one_lt _ fun _ _ => (renyi_map one_lt ..).trans near.piece.2
  have all := ((Step.draw one_lt first (weigh (3 * δn) δv (⟨none, [], []⟩ : State (model Γ τ)))).bind one_lt fun w _ =>
    exact_runs near (B w.a) (w := w) ⟨fun _ e => (by cases e), Nat.zero_le _⟩).renyi_le one_lt fun _ => none
  rw [weigh, ← xp_add] at all
  have fin := toReal_apply_le_renyi one_lt (Real.exp_pos _).le all true
  have e (Λ : Laws) (χ : PMF Pair) : strict τ Λ χ B =
      lazy ro (sample (start χ) >>= fun w => strictRun τ Λ w (B w.a) ⟨none, [], []⟩) (fun _ => none) true := (bind_true _ _).symm
  rw [e, e]
  refine fin.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← Real.exp_mul, Real.exp_le_exp]
  have : 0 ≤ (Γ.Qa : ℝ) * (3 * δn + δv) := by positivity
  simp only [left, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, sub_zero, zero_add]
  norm_num; linarith
end Glaze.Committees
