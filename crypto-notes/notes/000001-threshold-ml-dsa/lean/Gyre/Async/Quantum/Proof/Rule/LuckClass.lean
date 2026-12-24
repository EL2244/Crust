import Gyre.Async.Proof.Keys.LuckMulGame
import Gyre.Async.Quantum.Proof.Rule.LuckBase
import Gyre.Async.Quantum.Proof.Rule.Plan
open Gyre.Async.Base.CoverRun Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Gyre.Async.Base.Luck (Cls Tb Ub Reader)
open Gyre.Async.Coupling.Luck
open Gyre.Async.Base.CoverRun (nodes nodes_loc nodes_finite)
open Common (mean ind mean_le mean_mono mean_add mean_congr mean_unif_congr mean_unif_prod)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L] {H : Bytes → Common.Out} {a : Foe L} {b : ℕ} {x e : ℝ}

theorem share_eq (k n : ℕ) : ((k * n : ℕ) : ℝ≥0∞) / sixQ = .ofReal (k * n / (6 * q ^ 16)) := by
  rw [sixQ, ENNReal.ofReal_div_of_pos (by have : (0 : ℝ) < q := by norm_num [q]
                                          positivity)]
  congr 1
  · rw [← Nat.cast_mul, ENNReal.ofReal_natCast]
  · rw [← ENNReal.ofReal_natCast]; push_cast; rfl
theorem not_oracle : (fun c : Call₂ (V L) => !oracle c) = acts := funext fun c => by
  rcases c with (_ | _ | _ | _) | _ | _ <;> rfl
theorem reply_still {p : Game.Setup L} {τ υ ς step} (c : Call₂ (V L)) (σ) (hc : oracle c) :
    (p.reply H τ υ ς step c σ).2 = σ :=
  (reply_state c σ).elim id fun ⟨_, _, e, _⟩ => by subst e; cases hc
theorem reply_oracle {p : Game.Setup L} {τ τ' υ υ' ς step step'} (h : ∀ y, ¬ Luck.IsChain y → τ' y = τ y) (c σ)
    (hc : oracle c) (h1 : ∀ y, c = .old (.hash y) → τ' y = τ y) (h2 : ∀ y, c = .mul y → υ' y = υ y) :
    p.reply H τ' υ' ς step' c σ = p.reply H τ υ ς step c σ :=
  replyK_congr h c σ h1 h2 fun _ _ e => by subst e; cases hc
theorem mul_congr {υ υ' : Ub L} {y} (h : υ' y = υ y) : inField (·.s) υ' y = inField (·.s) υ y := by
  unfold inField
  rw [h]
def cands {X : Type} (V₀ : Finset (Option (Call₂ (V L)) × State ℕ (V L)))
    (cd : Call₂ (V L) → State ℕ (V L) → State ℕ (V L) → List X) : Finset X :=
  V₀.biUnion fun v => V₀.biUnion fun v' => (v.1.toList.flatMap fun c => cd c v.2 v'.2).toFinset
theorem mem_cands {X : Type} {V₀ cd} {p : Game.Setup L} {τ υ ς step}
    (hV : ∀ v ∈ CoverRun.nodes (p.reply H τ υ ς step) a .init, v ∈ V₀) {c t} (hv : (some c, t) ∈ CoverRun.nodes (p.reply H τ υ ς step) a .init) :
    p.Capped t ∧ ∀ y : X, y ∈ cd c t (p.reply H τ υ ς step c t).2 → y ∈ cands V₀ cd := by
  obtain ⟨h1, c', h2⟩ := node_next (J := p.Capped) (fun c _ h => cap_reply c h) a _ capped_init c t hv
  exact ⟨h1, fun y hy => Finset.mem_biUnion.2 ⟨_, hV _ hv, Finset.mem_biUnion.2 ⟨_, hV _ h2, by simpa using hy⟩⟩⟩

attribute [local irreducible] cx
theorem class_near {C : Cls L} {U : EnvU L} {w : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hC : CFit C U H w (.ofReal ε))
    (hb : ∀ τ y a, drop (degree (sidOf y).committee) a ∈ C.bad τ y → a ∈ C.bad τ y) (hR : RuleCOn stem oracle a ε x e)
    (hn : a.Calls acts b) {V₀} (hV : ∀ τ, ∀ v ∈ CoverRun.nodes (reshare U H τ) a .init, v ∈ V₀) {S : Finset (Place (V L))}
    (hS : cands V₀ (cand C) ⊆ S) :
    mean (unif (S → V L)) (fun f => worth (reshare U H (inField sidOf (table S f)))
      (fun _ σ => ind ((creader C U H).E (inField sidOf (table S f)) σ)) a .init) ≤ .ofReal ((√(b * w * ε + e) + x) ^ 2) := by
  let D := via (creader C U H) fun y => drop (degree (sidOf y).committee)
  have hh : ∀ τ, D.h τ = reshare U H (inField sidOf τ) := fun _ => rfl
  have hr : ∀ τ, D.reads τ = creads C U H (inField sidOf τ) := fun _ => rfl
  refine reader_le (D := D) hε (good₂_of (via_good hC.good hb))
    (fun | .old (.hash y) => if C.call y then some y else none | _ => none) (fun c => ?_) (fun τ c s hc => by rw [hh]; exact reply_still c s hc) (fun τ τ' c s hc ho hp => ?_)
    (rank_of hC.order.before) hR (not_oracle (L := L) ▸ hn) hC.init S fun τ c t hv y hy => ?_
  · rcases c with (y | _ | _ | _) | _ | _
    · cases y <;> first | rfl | exact (if_neg (hC.chain _)).trans (if_neg (hC.chain _)).symm
    all_goals rfl
  · rw [hh, hh]
    exact reply_oracle (fun y hy => inField_congr sidOf (ho y fun k => hy (hC.chain y k))) c s hc (fun y e =>
      inField_congr sidOf ((Classical.em (C.call y)).elim (fun k => hp y (by rw [e]; exact if_pos k)) (ho y))) fun _ _ => rfl
  · rw [hh] at hv
    obtain ⟨h1, h2⟩ := mem_cands (cd := cand C) (hV _) hv
    exact hS (h2 y (reads_cand hC c h1 (hr τ ▸ hy)))
theorem classM_near {U : EnvU L} {τ : Tb L} {n : ℕ} (hR : RuleCOn stem oracle a (6 * n / (6 * q ^ 16)) x e)
    (hn : a.Calls acts b) {V₀} (hV : ∀ υ, ∀ v ∈ CoverRun.nodes (reshare (U.at υ) H τ) a .init, v ∈ V₀) {S : Finset (MulCall (V L))}
    (hS : cands V₀ (candM U.p.toSetup) ⊆ S) :
    mean (unif (S → V L)) (fun f => worth (reshare (U.at (inField (·.s) (table S f))) H τ)
      (fun _ σ => ind ((readerM U H τ n).E (inField (·.s) (table S f)) σ)) a .init) ≤
      .ofReal ((√(b * 31 * (6 * n / (6 * q ^ 16)) + e) + x) ^ 2) := by
  let D := via (readerM U H τ n) fun y => drop (degree y.s.committee)
  have hh : ∀ υ, D.h υ = reshare (U.at (inField (·.s) υ)) H τ := fun _ => rfl
  have hr : ∀ υ, D.reads υ = readsM U H τ (inField (·.s) υ) := fun _ => rfl
  have good : D.Good₂ 31 (.ofReal (6 * n / (6 * q ^ 16))) := by
    have := via_good₂ (goodM (E := U) (H := H) (τ := τ) (e := n)) fun _ y a => badM_drop y a
    rwa [share_eq, Nat.cast_ofNat] at this
  refine reader_le (D := D) (by positivity) good
    (fun | .mul y => some y | _ => none) (fun c => ?_) (fun υ c s hc => by rw [hh]; exact reply_still c s hc) (fun υ υ' c s hc _ hp => ?_)
    (rank_of fun _ _ _ _ => Luck.uptoM_before) hR (not_oracle (L := L) ▸ hn) (fun _ hx => (List.not_mem_nil hx).elim) S
    fun υ c t hv y hy => ?_
  · rcases c with (y | _ | _ | _) | _ | _
    · cases y <;> rfl
    all_goals rfl
  · rw [hh, hh]
    exact reply_oracle (p := U.p) (υ := inField (·.s) υ) (υ' := inField (·.s) υ') (ς := U.ς) (fun _ _ => rfl) c s hc
      (fun _ _ => rfl) fun y e => mul_congr (hp y (by rw [e]; rfl))
  · rw [hh] at hv
    obtain ⟨h1, h2⟩ := mem_cands (cd := candM U.p.toSetup) (hV _) hv
    exact hS (h2 y (readsM_cand c h1 (hr υ ▸ hy)))
end Gyre.Async.Rule
