-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.FrontOuts`.
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Adaptive.Static.Proof.FlowStageDefs
import MoulinMajority.Adaptive.Static.Proof.Packed.SizeForms
open Common
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {S α β : Type}

inductive Program.Gives (P : β → Prop) : Program S β → Prop
  | done {b} : P b → Gives P (.done b) | fail : Gives P .fail | step {c k} : (∀ r, Gives P (k r)) → Gives P (.step c k)
theorem gives_bind {P : β → Prop} (p : Program S α) {f : α → Program S β} (h : ∀ a, (f a).Gives P) : (p >>= f).Gives P := by
  induction p with
  | done a => exact h a
  | fail => exact .fail
  | step c k ih => exact .step ih
theorem walk_gives {P : β → Prop} : ∀ (p : Program Affine β) n seen (γ : List (Broadcast G)) y, walk p n seen γ = some y → p.Gives P → P y.1
  | .done _, _, _, _, _, h, .done hp => by simp only [walk, Option.some.injEq] at h; subst h; exact hp
  | .fail, _, _, _, _, h, _ => by simp [walk] at h
  | .step _ _, _, _, [], _, h, _ => by simp [walk] at h
  | .step _ k, _, _, _ :: γ, y, h, .step hp => walk_gives (k _) _ _ γ y h (hp _)
theorem walk_last {top : Bool → ℕ} {last : β → Prop} : ∀ (p : Program Affine β) n seen (γ : List (Broadcast G)) y s cl pr,
    walk p n seen γ = some y → p.Within top last n s cl pr → last y.1
  | .done _, _, _, _, _, _, _, _, h, hp => by simp only [walk, Option.some.injEq] at h; subst h; exact hp
  | .fail, _, _, _, _, _, _, _, h, _ => by simp [walk] at h
  | .step _ _, _, _, [], _, _, _, _, h, _ => by simp [walk] at h
  | .step _ k, _, _, _ :: γ, y, _, _, _, h, hp => walk_last (k _) _ _ γ y _ _ _ h (hp.2.2.2.2.2.2 _ (by simp))
theorem making_gives [AddCommGroup S] [Module Moulin.Fp S] [One S] (r : Row) (kept e : ℕ → S) :
    (keygenProgram r kept e).Gives fun out => out.shared .wideMask = 0 ∧ out.shared .part = 0 := by
  unfold keygenProgram
  dsimp only
  refine gives_bind _ ?_
  rintro ⟨⟨tied, gm, x1⟩, gates⟩
  dsimp only
  exact gives_bind _ fun _ => gives_bind _ fun _ => .done ⟨rfl, rfl⟩
theorem batching_gives [AddCommGroup S] [Module Moulin.Fp S] [One S] (r : Row) (kept e : ℕ → S) (K live) :
    (batchProgram r kept e K live).Gives fun out => out.shared .wideMask = 0 ∧ out.shared .part = 0 := by
  unfold batchProgram
  dsimp only
  refine gives_bind _ ?_
  rintro ⟨⟨shown, nx, u⟩, coin⟩
  exact .done ⟨rfl, rfl⟩
theorem plan_gives (t : Task G) (e live) : (t.plan.program e live).Gives fun out => out.shared .wideMask = 0 ∧ out.shared .part = 0 := by
  cases t with
  | batch S key K => obtain ⟨K, k, w⟩ := K; simp only [Task.plan]; exact batching_gives _ _ e K live
  | keygen _ => exact making_gives _ _ e
  | reshare _ _ _ => exact making_gives _ _ e

theorem curve_fst (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : (curve f c e k).1 = ∑ m ∈ range (f + 1), (e : Moulin.Fp) ^ m * (c m k).1 := by
  simp [curve, Prod.fst_sum]
theorem curve_snd (f : ℕ) (c : ℕ → Vals) (e k : ℕ) : (curve f c e k).2 = ∑ m ∈ range (f + 1), (e : Fq) ^ m * (c m k).2 := by
  simp [curve, Prod.snd_sum]
def keptOf (v : Vals) : Dealt := fun b n => if b then (v n).1 else 0
theorem held_curve (x : Affine) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : x (keptOf (curve f c e)) =
    ∑ m ∈ range (f + 1), (e : Moulin.Fp) ^ m * (x.linear (keptOf (c m)) + if m = 0 then x 0 else 0) := by
  have h : keptOf (curve f c e) = ∑ m ∈ range (f + 1), (e : Moulin.Fp) ^ m • keptOf (c m) := by
    funext b n
    cases b <;> simp [keptOf, curve_fst, Finset.sum_apply]
  rw [show x (keptOf (curve f c e)) = x.linear (keptOf (curve f c e)) + x 0 from congrFun (AffineMap.decomp x) _, h, map_sum]
  simp only [mul_add, sum_add_distrib, map_smul, smul_eq_mul, mul_ite, mul_zero]
  simp
theorem ended_curve {P : Plan} {t : Task G} {out : Outputs Affine} (r₃ : Broadcast G)
    (hb : ∀ x k, Below (if · then P.kept else 0) (out.shared x k)) (c : ℕ → Vals) : ∃ c' : ℕ → OutputShares, ∀ j o,
    P.points t j o true = curve t.f c (G.point j) → ∀ x, (P.ended t out r₃).out j o x = curve t.f (c' · x) (G.point j) := by
  refine ⟨fun m x k => ((out.shared x k).linear (keptOf (c m)) + if m = 0 then out.shared x k 0 else 0, match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (c m k).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (c m (2816 * candidateOf t r₃ τ + k)).2 else 0
    | _ => 0), fun j o h x => funext fun k => Prod.ext ?_ ?_⟩
  · rw [curve_fst, ← held_curve, ← h]
    refine hb x k _ _ fun b n hn => ?_
    cases b
    · simp at hn
    · rfl
  · rw [curve_snd]
    cases x <;> simp only [Plan.ended, h, curve_snd, mul_zero, sum_const_zero] <;> split_ifs <;> simp

theorem front_long {P : Plan} {t : Task G} {γ : List (Got G)} {echo κ} (hn : t.receivers = ∅)
    (h : P.stage t γ = some (.inl (.lock echo κ))) : 4 ≤ γ.length := by
  rcases γ with _ | ⟨_, _ | ⟨_, _ | ⟨g, _ | ⟨_, γ⟩⟩⟩⟩
  · cases h
  · cases h
  · simp [Plan.stage, hn, Plan.engineStage] at h
  · simp only [Plan.stage, hn, if_true, Plan.engineStage] at h
    split_ifs at h
    generalize P.program (signsOf g.1.sum) (candidateOf t g.1) = p at h
    cases p <;> simp [reach, Plan.checkStage] at h
  · simp
end MoulinMajority.Adaptive
