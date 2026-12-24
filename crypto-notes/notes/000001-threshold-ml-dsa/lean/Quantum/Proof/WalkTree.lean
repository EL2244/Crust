import Quantum.Proof.WalkTreeFit
import Quantum.Proof.WalkTreeTie
import Quantum.Proof.Finite
import Quantum.Proof.Prune
import Common.Prog
import Common.Oracle
/-! # A bound on finite runs bounds each tree -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

theorem noDraw_of_plain {Q : Type} {R : Q → Type} {o : Q → Bool} {f : Prog Q R A} {j : ℕ} (h : Law.Plain o f j) :
    NoDraw f := by
  induction f generalizing j with
  | ret x => trivial
  | draw p k _ => exact h.elim
  | ask c k ih => exact fun r => ih r (h.2.2 r)
theorem tree_le {t : Tree S (Bit X) (Bit.Reply Y) α} {a : Bit X → Bool} {pt : X → Bool} {J q d h n n' : ℕ}
    (H : Counts t a pt J q d h n n') (μ : (x : X) → PMF (Y x)) (hμ : ∀ x, (μ x).support.Finite)
    (E : Set ((x : X) × Y x) → Prop) (hE : ∀ D D', D ⊆ D' → E D → E D') (op : X → Prop) (ho : ∀ c, a c → op c.1.point)
    (e : ℝ) (he : Runs μ E op pt ((2 * J - 1) * q + h) ((2 * J - 1) * d + h) n n' e) (ψ : S.Basis → ℂ)
    (hψ : Quantum.mass ψ = 1) : looked μ E (t.shadow ψ) ≤ .ofReal e := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨t', G, cut⟩ := exists_cut (L := fun c : Bit X => (μ c.1.point).support) (fun c => hμ _)
    (fun f hf => noDraw_of_plain hf) t H.caps (η := η) (by exact_mod_cast hη)
  have calls {c k} (hc : Law.Calls c t.skel k) : Law.Calls c t'.skel k :=
    (walkCalls _ _ _ c _ k).2 fun l x w => (walkCalls _ _ _ c _ k).1 hc l x (cut.walk l x w)
  have H' : Counts t' a pt J q d h n n' :=
    ⟨cut.caps _ _ _ _ _ H.caps, H.asks, calls H.only, calls H.peeks, calls H.own, calls H.part⟩
  obtain ⟨V, _, _, m, hm, runs⟩ := he (G.image fun c => c.1.point)
  have tie := toRun_tie H' μ hm G (fun c hc => mem_image_of_mem _ hc) cut.within E hE ψ hψ
  have run := runs S.Basis (toRun _ m J t') ψ hψ.le (toRun_sound H' op ho) (toRun_fit H' _)
  refine (cut.above _ (seen μ) ψ _ _ fun y => by split_ifs <;> simp).trans (add_le_add ?_ le_rfl)
  refine le_trans ?_ (tie.trans (ENNReal.ofReal_le_ofReal run))
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _
  rcases y with ⟨_ | x, s⟩
  · exact zero_le
  · exact le_rfl
end Common.Walk
