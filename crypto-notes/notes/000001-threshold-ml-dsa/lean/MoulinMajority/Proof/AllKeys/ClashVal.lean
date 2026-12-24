import Moulin.Proof.Signer.Whole.TopClash
import MoulinMajority.Proof.AllKeys.ClashNest
open Common.Hop
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Function Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
open scoped ENNReal

section
variable {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ))
theorem val_le_inv (Inv : σ → Prop) (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) {fin fin' : α → σ → ℝ≥0∞}
    (hf : ∀ a s, Inv s → fin a s ≤ fin' a s) : ∀ (p : Prog Q R α) s, Inv s → val h fin p s ≤ val h fin' p s := by
  intro p
  induction p with
  | ret a => intro s hs; simp only [val_ret]; exact hf a s hs
  | draw q k ih => intro s hs; simp only [val_draw]; exact avg_mono' q fun b => ih b s hs
  | ask x k ih =>
    intro s hs; simp only [val_ask]
    exact avg_le_avg fun r hr => ih r.1 r.2 (keep x s hs r hr)
theorem val_add (fin fin' : α → σ → ℝ≥0∞) : ∀ (p : Prog Q R α) s,
    val h (fun a s => fin a s + fin' a s) p s = val h fin p s + val h fin' p s := by
  intro p
  induction p with
  | ret a => intro s; simp only [val_ret]
  | draw q k ih => intro s; simp only [val_draw, ih, avg_add']
  | ask x k ih => intro s; simp only [val_ask, ih, avg_add']
theorem val_const (c : ℝ≥0∞) : ∀ (p : Prog Q R α) s, val h (fun _ _ => c) p s = c := by
  intro p
  induction p with
  | ret a => intro s; simp only [val_ret]
  | draw q k ih => intro s; simp only [val_draw, ih, avg_const']
  | ask x k ih => intro s; simp only [val_ask, ih, avg_const']
end

def Consistent (g : (z : Ora) → z.Ans) (L : Seen Ora.Ans) : Prop := ∀ a ∈ L, a.2 = g a.1
theorem serve_log {β : Type} (g : (z : Ora) → z.Ans) (p : X β) : ∀ L, Consistent g L →
    ∀ r ∈ (fixed g (p.serve (logger Up.watched) L)).support, Consistent g r.2 ∧ L ⊆ r.2 ∧ r.1 ∈ (fixed g p).support := by
  induction p with
  | ret a =>
    intro L hL r hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨hL, fun _ h => h, (PMF.mem_support_pure_iff ..).2 rfl⟩
  | draw q k ih =>
    intro L hL r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨c, s, m⟩ := ih b L hL r hr
    exact ⟨c, s, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, m⟩⟩
  | ask z k ih =>
    intro L hL r hr
    have hL' : Consistent g (if Up.watched z then ⟨z, g z⟩ :: L else L) := by
      split_ifs
      · rintro a (_ | ⟨_, ha⟩)
        · rfl
        · exact hL a ha
      · exact hL
    obtain ⟨c, s, m⟩ := ih (g z) _ hL' r hr
    refine ⟨c, fun a ha => s ?_, m⟩
    split_ifs
    · exact List.mem_cons_of_mem _ ha
    · exact ha
theorem fst_serve {β : Type} (watch : Ora → Bool) (p : X β) : ∀ L, Prod.fst <$> p.serve (logger watch) L = p := by
  induction p with
  | ret a => intro L; rfl
  | draw q k ih => intro L; exact congrArg _ (funext fun b => ih b L)
  | ask z k ih => intro L; exact congrArg _ (funext fun y => ih y _)
end MoulinMajority.AllKeys
