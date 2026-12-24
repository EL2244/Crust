import MoulinHelped.Proof.LinkFindSmall
import MoulinHelped.Proof.LinkFindSound
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Empty
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch MoulinHelped.ByteBlame.Finding
open Common.Hop (noDraw_call)
variable {G : Setup} {α : Type} {k : Kit G} {g : Fix'} {N : ℕ}
theorem al_any (p : Marked G α) : ∀ τ, Al k g N (fun _ _ => True) p τ := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q f ih => exact fun τ b _ => ih b τ
  | ask x f ih => exact fun τ r _ => ih _ _
theorem oddsM_mono (B : (Party G → Bytes) → Marked G α) {P P' : α → Flagged G × Ledger G → Prop} (u : ∀ a τ, P a τ → P' a τ) :
    oddsM k g N B P ≤ oddsM k g N B P' := (oddsM_or k g N B (P₂ := fun _ _ => False) fun a τ h => .inl (u a τ h)).trans_eq (by
  rw [show oddsM k g N B (fun _ _ => False) = 0 from
    (congrArg _ (funext fun _ => Al.zero ((al_any _ _).mono fun _ _ _ => id))).trans (Hop.Key.avg_const ..), add_zero])
theorem widen_few (q : Selector G) (W : List (Party G)) (key : KeyInfo) (K : ℕ) (T : Finset ℕ) :
    Find.Few (Task.batch (q.widen key.committee W).1.toFinset key ⟨K, (q.widen key.committee W).2.1, (q.widen key.committee W).2.2, T⟩) := by
  unfold Selector.widen; dsimp only; split_ifs with c
  exacts [Find.few_plain rfl, Find.few_of (by omega)]

end MoulinHelped.ByteBlame.Road.Empty
