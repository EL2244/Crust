import ExactSeeds.SlotBatch.Proof.Joined.BesideShape
import ExactSeeds.SlotBatch.Proof.Joined.SignsPage
/-! # Beside corrupt parties too, openings decide which attempts give output, and the values are drawn afterwards -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Aside
open Classical Finset Function Common Setup Page Page.Data
open scoped ENNReal

theorem beside_le {D : Data} (lead salt) (ν : D.ν = none) {F : Right D.J D.h D.a → ℝ≥0∞}
    (hF : ∀ salts rid v, F v ≤ (D.named salts rid).top v) :
    mean (lawWith D.host (D.x.prepareBeside D.C lead salt) (Right.start D.J D.h D.a)) (fun r => F r.2) ≤
      D.top (Right.start D.J D.h D.a) := by
  have other {D : Data} {α : Type} {p : D.S.Caller α} (hp : Only Other p) : Bounds D.host D.top p fun _ => D.top := fun v =>
    hp.potential (Inv := fun _ => True) (Ψ := D.top) (fun _ _ _ _ _ _ => trivial) (fun _ v ok _ => other_le ok v) trivial
  have key (salts) : Bounds D.host D.top
      (call (R := D.S.Answers) (.inl (.inl (.name (D.x.name salts)))) >>= fun rid : D.S.E.Dg =>
        toAll (D.S.preparers D.x.y \ D.C) (.start · (D.x.name salts)) >>= tail D.C D.x lead (D.x.name salts) rid) fun _ => F := ?_
  · rw [prepare_eq]
    exact Bounds.bind (B' := fun _ => F) (other (.call (by exact trivial))) (fun _ => (other (.toAll fun _ _ => by exact trivial)).bind
      fun _ => (other (.toAll fun _ _ => by exact trivial)).bind fun _ => key _) _
  refine Bounds.bind (B := fun rid => (D.named salts rid).top) (fun v => ?_) fun rid =>
    Bounds.bind (B := fun _ => (D.named salts rid).top) (fun v => ?_) fun _ v => ?_
  · refine le_trans (mean_mono _ fun r hr => top_named ν _ _ _ ?_) (other (.call (by exact trivial)) v)
    rw [lawWith_call] at hr
    obtain ⟨y, hy, rfl⟩ := mem_under hr
    exact engine_hash (D := D) v.1 (.name (D.x.name salts)) v.2 y hy
  · exact Only.potential (ok := fun c => ∃ i, c = .inr (.start i (D.x.name salts))) (Inv := fun _ => True) (Ψ := (D.named salts rid).top)
      (.toAll fun j _ => ⟨j, rfl⟩) (fun _ _ _ _ _ _ => trivial)
      (fun _ v ⟨_, e⟩ _ => by subst e; exact start_le (D := D.named salts rid) rfl v) trivial
  · refine le_trans (mean_mono _ fun r _ => hF _ rid r.2) (other (D := D.named salts rid) ((late_tail ..).mono fun c l => ?_) v)
    rcases c with (_ | _) | c
    exacts [trivial, l, by cases c <;> first | exact l.elim | trivial]

theorem pageLaw : PageLaw := fun Γ G J h H E C cap a s hid k' set x lead salt k na fits => by
  refine ⟨fun r hr => not_not.1 ?_, fun V V₀ V₁ go => ?_⟩
  · let D : Data := ⟨Γ, G, J, h, H, E, C, cap, a, s, hid, x, k, na, k', 0, 0, 0, none, True, set, fits,
      fun _ _ _ => (mean_const ..).le, nofun, nofun⟩
    refine (mean_ind_eq_zero _ fun r : _ × Right J h a => ¬ Drawn J h H C cap s x r.2.2.1.2).1 (le_antisymm ?_ zero_le) r hr
    refine (beside_le (D := D) lead salt rfl (F := fun v => ind (¬ Drawn J h H C cap s x v.2.1.2)) fun salts rid v => ?_).trans
      ((top_start rfl).trans (mean_le _ fun _ _ => by split <;> rfl))
    by_cases c : (D.named salts rid).top v = ⊤
    · exact le_top.trans c.ge
    · exact (ind_neg (not_not.2 (drawn_of c))).le.trans zero_le
  · let D : Data := ⟨Γ, G, J, h, H, E, C, cap, a, s, hid, x, k, na, k', V, V₀, V₁, none, True, set, fits, go, nofun, nofun⟩
    exact (beside_le (D := D) lead salt rfl fun salts rid v => worth_le (D := D.named salts rid) v).trans (top_start rfl)
end ExactSeeds.SlotBatch.Joined.Proof.Aside
