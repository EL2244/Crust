import SeedEngine.Witness.GameDigest
import SeedEngine.Statement.Agree
/-! # Control in the game: agreement can fail

If the pads of Verdict read the name in place of the last digest, the trace of the coordinator that splits a reply never agrees. -/
noncomputable section
namespace SeedEngine.Witness.Digest
open Common Finset Function Classical Setting Proof.Promise Witness.Small
open scoped ENNReal

/-- The claim on agreement for a variant of the engine. -/
def AgreeWith (V : (G : Setting) → [G.Chosen] → G.Profile → Engine G) : Prop :=
  ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    mean ((realWith X (V G X)).law (watched A)) (fun t => ind (¬ t.log.Agrees X t.taken)) ≤ .ofReal (bound X N k link)

theorem agreeWith_engine : AgreeWith (fun _ _ X => engine X) ↔ Agree := Iff.rfl

theorem runs_watch {α : Type} {eng : Engine G} {c : G.Call} {f : Call.Ans G c → Prog G.Call (Call.Ans G) α} {l : G.Trace} {s T Q} :
    Runs eng (Prod.snd <$> (call c >>= f).serve (fun c (l : G.Trace) => (fun a => (a, ⟨c, a⟩ :: l)) <$> call c) l) s T Q ↔
      Ends (eng c s) T fun r T' => Runs eng (Prod.snd <$> (f r.1).serve
        (fun c (l : G.Trace) => (fun a => (a, ⟨c, a⟩ :: l)) <$> call c) (⟨c, r.1⟩ :: l)) r.2 T' Q := Iff.rfl

theorem apart {x : Name} {rid : G.Dg} {o₁ o₂ : G.Result} {n₁ n₂ : ℕ} {l : G.Log} {took} (h₁ : n₁ = 1) (h₂ : n₂ = 1)
    (ne : o₁.shown () ≠ o₂.shown ()) : ¬ Log.Agrees (G := G) (⟨.inl (.result 2 1), some o₂⟩ :: ⟨.inl (.result 1 1), some o₁⟩ ::
      ⟨.inl (.start 2 x 0), some (rid, n₂)⟩ :: ⟨.inl (.start 1 x 0), some (rid, n₁)⟩ :: l) X took := fun h => by
  subst h₁ h₂
  exact ne (h.shown rid ⟨P, x.salt, fun _ _ => x.source⟩ 1 o₁ 2 o₂ ⟨1, 1, x, 0, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
    ⟨1, x, 0, .tail _ (.tail _ (.tail _ (.head _))), .tail _ (.head _)⟩ ⟨1, x, 0, .tail _ (.tail _ (.head _)), .head _⟩ () rfl)

theorem splits (t : G.Table) : Runs (noDigest G X) (watched attack) (begin t) (fun _ => none) fun l _ _ => ¬ l.log.Agrees X l.taken := by
  refine runs_watch.2 (other rfl (ends_fix ?_))
  refine runs_watch.2 (other rfl (ends_draw (by decide) rfl fun a => ?_))
  refine runs_watch.2 (other rfl (ends_draw (by decide) rfl fun b => ?_))
  refine runs_watch.2 (other rfl (ends_start rfl (fits (by decide) _ _ _) fun rid T₁ h₁ _ => ?_))
  refine runs_watch.2 (other rfl (ends_start rfl (fits (by decide) _ _ _) fun rid' T₂ h₂ g₂ => ?_))
  obtain rfl := g₂.eq h₁ h₂
  refine runs_watch.2 (join_step rfl rfl rfl (macs t rid').1 fun _ _ _ => ?_)
  refine runs_watch.2 (join_step rfl rfl rfl (macs t rid').2 fun _ _ _ => ?_)
  refine runs_watch.2 (reply_step rfl rfl rfl fun v₁ _ n₁ l₁ e₁ => ?_)
  refine runs_watch.2 (reply_step rfl rfl rfl fun v₂ _ n₂ l₂ e₂ => ?_)
  subst n₁
  refine runs_watch.2 (verdict_step rfl rfl l₁ ?_ fun o₁ _ k₁ => ?_)
  · refine (congrArg₂ (· + ·) ?_ (toward_flat (t := t) (w := 1) rfl (by decide)).1).trans (neg_add_cancel _)
    simp only [told]
    rw [if_pos (by simp)]
    rw [← n₂]
    exact (toward_flat (t := t) (w := 1) rfl (by decide)).2
  refine runs_watch.2 (verdict_step rfl rfl l₂ ?_ fun o₂ _ k₂ => ?_)
  · refine (congrArg₂ (· + ·) ?_ (toward_flat (t := t) (w := 2) rfl (by decide)).2).trans (add_neg_cancel _)
    simp only [told]
    rw [if_pos (by simp)]
    rw [n₂]
    exact (toward_flat (t := t) (w := 2) rfl (by decide)).1
  refine runs_watch.2 (other rfl (ends_result ?_))
  refine runs_watch.2 (other rfl (ends_result ?_))
  refine apart ?_ ?_ fun k => zero_ne_one (e₁.symm.trans ((k₁.symm.trans k).trans (k₂.trans e₂)))
  all_goals simp [Trace.drawn]

/-- **With no digest in the pads of Verdict the claim on agreement fails.** -/
theorem disagree : ¬ AgreeWith noDigest := fun k => by
  obtain ⟨N, n, b, one, res, lt⟩ := control.small
  have a := k G control.setting X matching control.profile n 0 one res (.inr control.unlinked) _ attack N b
  have c : 1 ≤ mean ((realWith X (noDigest G X)).law (watched attack)) fun t => ind (¬ t.log.Agrees X t.taken) := by
    rw [Env.mean_law]
    refine le_mean _ fun u hu => le_mean _ fun r hr => (ind_pos ?_).ge
    obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
    exact (splits t).support r hr
  exact absurd (c.trans a) (not_le.2 (ENNReal.ofReal_lt_one.2 (lt.trans (by norm_num))))

end SeedEngine.Witness.Digest
