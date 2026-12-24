import MoulinCores.Witness.Engine.Honest.Drive
import MoulinCores.Witness.Engine.Honest.Turns
import MoulinCores.Proof.Engine.Wired.Values

/-! # One honest batch on the functionality, with its run written out -/
noncomputable section
namespace MoulinCores.Run.Honest
open Common Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Proof.Plain Drive
/-- `drives`, with the run written out. -/
theorem drivesWhole : ∀ (G : Setting) [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching) (hash : (z : G.Hash) → Hash.Ans G z) (P : G.Program)
  (rule : Rule G) (rid g : G.Dg) (n : ℕ) (y : G.Read → G.Entry) (s : G.Func) (B : G.Record) (w : G.H → G.Priv) (all : Bool),
  G.corrupt = ∅ → P.Shape X → P.Meets → P.targets = P.preparers → P.tail = 0 → Begun P rid n s B w g →
  let h := B.hand (s.streams B.req.prog rid)
  P.Values h → (∀ j ∈ P.preparers, P.allowed j (w j)) →
  (∀ e, (∀ j ∈ P.preparers, P.Stands h w e j) → P.Linked → P.gap h e = 0) →
  (∀ e, (∀ p, P.Checked p → e p = P.truth h w e p) → (∀ p, P.IsSum (.prog p) → ∃ m, e p = rule p m) →
    ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.pub (P.before (r + 1) e))) →
  (all = false → ∀ p S term ws cut b, P.role p = .sum S term ws cut b → ∀ (e : G.H → G.Replies) e',
    ∑ j ∈ S, P.privately j (P.own j h (w j)) (e j) (y (P.early j (Program.held j h.t))) p + P.summed h e' p = 0) →
  Meet all (lawWith (host X M hash) ((drive P rule rid n g).via (handOn y)) s) fun r =>
    ∀ j ∈ P.preparers, r.2.stand j n = .passed (resultOf P rid h (P.run h w r.1 P.depth) g j) := by
  intro G _ X M hash P rule rid g n y s₀ B₀ w all clean sh me tg short b h hv al gap test hz
  have u : Setup X P B₀ w := ⟨clean, sh, tg, short, b.record.2, fun j hj => (b.joined j hj).1⟩
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇⟩ := b.fresh
  have base : Base rid g n s₀ B₀ s₀ B₀ := ⟨b.record.1, ⟨rfl, rfl, rfl, rfl, f₆⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  rw [lawWith_via]
  change Meet all (lawWith (side X M hash y) _ s₀) _
  refine (forSet (Inv := fun D s => Base rid g n s₀ B₀ s B₀ ∧ s.made g = none ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .going rid 1 else .joined rid) (fun D j s _ hj hD ⟨i, i', k⟩ => .call ?_)
    ⟨base, b.digest, fun j hj => (b.joined j hj).2⟩).seq fun ⟨_, s₁⟩ ⟨i, i', k⟩ => ?_
  · rw [side_go ((k j hj).trans (if_neg hD)) i.record (i.joined u)]
    refine .pure ⟨⟨i.record, i.kept, i.same, i.others.1, fun l m x => (Drive.put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)),
      i.others.2.2⟩, i', fun l hl => (Drive.put_apply ..).trans ?_⟩
    by_cases x : l = j
    · simp [x]
    · simp [x, k l hl]
  have start : Within P rule rid g n y s₀ B₀ w (all = false) 0 0 ∅ 0 s₁ B₀ := by
    refine ⟨i, ⟨f₂, f₇, i'⟩, fun j hj => (k j hj).trans (by simp [hj]), fun _ _ _ => by omega, fun p _ => ⟨congrFun f₁ p, fun _ => rfl⟩, fun p c => ?_, fun _ _ _ _ c => by simp at c; omega,
      by simp [f₅], fun _ _ _ => rfl, fun _ _ _ _ _ _ z => absurd z (notMem_empty _), by simp [f₄],
      fun p S term ws cut b x c => ⟨0, by simp, by simp [f₄], fun _ => rfl, fun z => ?_⟩⟩
    · have := (sh.places p).1
      unfold Program.Fitted at this
      refine ⟨fun how ⟨S, φ, o⟩ => ?_, fun j v o _ => ?_, fun S term ws cut b o => ?_⟩ <;> rw [o] at this <;> omega
    · obtain rfl := subset_empty.1 z
      simp [(sum_senders sh x).2.2 rfl]
  refine (start.rounds u hz).seq fun ⟨e, s₂⟩ ⟨B₂, i₂⟩ => (i₂.enterAll u hz le_rfl).seq fun ⟨m, s₃⟩ ⟨B, i₃⟩ => ?_
  obtain ⟨-, -, -, t₄⟩ := i₃.true u me hv al gap test
  refine (forSet (Inv := fun D s => ∃ f, Base rid g n s₀ B₀ s { B with first := f } ∧ (f = none ∧ s.made g = none ∨ f = some (g, 0)) ∧
    ∀ j ∈ P.preparers, s.stand j n = if j ∈ D then .passed (resultOf P rid h (P.run h w e P.depth) g j) else .going rid (P.depth + 2))
    (fun D j s _ hj hD ⟨f, i, i', k⟩ => .call ?_) ⟨none, i₃.stage.2.1 ▸ i₃.base, .inl ⟨rfl, i₃.stage.2.2⟩, fun j hj => (i₃.stand j hj).trans (by simp [hj])⟩).seq
    fun ⟨_, s₄⟩ ⟨f, i, _, k⟩ => .ret fun j hj => (k j hj).trans (if_pos hj)
  rw [side_judge ((k j hj).trans (if_neg hD)) i.record (i.priv u hj) ⟨i.streams ▸ t₄ _ f, by rcases i' with ⟨rfl, x⟩ | rfl; exacts [x, rfl]⟩
    (by rcases i' with ⟨rfl, -⟩ | rfl <;> rfl)]
  refine .pure ⟨some (g, 0), ⟨by simp [Func.note], i.kept, i.same, fun r x => (update_of_ne x ..).trans (i.others.1 r x),
    fun l m x => (Drive.put_apply ..).trans ((if_neg fun z => x z.2).trans (i.others.2.1 l m x)), fun g' x => (update_of_ne x ..).trans (i.others.2.2 g' x)⟩,
    .inr rfl, fun l hl => (Drive.put_apply ..).trans ?_⟩
  by_cases x : l = j
  · have run : Record.run { B with first := f } (s₀.streams B₀.req.prog rid) (w j) = P.run h w e P.depth := i₃.run u _
    have hd : Record.hand { B with first := f } (s₀.streams B₀.req.prog rid) = h := i₃.base.hand_eq _
    have st : s.streams P rid = s₀.streams B₀.req.prog rid := i₃.base.prog u ▸ i.streams
    simp only [x, and_self, if_true, mem_insert_self, Record.result, st, run, hd, i₃.base.prog u]; rfl
  · simp [x, k l hl]

end MoulinCores.Run.Honest
