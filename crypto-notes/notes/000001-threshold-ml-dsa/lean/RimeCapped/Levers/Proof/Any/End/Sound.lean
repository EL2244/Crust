import RimeCapped.Levers.Proof.Any.End.Moves
import RimeCapped.Levers.Proof.Any.End.SoundDraw
/-! # Any T of N: the moves keep the invariant -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro hro_some hro_none mem_hro Loaded ball)
open Levers.End (Tidy fill fill_off len_input ball_update)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {shown : Key G} {c : Core.Call G} {u : Joint S} {T : Table}

theorem not_answered {s : Core.Stage} (h : ¬ Sent s) : s ≠ .answered := by rintro rfl; exact h (by simp [Sent])
theorem Sound.move (h : Sound (u, T)) {x : Joint S × Table} (m : Move shown c u T x) : Sound x := by
  have arm : ∀ m y, u.b.armed m = some y → ∃ y0, u.b.armed m = some y0 ∧ y.arm = y0.arm ∧ y.plan = y0.plan := fun _ y e => ⟨y, e, rfl, rfl⟩
  have ent {P : Name G → Prop} : ∀ k e, u.b.entries k = some e → ∃ e0, u.b.entries k = some e0 ∧ e.lead = e0.lead ∧
      (e.responded → e0.responded ∨ P k) := fun _ e he => ⟨e, he, rfl, .inl⟩
  cases m with
  | idle books src e =>
    exact ⟨h.loaded, h.table, fun n v hv => (h.drawn n v hv).trans_eq (e _).symm, h.team, h.member, h.written, h.flagged,
      h.plan, h.lead, h.armed, h.responded⟩
  | hash y T' e =>
    exact ⟨e.loaded h.loaded, e.table h.table, h.drawn, h.team, h.member,
      fun z hz => ⟨List.mem_cons_of_mem _ (h.written z hz).1, (h.written z hz).2⟩, h.flagged, h.plan, h.lead, h.armed, h.responded⟩
  | deal key =>
    exact ⟨h.loaded, h.table, h.drawn, h.team, h.member, h.written, h.flagged, h.plan, h.lead, h.armed, h.responded⟩
  | lose =>
    exact ⟨h.loaded, h.table, h.drawn, h.team, h.member, h.written, h.flagged, h.plan, h.lead, h.armed, h.responded⟩
  | draw i ℓ join keys k o t _ r => exact h.draw keys k _ t o (not_not.1 (not_or.1 r).2).2
  | put n v v' b hv ht s s' _ hb =>
    obtain rfl | ⟨e, r, he, rfl⟩ := hb
    · exact h.put hv ht (not_answered s) (fun _ => rfl) (fun _ => id) (fun _ _ _ _ _ _ f => (s' f).elim) arm ent
    · refine h.put hv ht (not_answered s) (fun _ => rfl) (fun _ => id) (fun _ _ _ _ _ _ f => (s' f).elim) arm fun k e' he' => ?_
      obtain ⟨rfl, rfl⟩ | ⟨-, h1⟩ := update_some he'
      exacts [⟨e, he, rfl, .inl⟩, ⟨e', h1, rfl, .inl⟩]
  | fail n v v' hv ht s s' =>
    have k := h.put (b := u.b) hv ht (not_answered s) (fun _ => rfl) (fun _ => id) (fun _ _ _ _ _ _ f => (s' f).elim) arm ent
    exact ⟨k.loaded, k.table, k.drawn, k.team, k.member, k.written, k.flagged, k.plan, k.lead, k.armed, k.responded⟩
  | aim n aim z q coins p os _ hz hp => exact h.aim (aimedAt_some hz).1 q coins os fun w hw => (hp w hw).2
  | flag n x _ hx =>
    obtain ⟨h1, h2, ⟨m, h3, h4⟩, h5⟩ := member_some hx
    generalize flagOf x.2.2.1.1 x.2.1.val n.1 = β
    refine h.put (v' := { x.1 with stage := if β then .flagged else .done }) h1 rfl (by rw [h2]; nofun) (fun _ => rfl)
      (fun y hy => ?_) (fun m' t z e a hn s all => ?_) arm ent
    · split_ifs
      exacts [List.mem_cons_of_mem _ hy, hy]
    · obtain ⟨w, hw, e'⟩ := (h.member m' t e).2 n hn
      cases h1.symm.trans hw; cases h3.symm.trans e'; cases h4.symm.trans e; cases h5.symm.trans a
      have hβ : β := by cases β; exacts [by simp [Sent] at s, rfl]
      rw [if_pos ⟨hβ, fun l hl => all (l, x.2.1.num l) ⟨mem_of_mem_erase hl, rfl⟩ fun e => ne_of_mem_erase hl (congrArg Prod.fst e)⟩]
      exact List.mem_cons_self
  | respond n x e z _ hx he hz =>
    obtain ⟨h1, h2, -⟩ := member_some hx
    refine h.put (v' := { x.1 with stage := .answered }) h1 rfl (by rw [h2]; nofun) (fun i => ?_) (fun _ => id)
      (fun m t y e a _ _ all => h.flagged m t y e a fun k hk => ?_) (fun m y e => ?_) fun k e' he' => ?_
    · by_cases e : i = n.1
      · subst e; simp only [answeredBox, update_self]; rfl
      · exact congrArg Books.att (update_of_ne e _ _)
    · by_cases e : k = n
      · subst e; exact ⟨x.1, h1, by rw [h2]; simp [Sent]⟩
      · exact all k hk e
    · cases z with
      | none => exact arm m y e
      | some z =>
        obtain ⟨rfl, rfl⟩ | ⟨-, h3⟩ := update_some e
        exacts [⟨z.1, hz z rfl, rfl, rfl⟩, arm m y h3]
    · obtain ⟨rfl, rfl⟩ | ⟨-, h3⟩ := update_some he'
      exacts [⟨e.1, ready_some _ he, rfl, fun _ => .inr ⟨rfl, rfl⟩⟩, ⟨e', h3, rfl, .inl⟩]
theorem Sound.step (hp : Tidy G.ρ) {a : Rho × Mat} {img} {x : Joint S × Table} (h : Sound x) {r} (hr : r ∈ (step a shown img c x).support) : Sound r.2 :=
  h.move (move_of_mem hp h hr)
end RimeCapped.Levers.Any.End
