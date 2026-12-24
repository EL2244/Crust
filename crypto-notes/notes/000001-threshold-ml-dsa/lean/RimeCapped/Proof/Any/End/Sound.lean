import RimeCapped.Proof.Any.End.Moves
import RimeCapped.Proof.Any.End.SoundDraw
/-! # Any T of N: the moves keep the invariant -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro)
open scoped ENNReal
variable {G : Sharing} {S : Source G} {g : Bytes → Out} {A : Mat} {shown : Key G} {c : Core.Call G} {u : Joint S} {T : Table}

theorem not_answered {s : Core.Stage} (h : ¬ Sent s) : s ≠ .answered := by rintro rfl; exact h (by simp [Sent])
theorem Sound.move (h : Sound g (u, T)) {x : Joint S × Table} (m : Move g A shown c u T x) : Sound g x := by
  have arm : ∀ m y, u.b.armed m = some y → ∃ y0, u.b.armed m = some y0 ∧ y.arm = y0.arm ∧ y.plan = y0.plan := fun _ y e => ⟨y, e, rfl, rfl⟩
  have ent {P : Name G → Prop} : ∀ k e, u.b.entries k = some e → ∃ e0, u.b.entries k = some e0 ∧ e.lead = e0.lead ∧
      (e.responded → e0.responded ∨ P k) := fun _ e he => ⟨e, he, rfl, .inl⟩
  cases m with
  | idle books src e =>
    exact ⟨h.loaded, h.table, fun n v hv => (h.drawn n v hv).trans_eq (e _).symm, h.team, h.member, h.met, h.unique, h.written, h.flagged,
      h.plan, h.lead, h.armed, h.responded⟩
  | hash y T' e =>
    exact ⟨e.loaded h.loaded, e.table h.table, h.drawn, h.team, h.member, fun m t z h1 h2 => List.mem_cons_of_mem _ (h.met m t z h1 h2),
      h.unique, h.written, h.flagged, h.plan, h.lead, h.armed, h.responded⟩
  | deal key =>
    exact ⟨h.loaded, h.table, h.drawn, h.team, h.member, h.met, h.unique, h.written, h.flagged, h.plan, h.lead, h.armed, h.responded⟩
  | lose =>
    exact ⟨h.loaded, h.table, h.drawn, h.team, h.member, h.met, fun l => (l rfl).elim, h.written, h.flagged, h.plan, h.lead, h.armed,
      h.responded⟩
  | draw i ℓ join keys k coins τ t _ r _ => exact h.draw keys k τ t (not_not.1 (not_or.1 r).2).2
  | put n v v' b hv ht s s' hb =>
    obtain rfl | ⟨e, r, he, rfl⟩ := hb
    · exact h.put hv ht (not_answered s) (fun _ => rfl) (fun _ => id) (fun _ _ _ _ _ _ f => (s' f).elim) arm ent
    · refine h.put hv ht (not_answered s) (fun _ => rfl) (fun _ => id) (fun _ _ _ _ _ _ f => (s' f).elim) arm fun k e' he' => ?_
      obtain ⟨rfl, rfl⟩ | ⟨-, h1⟩ := update_some he'
      exacts [⟨e, he, rfl, .inl⟩, ⟨e', h1, rfl, .inl⟩]
  | aim n aim z c' T' _ hz hc hT =>
    obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := aiming_some hz
    have s : ¬ Sent ({ z.v with stage := .shown } : Attempt G).stage := by simp [Sent]
    have := h.put (v' := { z.v with stage := .shown }) h1 rfl (by intro e; simp [e] at h2) (fun _ => rfl) (fun _ => id)
      (fun _ _ _ _ _ _ f => (s f).elim) arm ent
    exact this.aim (I := z.k.I) (update_self ..) s h3 h4 h5 h7 hc hT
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
theorem Sound.step {a : Rho × Mat} {img} {x : Joint S × Table} (h : Sound g x) {r} (hr : r ∈ (step a shown img c x).support) : Sound g r.2 :=
  h.move (move_of_mem h hr)
end RimeCapped.Any.End
