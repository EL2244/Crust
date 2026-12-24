import Glaze.Counted.Witness.Forward
/-! # Two blocks on a lane, and two pools of a set -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {κ : Count} {x : Party Γ.ρ} {S : Finset (Party Γ.ρ)} {id : Sid} {g : Config (counted Γ κ)}

theorem crew_eq {q} (bad : ∀ j, g.log.Corrupt j ↔ j ∈ S.erase x) (mem : x ∈ S) (a : g.shared id = some q) (s : q.set = S) : crew g id = {x} := ext fun j => by
  rw [mem_crew, mem_singleton]
  exact ⟨fun ⟨_, e, m, c⟩ => by cases a.symm.trans e; exact by_contra fun n => c ((bad j).2 (mem_erase.2 ⟨n, s ▸ m⟩)), fun e => e ▸ ⟨q, a, s ▸ mem, mt (bad _).1 (notMem_erase _ _)⟩⟩
theorem waits_iff {b p} (c : crew g id = {x}) (bnd : Bound g id b x) (none' : answer g id b x = none) (hp : (ledger g x).pools id = some p) : Waits g id b ↔ p.stage b ≠ .used := by
  simp only [Waits, Complete, Released, Dropped, c, mem_singleton, forall_eq, singleton_nonempty, none', bnd, show (g.state x).1.2.1.pools id = some p from hp]
  simp
theorem twoWait : TwoWait := fun Γ κ S B x id ad mem l0 l1 => leaves_iff.2 fun ⟨_, g⟩ u => by
  obtain ⟨k, d, K, u⟩ := reach_play u
  obtain ⟨g₁, u₁, u⟩ := via_seq u
  obtain ⟨g₂, u₂, u⟩ := via_seq u
  obtain ⟨g₃, u₃, u₄⟩ := via_seq u
  obtain ⟨a₁, ok, b₁, t₁, z₁⟩ := run_approving (notMem_erase x S) u₁
  have bad₁ (j) : g₁.log.Corrupt j ↔ j ∈ S.erase x := a₁.later.2.1 ▸ first_corrupt
  have room : κ.Room ((tally g₁ x).marks S) := t₁ ▸ fun _ => ad.2.2.2.2.2.2
  obtain ⟨a₂, r₂⟩ := run_tossing a₁.later.1 bad₁ ad mem (z₁ ▸ rfl) (b₁ ▸ rfl) u₂
  rw [if_pos room] at r₂
  obtain ⟨⟨t, l₂⟩, t₂, q, q₁, q₂, -⟩ := r₂
  have h₂ := a₂.honest (mt (bad₁ x).1 (notMem_erase x S))
  have p₂ : (ledger g₂ x).pools id = some { set := S, order := B, tag := some t } := l₂ ▸ update_self ..
  obtain ⟨n₃, o₃, t₃, v, l₃⟩ := run_binding a₂.later.1 h₂ p₂ nofun (l0.trans l1) rfl (l₂ ▸ ok) (by
    rw [t₂]; split_ifs with c
    exacts [.inl (mem_insert_self ..), .inr ⟨c, room⟩]) u₃
  have a₃ := (ran_binding a₂.later.1 h₂ u₃).1
  have f₃ : id ∈ (tally g₃ x).flags := ((a₃.later.1.own x (a₃.honest h₂)).bound id 0 n₃).1
  obtain ⟨n₄, -, t₄, v', l₄⟩ := run_binding a₃.later.1 (a₃.honest h₂) ((congrFun l₃ id).trans (update_self ..)) (Option.some_ne_none t) l1 (by simp [spent, update_of_ne l0.ne', Pending]) (o₃ ▸ l₂ ▸ ok) (.inl f₃) u₄
  have a₄ := (ran_binding a₃.later.1 (a₃.honest h₂) u₄).1
  obtain ⟨q', z, s, -⟩ := ((a₃.trans a₄).grows id).2 q q₁
  have c := crew_eq (fun j => (a₂.later.2.trans (a₃.trans a₄).later.2).1 ▸ bad₁ j) mem z (s.trans q₂)
  have none' (b) : answer g id b x = none := by
    show (tally g x).answered id b = none
    rw [t₄, if_pos f₃, t₃, t₂, t₁]; split_ifs <;> rfl
  have p₄ := (congrFun l₄ id).trans (update_self ..)
  refine ⟨(waits_iff c n₄ (none' _) p₄).2 (by simp [spent]), (waits_iff c (a₄.bound _ _ n₃) (none' _) p₄).trans ?_⟩
  simp [spent, update_of_ne l0.ne, l0.ne, Pending]
theorem twoPools : TwoPools := fun Γ κ S B x id id' ad mem ne one => leaves_iff.2 fun ⟨_, g⟩ u => by
  obtain ⟨k, d, K, u⟩ := reach_play u
  obtain ⟨g₁, u₁, u⟩ := via_seq u
  obtain ⟨g₂, u₂, u⟩ := via_seq u
  obtain ⟨g₃, u₃, u⟩ := via_seq u
  obtain ⟨g₄, u₄, u₅⟩ := via_seq u
  obtain ⟨a₁, ok, b₁, t₁, z₁⟩ := run_approving (notMem_erase x S) u₁
  have bad₁ (j) : g₁.log.Corrupt j ↔ j ∈ S.erase x := a₁.later.2.1 ▸ first_corrupt
  have room : κ.Room 0 := fun _ => ad.2.2.2.2.2.2
  have full : κ.Room 1 ↔ ¬ κ.limits := by simp [Count.Room, one]
  obtain ⟨a₂, r₂⟩ := run_tossing a₁.later.1 bad₁ ad mem (z₁ ▸ rfl) (b₁ ▸ rfl) u₂
  rw [if_pos (t₁ ▸ room)] at r₂
  obtain ⟨⟨t, l₂⟩, t₂, q, q₁, q₂, q₃⟩ := r₂
  have bad₂ (j) : g₂.log.Corrupt j ↔ j ∈ S.erase x := a₂.later.2.1 ▸ bad₁ j
  have nb : (ledger g₂ x).pools id' = none := by rw [l₂]; exact (update_of_ne ne.symm ..).trans (b₁ ▸ rfl)
  obtain ⟨a₃, r₃⟩ := run_tossing a₂.later.1 bad₂ ad mem (((a₂.grows id').1 (z₁ ▸ rfl)).resolve_right ne.symm) nb u₃
  have h₃ := a₃.honest (mt (bad₂ x).1 (notMem_erase x S))
  obtain ⟨a₄, -⟩ := ran_binding a₃.later.1 h₃ u₄
  obtain ⟨a₅, stay⟩ := ran_binding a₄.later.1 (a₄.honest h₃) u₅
  have late := a₄.trans a₅
  have bad (j) : g.log.Corrupt j ↔ j ∈ S.erase x := (a₃.later.2.trans late.later.2).1 ▸ bad₂ j
  have shown {i p} (a : g₃.shared i = some p) (s : p.set = S) (t : p.tossed ≠ none) : crew g i = {x} ∧ TossShown g i ∧ OfSet g i S :=
    have ⟨p', z, s', _, t'⟩ := (late.grows i).2 p a; have c := crew_eq bad mem z (s'.trans s); ⟨c, ⟨c ▸ singleton_nonempty x, p', z, t' t⟩, p', z, s'.trans s⟩
  obtain ⟨q', z, s, -, q₄⟩ := (a₃.grows id).2 q q₁
  obtain ⟨c, tossed, ofSet⟩ := shown z (s.trans q₂) (q₄ q₃)
  have m₂ : (tally g₂ x).marks S = if κ.early then 1 else 0 := by rw [t₂, t₁]; split_ifs <;> simp [Tally.mark]
  have f₂ : κ.early → id ∈ (tally g₂ x).flags := fun e => by rw [t₂, if_pos e]; exact mem_insert_self ..
  have bind {p} (hp : (ledger g₃ x).pools id = some p) (e : p = { set := S, order := B, tag := some t }) (ap : (ledger g₃ x).approved 0 ≠ none)
      (r : id ∈ (tally g₃ x).flags ∨ ¬ κ.early ∧ κ.Room ((tally g₃ x).marks S)) := run_binding a₃.later.1 h₃ hp (e ▸ nofun) (e ▸ ad.2.2.2.2.1) (e ▸ rfl) ap (e ▸ r) u₄
  have complete {i} (c : crew g i = {x}) (b : Bound g i 0 x) : Complete g i 0 := ⟨c ▸ singleton_nonempty x, fun j m => mem_singleton.1 (c ▸ m) ▸ b⟩
  by_cases r : κ.Room ((tally g₂ x).marks S)
  · rw [if_pos r] at r₃
    obtain ⟨⟨t', l₃⟩, t₃, p, p₁, p₂, p₃⟩ := r₃
    obtain ⟨c', tossed', ofSet'⟩ := shown p₁ p₂ p₃
    obtain ⟨n₄, o₄, t₄, v, l₄⟩ := bind (by rw [l₃]; exact (update_of_ne ne ..).trans (l₂ ▸ update_self ..)) rfl (l₃ ▸ l₂ ▸ ok) (by
      rw [t₃]; split_ifs with e
      exacts [.inl (mem_insert_of_mem (f₂ e)), .inr ⟨e, r⟩])
    have first := complete c (a₅.bound _ _ n₄)
    refine ⟨tossed, first, iff_of_true tossed' (by rw [m₂] at r; split_ifs at r with e; exacts [.inr (full.1 r), .inl e]), ⟨fun second l => ?_, fun l => complete c' ?_⟩⟩
    · have := late.later.1.few l S (X := {id, id'}) (by rintro _ (rfl | rfl); exacts [⟨ofSet, (late.later.1.led first.led).1⟩, ⟨ofSet', (late.later.1.led second.led).1⟩])
      rw [Set.encard_pair ne, one] at this
      exact absurd this (by decide)
    · refine (run_binding (p := { set := S, order := B, tag := some t' }) a₄.later.1 (a₄.honest h₃) (by rw [l₄, update_of_ne ne.symm, l₃]; exact update_self ..) nofun ad.2.2.2.2.1 rfl
        (o₄ ▸ l₃ ▸ l₂ ▸ ok) (or_iff_not_imp_left.2 fun n => ⟨fun e => n ?_, fun c => (l c).elim⟩) u₅).1
      exact ((a₄.later.1.own x (a₄.honest h₃)).pool id' _ (by rw [show (side g₄ x).books = _ from l₄, update_of_ne ne.symm, l₃]; exact update_self ..)).2.2.2.1 e
  · rw [if_neg r] at r₃
    have ⟨e, l⟩ : κ.early ∧ κ.limits := by rw [m₂] at r; split_ifs at r with e; exacts [⟨e, not_not.1 (mt full.2 r)⟩, (r room).elim]
    obtain ⟨n₄, -, -, v, l₄⟩ := bind (r₃.1 ▸ l₂ ▸ update_self ..) rfl (r₃.1 ▸ l₂ ▸ ok) (.inl (r₃.2 ▸ f₂ e))
    have n₄' : (ledger g₄ x).pools id' = none := by rw [l₄, update_of_ne ne.symm, r₃.1, nb]
    have none' (j) (f : id' ∈ (side g j).tally.flags) (hj : j ∈ crew g id') : False := by
      obtain ⟨_, -, -, hb⟩ := mem_crew.1 hj
      refine (late.later.1.own j hb).flagged id' f ?_
      by_cases n : j = x
      · subst n; exact (congrFun (congrArg Ledger.pools (stay n₄')) id').trans n₄'
      · show (g.state j).1.2.1.pools id' = none
        rw [late.others j n, a₃.others j n, a₂.others j n, a₁.others j n]; rfl
    exact ⟨tossed, complete c (a₅.bound _ _ n₄), iff_of_false (fun s => have ⟨j, m, f⟩ := (late.later.1.shown e s).1; none' j f (mem_of_min m)) (by simp [e, l]),
      iff_of_false (fun s => have ⟨j, m, f⟩ := (late.later.1.led s.led).1; none' j f (mem_of_min m)) (by simp [l])⟩

end Glaze.Game.Joined.Counted
