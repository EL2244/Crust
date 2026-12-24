import MoulinMajority.Proof.LinkKeepField
import MoulinMajority.WithoutKeyFile.Proof.Approvals.WireInv
import MoulinMajority.WithoutKeyFile.Proof.Approvals.WireLogic
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Linking (passAt)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {I : GameState G → Prop} {s : Wires G} {z : GameState G}

abbrev Steps (o : Oracles) (I : GameState G → Prop) : Prop := ∀ x z y z', I z → Does o x z y z' → I z' ∧ Moved x z y z'
theorem wp_roster (ok : k.Ok) (i : Tied o h I s z) (ρ data) : Wp o h (MoulinMajority.act k (.committee ρ data)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.committee ρ data) (s, z) r (s', z') := by
  refine wp_get (wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) ?_)
  rintro _ rfl
  refine wp_need ⟨i, rfl, rfl, rfl⟩ fun u => wp_set (wp_pure ⟨?_, rfl, rfl, rfl⟩)
  refine inv_same i i.core .refl rfl (List.subset_cons_self ..) ⟨?_, .cons (fun x m => ⟨(u.2.2.2.2.1 x m).1.symm, (u.2.2.2.2.1 x m).2.symm⟩) i.rosters.2⟩ rfl
  intro x m
  rcases List.mem_cons.1 m with rfl | m
  · have := Linking.Keep.card_on ok.1 ρ
    exact ⟨rfl, by show data.length < _; rw [u.2.1]; omega⟩
  · exact i.rosters.1 x m
theorem wp_outside (i : Tied o h I s z) (j ct y a b lo hi) : Wp o h (MoulinMajority.act k (.outside j ct y a b lo hi)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.outside j ct y a b lo hi) (s, z) r (s', z') := by
  refine wp_get (wp_then (sure := True) (U := fun _ => True) ?_ (fun n => (n trivial).elim) fun x _ => ?_)
  · cases y <;> exact (still_hash _ _).mono fun _ _ => trivial
  refine wp_need ⟨i, ⟨rfl, rfl⟩, rfl⟩ fun u => wp_set (wp_still (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => ?_)
  exact ⟨inv_same i i.core .refl rfl (fun _ => id) i.rosters rfl, ⟨rfl, rfl⟩, rfl⟩
theorem wp_hedge (i : Tied o h I s z) (y n) : Wp o h (MoulinMajority.act k (.hedge y n)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.hedge y n) (s, z) r (s', z') :=
  wp_then (sure := True) still_sec' (fun n => (n trivial).elim) fun _ _ => wp_pure ⟨i, ⟨rfl, rfl⟩, rfl⟩
theorem wp_refused (i : Tied o h I s z) (c j) : Wp o h (MoulinMajority.act k (.refused c j)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.refused c j) (s, z) r (s', z') := by
  have same (r) : Tied o h I s z ∧ Wrote o h (.refused c j) (s, z) r (s, z) := ⟨i, ⟨rfl, rfl⟩, rfl⟩
  refine wp_get ?_
  split
  swap; · exact wp_fail (same _)
  exact wp_need (same _) fun _ => wp_still (sure := True) (U := fun _ => True) (still_map (still_mapM' (fun _ => by exact still_sec') _))
    (fun n => (n trivial).elim) fun _ _ => same _
theorem wp_stop (C : Steps o I) (i : Tied o h I s z) (c) : Wp o h (MoulinMajority.act k (.abort c)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.abort c) (s, z) r (s', z') := by
  refine wp_get ?_
  split
  swap; · exact wp_fail ⟨i, ⟨rfl, rfl⟩, .inl rfl⟩
  rename_i l m
  refine wp_need ⟨i, ⟨rfl, rfl⟩, .inl rfl⟩ fun _ => wp_modify (wp_down fun y z' a => ?_)
  have j := inv_close i m
  have e : Tied o h I { s with links := s.links.set c { l with isOpen := false } } z' ∧ z'.2 = z.2 := by
    rcases a with rfl | ⟨e, y, d⟩
    · exact ⟨j, rfl⟩
    · obtain ⟨u, v, w⟩ := C _ _ _ _ i.core d
      exact ⟨inv_same j u (holds_of v w) rfl (fun _ => id) j.rosters rfl, w⟩
  split
  exacts [wp_pure ⟨e.1, ⟨rfl, e.2⟩, .inr ⟨l, m, rfl⟩⟩, wp_fail ⟨e.1, ⟨rfl, e.2⟩, .inr ⟨l, m, rfl⟩⟩]
theorem late_length (z : GameState G) : (late z).length = z.2.runs.length := List.length_map _
theorem early_length (z : GameState G) : (early z).length = z.1.runs.length := List.length_map _
theorem rho_keep {z' : GameState G} {l : Link G} (r : Rides z l) (u : ∀ v, runAt z l.runBelow = some v → runAt z' l.runBelow = some v) :
    rhoSeen z' l = rhoSeen z l := by
  obtain ⟨d, e, -⟩ := r.run
  have e' := u _ e
  unfold rhoSeen
  revert e e'
  cases l.runBelow with
  | inl => intros; rfl
  | inr x => intro e e'; simp only [runAt, Sum.elim_inr] at e e' ⊢; rw [e, e']
theorem set_last {α : Type} (L : List α) (a b : α) : (L ++ [a]).set L.length b = L ++ [b] := by simp
theorem wp_wave (C : Steps o I) (i : Tied o h I s z) (c data) : Wp o h (MoulinMajority.act k (.sign c data)) s z fun r s' z' =>
    Tied o h I s' z' ∧ Wrote o h (.sign c data) (s, z) r (s', z') := by
  have no : Tied o h I s z ∧ Wrote o h (.sign c data) (s, z) none (s, z) := ⟨i, rfl, rfl, fun _ _ => rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  refine wp_get ?_
  split
  swap; · exact wp_fail no
  rename_i l m
  split
  swap; · exact wp_fail no
  rename_i rid ts msg e E
  obtain ⟨E₁, E₂⟩ := Prod.mk.inj E
  refine wp_need no fun _ => wp_down ?_
  rintro y z₁ ⟨y₁, -, rfl⟩
  refine wp_down fun said z' d => ?_
  obtain ⟨u, v₁, v₂, v⟩ := C _ _ _ _ i.core d
  rcases v with ⟨n, rfl⟩ | ⟨⟨b, rfl⟩, j, D, w₁, w₂, w₃, w₄⟩
  · split
    exacts [(n ⟨_, rfl⟩).elim, wp_fail no]
  have ml := List.mem_of_getElem? m
  have r := i.rides l ml
  obtain ⟨D', r₁, r₂, -⟩ := r.run
  rw [E₂] at r₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (w₁.symm.trans r₁))
  have H : Holds z₁ z' := ⟨fun a x e => by
    cases a with
    | inl a => simpa [runAt, v₁] using e
    | inr a => simp only [runAt, Sum.elim_inr, w₃] at e ⊢; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e],
    fun _ m _ => v₁ ▸ m, v₂⟩
  have tr : l.task.attempts ≠ 0 := by
    have := (i.reads l ml).1
    rw [r₂] at w₂; revert w₂ this
    generalize l.task = t
    rcases t with _ | ⟨S, key, ⟨K, k, w⟩⟩ | _ <;> simp [Task.attempts, Task.Ok] <;> omega
  have n0 : l.n ≠ 0 := fun e => by have := (r.zero e).2; rw [E₂] at this; cases this
  refine wp_then (sure := True) (still_hash _ _) (fun n => (n trivial).elim) fun dg _ => wp_set ?_
  refine wp_put (U := fun _ => True) _ _ _ (fun _ _ => still_message _ _) fun y' b op _ _ _ => ⟨?_, rfl, v₂, fun l₁ m₁ => ?_, .inr ⟨rfl, ?_⟩⟩
  · refine inv_push i u H (set_last ..) rfl rfl ?_ ⟨⟨⟨D.task, { request := (ts.tail.map (·.val), msg) } :: D.past⟩, ?_, r₂, fun _ e => (tr e).elim⟩, fun _ e => (tr e).elim, fun e => (tr e).elim,
      fun e => (n0 e).elim, r.rid⟩ ((i.reads l ml).keep (fun _ => id) (v₂ ▸ fun _ => id) rfl rfl rfl)
    · simp [runAt, y₁, late_length]
    · simp [runAt, y₁, w₃, ← late_length]
  · exact rho_keep (i.rides l₁ m₁) (H.runs _)
  · refine ⟨l, _, rid, ts, msg, m, E₁, set_last .., r₂ ▸ w₂, rfl, rfl, rfl, ?_⟩
    rintro j m' ⟨τ, mτ, rfl, x, mx, n, rfl⟩
    rcases w₄ τ mτ with v | v
    · exact .inl ⟨τ, v, rfl, x, mx, n, rfl⟩
    · obtain ⟨v₃, v₄⟩ := Prod.mk.inj v
      rw [v₄] at mx; cases mx
      exact .inr ⟨v₃, rfl⟩
end MoulinMajority.WithoutKeyFile.Approvals.Wire
