import Glaze.Counted.Proof.Reach
import Glaze.Counted.Statement.Rules
/-! # What a call of the check and an operation of a party change in the pools -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {c : Option (Party Γ.ρ)} {i : Party Γ.ρ}

abbrev Pools (Γ : Setting) := Sid → Option (Pool Γ)
/-- A tossed pool has the entries of all members. -/
def Full (z : Pools Γ) : Prop := ∀ id p, z id = some p → p.tossed ≠ none → ∀ l ∈ p.set, p.entries l ≠ none
/-- Pools keep set and order, and new entries and proofs are those of the caller `c`, within `en` and `pr`. -/
structure Change (c : Option (Party Γ.ρ)) (en : Sid → Prop) (pr : Sid → ℕ → Prop) (z z' : Pools Γ) : Prop where
  keep : ∀ id p, z id = some p → ∃ p', z' id = some p' ∧ p'.set = p.set ∧ p'.order = p.order
  entries : ∀ id p' l, z' id = some p' → p'.entries l ≠ none → (∃ p, z id = some p ∧ p.entries l ≠ none) ∨ c = some l ∧ en id
  proved : ∀ id p' y, z' id = some p' → p'.proved y ≠ none → (∃ p, z id = some p ∧ p.proved y ≠ none) ∨ c = some y.who ∧ pr id y.n
  full : Full z → Full z'
variable {en en' : Sid → Prop} {pr pr' : Sid → ℕ → Prop} {z z' z'' : Pools Γ}
theorem Change.refl (z : Pools Γ) : Change c en pr z z := ⟨fun _ p h => ⟨p, h, rfl, rfl⟩, fun _ p _ h e => .inl ⟨p, h, e⟩, fun _ p _ h e => .inl ⟨p, h, e⟩, id⟩
theorem Change.trans (a : Change c en pr z z') (b : Change c en pr z' z'') : Change c en pr z z'' where
  keep id p h := have ⟨p', h', s, o⟩ := a.keep id p h; have ⟨q, h'', s', o'⟩ := b.keep id p' h'; ⟨q, h'', s'.trans s, o'.trans o⟩
  entries id q l h e := (b.entries id q l h e).elim (fun ⟨p, h, e⟩ => a.entries id p l h e) .inr
  proved id q l h e := (b.proved id q l h e).elim (fun ⟨p, h, e⟩ => a.proved id p l h e) .inr
  full h := b.full (a.full h)
theorem Change.mono (a : Change c en pr z z') (h : ∀ id, en id → en' id) (h' : ∀ id n, pr id n → pr' id n) : Change c en' pr' z z' :=
  ⟨a.keep, fun id p l u v => (a.entries id p l u v).imp_right (.imp_right (h id)), fun id p l u v => (a.proved id p l u v).imp_right (.imp_right (h' id _)), a.full⟩
/-- No new entry and no new proof. -/
abbrev Still (c : Option (Party Γ.ρ)) := Change c (fun _ => False) fun _ _ => False
theorem Still.to (a : Still c z z') : Change c en pr z z' := a.mono nofun nofun

/-- What one call does to its pool. -/
structure Served (c : Option (Party Γ.ρ)) (x : Ask Γ) (p : Pool Γ) (r : x.Ans) (p' : Pool Γ) : Prop where
  keep : p'.set = p.set ∧ p'.order = p.order
  entries : ∀ l, (p.entries l ≠ none → p'.entries l ≠ none) ∧ (p'.entries l ≠ none → p.entries l ≠ none ∨ c = some l ∧ ∃ id e, x = .enter id e)
  proved : ∀ y, p'.proved y ≠ none → p.proved y ≠ none ∨ c = some y.who ∧ ∃ id r, x = .prove id y r
  tossed : p'.tossed ≠ none → p.tossed ≠ none ∨ ∀ l ∈ p.set, p.entries l ≠ none
theorem Served.same {x : Ask Γ} {p p' : Pool Γ} {r} (h : p'.set = p.set ∧ p'.order = p.order ∧ p'.entries = p.entries ∧ p'.proved = p.proved ∧ p'.tossed = p.tossed) : Served c x p r p' :=
  ⟨⟨h.1, h.2.1⟩, fun _ => h.2.2.1 ▸ ⟨id, .inl⟩, fun _ => h.2.2.2.1 ▸ .inl, h.2.2.2.2 ▸ .inl⟩
theorem served {Q : Type} {R : Q → Type} {t d} {x : Ask Γ} {p p' : Pool Γ} {r} (h : Reach (r, p') (p.serve (M := Prog Q R) sample t d c x)) : Served c x p r p' := by
  have same {r r' : x.Ans} (u : Reach (r, p') (pure (r', p) : Prog Q R _)) : Served c x p r p' := by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 u); exact .same ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases c with _ | i <;> cases x <;> simp only [Pool.serve] at h <;> try exact same h
  case none.toss =>
    split_ifs at h with e
    · obtain ⟨a, -, ⟨⟩⟩ := reach_map.1 h
      exact ⟨⟨rfl, rfl⟩, fun _ => ⟨id, .inl⟩, fun _ => .inl, fun _ => .inr e.2⟩
    · exact same h
  case none.name => obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 h); split_ifs <;> exact .same ⟨rfl, rfl, rfl, rfl, rfl⟩
  case none.spin | some.spin =>
    split_ifs at h
    · obtain ⟨a, -, ⟨⟩⟩ := reach_map.1 h; exact .same ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact same h
  case some.join => have := reach_pure.1 h; split_ifs at this <;> cases this <;> exact .same ⟨rfl, rfl, rfl, rfl, rfl⟩
  case some.enter id e =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 h)
    split_ifs
    · refine ⟨⟨rfl, rfl⟩, fun l => ?_, fun _ => .inl, .inl⟩
      by_cases q : l = i
      · subst q; exact ⟨fun _ => by simp, fun _ => .inr ⟨rfl, _, _, rfl⟩⟩
      · simp only [update_of_ne q]; exact ⟨_root_.id, .inl⟩
    · exact .same ⟨rfl, rfl, rfl, rfl, rfl⟩
  case some.share =>
    cases e : p.tossed <;> simp only [e, Option.elim] at h
    · exact same h
    split_ifs at h
    · obtain ⟨a, -, ⟨⟩⟩ := reach_map.1 h; exact .same ⟨rfl, rfl, rfl, rfl, e.symm⟩
    · exact same h
  case some.prove id y v =>
    cases e : p.tossed <;> simp only [e, Option.elim] at h
    · exact same h
    by_cases w : y.who = i ∧ i ∈ p.set ∧ y.n < p.order.size
    swap; · rw [if_neg w] at h; exact same h
    rw [if_pos w] at h
    obtain ⟨a, -, h⟩ := reach_bind.1 h
    obtain ⟨b, -, h⟩ := reach_bind.1 h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (reach_pure.1 h)
    refine ⟨⟨rfl, rfl⟩, fun _ => ⟨_root_.id, .inl⟩, fun y' u => ?_, fun _ => .inl (e ▸ Option.some_ne_none _)⟩
    by_cases q : y' = y
    · subst q; exact .inr ⟨w.1 ▸ rfl, _, _, rfl⟩
    · have key (C : Prop) {_ : Decidable C} (n : p.proved y' = none) : (if C then update p.proved y (some v) else p.proved) y' = none := by
        split_ifs
        exacts [by rwa [update_of_ne q], n]
      exact .inl fun n => u (key _ n)
/-- The paths of a call of the check. -/
theorem reach_check {x : Ask Γ} {r} (h : Reach (r, z') (check c x z)) : poolFor z x = none ∧ r = x.refuse ∧ z' = z ∨ ∃ p p', poolFor z x = some p ∧ z' = update z x.pool (some p') ∧
    Reach (r, p') (p.serve (M := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)) sample (fun p _ => sample (indep fun _ => spinning Γ.R p.order.K)) (fun p τ n => sample (p.sharing τ n)) c x) := by
  rw [check] at h
  cases e : poolFor z x <;> rw [e] at h
  · cases reach_pure.1 h; exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨a, u, ⟨⟩⟩ := reach_map.1 h; exact .inr ⟨_, _, rfl, rfl, u⟩
theorem poolFor_some {x : Ask Γ} {p} (h : poolFor z x = some p) : z x.pool = some p ∨ z x.pool = none ∧ (∀ l, p.entries l = none) ∧ (∀ y, p.proved y = none) ∧ p.tossed = none := by
  cases x <;> try exact .inl h
  rename_i id S B
  rw [poolFor] at h
  cases e : z id <;> rw [e] at h
  · rw [Option.none_or] at h
    split_ifs at h
    cases h; exact .inr ⟨e, fun _ => rfl, fun _ => rfl, rfl⟩
  · exact .inl (e.trans h)
theorem check_change {x : Ask Γ} {r} (h : Reach (r, z') (check c x z)) : Change c (fun id => ∃ e, x = .enter id e) (fun id n => ∃ y v, x = .prove id y v ∧ y.n = n) z z' := by
  obtain ⟨-, -, rfl⟩ | ⟨p, p', e, rfl, u⟩ := reach_check h
  · exact .refl _
  have s := served u
  have at' {id q} (a : update z x.pool (some p') id = some q) : id = x.pool ∧ q = p' ∨ z id = some q := by
    by_cases b : id = x.pool
    · subst b; rw [update_self] at a; exact .inl ⟨rfl, (Option.some.inj a).symm⟩
    · exact .inr (by rwa [update_of_ne b] at a)
  refine ⟨fun id q a => ?_, fun id q l a b => ?_, fun id q y a b => ?_, fun f id q a b l hl => ?_⟩
  · by_cases b : id = x.pool
    · subst b
      obtain rfl : p = q := by rcases poolFor_some e with w | w <;> simp_all
      exact ⟨p', update_self .., s.keep⟩
    · exact ⟨q, by rwa [update_of_ne b], rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ | a := at' a
    swap; · exact .inl ⟨q, a, b⟩
    obtain b | ⟨b, id, v, rfl⟩ := (s.entries l).2 b
    · exact (poolFor_some e).elim (fun w => .inl ⟨p, w, b⟩) fun w => (b (w.2.1 l)).elim
    · exact .inr ⟨b, v, rfl⟩
  · obtain ⟨rfl, rfl⟩ | a := at' a
    swap; · exact .inl ⟨q, a, b⟩
    obtain b | ⟨b, id, v, rfl⟩ := s.proved y b
    · exact (poolFor_some e).elim (fun w => .inl ⟨p, w, b⟩) fun w => (b (w.2.2.1 y)).elim
    · exact .inr ⟨b, y, v, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ | a := at' a
    swap; · exact f id q a b l hl
    rw [s.keep.1] at hl
    refine (s.entries l).1 ((s.tossed b).elim (fun t => ?_) fun t => t l hl)
    exact (poolFor_some e).elim (fun w => f _ p w t l hl) fun w => (t w.2.2.2).elim
theorem check_join {id S B} (h : Reach (true, z') (check c (.join id S B) z)) : ∃ p, z' id = some p ∧ p.set = S ∧ p.order = B := by
  obtain ⟨-, e, -⟩ | ⟨p, p', -, rfl, u⟩ := reach_check (x := .join id S B) h
  · cases e
  refine ⟨p', update_self .., ?_⟩
  cases c <;> have := reach_pure.1 u
  · cases this
  · split_ifs at this with w <;> cases this
    exact ⟨w.1, w.2.1⟩
theorem check_check {id y} (h : Reach (true, z') (check c (.check id y) z)) : ∃ p, z' id = some p ∧ p.proved y ≠ none := by
  obtain ⟨-, e, -⟩ | ⟨p, p', -, rfl, u⟩ := reach_check (x := .check id y) h
  · cases e
  refine ⟨p', update_self .., ?_⟩
  cases c <;> obtain ⟨a, rfl⟩ := Prod.mk.inj (reach_pure.1 u) <;> simpa using a

/-- How the calls of party `i` reach the oracles and the check. -/
def link (i : Party Γ.ρ) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Pools Γ → Prog (Bytes ⊕ Ora Γ) (Hashes Γ) (Two (Hashes Γ) Ask.Ans x × Pools Γ)
  | .inl x, z => (·, z) <$> call x
  | .inr x, z => check (some i) x z
theorem via_ask' {x : Ask Γ} {r} (h : Via (link i) (ask x) z r z') : Reach (r, z') (check (some i) x z) := (via_call (x := Sum.inr x)).1 h
/-- The calls that add no entry and no proof. -/
def Mild : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inr (.enter ..) | .inr (.prove ..) => False | _ => True
theorem mild_still {α : Type} {P : α → Prop} {p : Calls Γ α} (u : Calm Mild P p) {a} (v : Via (link i) p z a z') : P a ∧ Still (some i) z z' :=
  u.via (E := Still (some i)) .refl .trans (fun x s r t ok w => by
    rcases x with x | x
    · obtain ⟨_, -, ⟨⟩⟩ := reach_map.1 w; exact .refl _
    · exact (check_change w).mono (by rintro _ ⟨_, rfl⟩; exact ok) (by rintro _ _ ⟨_, _, rfl, -⟩; exact ok)) v
variable {k : Public} {v : Vault Γ}
/-- The operations that add no entry and no proof. -/
def Quiet : Op Γ → Prop | .join .. | .prove .. => False | _ => True
theorem quiet_mild {x : Op Γ} (h : Quiet x) : Calm Mild (fun _ => True) (operate k i x v) := by
  cases x <;> try exact h.elim
  case commit =>
    refine fun _ => ⟨trivial, fun _ => ⟨trivial, fun w => Calm.bind (p := each _ _) (Calm.each (P := fun _ _ => True) fun n => ?_) fun _ _ => trivial⟩⟩
    split
    exacts [fun _ => ⟨trivial, fun _ => trivial⟩, trivial]
  case score =>
    rw [operate]
    refine Calm.bind (P := fun _ => True) ⟨trivial, fun _ => trivial⟩ fun w _ => ?_
    split
    exacts [fun _ => trivial, trivial]
  case respond =>
    refine Calm.bind (P := fun _ => True) (Calm.bind (p := each _ _) (Calm.each (P := fun _ _ => True) fun l => ?_) fun _ _ => trivial) fun _ _ => trivial
    split_ifs
    exacts [⟨trivial, fun _ => trivial⟩, trivial]
  case «open» => trivial
  all_goals exact ⟨trivial, fun _ => trivial⟩
theorem op_join {id S B r} (h : Via (link i) (operate k i (.join id S B) v) z r z') :
    r.1 = false ∧ Still (some i) z z' ∨ r.1 = true ∧ Change (some i) (· = id) (fun _ _ => False) z z' ∧ ∃ p, z' id = some p ∧ p.set = S ∧ p.order = B := by
  obtain ⟨ok, z₁, u, h⟩ := via_bind.1 h
  have a : Still (some i) z z₁ := (check_change (via_ask' u)).mono nofun nofun
  cases ok
  · obtain ⟨rfl, rfl⟩ := via_pure.1 h; exact .inl ⟨rfl, a⟩
  obtain ⟨d, _, w, h⟩ := via_bind.1 h
  cases via_sample w
  obtain ⟨_, z₂, w, h⟩ := via_bind.1 h
  obtain ⟨rfl, rfl⟩ := via_pure.1 h
  have b := check_change (via_ask' w)
  obtain ⟨p, e, s, o⟩ := check_join (via_ask' u)
  obtain ⟨p', e', s', o'⟩ := b.keep id p e
  exact .inr ⟨rfl, a.to.trans (b.mono (by rintro _ ⟨_, ⟨⟩⟩; rfl) nofun), p', e', s'.trans s, o'.trans o⟩
theorem op_prove {id n ct x o r} (h : Via (link i) (operate k i (.prove id n ct x o) v) z r z') : Change (some i) (fun _ => False) (fun id' n' => id' = id ∧ n' = n) z z' := by
  obtain ⟨l, z₁, u, h⟩ := via_bind.1 h
  obtain ⟨_, w, -⟩ := via_map.1 h
  exact ((check_change (via_ask' u)).mono nofun nofun).trans ((check_change (via_ask' w)).mono nofun (by rintro _ _ ⟨_, _, ⟨⟩, rfl⟩; exact ⟨rfl, rfl⟩))
theorem op_check {id y v'} (h : Via (link i) (operate k i (.check id y) v) z (true, v') z') : ∃ p, z' id = some p ∧ p.proved y ≠ none := by
  obtain ⟨_, w, ⟨⟩⟩ := via_map.1 h
  exact check_check (via_ask' w)

end Glaze.Game.Joined.Counted
