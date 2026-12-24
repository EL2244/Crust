import HostLayer.StateIsCache
/-! What a load leaves, what a user act can still cause, and a model in which all premises hold. -/
namespace LedgerRules.HostCore
open List
section
variable {S : Sys} {T : S.I → Option (Ch S)} {s t : St S} {U U' : List S.I}
/-- load and sync = restore and sync, as STATES: all that follows from the core is the same -/
theorem load_eq_restore (h : Truth T) (r : Reach T s []) (r' : Reach T t []) (k : s.k = t.k) (e : s.v.tip = t.v.tip)
    (a : s.time ≠ 0) (b : t.time ≠ 0) (g : s.got = t.got) : s = t := by
  obtain ⟨L, o⟩ := tip_true h r; obtain ⟨v, c⟩ := cache h r o; obtain ⟨v', c'⟩ := cache h r' (e ▸ o)
  have x : s.armed = [] := eq_nil_iff_forall_not_mem.2 fun x m => nomatch (inv h r).2 x m
  have y : t.armed = [] := eq_nil_iff_forall_not_mem.2 fun x m => nomatch (inv h r').2 x m
  have z := Option.some.inj ((c.resolve_left a).symm.trans (c'.resolve_left b))
  cases s; cases t; simp_all
/-- until a tip is adopted in this life nothing is shown, built or released -/
theorem boot_mute (k : S.K) (d now) : (boot k d).show now = none ∧ (∀ a r co, (boot k d).build now a r co = none) ∧
    ∀ r q an, ((boot k d).act r).gate now q an = false := by
  have : (boot k d).time = 0 := rfl
  refine ⟨by simp [St.show, St.fresh, this], by simp [St.build, St.fresh, this], fun r q an => ?_⟩
  have : ((boot k d).act r).time = 0 := rfl
  simp [St.gate, St.attended, St.fresh, this]
/-- with no plan files all held candidates are free (plan files, a filter on held, only take candidates away) -/
theorem free_nil (v : View S) : v.free [] = v.held := by simp [View.free]
/-- DOUBT. hor l: last length at which a plan built at length l lives. A plan built by any copy at a length up to l1 is void,
    and released by no copy, above hor l1; same: later files of that plan. Up to hor l1 a host without the file cannot know of it. -/
theorem doubt {hor : Nat → Nat} (mono : ∀ a b, a ≤ b → hor a ≤ hor b)
    (life : ∀ a k ch r co q l, S.build a k ch r co = some q → S.lives q l = true → l ≤ hor ch.length)
    {now a r co q q' l1} (b : s.build now a r co = some q) (l : s.v.chain.length ≤ l1) (same : S.lives q' = S.lives q)
    (late : hor l1 < t.v.chain.length) (n an) : t.v.void q' = true ∧ t.gate n q' an = false := by
  simp only [St.build, Option.ite_none_right_eq_some] at b
  have := life _ _ _ _ _ _ t.v.chain.length b.2; have := mono _ _ l
  have v : t.v.void q' = true := by simp only [View.void, same, Bool.or_eq_true]; exact .inr (by grind)
  exact ⟨v, by simp [St.gate, View.due, v]⟩
/-- the same with a signed expiry (default: till <= length + 47): void above till, for every copy -/
theorem doubt_till {q} (z : S.till q ≠ 0) (late : S.till q < t.v.chain.length) (n an) : t.v.void q = true ∧ t.gate n q an = false := by
  have v : t.v.void q = true := by simp [View.void, z, late]
  exact ⟨v, by simp [St.gate, View.due, v]⟩
/-- the cure inside the doubt: a plan that spends all that is held shares an input with every due plan that has one -/
theorem sweep_meets {v : View S} {q q'} (all : ∀ e ∈ v.held, S.nid e.x ∈ S.ins q') (d : v.due q = true) : ∀ i ∈ S.ins q, i ∈ S.ins q' := by
  simp only [View.due, View.has, Bool.and_eq_true, all_eq_true, any_eq_true, decide_eq_true_eq] at d
  intro i m; obtain ⟨e, me, rfl⟩ := d.1 i m; exact all e me
end
/-! Toy: a block makes notes, spends notes, holds txids. Premises are met; pay twice is reachable. -/
namespace Toy
abbrev S : Sys := { I := Nat, B := List Nat × List Nat × List Nat, K := Unit, N := Nat, Q := Nat × List Nat × Nat, A := Unit, F := Nat × List Nat, C := Nat, R := List Nat
                    gen := 0, tag := fun _ => 0, scan := fun _ b => b.1, nid := id, hit := fun _ b x => b.2.1.contains x, txids := (·.2.2), coins := fun _ => []
                    rid := (·.1), ins := (·.2.1), txid := (some ·.1), coin := fun _ => 0, till := fun _ => 0, lives := fun q l => l ≤ q.2.2, may := fun _ _ _ => true
                    rins := id, build := fun _ _ ch r co => some (co, r, ch.length + 5), prove := fun _ _ _ q _ _ => some (q.1, q.2.1), anc := fun _ => 7 }
def b1 : Hd S × S.B := (⟨1, 0, 7, 100⟩, [10, 11], [], [])
def b2 : Hd S × S.B := (⟨2, 1, 7, 175⟩, [12], [10], [50])      -- plan 50 is mined
def b3 : Hd S × S.B := (⟨3, 1, 7, 180⟩, [], [], [])            -- a rival branch
def T : Nat → Option (Ch S) | 0 => some [] | 1 => some [b1] | 2 => some [b2, b1] | 3 => some [b3, b1] | _ => none
theorem truth : Truth (S := S) T := ⟨rfl, fun {i} _ _ h => by unfold T at h; split at h <;> cases h <;> exact ⟨rfl, rfl⟩,
  fun {i} h => by unfold T at h; split at h <;> cases h; rfl⟩
def go (s : St S) (f : Nat) (N : Ch S) : St S := (s.adopt f (offers N) 100).getD s
def one := go (boot (S := S) () none) 0 [b1]
def form (s : St S) (now : Nat) (q : S.Q) := (s.out now () q 1 0).map (·.1)
/-- one copy pays from note 10; a restored copy, asked again, pays from note 11: two forms, disjoint, both due -/
example : form (one.act 50) 110 (50, [10], 6) = some (50, [10]) ∧ form (one.act 51) 120 (51, [11], 6) = some (51, [11]) ∧
    one.build 120 () [11] 51 = some (51, [11], 6) := by decide
/-- a disk of the mined branch, loaded, after a reorg: note 10 is back, 12 is gone, the plan waits for the user -/
example : let s := go (boot (S := S) () (some (go one 1 [b2]).v)) 1 [b3]
    ((go one 1 [b2]).show 200).map (·.map (·.x)) = some [11, 12] ∧ (s.show 200).map (·.map (·.x)) = some [10, 11] ∧
    form s 200 (50, [10], 6) = none ∧ form (s.act 50) 200 (50, [10], 6) = some (50, [10]) ∧ form ((go one 1 [b2]).act 50) 200 (50, [10], 6) = none := by decide
end Toy
end LedgerRules.HostCore
#print axioms LedgerRules.HostCore.cache
#print axioms LedgerRules.HostCore.twins
#print axioms LedgerRules.HostCore.heals
#print axioms LedgerRules.HostCore.attended
#print axioms LedgerRules.HostCore.dropped
#print axioms LedgerRules.HostCore.load_eq_restore
#print axioms LedgerRules.HostCore.doubt
