import Refine.ChainBoard.Proof.CarryModel
import Refine.ChainBoard.Proof.CarryCode

/-! # What a board that shows the model's board says of it -/

namespace Refine.ChainBoard.Proof.Views
open Finset Spec Code
open Consensus.Receipts (Stage Kind faults quorum)

variable {R : Rules} {name : Post → ℕ} {label : ℕ × Dig → ℕ}

@[simp] theorem mem_members {S : Parties} {i : Fin R.n} : i ∈ members R S ↔ i.val + 1 ∈ S := by simp [members]

theorem succ_mem (i : Fin R.n) : i.val + 1 ∈ Icc 1 R.n := by
  have := i.isLt
  simp only [mem_Icc]
  omega

theorem of_party {j : ℕ} (hj : j ∈ Icc 1 R.n) : ∃ i : Fin R.n, i.val + 1 = j := by
  simp only [mem_Icc] at hj
  exact ⟨⟨j - 1, by omega⟩, by simp only; omega⟩

theorem card_members {S : Parties} (hS : S ⊆ Icc 1 R.n) : #(members R S) = #S := by
  refine card_bij (fun i _ => i.val + 1) (fun i hi => mem_members.1 hi) (fun a _ b _ h => Fin.ext (by omega)) ?_
  intro j hj
  obtain ⟨i, rfl⟩ := of_party (hS hj)
  exact ⟨i, mem_members.2 hj, rfl⟩

theorem card_members_le (S : Parties) : #(members R S) ≤ #S :=
  card_le_card_of_injOn (fun i => i.val + 1) (fun _ hi => mem_members.1 hi) fun a _ b _ h => Fin.ext (by
    simp only at h; omega)

theorem card_compl (S : Parties) : #(members R S)ᶜ = #(Icc 1 R.n \ S) := by
  rw [← card_members (R := R) sdiff_subset]
  congr 1
  ext i
  simp only [mem_compl, mem_members, mem_sdiff, succ_mem, true_and]

theorem member_eq {j : ℕ} {i : Fin R.n} : member R j = some i ↔ j = i.val + 1 := by
  have := i.isLt
  unfold member
  split
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [reduceCtorEq, false_iff]
    omega

theorem members_empty {S : Parties} (hS : S ⊆ Icc 1 R.n) : members R S = ∅ ↔ S = ∅ := by
  rw [← card_eq_zero, card_members hS, card_eq_zero]

theorem those_sub {s : Session} (hr : s.rules = R) (p : Place → Prop) : s.those p ⊆ Icc 1 R.n :=
  fun _ hj => hr ▸ (mem_those.1 hj).1

theorem mem_those' {s : Session} (hr : s.rules = R) {p : Place → Prop} {i : Fin R.n} :
    i.val + 1 ∈ s.those p ↔ ∃ a ∈ s.posts (i.val + 1), p a := by
  rw [mem_those, hr]
  simp only [succ_mem, true_and]

theorem kind_bound {p : Post} : (modelPost R name p).kind = .bound ↔ BoundStep p.step := by
  unfold modelPost
  simp only
  split
  · simp [*]
  · split <;> simp [*]

theorem kind_parted {p : Post} (h : 0 < R.maxPart p.step) : (modelPost R name p).kind ≠ .plain := by
  unfold modelPost
  simp only [h, if_true]
  split <;> simp

section
variable {d : Consensus.Receipts.Round R.n} {S : Finset (Fin R.n)} {posts : ℕ → Option Place}

/-- A place belongs to a member, and tells what the model holds for it. -/
theorem listed (hl : Lists R name label d S posts) {j : ℕ} {a : Place} (ha : a ∈ posts j) :
    ∃ i : Fin R.n, i.val + 1 = j ∧ i ∈ S ∧ Tells R name label d i a := by
  have hj : j ∈ Icc 1 R.n := by
    by_contra hx
    rw [hl.2 j hx] at ha
    cases ha
  obtain ⟨i, rfl⟩ := of_party hj
  exact ⟨i, rfl, (hl.1 i).1.1 (by rw [ha]; rfl), (hl.1 i).2 a ha⟩

theorem placed (hl : Lists R name label d S posts) {i : Fin R.n} (hi : i ∈ S) :
    ∃ a ∈ posts (i.val + 1), Tells R name label d i a := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((hl.1 i).1.2 hi)
  exact ⟨a, ha, (hl.1 i).2 a ha⟩
end

section
variable {h₀ k : ℕ} {s : Session} {b : Consensus.Receipts.Board R.n}

theorem bound_sub (hr : s.rules = R) (h : Shows R name label h₀ k s b) :
    members R (s.those fun a => BoundStep a.post.step) ⊆ b.now.boundSenders := by
  intro i hi
  obtain ⟨a, ha, hb⟩ := (mem_those' hr).1 (mem_members.1 hi)
  exact mem_filter.2 ⟨mem_univ _, _, ((h.2.2.2.2.1.1 i).2 a ha).1, kind_bound.2 hb⟩

theorem parted_sub (hr : s.rules = R) (h : Shows R name label h₀ k s b) :
    members R s.parted ⊆ b.now.partedSenders := by
  intro i hi
  obtain ⟨a, ha, hb⟩ := (mem_those' hr).1 (mem_members.1 hi)
  exact mem_filter.2 ⟨mem_univ _, _, ((h.2.2.2.2.1.1 i).2 a ha).1, kind_parted (hr ▸ hb)⟩

theorem early (h : Shows R name label h₀ k s b) (hs : rank s.stage ≤ 1) : Lists R name label b.now b.now.senders s.posts := by
  have := h.2.2.2.2.1
  rwa [if_pos hs] at this

theorem late (h : Shows R name label h₀ k s b) (hs : 2 ≤ rank s.stage) :
    Lists R name label b.now (b.now.standing R.t) s.posts := by
  have := h.2.2.2.2.1
  rwa [if_neg (by omega)] at this

theorem senders_eq (hr : s.rules = R) (h : Shows R name label h₀ k s b) (hs : rank s.stage ≤ 1) :
    members R s.senders = b.now.senders := by
  ext i
  rw [mem_members, Session.senders, mem_those' hr, ← ((early h hs).1 i).1, Option.isSome_iff_exists]
  simp

theorem bound_eq (hr : s.rules = R) (h : Shows R name label h₀ k s b) (hs : rank s.stage ≤ 1) :
    members R (s.those fun a => BoundStep a.post.step) = b.now.boundSenders := by
  refine Subset.antisymm (bound_sub hr h) fun i hi => ?_
  obtain ⟨p, hp, hk⟩ := (mem_filter.1 hi).2
  obtain ⟨a, ha, ht⟩ := placed (early h hs) (i := i) (mem_filter.2 ⟨mem_univ _, by rw [hp]; rfl⟩)
  obtain rfl : p = modelPost R name a.post := Option.mem_unique hp ht.1
  exact mem_members.2 ((mem_those' hr).2 ⟨a, ha, kind_bound.1 hk⟩)

theorem bound_of (hr : s.rules = R) (hf : R.f = faults R.n) (h : Shows R name label h₀ k s b) (hs : rank s.stage ≤ 1)
    (hb : b.now.Bound) : members R s.bound = b.now.boundSenders ∧ s.bound ≠ ∅ := by
  have h1 := bound_eq hr h hs
  have h2 : s.rules.f < #(s.those fun a => BoundStep a.post.step) := by
    rw [← card_members (those_sub hr _), h1, hr, hf]
    exact hb
  have h3 : s.bound = s.those fun a => BoundStep a.post.step := if_pos h2
  refine ⟨h3 ▸ h1, ?_⟩
  rw [h3, ← card_ne_zero_iff_ne_empty]
  omega
  where card_ne_zero_iff_ne_empty {S : Parties} : #S ≠ 0 ↔ S ≠ ∅ := card_eq_zero.not

theorem bound_le (s : Session) : s.bound ⊆ s.those fun a => BoundStep a.post.step := by
  unfold Session.bound
  split
  · exact Subset.rfl
  · exact empty_subset _

theorem many_bound (hr : s.rules = R) (h : s.bound ≠ ∅) : R.f < #(members R (s.those fun a => BoundStep a.post.step)) := by
  rw [card_members (those_sub hr _), ← hr]
  by_contra hx
  exact h (if_neg hx)
end

/-! ## Entries -/

theorem model_heads {e : Entry} {r : ℕ} {i : Fin R.n} {H P : Finset (Fin R.n)}
    (h : modelEntry R name label e = some (.heads r i H P)) :
    ∃ H' P' sig, e = .heads r (i.val + 1) H' P' sig ∧ H = members R H' ∧ P = members R P' := by
  cases e <;> simp only [modelEntry, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at h
  obtain ⟨a, ha, hb⟩ := h
  cases hb
  exact ⟨_, _, _, by rw [member_eq.1 ha], rfl, rfl⟩

theorem model_bundles {e : Entry} {r : ℕ} {i : Fin R.n} {S : Finset (Fin R.n)}
    (h : modelEntry R name label e = some (.bundles r i S)) :
    ∃ S' sig, e = .bundles r (i.val + 1) S' sig ∧ S = members R S' := by
  cases e <;> simp only [modelEntry, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at h
  obtain ⟨a, ha, hb⟩ := h
  cases hb
  exact ⟨_, _, by rw [member_eq.1 ha], rfl⟩

theorem model_due {e : Entry} {r : ℕ} {st : Stage} {i : Fin R.n} (h : e.place = some (r, st, i.val + 1)) :
    ∃ e', modelEntry R name label e = some e' ∧ Consensus.Receipts.Due r st i e' := by
  have hm : member R (i.val + 1) = some i := member_eq.2 rfl
  cases e <;> cases h <;> simp [modelEntry, hm, Consensus.Receipts.Due]

variable {es : ℕ → List Entry} {k : ℕ}

theorem mem_entries {e' : Consensus.Receipts.Entry R.n} : e' ∈ (blocks R name label es).entries k ↔
    ∃ e ∈ (es k).rtakeWhile (·.place.isSome), modelEntry R name label e = some e' := List.mem_filterMap

theorem of_entries {e' : Consensus.Receipts.Entry R.n} (h : e' ∈ (blocks R name label es).entries k) :
    ∃ e ∈ es k, modelEntry R name label e = some e' := by
  obtain ⟨e, he, hm⟩ := mem_entries.1 h
  exact ⟨e, (List.rtakeWhile_suffix _ _).subset he, hm⟩

theorem roots_zero : (blocks R name label es).roots k = 0 ↔ ∀ e ∈ es k, e.place.isSome := by
  show List.countP _ _ = 0 ↔ _
  simp [List.countP_eq_zero, Option.isSome_iff_ne_none]

theorem all_entries (h0 : (blocks R name label es).roots k = 0) {e : Entry} (he : e ∈ es k)
    {e' : Consensus.Receipts.Entry R.n} (hm : modelEntry R name label e = some e') :
    e' ∈ (blocks R name label es).entries k :=
  mem_entries.2 ⟨e, by rwa [List.rtakeWhile_eq_self_iff.2 (roots_zero.1 h0)], hm⟩

end Refine.ChainBoard.Proof.Views
