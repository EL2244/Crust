import Refine.GyreHelped.Proof.HandOff
/-! # Each group once -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

open Aeneas.Std.WP

variable {O : Oracles} {P : Setting}
/-- A sender refuses and stays, or answers a request whose groups were not marked, and marks them alone. -/
theorem handOff_cases (s : Sender P) (b : Bytes) : ((∃ e, (s.handOff O b).1 = .error e) ∧ (s.handOff O b).2 = s) ∨
    ∃ r v, readRequest b = some r ∧ (s.handOff O b).1 = .ok v ∧ r.groups ≠ [] ∧ r.groups.Nodup ∧
      (∀ n ∈ r.groups, (s.groups.map (·.2))[n.val]? = some false) ∧
      ∀ i, ((s.handOff O b).2.groups.map (·.2))[i]? = (s.groups.map (·.2))[i]?.map (· || decide (∃ n ∈ r.groups, n.val = i)) := by
  unfold Sender.handOff
  split_ifs
  · exact .inl ⟨⟨_, rfl⟩, rfl⟩
  split
  · exact .inl ⟨⟨_, rfl⟩, rfl⟩
  rename_i r e
  split_ifs with c
  swap
  · exact .inl ⟨⟨_, rfl⟩, rfl⟩
  refine .inr ⟨r, _, e, rfl, c.1.1, c.1.2.1, fun n hn => ?_, fun i => ?_⟩
  · obtain ⟨g, hg⟩ := c.2.2 n hn
    rw [List.getElem?_map, hg]; rfl
  · simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl

theorem handOffs_spec [Wide] [X : Ext] {p} (hX : Plays X O) (hp : IsPublic p P) (l : List (Slice U8)) :
    ∀ {x} {s : Sender P}, IsSender x s → (∀ b ∈ l, Small b.val) → handOffs p x l ⦃ x' sent =>
      ([] ∉ sent ∧ sent.flatten.Nodup ∧ ∀ n ∈ sent.flatten, x.spent.val[n.val]? = some false ∧ x'.spent.val[n.val]? = some true) ∧
      ∀ i : ℕ, x.spent.val[i]? = some true → x'.spent.val[i]? = some true ⦄ := by
  induction l with
  | nil => intro x s _ _; exact (spec_ok _).2 ⟨by simp, fun _ t => t⟩
  | cons b l ih =>
    intro x s h sm
    refine spec_bind (((sends O P p hX hp).2.2 x s h).2 b (sm b List.mem_cons_self)) fun ⟨r, y⟩ ⟨g, hy⟩ => ?_
    refine spec_bind (ih hy fun d hd => sm d (List.mem_cons_of_mem _ hd)) fun ⟨z, sent⟩ ⟨⟨k1, k2, k3⟩, k4⟩ => (spec_ok _).2 ?_
    have e1 := h.spent
    have e2 := hy.spent
    simp only at g k3 k4 e2 ⊢
    rcases handOff_cases (O := O) s (bytes b.val) with ⟨⟨e, he⟩, same⟩ | ⟨q', v, rd, he, ne, nd, free, marks⟩ <;> rw [he] at g <;>
      rcases r with r | r <;> simp only [Gives] at g
    · rw [same, ← e1] at e2
      rw [e2] at k3 k4
      exact ⟨⟨k1, k2, k3⟩, k4⟩
    rw [← e1] at free
    rw [← e1, ← e2] at marks
    have now (n) (hn : n ∈ q'.groups) : y.spent.val[n.val]? = some true := by
      rw [marks, free n hn, Option.map_some, decide_eq_true ⟨n, hn, rfl⟩]; rfl
    simp only [rd, Option.map_some, Option.getD_some, List.singleton_append, List.flatten_cons]
    refine ⟨⟨fun t => (List.mem_cons.1 t).elim ne.symm k1, List.nodup_append.2 ⟨nd, k2, fun n hn m hm t => ?_⟩, fun n hn => ?_⟩, fun i t => k4 i (by rw [marks, t]; rfl)⟩
    · have := (k3 m hm).1
      rw [← t, now n hn] at this; cases this
    · rcases List.mem_append.1 hn with hn | hn
      · exact ⟨free n hn, k4 _ (now n hn)⟩
      · refine ⟨?_, (k3 n hn).2⟩
        have := (k3 n hn).1
        rw [marks] at this
        revert this
        rcases x.spent.val[n.val]? with _ | _ | _ <;> simp

theorem sendsOnce [Wide] : SendsOnce := by
  refine ⟨fun O P p x s l hX hp h sm => spec_mono (handOffs_spec hX hp l h sm) fun _ k => k.1, fun P r r' h h' => ?_⟩
  have size {r : Request} (h : r.Rules P) : P.m + P.h < 2 * (r.H' P).card := by
    rw [Request.H', List.toFinset_card_of_nodup h.facts.2.2.2.2.2, h.facts.2.2.2.1]; exact h.2.2.2.2.2.2.2.2.2.2
  have := size h
  have := size h'
  have := card_union_add_card_inter (r.H' P) (r'.H' P)
  have : (r.H' P ∪ r'.H' P).card ≤ P.m := (card_le_univ _).trans (Fintype.card_fin _).le
  omega
end Refine.GyreHelped
