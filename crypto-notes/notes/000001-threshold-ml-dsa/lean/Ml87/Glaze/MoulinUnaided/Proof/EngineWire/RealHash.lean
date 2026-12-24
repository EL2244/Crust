import Ml87.Glaze.MoulinUnaided.Statement.EngineCompiled
import Ml87.Glaze.Common.Channels.Proof.Running
-- A copy of `MoulinUnaided.Proof.EngineWire.RealHash`, cut to what is used here, with no constant changed.
/-! # Two inputs of streams with one hashed form give a collision of the hash -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} (Γ : Suite G)

theorem parting_mem {S C D : Type} (h : S ⊕ D × C → D) (s s' : S) : ∀ l l' : List C,
    (∃ k ∈ l.tails, (parting h s s' l l').1 = lastInput h s k) ∧ ∃ k ∈ l'.tails, (parting h s s' l l').2 = lastInput h s' k
  | [], l' => ⟨⟨[], by simp, by cases l' <;> rfl⟩, l', by simp, by cases l' <;> rfl⟩
  | c :: l, [] => ⟨⟨c :: l, by simp, rfl⟩, [], by simp, rfl⟩
  | c :: l, c' :: l' => by
    rw [parting]
    split_ifs
    · obtain ⟨⟨k, hk, e⟩, k', hk', e'⟩ := parting_mem h s s' l l'
      exact ⟨⟨k, by simp only [List.tails_cons]; exact .tail _ hk, e⟩, k', by simp only [List.tails_cons]; exact .tail _ hk', e'⟩
    · exact ⟨⟨c :: l, by simp, rfl⟩, c' :: l', by simp, rfl⟩
theorem near_handle (t : Task G) (r : Common G) (n : ℕ) : (r.near t n).handle = r.handle := by
  unfold Common.near; split <;> rfl
theorem nearAll_handles (t : Task G) (l : List (Common G)) : (nearAll t l).map (·.handle) = l.map (·.handle) := by
  induction l with
  | nil => rfl
  | cons r l ih => rw [nearAll, List.map_cons, List.map_cons, near_handle, ih]
/-- Lists with the same hashes are equal, or they hold a collision. -/
theorem hashes_eq {X Y : Type} (f : X → Y) : ∀ l l' : List X, l.map f = l'.map f →
    l = l' ∨ ∃ r ∈ l, ∃ r' ∈ l', r ≠ r' ∧ f r = f r'
  | [], [], _ => .inl rfl
  | [], _ :: _, e => nomatch e
  | _ :: _, [], e => nomatch e
  | r :: l, r' :: l', e => by
    obtain ⟨e1, e2⟩ := List.cons.inj e
    by_cases c : r = r'
    · exact (hashes_eq f l l' e2).imp (fun e => by rw [c, e]) fun ⟨a, ha, b, hb, h⟩ => ⟨a, .tail _ ha, b, .tail _ hb, h⟩
    · exact .inr ⟨r, .head _, r', .head _, c, e1⟩
theorem marked_eq {i j : Party G} {t : Task G} {l l' : List (Common G)} (e : (Γ.marked i j (t, l)).2 = (Γ.marked i j (t, l')).2) :
    l = l' ∨ ∃ r ∈ l, ∃ r' ∈ l', r ≠ r' ∧ Γ.hash (.inr r) = Γ.hash (.inr r') := by
  unfold Suite.marked at e
  split_ifs at e
  swap; · exact .inl e
  obtain ⟨_ | _ | _⟩ := t
  case hand =>
    have := congrArg (List.map (·.handle)) e
    simp only [Digest.near, nearAll_handles, List.map_map] at this
    exact hashes_eq _ _ _ this
  all_goals exact .inl ((List.map_id l).symm.trans (e.trans (List.map_id l')))
theorem clash {x x' : Input G (Digest G) (Name G)} (ne : x ≠ x') (e : Γ.hashed x = Γ.hashed x') :
    ∃ y y', Γ.Hashes y x ∧ Γ.Hashes y' x' ∧ y ≠ y' ∧ Γ.hash y = Γ.hash y' := by
  rcases x with ⟨a, i, j, ⟨t, l⟩, x⟩ | ⟨s, i, j⟩ <;> rcases x' with ⟨a', i', j', ⟨t', l'⟩, x'⟩ | ⟨s', i', j'⟩ <;>
    simp only [Suite.hashed, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at e
  · obtain ⟨rfl, rfl, rfl, e, rfl⟩ := e
    by_cases c : (nameOf (t, l), (Γ.marked i j (t, l)).2) = (nameOf (t', l'), (Γ.marked i j (t', l')).2)
    · obtain rfl : t = t' := congrArg (·.1.1) c
      rcases marked_eq Γ (congrArg (·.2) c) with rfl | ⟨r, hr, r', hr', ne', e'⟩
      · exact absurd rfl ne
      · exact ⟨_, _, .inr ⟨r, hr, rfl⟩, .inr ⟨r', hr', rfl⟩, fun c => ne' (Sum.inr.inj c), e'⟩
    · have p := parting_clash _ _ _ _ _ c e
      obtain ⟨⟨k, hk, e1⟩, k', hk', e2⟩ := parting_mem (Γ.hash ∘ .inl) (nameOf (t, l)) (nameOf (t', l'))
        (Γ.marked i j (t, l)).2 (Γ.marked i j (t', l')).2
      exact ⟨_, _, .inl ⟨k, hk, congrArg _ e1⟩, .inl ⟨k', hk', congrArg _ e2⟩, fun c => p.1 (Sum.inl.inj c), p.2⟩
  · obtain ⟨e, rfl, rfl⟩ := e
    exact ⟨_, _, rfl, rfl, fun c => ne (by cases c; rfl), e⟩
end MoulinUnaided.EngineWire
