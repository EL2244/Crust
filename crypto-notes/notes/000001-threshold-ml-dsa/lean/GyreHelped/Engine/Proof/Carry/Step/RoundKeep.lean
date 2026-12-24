import GyreHelped.Engine.Proof.Carry.Step.RoundFacts
/-! # Keeping the states beside each other through the hand-off and the rounds

A move that changes neither the runs that count, the takes nor the processes of key generation keeps `Beside` when the bare layer's
record of each lane follows the messages of its rounds. -/
noncomputable section
namespace GyreHelped.Engine.Rounds
open Classical Finset Function Common
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField} {expandA : Rho → Mat} {sl : Key.Slots L} {n gp : ℕ} {x : Draws p L n}
  {s s' : State p L} {w : MidState p L}

theorem namedK_keys (h : s'.keys = s.keys) (r : Run p) : namedK expandA sl x s' r = namedK expandA sl x s r := by
  funext i
  simp only [namedK, heldKey, helperHeld, State.keyProc, h]
theorem lanes_takes (h : s'.takes = s.takes) (r : Run p) : s'.lanes r = s.lanes r := by simp only [State.lanes, h]
theorem mem_of_idxOf {α : Type} [BEq α] [LawfulBEq α] {l : List α} {a : α} {k : ℕ} (h : (l.take n).idxOf? a = some k) :
    k < n ∧ l[k]? = some a := by
  obtain ⟨h1, h2, -⟩ := List.idxOf?_eq_some_iff.1 h
  have h3 : k < n ∧ k < l.length := by simpa using h1
  refine ⟨h3.1, ?_⟩
  rw [List.getElem_take] at h2
  rw [List.getElem?_eq_getElem h3.2, h2]

/-- **A lane of the planted run has its record**, while the lanes taken are at most `n`. -/
theorem rec_exists (hb : Beside expandA sl gp x s w) {r : Run p} (hr : s.born[gp]? = some r) {a : Name p} (ha : a ∈ s.lanes r)
    (hn : (s.lanes r).length ≤ n) (ht : ∃ y ∈ s.takes, y.2.1.rid.run = r) :
    w.2.K = some (namedK expandA sl x s r) ∧ ∃ k v3, k < n ∧ (s.lanes r)[k]? = some a ∧
      w.2.nonces a = some (bareRec expandA x (namedK expandA sl x s r) s a k v3) ∧ ∀ j, (v3 j).isSome → (s.v3 a j).isSome := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 (hb.named.2 ⟨r, hr, ht⟩)
  obtain rfl := hb.K K r hK hr
  have hm : a ∈ (s.lanes r).take n := by rwa [List.take_of_length_le hn]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 hm)
  have e := hb.recs a
  rw [hr, Option.bind_some, hk, Option.bind_some, hK, Option.map_some] at e
  exact ⟨hK, k, _, (mem_of_idxOf hk).1, (mem_of_idxOf hk).2, e, fun j hj => hb.v3 a _ j e hj⟩

/-- A move that leaves the bare layer alone keeps the relation when it leaves the messages of the planted run's lanes alone. -/
theorem keep_still (hb : Beside expandA sl gp x s w) (hborn : s'.born = s.born) (htakes : s'.takes = s.takes)
    (hkeys : s'.keys = s.keys)
    (hmsg : ∀ r a, s.born[gp]? = some r → a ∈ s.lanes r → s'.msg1 a = s.msg1 a ∧ s'.e2 a = s.e2 a)
    (hv3 : ∀ a j, (s.v3 a j).isSome → (s'.v3 a j).isSome) :
    Beside expandA sl gp x s' (({ w.1 with s := s', gcache := fun _ => none } : SimState p L), w.2) := by
  refine ⟨rfl, rfl, hb.asked, hb.keyed, by rw [hborn, htakes]; exact hb.named,
    fun K r hK hr => (hb.K K r hK (hborn ▸ hr)).trans (namedK_keys hkeys r).symm,
    by simp only [hborn, lanes_takes htakes]; exact hb.count, fun a => ?_, fun a rec j h hj => hv3 a j (hb.v3 a rec j h hj)⟩
  refine (hb.recs a).trans ?_
  simp only [hborn, lanes_takes htakes]
  refine Option.bind_congr fun r hr => Option.bind_congr fun k hk => Option.map_congr fun K _ => ?_
  obtain ⟨h1, h2⟩ := hmsg r a hr (List.mem_of_getElem? (mem_of_idxOf hk).2)
  simp only [bareRec, h1, h2]

/-- A round of a lane of the planted run keeps the relation when the bare layer's record of the lane takes the round's message. -/
theorem keep_round (hb : Beside expandA sl gp x s w) (hborn : s'.born = s.born) (htakes : s'.takes = s.takes)
    (hkeys : s'.keys = s.keys) {a₀ : Name p} {rec rec' : Layer.NonceRec L p.N} (h₀ : w.2.nonces a₀ = some rec)
    (hd : rec'.d = rec.d) (hS : rec'.S = rec.S) (hsh : rec'.share = rec.share) (h1 : rec'.msg1 = s'.msg1 a₀)
    (h2 : rec'.e2 = s'.e2 a₀) (h3 : ∀ j, (rec'.v3 j).isSome → (s'.v3 a₀ j).isSome)
    (hmsg : ∀ a, a ≠ a₀ → s'.msg1 a = s.msg1 a ∧ s'.e2 a = s.e2 a) (hv3 : ∀ a j, (s.v3 a j).isSome → (s'.v3 a j).isSome) :
    Beside expandA sl gp x s' (({ w.1 with s := s', gcache := fun _ => none } : SimState p L),
      { w.2 with nonces := update w.2.nonces a₀ (some rec') }) := by
  refine ⟨rfl, rfl, hb.asked, hb.keyed, by rw [hborn, htakes]; exact hb.named,
    fun K r hK hr => (hb.K K r hK (hborn ▸ hr)).trans (namedK_keys hkeys r).symm,
    by simp only [hborn, lanes_takes htakes]; exact hb.count, fun a => ?_, fun a rec₁ j h hj => ?_⟩
  · simp only [hborn, lanes_takes htakes]
    by_cases ha : a = a₀
    · subst ha
      have e := hb.recs a
      rw [h₀] at e
      obtain ⟨r, hr, e⟩ := Option.bind_eq_some_iff.1 e.symm
      obtain ⟨k, hk, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨K, hK, e⟩ := Option.map_eq_some_iff.1 e
      rw [update_self, hr, Option.bind_some, hk, Option.bind_some, hK, Option.map_some]
      congr 1
      obtain ⟨d, S, share, m1, e2, v3⟩ := rec'
      dsimp only at hd hS hsh h1 h2
      rw [hd, hS, hsh, h1, h2, ← e]
      rfl
    · rw [update_of_ne ha]
      refine (hb.recs a).trans ?_
      refine Option.bind_congr fun r _ => Option.bind_congr fun k _ => Option.map_congr fun K _ => ?_
      simp only [bareRec, (hmsg a ha).1, (hmsg a ha).2]
  · by_cases ha : a = a₀
    · subst ha
      simp only [update_self, Option.some.injEq] at h
      subst h
      exact h3 j hj
    · simp only [update_of_ne ha] at h
      exact hv3 a j (hb.v3 a rec₁ j h hj)

/-- A run that counts in a state on the way to the cell is planted there exactly when it is planted in the cell. -/
theorem planted_iff {π : State p L} (he : s.born <+: π.born) (hn : π.born.Nodup) {r : Run p} (hr : r ∈ s.born) :
    s.born[gp]? = some r ↔ π.born[gp]? = some r := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  obtain ⟨hi', -⟩ := List.getElem?_eq_some_iff.1 hi
  have hπ : π.born[i]? = some r := by rw [← hu, List.getElem?_append_left hi']; exact hi
  constructor
  · intro h
    obtain ⟨hg, -⟩ := List.getElem?_eq_some_iff.1 h
    rw [← hu, List.getElem?_append_left hg]; exact h
  · intro h
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hπ
    obtain rfl : gp = i := (List.Nodup.getElem_inj_iff hn).1 (h2.trans h4.symm)
    exact hi
end GyreHelped.Engine.Rounds
