import GyreHelped.Links.Statement.Lazy
/-! # The rule for winning on lists is the wider rule -/
noncomputable section
namespace GyreHelped.Links.Lazy
open Classical Finset Function Common Common.Channels GyreHelped.Engine
variable {p : Setup} {L : Layer.LockField} {E : Rho → Mat} {sl : Key.Slots L} {s : State p L} {r : Run p}

theorem mem_seedsIn {W : List (Input 1)} {rho} :
    rho ∈ seedsIn W ↔ ∃ V f pr, V ++ [.listed f, .sealed pr] <+: W ∧ rho = Key.rhoOf (Key.atZero 32 pr) := by
  simp only [seedsIn, List.mem_filterMap, List.mem_tails]
  refine ⟨fun ⟨t, ⟨V, e⟩, h⟩ => ?_, fun ⟨V, f, pr, ⟨u, e⟩, h⟩ => ⟨.listed f :: .sealed pr :: u, ⟨V, by simpa using e⟩, by rw [h]⟩⟩
  split at h
  · rename_i f pr u
    exact ⟨V, f, pr, ⟨u, by simpa using e⟩, (Option.some.inj h).symm⟩
  · cases h
theorem mem_keysIn {W : List (Input 1)} {pk} : pk ∈ keysIn W ↔ ∃ V f pr pt, V ++ [.listed f, .sealed pr, .sealed pt] <+: W ∧
    pk = (Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt) := by
  simp only [keysIn, List.mem_filterMap, List.mem_tails]
  refine ⟨fun ⟨t, ⟨V, e⟩, h⟩ => ?_,
    fun ⟨V, f, pr, pt, ⟨u, e⟩, h⟩ => ⟨.listed f :: .sealed pr :: .sealed pt :: u, ⟨V, by simpa using e⟩, by rw [h]⟩⟩
  split at h
  · rename_i f pr pt u
    exact ⟨V, f, pr, pt, ⟨u, by simpa using e⟩, (Option.some.inj h).symm⟩
  · cases h
theorem mem_views {W} : W ∈ views s r ↔ ∃ a x, s.keyProc (.inl a) r = some x ∧ x.core.view = W := by
  simp only [views, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
theorem mem_keysOf {pk} : pk ∈ keysOf E sl s r ↔ s.Holds E sl r pk := by
  simp only [keysOf, State.Holds, List.mem_append, List.mem_flatMap, mem_views, mem_keysIn, List.mem_filterMap, List.mem_finRange,
    true_and, Option.map_eq_some_iff, Option.mem_def, or_assoc]
  refine or_congr ⟨?_, ?_⟩ (or_congr (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm)
    (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => eq_comm))
  · rintro ⟨_, ⟨a, x, e, rfl⟩, V, f, pr, pt, h⟩
    exact ⟨a, x, V, f, pr, pt, e, h⟩
  · rintro ⟨a, x, V, f, pr, pt, e, h⟩
    exact ⟨_, ⟨a, x, e, rfl⟩, V, f, pr, pt, h⟩
theorem mem_seeds {rho} : rho ∈ (views s r).flatMap seedsIn ↔ s.Opened r rho := by
  simp only [State.Opened, List.mem_flatMap, mem_views, mem_seedsIn]
  constructor
  · rintro ⟨_, ⟨a, x, e, rfl⟩, V, f, pr, h⟩
    exact ⟨a, x, V, f, pr, e, h⟩
  · rintro ⟨a, x, V, f, pr, e, h⟩
    exact ⟨_, ⟨a, x, e, rfl⟩, V, f, pr, h⟩
/-- A run for which a party holds a key or has opened a seed has a process of key generation or a stored key. -/
theorem mem_runs (h : (∃ pk, s.Holds E sl r pk) ∨ ∃ rho, s.Opened r rho) : r ∈ runs s := by
  refine List.mem_append.2 ?_
  have k {x y} (e : s.keyProc x r = some y) : r ∈ s.keys.map (·.core.run) := by
    have h2 := List.find?_some e
    simp only [decide_eq_true_eq] at h2
    exact List.mem_map.2 ⟨y, List.mem_of_find?_eq_some e, h2.2⟩
  have hk {a o} (e : s.helperKey E sl a r = some o) : r ∈ s.keys.map (·.core.run) := by
    obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 e
    exact k hy
  rcases h with ⟨_, ⟨a, x, V, f, pr, pt, e, -⟩ | ⟨a, o, e, -⟩ | ⟨i, o, e, -⟩⟩ | ⟨_, a, x, V, f, pr, e, -⟩
  rotate_right
  · exact .inl (k e)
  · exact .inl (k e)
  · exact .inl (hk e)
  · simp only [State.holderKey, Option.mem_def] at e
    split_ifs at e
    · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 e
      exact .inl (hk hy)
    · obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 e
      have h2 := List.find?_some hy
      simp only [decide_eq_true_eq] at h2
      exact .inr (List.mem_map.2 ⟨y, List.mem_of_find?_eq_some hy, h2.2⟩)
theorem held : Held := by
  intro p L sl H E count n y s
  simp only [wins, HeldWins, State.Strays, mem_keysOf, mem_seeds]
  constructor
  · rintro (⟨c, v, b⟩ | ⟨r, -, ⟨pk, h⟩ | ⟨rho, h⟩⟩)
    · exact .inl ⟨⟨_, .inl ⟨c, rfl⟩, v⟩, b⟩
    · exact .inr (.inl ⟨r, pk, h⟩)
    · exact .inr (.inr ⟨r, rho, h⟩)
  · rintro (⟨⟨pk, a, v⟩, b⟩ | ⟨r, pk, h⟩ | ⟨r, rho, h⟩)
    · by_cases c : s.Counts E y.1 pk
      · exact .inl ⟨c.1, c.2 ▸ v, b⟩
      · exact .inr ⟨_, mem_runs (.inl ⟨_, a.resolve_left c⟩), .inl ⟨_, a.resolve_left c, c⟩⟩
    · exact .inr ⟨r, mem_runs (.inl ⟨pk, h.1⟩), .inl ⟨pk, h⟩⟩
    · exact .inr ⟨r, mem_runs (E := E) (sl := sl) (.inr ⟨rho, h.1⟩), .inr ⟨rho, h⟩⟩
theorem wins_eq (H : Bytes → Out) (E : Rho → Mat) (sl : Key.Slots L) (count n : ℕ) :
    wins (p := p) H E sl count n = HeldWins H E sl count n := funext fun y => funext fun s => propext (held p L sl H E count n y s)
end GyreHelped.Links.Lazy
