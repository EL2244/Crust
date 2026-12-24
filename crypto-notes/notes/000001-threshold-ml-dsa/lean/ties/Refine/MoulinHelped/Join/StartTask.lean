import Refine.MoulinHelped.Join.StartOpen
import Refine.MoulinHelped.Statement.Game
open MoulinHelped
/-! # The game's test of a task, read in both directions -/
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {w : Wires G} {j : Party G} {data : Bytes} {parts : List Bytes} {t : MoulinHelped.Task G} {keys : Party G → ℕ}

def homeOf (w : Wires G) (y : Bytes) : Option ℕ := (w.committees.find? (·.2.2 = y)).map (·.1)
def namedIn (ρ : ℕ) (sts : Bytes) : Finset (Party G) := (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i))
def heldIn (w : Wires G) (j : Party G) (S : Finset (Party G)) (ρ : ℕ) (nm : Bytes) :=
  w.stored.find? fun y => y.2.1 = nm ∧ y.2.2.1.committee = ρ ∧ (j ∈ S → y.1 = j)
def pointsOf (S : Finset (Party G)) : List ℕ := (S.sort (· ≤ ·)).map G.point
/-- The signers that a packed or plain batch names, by their points. -/
def pointsIn (T : Bytes) : Finset ℕ := (T.tail.map (·.val)).toFinset
variable (X w j) in
/-- The parts name the task t, with these places of pair keys. -/
def Names' (parts : List Bytes) (t : MoulinHelped.Task G) (keys : Party G → ℕ) : Prop :=
  ∃ (kd kb : Fin 256) (ros sts nm : Bytes) (more : List Bytes) (ρ : ℕ), parts = text "moulin-h-1" :: [kd] :: [kb] :: ros :: sts :: nm :: more ∧
    homeOf w ros = some ρ ∧ let S : Finset (Party G) := namedIn ρ sts
    (kd = 1 ∧ more = [] ∧ (kb = 0 ∧ nm = [] ∧ S = G.members ρ ∧ sts = counted (pointsOf S)) ∧ t = .keygen ρ ∧ keys = 0) ∨
    ∃ x, heldIn w j S ρ nm = some x ∧
      ((∃ T : Bytes, kd = 2 ∧ more = [T, startKeyHash X x.2.2.1] ∧ sts = counted (pointsOf S) ∧ T = counted ((pointsIn T).sort (· ≤ ·)) ∧
        t = .batch S x.2.2.1 ⟨kb, 0, 0, pointsIn T⟩ ∧ keys = x.2.2.2) ∨
      (∃ (T : Bytes) (a b : Fin 256), kd = 4 ∧ more = [T, [a, b], startKeyHash X x.2.2.1] ∧ a ≠ 0 ∧ sts = counted (pointsOf S) ∧
        T = counted ((pointsIn T).sort (· ≤ ·)) ∧ t = .batch S x.2.2.1 ⟨kb, a, b, pointsIn T⟩ ∧ keys = x.2.2.2) ∨
      ∃ new ρ', kd = 3 ∧ more = [new, startKeyHash X x.2.2.1] ∧ homeOf w new = some ρ' ∧ kb = 0 ∧
        sts = le 1 #S ++ (pointsOf S).flatMap (le 2) ∧ t = .reshare S x.2.2.1 ρ' ∧ keys = if j ∈ S then x.2.2.2 else 0)

theorem tests_names (h : testsOf X w j data = some (parts, t, keys)) : decodeParts data = some parts ∧ Names' X w j parts t keys := by
  unfold testsOf at h
  split at h
  swap
  · cases h
  rename_i ver kd kb ros sts nm more e
  dsimp only at h
  split at h
  swap
  · cases h
  rename_i ρ hρ
  have fin {c : Prop} [Decidable c] {z : MoulinHelped.Task G × (Party G → ℕ)} {p : List Bytes}
      (h : (if c then some z >>= fun z => if ver = text "moulin-h-1" then some (p, z.1, z.2) else none
        else none >>= fun z : MoulinHelped.Task G × (Party G → ℕ) => if ver = text "moulin-h-1" then some (p, z.1, z.2) else none) = some (parts, t, keys)) :
      c ∧ ver = text "moulin-h-1" ∧ parts = p ∧ t = z.1 ∧ keys = z.2 := by
    simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
    split_ifs at h with c d
    cases h; exact ⟨c, d, rfl, rfl, rfl⟩
  split at h
  · rename_i k1
    obtain ⟨c, rfl, rfl, rfl, rfl⟩ := fin h
    exact ⟨e, kd, kb, ros, sts, nm, _, ρ, rfl, hρ, .inl ⟨Fin.ext k1, rfl, c, rfl, rfl⟩⟩
  · rename_i T y x k1 hx
    obtain ⟨c, rfl, rfl, rfl, rfl⟩ := fin h
    exact ⟨e, kd, kb, ros, sts, nm, _, ρ, rfl, hρ, .inr ⟨x, hx, .inl ⟨T, Fin.ext k1, by rw [c.2.2], c.1, c.2.1, rfl, rfl⟩⟩⟩
  · rename_i T a b y x k1 hx
    obtain ⟨c, rfl, rfl, rfl, rfl⟩ := fin h
    exact ⟨e, kd, kb, ros, sts, nm, _, ρ, rfl, hρ, .inr ⟨x, hx, .inr (.inl ⟨T, a, b, Fin.ext k1, by rw [c.2.2.2], c.1, c.2.1, c.2.2.1, rfl, rfl⟩)⟩⟩
  · rename_i new y x k1 hx
    split at h
    swap
    · cases h
    rename_i ρ' h'
    obtain ⟨c, rfl, rfl, rfl, rfl⟩ := fin h
    exact ⟨e, kd, kb, ros, sts, nm, _, ρ, rfl, hρ, .inr ⟨x, hx, .inr (.inr ⟨new, ρ', Fin.ext k1, by rw [c.2.2], h', c.1, c.2.1, rfl, rfl⟩)⟩⟩
  · cases h
theorem names_tests (e : decodeParts data = some parts) (h : Names' X w j parts t keys) : testsOf X w j data = some (parts, t, keys) := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, rfl, hρ, h⟩ := h
  unfold homeOf at hρ
  unfold testsOf
  rw [e]
  dsimp only
  rw [hρ]
  dsimp only
  rcases h with ⟨rfl, rfl, c, rfl, rfl⟩ | ⟨x, hx, h⟩
  · erw [if_pos c]; simp
  unfold heldIn namedIn at hx
  rw [hx]
  rcases h with ⟨T, rfl, rfl, c, cT, rfl, rfl⟩ | ⟨T, a, b, rfl, rfl, c, d, cT, rfl, rfl⟩ | ⟨new, ρ', rfl, rfl, h', c, d, rfl, rfl⟩
  · show (if _ then _ else _) = _
    erw [if_pos ⟨c, cT, rfl⟩]; simp [namedIn, pointsIn]
  · show (if _ then _ else _) = _
    erw [if_pos ⟨c, d, cT, rfl⟩]; simp [namedIn, pointsIn]
  · unfold homeOf at h'
    show (match (w.committees.find? (·.2.2 = new)).map (·.1) with | some ρ' => _ | _ => _) = _
    rw [h']
    dsimp only
    erw [if_pos ⟨c, d, rfl⟩]; simp [namedIn]

theorem le_one' (p : ℕ) : le 1 p = [Fin.ofNat 256 p] := by simp [le]
theorem mem_counted (l : List ℕ) (x : Fin 256) : x ∈ (counted l).tail ↔ ∃ p ∈ l, Fin.ofNat 256 p = x := by
  simp [counted, le_one', eq_comm]
theorem point_byte (ok : G.Ok) {ρ} {i i' : Party G} (hi : i ∈ G.members ρ) (hi' : i' ∈ G.members ρ) (e : Fin.ofNat 256 (G.point i') = .ofNat 256 (G.point i)) : i' = i := by
  have := congrArg Fin.val e
  have b := (ok.1 i).2; have c := (ok.1 i').2
  simp only [Fin.val_ofNat] at this
  exact (ok.2 ρ).1.injOn hi' hi (by omega)
theorem named_counted (ok : G.Ok) {S : Finset (Party G)} {ρ} (h : S ⊆ G.members ρ) : namedIn ρ (counted (pointsOf S)) = S := by
  ext i
  simp only [namedIn, mem_filter, List.contains_iff_mem, mem_counted, pointsOf, List.mem_map, mem_sort]
  exact ⟨fun ⟨a, _, ⟨i', m, rfl⟩, e⟩ => point_byte ok a (h m) e ▸ m, fun m => ⟨h m, _, ⟨i, m, rfl⟩, rfl⟩⟩
theorem named_wide (ok : G.Ok) {S : Finset (Party G)} {ρ} (h : S ⊆ G.members ρ) (n : ℕ) : namedIn ρ (le 1 n ++ (pointsOf S).flatMap (le 2)) = S := by
  ext i
  have two (p : ℕ) : le 2 p = [Fin.ofNat 256 p, Fin.ofNat 256 (p / 256)] := by simp [le, List.range_succ]
  simp only [namedIn, mem_filter, List.contains_iff_mem, le_one', List.cons_append, List.nil_append, List.tail_cons, List.mem_flatMap, pointsOf,
    List.mem_map, mem_sort, two, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨fun ⟨a, _, ⟨i', m, rfl⟩, e⟩ => ?_, fun m => ⟨h m, _, ⟨i, m, rfl⟩, .inl rfl⟩⟩
  rcases e with e | e
  · exact point_byte ok a (h m) e.symm ▸ m
  · have := congrArg Fin.val e
    have b := ok.1 i; have c := ok.1 i'
    simp only [Fin.val_ofNat] at this
    omega
theorem decode_some (e : decodeParts data = some parts) : data = encode parts := by
  unfold decodeParts at e
  split at e
  · rename_i h; cases e; exact h.choose_spec.symm
  · cases e
theorem part_of (e : decodeParts data = some parts) (n : ℕ) : part data n = parts.getD n [] := by rw [part, e]; rfl

/-- The parties that get a ciphertext from j at the start. -/
theorem targets_sizes (o : #t.parties ≤ 128) (n : #t.receivers ≤ 128) (hd : j ∈ t.parties → j ∉ t.receivers) : (openTargets t j).length ≤ 256 ∧
    (∀ i ∈ openTargets t j, i ∈ t.parties ∨ i ∈ t.receivers) ∧ (t.attempts ≠ 0 → openTargets t j = []) := by
  have o' : t.partyList.length ≤ 128 := by rwa [Task.partyList, length_sort]
  have n' : t.receiverList.length ≤ 128 := by rwa [Task.receiverList, length_sort]
  have mo (i) : i ∈ t.partyList ↔ i ∈ t.parties := mem_sort _
  have mn (i) : i ∈ t.receiverList ↔ i ∈ t.receivers := mem_sort _
  have er (l : List (Party G)) : (l.erase j).length ≤ l.length := List.length_erase_le
  rcases t with ρ | ⟨S, key, K, _ | k, u, T⟩ | ⟨S, key, ρ⟩
  · have : openTargets (.keygen ρ : MoulinHelped.Task G) j = if j ∈ (Task.keygen ρ : MoulinHelped.Task G).partyList then (Task.keygen ρ : MoulinHelped.Task G).partyList.erase j else [] := by
      simp only [openTargets, Link.fields, Task.rounds, if_true, List.cons_append, List.getD_cons_zero, List.filter_cons, List.filter_nil, Field.senders]
      split_ifs <;> simp_all [Field.targets]
    rw [this]
    refine ⟨?_, fun i => ?_, fun h => absurd rfl h⟩ <;> split_ifs
    exacts [(er _).trans (by omega), by simp, fun h => .inl ((mo _).1 (List.mem_of_mem_erase h)), by simp]
  · have : openTargets (.batch S key ⟨K, 0, u, T⟩ : MoulinHelped.Task G) j = [] := by
      simp [openTargets, Link.fields, Task.rounds, Field.targets]
    simp [this]
  · have : openTargets (.batch S key ⟨K, k + 1, u, T⟩ : MoulinHelped.Task G) j = [] := by
      simp [openTargets, Link.fields, Task.rounds, Field.targets]
    simp [this]
  · generalize e : (Task.reshare S key ρ : MoulinHelped.Task G) = t at *
    have : openTargets t j = (if j ∈ t.partyList then t.receiverList.erase j else []) ++ if j ∈ t.receiverList then (t.partyList ++ t.receiverList).erase j else [] := by
      subst e
      simp only [openTargets, Link.fields, Task.rounds, if_true, List.cons_append, List.getD_cons_zero, List.filter_cons, List.filter_nil, Field.senders]
      split_ifs <;> simp_all [Field.targets]
    rw [this]
    have a := er t.receiverList; have b := er (t.partyList ++ t.receiverList)
    rw [List.length_append] at b
    refine ⟨?_, fun i h => ?_, fun h => absurd (e ▸ rfl) h⟩
    · split_ifs with c d
      · exact absurd ((mn _).1 d) (hd ((mo _).1 c))
      all_goals simp only [List.length_append, List.length_nil]; omega
    · rw [← mo, ← mn, ← List.mem_append]
      rcases List.mem_append.1 h with h | h <;> split_ifs at h
      · exact List.mem_append_right _ (List.mem_of_mem_erase h)
      · cases h
      · exact List.mem_of_mem_erase h
      · cases h
end Refine.Helped
