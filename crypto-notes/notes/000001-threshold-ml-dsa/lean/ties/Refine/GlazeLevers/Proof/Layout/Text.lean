import Refine.GlazeLevers.Statement.Layout
/-! # Facts on the text of the layout -/
noncomputable section
namespace Refine.GlazeLevers.Lay
open Classical Layout
variable {L : Layout}

theorem cap_le (c) : cap c ≤ 65536 := by cases c <;> decide
theorem values_le (h : L.Fits) : L.values ≤ 256 * L.samples ∧ 256 * L.samples ≤ 65536 ∧ 4 * L.fours ≤ L.samples := by
  have := h.2.2.2.2.2.2.2.1.trans (cap_le _)
  unfold samples at *; omega
theorem value_lt {k i} (hk : k < L.coins + 5 * L.groups) (hi : i ≤ L.squares) : L.value k i + 4 * L.blocks < L.values := by
  have : (k + 1) * (L.squares + 1) ≤ (L.coins + 5 * L.groups) * (L.squares + 1) := Nat.mul_le_mul_right _ hk
  unfold value values; rw [Nat.add_mul, Nat.one_mul] at this; omega
theorem value_inj {k i k' i'} (hi : i ≤ L.squares) (hi' : i' ≤ L.squares) (e : L.value k i = L.value k' i') : k = k' ∧ i = i' := by
  have d (k i) (hi : i ≤ L.squares) : L.value k i / (L.squares + 1) = k := by
    unfold value; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have := d k i hi; rw [e, d k' i' hi'] at this; subst this
  exact ⟨rfl, by unfold value at e; omega⟩
theorem value_below {k i} (hk : k < L.coins) (hi : i ≤ L.squares) (j) : L.value k i < L.value L.coins j := by
  have : (k + 1) * (L.squares + 1) ≤ L.coins * (L.squares + 1) := Nat.mul_le_mul_right _ hk
  unfold value; rw [Nat.add_mul, Nat.one_mul] at this; omega
theorem mem_late {v} : v ∈ L.late ↔ (∃ k < L.coins, v = L.value k L.squares) ∨ ∃ j < 4 * L.blocks, v = L.value L.coins j := by
  simp [late, eq_comm]
theorem late_lt (h : L.Fits) : ∀ v ∈ L.late, v < L.values := by
  intro v hv
  rcases mem_late.1 hv with ⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩
  · have := value_lt (L := L) (k := k) (by omega) le_rfl; omega
  · have := value_lt (L := L) (k := L.coins) (i := 0) (by have := h.2.2.1; omega) (by omega)
    unfold value at *; omega
theorem late_nodup : L.late.Nodup := by
  refine List.Nodup.append (List.nodup_range.map fun a b e => (value_inj le_rfl le_rfl e).1) (List.nodup_range.map fun a b e => by unfold value at e; omega) ?_
  intro v h1 h2
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h1; obtain ⟨j, -, e⟩ := List.mem_map.1 h2
  have := value_below (List.mem_range.1 hk) le_rfl j; omega
theorem late_length : L.late.length = L.coins + 4 * L.blocks := by simp [late]

/-! Units -/
def ends (L : Layout) : List ℕ := (List.range' 1 (L.chain - 1)).filter L.Ends
theorem units_length : L.units.length = (ends L).length + 2 := by simp [units, ends]
theorem unit_cases {u} (hu : u < L.units.length) : (u = 0 ∧ L.units[u]! = (L.chain + 3, L.index - 3)) ∨ (u = 1 ∧ L.units[u]! = (L.chain, 3)) ∨
    2 ≤ u ∧ ∃ i, (ends L)[u - 2]? = some i ∧ L.units[u]! = (i - 1, 2) ∧ 1 ≤ i ∧ i < L.chain ∧ L.Ends i := by
  rw [units_length] at hu
  match u with
  | 0 => exact .inl ⟨rfl, rfl⟩
  | 1 => exact .inr (.inl ⟨rfl, rfl⟩)
  | u + 2 =>
    have hu : u < (ends L).length := by omega
    have m := List.mem_filter.1 (List.getElem_mem hu)
    have r := List.mem_range'_1.1 m.1
    refine .inr (.inr ⟨by omega, (ends L)[u], by simp, ?_, r.1, Nat.lt_of_lt_of_le r.2 (by have := Nat.lt_of_le_of_lt r.1 r.2; omega), of_decide_eq_true m.2⟩)
    show (((ends L).map fun i => (i - 1, 2)))[u]! = _
    simp [hu]
theorem pairs_le (h : L.Fits) : 1 ≤ L.pairs ∧ L.pairs ≤ 22 ∧ L.units.length = L.pairs + 2 := by
  obtain ⟨-, -, -, -, a, b, -⟩ := h
  have : 1 ∈ ends L := List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), decide_eq_true (.inl (by split <;> omega))⟩
  have := List.length_pos_of_mem this
  have : (ends L).length ≤ L.chain - 1 := (List.length_filter_le ..).trans (by simp)
  unfold pairs; rw [units_length]; omega
theorem unit_sized (h : L.Fits) {u} (hu : u < L.units.length) : L.units[u]!.1 + L.units[u]!.2 ≤ L.sources ∧ L.units[u]!.2 ≤ 4 ∧ (2 ≤ u → L.units[u]!.2 = 2) := by
  have := h.2.2.2.2.2.2.1
  unfold sources
  rcases unit_cases hu with ⟨a, e⟩ | ⟨a, e⟩ | ⟨a, i, -, e, b, c, -⟩ <;> rw [e] <;> dsimp only <;> omega
theorem unit_apart {u u' a a'} (hu : u < L.units.length) (hu' : u' < L.units.length) (ha : a < L.units[u]!.2) (ha' : a' < L.units[u']!.2)
    (e : L.units[u]!.1 + a = L.units[u']!.1 + a') : u = u' := by
  rcases unit_cases hu with ⟨c, f⟩ | ⟨c, f⟩ | ⟨c, i, g, f, b, d, z⟩ <;> rcases unit_cases hu' with ⟨c', f'⟩ | ⟨c', f'⟩ | ⟨c', i', g', f', b', d', z'⟩ <;>
    rw [f] at ha e <;> rw [f'] at ha' e <;> dsimp only at ha ha' e <;> try omega
  have : i = i' := by
    unfold Ends at z z'; dsimp only at z z'
    split at z <;> split at z' <;> omega
  subst this
  have nd : (ends L).Nodup := (List.nodup_range' ..).filter _
  obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 g; obtain ⟨p', q'⟩ := List.getElem?_eq_some_iff.1 g'
  have := (List.Nodup.getElem_inj_iff nd).1 (q.trans q'.symm); omega
/-- The number of unit u of coin k. -/
def number (L : Layout) (k u : ℕ) : ℕ := if u < 2 then u * L.coins + k else 2 * L.coins + (L.pairs * k + (u - 2))
theorem owner_of (h : L.Fits) {x} (hx : x < L.coins * L.units.length) :
    (L.owner x).1 < L.coins ∧ (L.owner x).2 < L.units.length ∧ ((L.owner x).2 < 2 ↔ x < 2 * L.coins) ∧ number L (L.owner x).1 (L.owner x).2 = x := by
  obtain ⟨p1, -, p3⟩ := pairs_le h
  have c : 0 < L.coins := Nat.mul_pos h.1 h.2.1
  rw [p3, Nat.mul_add] at hx
  unfold owner number
  split <;> dsimp only
  · have : x / L.coins < 2 := (Nat.div_lt_iff_lt_mul c).2 (by omega)
    have e := Nat.div_add_mod' x L.coins
    exact ⟨Nat.mod_lt _ c, by omega, by omega, by rw [if_pos this, e]⟩
  · have := Nat.mod_lt (x - 2 * L.coins) p1
    have e := Nat.div_add_mod (x - 2 * L.coins) L.pairs
    exact ⟨(Nat.div_lt_iff_lt_mul p1).2 (by omega), by omega, by omega, by rw [if_neg (by omega)]; omega⟩
theorem number_owner (h : L.Fits) {k u} (hk : k < L.coins) (hu : u < L.units.length) : number L k u < L.coins * L.units.length ∧ L.owner (number L k u) = (k, u) := by
  obtain ⟨p1, -, p3⟩ := pairs_le h
  have : L.pairs * (k + 1) ≤ L.pairs * L.coins := Nat.mul_le_mul_left _ hk
  rw [Nat.mul_add] at this
  rw [p3, Nat.mul_add, Nat.mul_comm L.coins L.pairs]
  unfold owner number
  by_cases c : u < 2
  · have : u * L.coins ≤ 1 * L.coins := Nat.mul_le_mul_right _ (by omega)
    rw [if_pos c, if_pos (by omega), Nat.add_comm (u * _), Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega), Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
    exact ⟨by omega, by simp⟩
  · rw [if_neg c, if_neg (by omega), Nat.add_sub_cancel_left, Nat.mul_add_div p1, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by congr 1; omega⟩
theorem seat_of (h : L.Fits) {x a} (hx : x < L.coins * L.units.length) (ha : a < L.size x) :
    (L.seat x).1 < 256 * L.fours ∧ (L.seat x).2 + a < 4 ∧ (2 * L.coins ≤ x → a < 2) := by
  obtain ⟨-, o2, o3, -⟩ := owner_of h hx
  obtain ⟨-, s2, s3⟩ := unit_sized h o2
  obtain ⟨-, -, p3⟩ := pairs_le h
  rw [p3, Nat.mul_add] at hx
  unfold size at ha
  unfold seat fours
  split <;> dsimp only <;> omega
def key (L : Layout) (x a : ℕ) : ℕ := L.value (L.owner x).1 (L.units[(L.owner x).2]!.1 + a)
def spot (L : Layout) (x a : ℕ) : ℕ := 256 * L.sample x a + (L.seat x).1 % 256
theorem mem_placed {y} : y ∈ L.placed ↔ ∃ x < L.coins * L.units.length, ∃ a < L.size x, y = (key L x a, spot L x a) := by
  simp [placed, key, spot, eq_comm]
theorem source_lt (h : L.Fits) {x a} (hx : x < L.coins * L.units.length) (ha : a < L.size x) : L.units[(L.owner x).2]!.1 + a < L.sources := by
  have := (unit_sized h (owner_of h hx).2.1).1; unfold size at ha; omega
theorem nodup_flat (n : ℕ) (s : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (inj : ∀ x < n, ∀ a < s x, ∀ x' < n, ∀ a' < s x', f x a = f x' a' → x = x' ∧ a = a') :
    ((List.range n).flatMap fun x => (List.range (s x)).map (f x)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x hx => List.nodup_range.map_on fun a ha b hb e => (inj x (List.mem_range.1 hx) a (List.mem_range.1 ha) x (List.mem_range.1 hx) b (List.mem_range.1 hb) e).2,
    List.Pairwise.imp_of_mem (fun {x y} hx hy ne v h1 h2 => ?_) List.nodup_range⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h1; obtain ⟨b, hb, e⟩ := List.mem_map.1 h2
  exact ne (inj x (List.mem_range.1 hx) a (List.mem_range.1 ha) y (List.mem_range.1 hy) b (List.mem_range.1 hb) e.symm).1
theorem keys_nodup (h : L.Fits) : (L.placed.map (·.1)).Nodup := by
  have : L.placed.map (·.1) = (List.range (L.coins * L.units.length)).flatMap fun x => (List.range (L.size x)).map (key L x) := by
    simp only [placed, List.map_flatMap, List.map_map]; rfl
  rw [this]
  refine nodup_flat _ _ _ fun x hx a ha x' hx' a' ha' e => ?_
  have s := source_lt h hx ha; have s' := source_lt h hx' ha'
  obtain ⟨e1, e2⟩ := value_inj (by unfold squares; omega) (by unfold squares; omega) e
  have e3 := unit_apart (owner_of h hx).2.1 (owner_of h hx').2.1 ha ha' e2
  refine ⟨by rw [← (owner_of h hx).2.2.2, e1, e3, (owner_of h hx').2.2.2], by rw [e3] at e2; omega⟩
theorem spots_nodup (h : L.Fits) : (L.placed.map (·.2)).Nodup := by
  have : L.placed.map (·.2) = (List.range (L.coins * L.units.length)).flatMap fun x => (List.range (L.size x)).map (spot L x) := by
    simp only [placed, List.map_flatMap, List.map_map]; rfl
  rw [this]
  refine nodup_flat _ _ _ fun x hx a ha x' hx' a' ha' e => ?_
  obtain ⟨-, s, t⟩ := seat_of h hx ha; obtain ⟨-, s', t'⟩ := seat_of h hx' ha'
  unfold spot sample seat at e; unfold seat at s s'
  split at e <;> split at e <;> simp only [*, if_true, if_false] at s s' <;> dsimp only at e s s' <;> omega
theorem sample_lt (h : L.Fits) {x a} (hx : x < L.coins * L.units.length) (ha : a < L.size x) : L.sample x a < 4 * L.fours := by
  obtain ⟨r, s, -⟩ := seat_of h hx ha; unfold sample; omega
theorem placed_lt (h : L.Fits) : ∀ y ∈ L.placed, y.1 < L.values ∧ y.2 < 256 * L.samples := by
  intro y hy
  obtain ⟨x, hx, a, ha, rfl⟩ := mem_placed.1 hy
  have := value_lt (L := L) (k := (L.owner x).1) (i := L.units[(L.owner x).2]!.1 + a) (by have := (owner_of h hx).1; omega) (by have := source_lt h hx ha; unfold squares; omega)
  have := sample_lt h hx ha; have := values_le h
  unfold key spot; dsimp only; omega
theorem late_free (h : L.Fits) : ∀ v ∈ L.late, v ∉ L.placed.map (·.1) := by
  intro v hv m
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  obtain ⟨x, hx, a, ha, rfl⟩ := mem_placed.1 hy
  have s := source_lt h hx ha
  have s' : L.units[(L.owner x).2]!.1 + a ≤ L.squares := by unfold squares; omega
  rcases mem_late.1 hv with ⟨k, -, e⟩ | ⟨j, -, e⟩
  · have := (value_inj s' le_rfl e).2; unfold squares at this; omega
  · have := value_below (owner_of h hx).1 s' j; unfold key at e; dsimp only at e; omega
theorem count_out (n : ℕ) (l : List ℕ) (nd : l.Nodup) (lt : ∀ x ∈ l, x < n) : ((List.range n).filter (· ∉ l)).length + l.length = n := by
  have p : ((List.range n).filter (· ∉ l) ++ l).Perm (List.range n) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.append (List.nodup_range.filter _) nd fun x h1 h2 => by simp at h1; exact h1.2 h2) List.nodup_range).2 fun x => ?_
    have := lt x
    by_cases c : x ∈ l <;> simp [c, this]
  simpa using p.length_eq
theorem room (h : L.Fits) : L.rest.length + L.late.length ≤ L.empty.length := by
  have a := count_out (256 * L.samples) _ (spots_nodup h) fun x m => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact (placed_lt h y hy).2
  have b := count_out L.values (L.placed.map (·.1) ++ L.late) ((keys_nodup h).append late_nodup fun v h1 h2 => late_free h v h2 h1) fun x m => by
    rcases List.mem_append.1 m with m | m
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact (placed_lt h y hy).1
    · exact late_lt h x m
  have e : L.rest = (List.range L.values).filter (· ∉ L.placed.map (·.1) ++ L.late) := List.filter_congr fun x _ => by simp
  have := values_le h
  rw [← e] at b; simp only [List.length_append, List.length_map] at a b
  unfold empty; omega

/-! Slots -/
def given (L : Layout) : List (ℕ × ℕ) := L.placed ++ L.late.zip L.tail ++ L.rest.zip L.empty
theorem tail_length (h : L.Fits) : L.tail.length = L.late.length := by have := room h; simp [tail]; omega
theorem given_keys (h : L.Fits) : (given L).map (·.1) = L.placed.map (·.1) ++ L.late ++ L.rest := by
  have := room h
  rw [given, List.map_append, List.map_append, List.map_fst_zip (tail_length h).ge, List.map_fst_zip (by omega)]
theorem given_spots (h : L.Fits) : (given L).map (·.2) = L.placed.map (·.2) ++ L.tail ++ L.empty.take L.rest.length := by
  have := room h
  rw [given, List.map_append, List.map_append, List.map_snd_zip (tail_length h).le]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem lookup_mem : ∀ {g : List (ℕ × ℕ)}, (g.map (·.1)).Nodup → ∀ y ∈ g, g.lookup y.1 = some y.2
  | (a, b) :: g, nd, y, m => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have : y.1 ≠ a := fun e => nd.1 (List.mem_map.2 ⟨y, m, e⟩)
      rw [List.lookup_cons, show (y.1 == a) = false by simpa using this]
      exact lookup_mem nd.2 y m
theorem slot_given (h : L.Fits) : ∀ y ∈ given L, L.slot y.1 = y.2 := by
  intro y m
  have nd : ((given L).map (·.1)).Nodup := by
    rw [given_keys h]
    refine ((keys_nodup h).append late_nodup fun v h1 h2 => late_free h v h2 h1).append (List.nodup_range.filter _) fun v h1 h2 => ?_
    have := (List.mem_filter.1 h2).2
    rw [decide_eq_true_eq] at this
    rcases List.mem_append.1 h1 with c | c
    · exact this.1 c
    · exact this.2 c
  show ((given L).lookup y.1).getD 0 = _
  rw [lookup_mem nd y m]; rfl
theorem slot_placed (h : L.Fits) : ∀ y ∈ L.placed, L.slot y.1 = y.2 := fun y m => slot_given h y (by simp [given, m])
theorem slot_late (h : L.Fits) : ∀ i < L.late.length, L.slot L.late[i]! = L.empty[L.empty.length - L.late.length + i]! := by
  intro i hi
  have := room h; have t := tail_length h
  have m : (L.late[i], L.tail[i]) ∈ L.late.zip L.tail := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  rw [getElem!_pos _ i hi, slot_given h (L.late[i], L.tail[i]) (by simp [given, m]), getElem!_pos _ _ (by omega)]
  simp [tail]
theorem slot_rest (h : L.Fits) : ∀ i < L.rest.length, L.slot L.rest[i]! = L.empty[i]! := by
  intro i hi
  have := room h
  have m : (L.rest[i], L.empty[i]) ∈ L.rest.zip L.empty := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  rw [getElem!_pos _ i hi, slot_given h (L.rest[i], L.empty[i]) (by simp [given, m]), getElem!_pos _ _ (by omega)]
theorem given_all (h : L.Fits) {v} (hv : v < L.values) : (v, L.slot v) ∈ given L := by
  have : v ∈ (given L).map (·.1) := by
    rw [given_keys h]
    by_cases c : v ∈ L.placed.map (·.1) ++ L.late
    · exact List.mem_append_left _ c
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_range.2 hv, by simpa using c⟩)
  obtain ⟨y, m, rfl⟩ := List.mem_map.1 this
  rwa [slot_given h y m]
theorem slot_lt (h : L.Fits) : ∀ v < L.values, L.slot v < 256 * L.samples := by
  intro v hv
  have : L.slot v ∈ (given L).map (·.2) := List.mem_map_of_mem (f := (·.2)) (given_all h hv)
  have e (x) (m : x ∈ L.empty) : x < 256 * L.samples := List.mem_range.1 (List.mem_filter.1 m).1
  rw [given_spots h] at this
  rcases List.mem_append.1 this with m | m
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨y, hy, e⟩ := List.mem_map.1 m; exact e ▸ (placed_lt h y hy).2
    · exact e _ (List.mem_of_mem_drop m)
  · exact e _ (List.mem_of_mem_take m)
theorem slot_inj (h : L.Fits) {v w} (hv : v < L.values) (hw : w < L.values) (e : L.slot v = L.slot w) : v = w := by
  have nd : ((given L).map (·.2)).Nodup := by
    have := room h
    have ne : L.empty.Nodup := List.nodup_range.filter _
    have out (x) (m : x ∈ L.empty) : x ∉ L.placed.map (·.2) := by simpa using (List.mem_filter.1 m).2
    rw [given_spots h]
    refine ((spots_nodup h).append (ne.sublist (List.drop_sublist ..)) fun x h1 h2 => out x (List.mem_of_mem_drop h2) h1).append (ne.sublist (List.take_sublist ..)) fun x h1 h2 => ?_
    rcases List.mem_append.1 h1 with c | c
    · exact out x (List.mem_of_mem_take h2) c
    · exact List.disjoint_take_drop ne (by omega) h2 c
  exact congrArg (·.1) (List.inj_on_of_nodup_map nd (given_all h hv) (given_all h hw) e)
theorem crossed_lt (h : L.Fits) {y} (c : L.Crossed y) : y.1 < y.2 ∧ y.2 < 4 * L.fours := by
  obtain ⟨x, hx, a, b, ab, hb, rfl⟩ := c
  exact ⟨by unfold sample; omega, sample_lt h hx hb⟩
/-- Two sources of a unit lie on two samples of one four, which are crossed. -/
theorem joined (h : L.Fits) {k s t} (hk : k < L.coins) (j : L.Joined s t) : s < L.sources ∧ t < L.sources ∧ let a := L.source k s / 256; let b := L.source k t / 256
    4 * a + b % 4 < 16 * L.fours ∧ within (4 * a + b % 4) = (a, b) ∧ L.Crossed (a, b) ∧ L.source k s % 256 = L.source k t % 256 := by
  obtain ⟨y, m, j1, j2, j3⟩ := j
  obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.1 m
  rw [← getElem!_pos L.units u hu] at j1 j3
  obtain ⟨hx, o⟩ := number_owner h hk hu
  generalize number L k u = x at hx o
  have sz : L.size x = L.units[u]!.2 := by rw [size, o]
  have at' (r) (h1 : L.units[u]!.1 ≤ r) (h2 : r < L.units[u]!.1 + L.units[u]!.2) : L.source k r = spot L x (r - L.units[u]!.1) := by
    have := slot_placed h _ (mem_placed.2 ⟨x, hx, r - L.units[u]!.1, by omega, rfl⟩)
    rwa [key, o, Nat.add_sub_cancel' h1] at this
  have := (unit_sized h hu).1
  obtain ⟨r1, r2, -⟩ := seat_of h hx (a := t - L.units[u]!.1) (by omega)
  have d (a) : spot L x a / 256 = L.sample x a := by unfold spot; omega
  rw [at' s j1 (by omega), at' t (by omega) j3, d, d]
  refine ⟨by omega, by omega, by unfold sample; omega, by unfold within sample; congr 1 <;> omega, ⟨x, hx, _, _, by omega, by omega, rfl⟩, by unfold spot; omega⟩
theorem products_length (h : L.Fits) : L.products.length ≤ 2 ^ 11 := by
  have := values_le h
  have := List.length_filter_le (fun y => decide (L.Crossed y)) ((List.range (16 * L.fours)).map within)
  simp only [products, List.length_append, List.length_map, List.length_range] at *
  omega
theorem apart : Apart := fun L h => by
  have vl := values_le h
  refine ⟨fun v hv => ⟨slot_lt h v hv, fun w hw => slot_inj h hv hw⟩, fun v m => ?_, ?_, fun y m => ?_, fun k hk s t j => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 m
    have := room h
    rw [← getElem!_pos L.late i hi, slot_late h i hi, last, getElem!_pos L.empty _ (by omega), getElem!_pos L.tail 0 (by rw [tail_length h]; omega)]
    refine Nat.div_le_div_right ?_
    simp only [tail, List.getElem_drop, Nat.add_zero]
    rcases Nat.eq_zero_or_pos i with rfl | p
    · rfl
    · exact (List.pairwise_iff_getElem.1 (List.pairwise_lt_range.filter _) _ _ _ _ (by omega)).le
  · refine List.Nodup.append (List.nodup_range.map fun a b e => congrArg (·.1) e) ((List.nodup_range.map fun a b e => ?_).filter _) fun y h1 h2 => ?_
    · simp only [within, Prod.mk.injEq] at e; omega
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1
      have := (crossed_lt h (of_decide_eq_true (List.mem_filter.1 h2).2)).1; omega
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m; exact ⟨le_rfl, List.mem_range.1 hj⟩
    · have := crossed_lt h (of_decide_eq_true (List.mem_filter.1 m).2); omega
  · obtain ⟨-, -, a, b, c, d⟩ := joined h hk j
    exact ⟨d, List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, List.mem_range.2 a, b⟩, decide_eq_true c⟩)⟩

end Refine.GlazeLevers.Lay
