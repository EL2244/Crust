import Gyre.Records.Statement.Meanings
import Gyre.Records.Proof.TypedAlgebra
import Gyre.Party.Bridge.Proof.Codec
/-! # Members and their numbers: reading sets, lists, headers and keys back from what is written -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
variable {p : Setup} {π : Primitives} {c c' : Committee p} {M M' : Members p} {i j l : Party p} {G D : Finset (Party p)}

/-! ## Numbers -/
theorem num_same (ok : c.Ok) (hi : i ∈ c.members) (hj : j ∈ c.members) (e : num c i = num c j) : i = j :=
  ok.2.2.2.2.1 hi hj (ZMod.val_injective _ e)
theorem num_pos (ok : c.Ok) (hj : j ∈ c.members) : 0 < num c j := Nat.pos_of_ne_zero fun e => ok.2.2.2.2.2 j hj ((ZMod.val_eq_zero _).1 e)
theorem member_some {k} (h : member c k = some j) : j ∈ c.members ∧ num c j = k := by simpa using List.find?_some h
theorem member_of (ok : c.Ok) (hj : j ∈ c.members) : member c (num c j) = some j := by
  rcases e : member c (num c j) with _ | i
  · simpa [hj] using List.find?_eq_none.1 e j (List.mem_finRange _)
  · rw [num_same ok (member_some e).1 hj (member_some e).2]
theorem member_iff (ok : c.Ok) {k} : member c k = some j ↔ j ∈ c.members ∧ num c j = k :=
  ⟨member_some, fun ⟨h, e⟩ => e ▸ member_of ok h⟩
theorem both_iff {a b} : both c c' a b = some (i, l) ↔ member c a = some i ∧ member c' b = some l := by
  unfold both; cases member c a <;> cases member c' b <;> simp
theorem both_of (ok : c.Ok) (ok' : c'.Ok) (hi : i ∈ c.members) (hl : l ∈ c'.members) : both c c' (num c i) (num c' l) = some (i, l) :=
  both_iff.2 ⟨member_of ok hi, member_of ok' hl⟩

/-! ## The order of points -/
theorem roll_nodup (c : Committee p) (M : Members p) : (roll c M).Nodup := ranked_nodup c M
theorem roll_length (c : Committee p) (M : Members p) : (roll c M).length = #{i | (M i).isSome} := ranked_length c M
theorem roll_same (h : ∀ i, (M i).isSome = (M' i).isSome) : roll c M = roll c M' := by simp only [roll, h]
theorem roll_le (ok : c.Ok) (hM : ∀ i, (M i).isSome → i ∈ c.members) : (roll c M).length ≤ p.T :=
  (roll_length c M).trans_le ((card_le_card fun i hi => hM i (mem_filter.1 hi).2).trans ok.1)
theorem roll_idx (ok : c.Ok) (hM : ∀ i, (M i).isSome → i ∈ c.members) (hl : (M l).isSome) : (roll c M).idxOf l < p.T :=
  (List.idxOf_lt_length_of_mem (roll_mem.2 hl)).trans_le (roll_le ok hM)
theorem mem_everyone : i ∈ everyone c ↔ i ∈ c.members := by simp [everyone, roll_mem]
theorem everyone_nodup (c : Committee p) : (everyone c).Nodup := roll_nodup ..
theorem everyone_length (c : Committee p) : (everyone c).length = #c.members := by
  rw [← List.toFinset_card_of_nodup (everyone_nodup c)]; congr 1; ext; simp [mem_everyone]
theorem everyone_idx (ok : c.Ok) (hl : l ∈ c.members) : (everyone c).idxOf l < p.T :=
  (List.idxOf_lt_length_of_mem (mem_everyone.2 hl)).trans_le ((everyone_length c).trans_le ok.1)
theorem mem_take {d : List Digest} {k n : ℕ} (hk : k < n) {e} (h : d[k]? = some e) : e ∈ (d.take n).toFinset :=
  List.mem_toFinset.2 (List.mem_iff_getElem?.2 ⟨k, by rwa [List.getElem?_take_of_lt hk]⟩)

/-! ## Sets -/
/-- The parties of a set, in the order of their points. -/
def ordered (c : Committee p) (G : Finset (Party p)) : List (Party p) := roll c fun i => if i ∈ G then some 0 else none
theorem mem_ordered : i ∈ ordered c G ↔ i ∈ G := by simp [ordered, roll_mem]
theorem numbers_eq (c : Committee p) (G) : numbers c G = (ordered c G).map (num c) := rfl
theorem mem_numbers {k} : k ∈ numbers c G ↔ ∃ i ∈ G, num c i = k := by simp [numbers_eq, mem_ordered]
theorem numbers_length (c : Committee p) (G : Finset (Party p)) : (numbers c G).length = #G := by
  rw [numbers_eq, List.length_map, ← List.toFinset_card_of_nodup (l := ordered c G) (roll_nodup ..)]; congr 1; ext; simp [mem_ordered]
theorem numbers_le (ok : c.Ok) (hG : G ⊆ c.members) : (numbers c G).length ≤ p.T :=
  (numbers_length c G).trans_le ((card_le_card hG).trans ok.1)
theorem mem_setOf {L} : i ∈ setOf c L ↔ i ∈ c.members ∧ num c i ∈ L := mem_filter
theorem setOf_subset (c : Committee p) (L) : setOf c L ⊆ c.members := filter_subset ..
theorem setOf_numbers (ok : c.Ok) (hG : G ⊆ c.members) : setOf c (numbers c G) = G := by
  ext i
  simp only [mem_setOf, mem_numbers]
  exact ⟨fun ⟨hi, l, hl, e⟩ => num_same ok (hG hl) hi e ▸ hl, fun h => ⟨hG h, i, h, rfl⟩⟩
theorem numbers_idx (ok : c.Ok) (hG : G ⊆ c.members) (hi : i ∈ c.members) : (numbers c G).idxOf (num c i) = (ordered c G).idxOf i := by
  have key : ∀ L : List (Party p), (∀ l ∈ L, l ∈ c.members) → (L.map (num c)).idxOf (num c i) = L.idxOf i := fun L hL => by
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases e : a = i
      · simp [e]
      · rw [List.map_cons, List.idxOf_cons_ne _ e, List.idxOf_cons_ne _ fun z => e (num_same ok (hL a List.mem_cons_self) hi z),
          ih fun l hl => hL l (List.mem_cons_of_mem _ hl)]
  exact key _ fun l hl => hG (mem_ordered.1 hl)

/-! ## Hellos and objections -/
/-- The hellos and the objections that two lists name. -/
def readHellos (c : Committee p) (L : List (ℕ × Digest × π.kem.EK)) : Hellos p π := fun i =>
  if i ∈ c.members then (L.find? (·.1 = num c i)).map (·.2) else none
def readPairs (c : Committee p) (O : List (ℕ × ℕ)) : Finset (Party p × Party p) :=
  {y | y.1 ∈ c.members ∧ y.2 ∈ c.members ∧ (num c y.1, num c y.2) ∈ O}
theorem readHellos_member {L : List (ℕ × Digest × π.kem.EK)} (h : (readHellos c L i).isSome) : i ∈ c.members :=
  by_contra fun n => by simp [readHellos, n] at h
theorem readHellos_mem {L : List (ℕ × Digest × π.kem.EK)} {m} (h : readHellos c L i = some m) : (num c i, m) ∈ L := by
  simp only [readHellos, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨-, y, hy, rfl⟩ := h
  have e : y.1 = num c i := by simpa using List.find?_some hy
  exact e ▸ List.mem_of_find?_eq_some hy
theorem mem_hellos {M : Hellos p π} {y} : y ∈ hellos c M ↔ ∃ i m, M i = some m ∧ y = (num c i, m) := by
  simp only [hellos, List.mem_filterMap, roll_mem, listed, Option.isSome_map, Option.map_eq_some_iff]
  exact ⟨fun ⟨i, _, m, h, e⟩ => ⟨i, m, h, e.symm⟩, fun ⟨i, m, h, e⟩ => ⟨i, by simp [h], m, h, e.symm⟩⟩
theorem hellos_le (ok : c.Ok) {M : Hellos p π} (hM : ∀ i, (M i).isSome → i ∈ c.members) : (hellos c M).length ≤ p.T :=
  (List.length_filterMap_le ..).trans (roll_le ok fun i hi => hM i (by simpa [listed] using hi))
theorem hellos_read (ok : c.Ok) {M : Hellos p π} (hM : ∀ i, (M i).isSome → i ∈ c.members) : readHellos c (hellos c M) = M := by
  funext i
  unfold readHellos
  split_ifs with hi
  · generalize e : (hellos c M).find? _ = v
    rcases v with _ | y
    · rcases hm : M i with _ | m
      · rfl
      · simpa using List.find?_eq_none.1 e _ (mem_hellos.2 ⟨i, m, hm, rfl⟩)
    · obtain ⟨l, m, hl, rfl⟩ := mem_hellos.1 (List.mem_of_find?_eq_some e)
      have := List.find?_some e
      simp only [decide_eq_true_eq] at this
      rw [← num_same ok (hM l (by simp [hl])) hi this, hl]; rfl
  · exact (Option.not_isSome_iff_eq_none.1 (mt (hM i) hi)).symm
theorem pairs_read (ok : c.Ok) {o : Finset (Party p × Party p)} (ho : ∀ y ∈ o, y.1 ∈ c.members ∧ y.2 ∈ c.members) :
    readPairs c (pairs c o) = o := by
  ext ⟨l, i⟩
  simp only [readPairs, pairs, mem_filter, mem_univ, true_and, List.mem_flatMap, List.mem_map, List.mem_filter, mem_everyone, decide_eq_true_eq,
    Prod.mk.injEq]
  refine ⟨fun ⟨hl, hi, l', hl', i', ⟨hi', h⟩, e, e'⟩ => ?_, fun h => ⟨(ho _ h).1, (ho _ h).2, l, (ho _ h).1, i, ⟨(ho _ h).2, h⟩, rfl, rfl⟩⟩
  rwa [← num_same ok hl' hl e, ← num_same ok hi' hi e']

/-! ## Headers -/
open Gyre.Party.Bridge (digestBytes length_digestBytes length_rows rows_append digests_inj pack_inj digestBytes_inj)
theorem sums_length (c : Committee p) (k : Head p) :
    (((List.ofFn k.sums).take (c.f + 1)).map List.ofFn).flatten.length = min (c.f + 1) (p.f + 1) * 16 := by
  rw [length_rows (n := 16) (by simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact List.length_ofFn), List.length_map, List.length_take,
    List.length_ofFn]
theorem head_length (c : Committee p) (k : Head p) :
    (k.lines c).length = k.digests.length * 64 + Party.packedLen (min (c.f + 1) (p.f + 1) * 16) := by
  rw [Head.lines, List.length_append, Party.pack_length, sums_length, length_rows (n := 64) (by simp), List.length_map]
/-- The bytes of a header fix it, if its sums vanish above the bound. -/
theorem head_inj {k k' : Head p} (hk : ∀ e, c.f < e.val → k.sums e = 0) (hk' : ∀ e, c.f < e.val → k'.sums e = 0)
    (e : k.lines c = k'.lines c) : k = k' := by
  obtain ⟨a, b⟩ := List.append_inj' e (by rw [Party.pack_length, Party.pack_length, sums_length, sums_length])
  have all (k : Head p) : ∀ u ∈ ((List.ofFn k.sums).take (c.f + 1)).map List.ofFn, u.length = 16 := by
    simp only [List.mem_map]; rintro _ ⟨_, -, rfl⟩; exact List.length_ofFn
  have := List.map_injective_iff.2 List.ofFn_injective (rows_append (u := []) (v := []) (all k) (all k')
    (by simp only [List.length_map, List.length_take, List.length_ofFn]) (by rw [pack_inj.1 b])).1
  obtain ⟨d, s⟩ := k; obtain ⟨d', s'⟩ := k'
  obtain rfl := digests_inj.1 a
  refine congrArg (Head.mk d) (funext fun j => ?_)
  by_cases h : c.f < j.val
  · exact (hk j h).trans (hk' j h).symm
  · have := congrArg (·[j.val]?) this
    simpa only [List.getElem?_take_of_lt (show j.val < c.f + 1 by omega), List.getElem?_ofFn, dif_pos j.isLt, Option.some.injEq] using this
theorem lines_eq {h : Party p → Option (Head p)} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (m) :
    lines c h m = ((ordered c D).map fun i => ((h i).map (Head.lines c)).getD []).flatten ++ m.elim [] digestBytes := by
  rw [lines, show roll c _ = ordered c D from roll_same fun i => by
    by_cases hi : i ∈ D
    · simp [hi, (hD i).2 hi]
    · simp [hi, Option.not_isSome_iff_eq_none.1 (mt (hD i).1 hi)], ← List.filterMap_eq_map]
  refine congrArg (List.flatten · ++ _) (List.filterMap_congr fun i hi => ?_)
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 ((hD i).2 (mem_ordered.1 hi))
  simp [e]
/-- The bytes of a first view fix its headers and the digest of its matrix, given the dealers and the sizes. -/
theorem lines_inj {h h' : Party p → Option (Head p)} {m m' : Option Digest} {n} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (hD' : ∀ i, (h' i).isSome ↔ i ∈ D)
    (a : ∀ i, ∀ k ∈ h i, k.digests.length = n ∧ ∀ e, c.f < e.val → k.sums e = 0)
    (a' : ∀ i, ∀ k ∈ h' i, k.digests.length = n ∧ ∀ e, c.f < e.val → k.sums e = 0) (e : lines c h m = lines c h' m') : h = h' ∧ m = m' := by
  have size {h : Party p → Option (Head p)} (hD : ∀ i, (h i).isSome ↔ i ∈ D) (a : ∀ i, ∀ k ∈ h i, k.digests.length = n ∧ ∀ e, c.f < e.val → k.sums e = 0) :
      ∀ u ∈ (ordered c D).map fun i => ((h i).map (Head.lines c)).getD [], u.length = n * 64 + Party.packedLen (min (c.f + 1) (p.f + 1) * 16) := by
    simp only [List.mem_map]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 ((hD i).2 (mem_ordered.1 hi))
    rw [e, Option.map_some, Option.getD_some, head_length, (a i k e).1]
  rw [lines_eq hD, lines_eq hD'] at e
  obtain ⟨e₁, e₂⟩ := rows_append (size hD a) (size hD' a') (by simp only [List.length_map]) e
  refine ⟨funext fun i => ?_, ?_⟩
  · by_cases hi : i ∈ D
    · obtain ⟨k, z⟩ := Option.isSome_iff_exists.1 ((hD i).2 hi)
      obtain ⟨k', z'⟩ := Option.isSome_iff_exists.1 ((hD' i).2 hi)
      have := List.map_inj_left.1 e₁ i (mem_ordered.2 hi)
      rw [z, z'] at this ⊢
      rw [head_inj (a i k z).2 (a' i k' z').2 this]
    · rw [Option.not_isSome_iff_eq_none.1 (mt (hD i).1 hi), Option.not_isSome_iff_eq_none.1 (mt (hD' i).1 hi)]
  · rcases m with _ | d <;> rcases m' with _ | d'
    · rfl
    · simpa using congrArg List.length e₂
    · simpa using congrArg List.length e₂
    · rw [digestBytes_inj.1 e₂]
/-- The form of the headers and of the matrix in a first view of the batch. -/
def Parsed (b : Below p π) (L : List ℕ) (rest : Bytes) (h : Party p → Option (Head p)) (m : Option Digest) : Prop :=
  numbers b.1.com (setOf b.1.com L) = L ∧ (∀ i, (h i).isSome ↔ i ∈ setOf b.1.com L) ∧
    (∀ i, ∀ k ∈ h i, k.digests.length = (roll b.1.com b.2).length ∧ ∀ e, b.1.com.f < e.val → k.sums e = 0) ∧
    m.isSome = b.1.name.isSome ∧ lines b.1.com h m = rest
theorem parse_iff {r : Core p π} {sid L rest b h m} : r.parse sid L rest = some (b, h, m) ↔ r.batch sid = some b ∧ Parsed b L rest h m := by
  unfold Core.parse
  rcases r.batch sid with _ | b'
  · simp
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.dite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, rfl, e⟩
    have := a.2.choose_spec
    rw [e] at this
    exact ⟨rfl, a.1, this⟩
  · rintro ⟨rfl, a, P⟩
    have x : ∃ y : (Party p → Option (Head p)) × Option Digest, (∀ i, (y.1 i).isSome ↔ i ∈ setOf b'.1.com L) ∧
      (∀ i, ∀ k ∈ y.1 i, k.digests.length = (roll b'.1.com b'.2).length ∧ ∀ e, b'.1.com.f < e.val → k.sums e = 0) ∧
      y.2.isSome = b'.1.name.isSome ∧ lines b'.1.com y.1 y.2 = rest := ⟨(h, m), P⟩
    have Q := x.choose_spec
    exact ⟨⟨a, x⟩, rfl, Prod.ext_iff.2 (lines_inj Q.1 P.1 Q.2.1 P.2.1 (Q.2.2.2.trans P.2.2.2.symm))⟩
/-- A first view that a party writes is read back. -/
theorem parse_lines {r : Core p π} {sid b} {h : Party p → Option (Head p)} {m : Option Digest} (hb : r.batch sid = some b) (ok : b.1.com.Ok)
    (sub : D ⊆ b.1.com.members) (hD : ∀ i, (h i).isSome ↔ i ∈ D)
    (a : ∀ i, ∀ k ∈ h i, k.digests.length = (roll b.1.com b.2).length ∧ ∀ e, b.1.com.f < e.val → k.sums e = 0) (hm : m.isSome = b.1.name.isSome) :
    r.parse sid (numbers b.1.com D) (lines b.1.com h m) = some (b, h, m) :=
  parse_iff.2 ⟨hb, by rw [setOf_numbers ok sub], by rwa [setOf_numbers ok sub], a, hm, rfl⟩
theorem parse_congr {r r' : Core p π} {sid} (h : r.batch sid = r'.batch sid) (L rest) : r.parse sid L rest = r'.parse sid L rest := by
  rw [Core.parse, Core.parse, h]

/-! ## Seats -/
variable {pub : Public p.N π} {f T : ℕ} {ids : List π.sig.PK}
theorem seats_T (pub : Public p.N π) (f T ids) : (seats pub f T ids).T = T := rfl
theorem seats_f (pub : Public p.N π) (f T ids) : (seats pub f T ids).f = f := rfl
/-- An honest party sits at its key. A corrupt one sits by place, at a key that is no honest party's. -/
theorem seat_some {k} (h : seat pub ids k = some j) : ∃ v, ids[k]? = some v ∧
    (j ∉ p.C ∧ pub j = v ∨ j ∈ p.C ∧ p.C.toList[k]? = some j ∧ ∀ l ∉ p.C, pub l ≠ v) := by
  obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨v, hv, ?_⟩
  rcases a : (List.finRange p.N).find? fun j => j ∉ p.C ∧ pub j = v with _ | l <;> rw [a] at e
  · exact .inr ⟨mem_toList.1 (List.mem_of_getElem? e), e, fun l hl z => by simpa [hl, z] using List.find?_eq_none.1 a l (List.mem_finRange _)⟩
  · cases e; exact .inl (by simpa using List.find?_some a)
theorem mem_seats : j ∈ (seats pub f T ids).members ↔ ∃ k, seat pub ids k = some j := by
  simp only [seats, mem_filter, mem_univ, true_and, List.find?_isSome, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, let ⟨_, e, _⟩ := seat_some h; (List.getElem?_eq_some_iff.1 e).1, h⟩⟩
theorem seats_point (hj : j ∈ (seats pub f T ids).members) :
    ∃ k < ids.length, seat pub ids k = some j ∧ (seats pub f T ids).point j = (k + 1 : ℕ) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
  exact ⟨k, List.mem_range.1 (List.mem_of_find?_eq_some e), by simpa using List.find?_some e, by simp only [seats, e, Option.elim_some]⟩
theorem members_lt (ok : c.Ok) : #c.members < q := by
  have := card_le_card_of_injOn (s := c.members) (t := Ioo 0 q) (num c)
    (fun j hj => mem_coe.2 (mem_Ioo.2 ⟨num_pos ok hj, ZMod.val_lt _⟩)) fun _ a _ b => num_same ok a b
  rw [Nat.card_Ioo] at this
  exact this.trans_lt (by norm_num)
/-- If each place has a member of its own, then a member sits at its number. -/
theorem seat_num (ok : (seats pub f T ids).Ok) (len : #(seats pub f T ids).members = ids.length) (hj : j ∈ (seats pub f T ids).members) :
    seat pub ids (num (seats pub f T ids) j - 1) = some j := by
  obtain ⟨k, lt, s, e⟩ := seats_point hj
  have := members_lt ok
  rwa [num, e, ZMod.val_natCast_of_lt (by omega), Nat.add_sub_cancel]
theorem mark_inj (hc : Countable π.sig.PK) {label label' : Bytes} {ids ids' : List π.sig.PK} (e : mark label ids = mark label' ids') :
    label = label' ∧ ids = ids' :=
  Prod.mk.inj (epsilon_spec (p := fun f : Bytes × List π.sig.PK → ℕ => f.Injective) (exists_injective_nat _) e)

/-! ## Records -/
variable [Inhabited π.kem.EK]
/-- The link keys by party. -/
def readKeys (c : Committee p) (links : List π.kem.EK) : Party p → π.kem.EK := fun j =>
  if j ∈ c.members then links.getD (num c j - 1) default else default
theorem seated_com (s : Sheet π) : (s.seated pub).com = seats pub s.f s.T s.ids := rfl
theorem seated_keys (s : Sheet π) : (s.seated pub).keys = readKeys (s.seated pub).com s.links := rfl
theorem seated_sheet (s : Sheet π) : (s.seated pub).toSheet = s := rfl
/-- The identity key of a member of a record whose identity keys can be written out again. -/
theorem seated_vk {s : Sheet π} (ok : (s.seated pub).com.Ok) (all : (everyone (s.seated pub).com).map (s.seated pub).vk = s.ids.map some)
    (hj : j ∈ (s.seated pub).com.members) : ∃ v, (s.seated pub).vk j = some v ∧ (j ∉ p.C ∧ pub j = v ∨ j ∈ p.C ∧ ∀ l ∉ p.C, pub l ≠ v) := by
  have len := congrArg List.length all
  rw [List.length_map, List.length_map, everyone_length] at len
  obtain ⟨v, e, h⟩ := seat_some (seat_num ok len hj)
  exact ⟨v, e, h.imp id fun a => ⟨a.1, a.2.2⟩⟩
theorem vk_honest {s : Sheet π} (ok : (s.seated pub).com.Ok) (all : (everyone (s.seated pub).com).map (s.seated pub).vk = s.ids.map some)
    (hj : j ∈ (s.seated pub).com.members) (hC : j ∉ p.C) : (s.seated pub).vk j = some (pub j) := by
  obtain ⟨v, e, ⟨-, rfl⟩ | ⟨h, -⟩⟩ := seated_vk ok all hj
  exacts [e, absurd h hC]
theorem vk_corrupt {s : Sheet π} (ok : (s.seated pub).com.Ok) (all : (everyone (s.seated pub).com).map (s.seated pub).vk = s.ids.map some)
    (hj : j ∈ (s.seated pub).com.members) (hC : j ∈ p.C) (hl : l ∉ p.C) : (s.seated pub).vk j ≠ some (pub l) := by
  obtain ⟨v, e, ⟨h, -⟩ | ⟨-, h⟩⟩ := seated_vk ok all hj
  exacts [absurd hC h, fun z => h l hl (Option.some.inj (z.symm.trans e))]
end Gyre.Records.Typed
