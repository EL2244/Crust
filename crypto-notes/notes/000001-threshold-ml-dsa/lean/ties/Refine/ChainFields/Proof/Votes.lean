import Refine.ChainFields.Proof.Undone
/-! # Fields and certificates in the specification -/
noncomputable section
namespace Refine.ChainFields
open Spec Classical
open Common (Bytes)

open _root_.Consensus (be)

theorem number_be : ∀ k n, number (be k n) = n % 256 ^ k
  | 0, _ => by simp [number, be, Nat.mod_one]
  | k + 1, n => by
    have ih := number_be k (n / 256)
    unfold number at ih ⊢
    rw [be, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Nat.pow_succ', Nat.mod_mul]
    show _ + n % 256 = _
    omega

theorem be_number (b : Bytes) : be b.length (number b) = b := by
  induction b using List.reverseRecOn with
  | nil => rfl
  | append_singleton b x ih =>
    have := x.isLt
    have e : number (b ++ [x]) = number b * 256 + x.val := by simp [number]
    rw [List.length_append, List.length_singleton, be, e, show (number b * 256 + x.val) / 256 = number b by omega, ih]
    congr 2
    exact Fin.ext (by show (number b * 256 + x.val) % 256 = x.val; omega)

theorem field_shows {size view : ℕ} {keys b : Bytes} (hv : view < 2 ^ 64) (h : field size view keys = some b) :
    b.length = size ∧ viewOf b = view ∧ keysOf b keys.length = some keys := by
  unfold field at h
  split at h
  swap; · cases h
  obtain rfl := Option.some.inj h
  have l : (be 8 view ++ keys).length = 8 + keys.length := by simp [be_length]
  refine ⟨by simp [be_length]; omega, ?_, ?_⟩
  · rw [viewOf, List.append_assoc, List.take_left' (be_length 8 view), number_be, Nat.mod_eq_of_lt (by omega)]
  · rw [keysOf, if_pos ⟨by simp [be_length], by rw [List.drop_left' l]; simp [zeros]⟩, List.append_assoc,
      List.drop_left' (be_length 8 view), List.take_left]

theorem field_of_keys {b keys : Bytes} {len : ℕ} (h : keysOf b len = some keys) : field b.length (viewOf b) keys = some b := by
  unfold keysOf at h
  split at h
  swap; · cases h
  rename_i c
  obtain rfl := Option.some.inj h
  have l : ((b.drop 8).take len).length = len := by simp; omega
  have l8 : (b.take 8).length = 8 := by simp; omega
  have v : be 8 (viewOf b) = b.take 8 := by
    have := be_number (b.take 8)
    rwa [l8] at this
  have z : zeros (b.length - 8 - len) = (b.drop 8).drop len := by
    rw [List.drop_drop]
    exact (List.eq_replicate_iff.2 ⟨by simp; omega, c.2⟩).symm
  rw [field, l, if_pos c.1, v, z, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem signed : Signed := by
  refine ⟨fun size view keys b hv h => ?_, fun _ _ _ => field_of_keys, fun f h c => by unfold long; omega⟩
  obtain ⟨h1, h2, h3⟩ := field_shows hv h
  refine ⟨h1, h2, h3, fun S A i ht hi hl => ?_⟩
  simp [Side.Passes, h2, hi, ht, ← hl, h3]

theorem keysOf_length {b keys : Bytes} {len : ℕ} (h : keysOf b len = some keys) : keys.length = len := by
  unfold keysOf at h
  split at h
  swap; · cases h
  rename_i c
  obtain rfl := Option.some.inj h
  simp; omega

/-- The keys are cut from the bytes just if they have the voters' lengths and fill the bytes. -/
theorem cut_iff (A : Table) : ∀ (l : List ℕ) (b : Bytes) (keys : List Bytes),
    A.cut l b = some keys ↔ keys.map List.length = l.map A.len ∧ keys.flatten = b
  | [], b, keys => by
    rw [Table.cut]
    constructor
    · intro h; split at h
      · obtain rfl := Option.some.inj h; simp [*]
      · cases h
    · rintro ⟨h, rfl⟩
      obtain rfl : keys = [] := by simpa using h
      simp
  | j :: l, b, keys => by
    rw [Table.cut]
    constructor
    · intro h; split at h
      swap; · cases h
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := (cut_iff A l _ r).1 hr
      simp [h1, h2, *]
    · rintro ⟨h, rfl⟩
      cases keys with
      | nil => simp at h
      | cons k keys =>
        obtain ⟨h1, h2⟩ := List.cons.inj h
        rw [List.flatten_cons, ← h1, if_pos (by simp), List.drop_left, List.take_left, (cut_iff A l _ keys).2 ⟨h2, rfl⟩]
        rfl

theorem parties_pos {b : Bytes} {j : ℕ} (h : j ∈ parties b) : 1 ≤ j := ((Refine.Seed.Proof.sets_match.1 _ 0).2.1 j h).1

theorem verified : Verified := by
  intro S view A c ht hA hc v
  rw [Side.verify, if_neg (by simp), ht]
  dsimp only
  constructor
  · intro h
    split at h
    swap; · cases h
    rename_i hn
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨keys, hk, hx⟩ := Option.bind_eq_some_iff.1 hx
    split at h
    swap; · cases h
    rename_i z
    obtain ⟨k1, k2⟩ := (cut_iff A _ _ _).1 hk
    have short : ∀ b ∈ keys, b.length < 2 ^ 32 := fun b hb =>
      lt_of_le_of_lt (k2 ▸ (List.sublist_flatten_of_mem hb).length_le) hc
    have := ((hA.opens view _ keys (fun j hj => ⟨parties_pos hj, hn j hj⟩) short).1).1 (by simp [hx])
    exact ⟨keys, x, (Option.some.inj h).symm, hn, this.1, k1, k2, this.2.2.2, hx, z⟩
  · rintro ⟨keys, x, rfl, hn, -, k1, k2, -, hx, z⟩
    rw [if_pos hn, (cut_iff A _ _ _).2 ⟨k1, k2⟩, Option.bind_some, hx, Option.bind_some, if_pos z]

/-- Votes of distinct members give their fields by party, rising. -/
theorem byParty_ok (S : Side) : ∀ (l : List (ℕ × Bytes)) (held : List (ℕ × Bytes)), held.Pairwise (·.1 < ·.1) →
    (l.map (·.1)).Nodup → (∀ x ∈ l, x.1 < S.members ∧ x.1 + 1 ∉ held.map (·.1)) →
    ∃ r, S.byParty (l.map fun x => (x.1, some x.2)) held = .ok r ∧ r.Pairwise (·.1 < ·.1) ∧ r.length = held.length + l.length ∧
      ∀ y ∈ r, y ∈ held ∨ ∃ x ∈ l, y = (x.1 + 1, x.2)
  | [], held, hh, _, _ => ⟨held, rfl, hh, rfl, fun _ h => .inl h⟩
  | (i, b) :: l, held, hh, hn, hl => by
    obtain ⟨h1, h2⟩ := hl (i, b) (by simp)
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have ne : ∀ y ∈ held, y.1 ≠ i + 1 := fun y hy e => h2 (List.mem_map.2 ⟨y, hy, e⟩)
    have len : (held.filter (·.1 < i + 1)).length + (held.filter (i + 1 < ·.1)).length = held.length := by
      rw [List.length_eq_length_filter_add (fun y => decide (y.1 < i + 1)) (l := held)]
      congr 2
      exact List.filter_congr fun y hy => by have := ne y hy; simp; omega
    obtain ⟨r, e, r1, r2, r3⟩ := byParty_ok S l (held.filter (·.1 < i + 1) ++ (i + 1, b) :: held.filter (i + 1 < ·.1)) (by
        rw [List.pairwise_append, List.pairwise_cons]
        refine ⟨hh.filter _, ⟨fun y hy => by simpa using (List.mem_filter.1 hy).2, hh.filter _⟩, fun y hy z hz => ?_⟩
        have hy' : y.1 < i + 1 := by simpa using (List.mem_filter.1 hy).2
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy'
        · exact lt_trans hy' (by simpa using (List.mem_filter.1 hz).2)) n2 fun x hx => by
      obtain ⟨a1, a2⟩ := hl x (by simp [hx])
      refine ⟨a1, fun z => ?_⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.1 z
      rcases List.mem_append.1 hy with hy | hy
      · exact a2 (List.mem_map.2 ⟨y, (List.mem_filter.1 hy).1, e⟩)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact n1 (List.mem_map.2 ⟨x, hx, by dsimp only at e ⊢; omega⟩)
      · exact a2 (List.mem_map.2 ⟨y, (List.mem_filter.1 hy).1, e⟩)
    refine ⟨r, ?_, r1, by simp only [List.length_append, List.length_cons] at r2 ⊢; omega, fun y hy => ?_⟩
    · rw [List.map_cons, Side.byParty, if_neg (by omega), if_neg h2, e]
    · rcases r3 y hy with hy | ⟨x, hx, rfl⟩
      · rcases List.mem_append.1 hy with hy | hy
        · exact .inl (List.mem_filter.1 hy).1
        rcases List.mem_cons.1 hy with rfl | hy
        · exact .inr ⟨(i, b), by simp, rfl⟩
        · exact .inl (List.mem_filter.1 hy).1
      · exact .inr ⟨x, by simp [hx], rfl⟩

theorem allSome_map {α β : Type} (f : α → Option β) (g : α → β) : ∀ l : List α, (∀ x ∈ l, f x = some (g x)) →
    (l.map f).allSome = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    have ih := allSome_map f g l fun y hy => h y (by simp [hy])
    unfold List.allSome at ih ⊢
    simp [List.mapM_cons, h x (by simp), ih]

theorem len_sum (A : Table) : ∀ l : List ℕ,
    (l.map A.len).sum = 32 * l.length + (l.filter (· ∉ A.dealers)).length * (16 + 32 * A.f)
  | [] => by simp
  | j :: l => by
    rw [List.map_cons, List.sum_cons, len_sum A l, Table.len]
    by_cases h : j ∈ A.dealers
    · simp [h]; omega
    · simp only [h, if_false, List.filter_cons, not_false_eq_true, decide_true, if_true, List.length_cons, long, Nat.succ_mul]
      omega

theorem bitmap_length (l : List ℕ) : (bitmap l).length = 16 := by simp [bitmap, Refine.Seed.setBytes]

theorem parties_bitmap {l : List ℕ} (h : l.Pairwise (· < ·)) (hl : ∀ j ∈ l, 1 ≤ j ∧ j ≤ 128) : parties (bitmap l) = l := by
  refine Refine.Seed.Proof.sets_match.2 l _ 0 h hl ?_
  have small : ∀ x ∈ Refine.Seed.setBytes l, x < 256 := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have : ((List.range 8).map fun b => if 8 * i + b + 1 ∈ l then 2 ^ b else 0).sum ≤ ((List.range 8).map fun b => 2 ^ b).sum :=
      List.sum_le_sum fun b _ => by split <;> simp
    exact lt_of_le_of_lt this (by decide)
  have e : Rust.nats (Rust.unbytes (bitmap l)) = Refine.Seed.setBytes l := by
    simp only [Rust.nats, Rust.unbytes, bitmap, List.map_map]
    conv_rhs => rw [← List.map_id (Refine.Seed.setBytes l)]
    exact List.map_congr_left fun x hx => by simp [Nat.mod_eq_of_lt (small x hx)]
  rw [e, List.drop_zero, List.take_of_length_le (by simp [Refine.Seed.setBytes])]

theorem assembled : Assembled := by
  intro S view l hA h1 hn hq hp
  have mem : ∀ x ∈ l, x.1 < S.members := fun x hx => (hp x hx).2.2.1
  obtain ⟨held, e, rises, len, from_⟩ := byParty_ok S l [] List.Pairwise.nil hn fun x hx => ⟨mem x hx, by simp⟩
  have len : held.length = l.length := by simpa using len
  have q1 : 1 ≤ quorum S.members := by unfold quorum faults; omega
  have vote : ∀ y ∈ held, ∃ i, y.1 = i + 1 ∧ S.Passes S.epoch view i y.2 := fun y hy => by
    rcases from_ y hy with z | ⟨x, hx, rfl⟩
    exacts [absurd z (by simp), ⟨x.1, rfl, hp x hx⟩]
  obtain ⟨first, hf⟩ : ∃ x, held.head? = some x := by
    cases held with
    | nil => simp at len; omega
    | cons x _ => exact ⟨x, rfl⟩
  obtain ⟨i, -, p⟩ := vote first (List.mem_of_mem_head? hf)
  rw [Side.assemble, e]
  simp only [Except.bind, if_neg (show ¬held.length < quorum S.members by omega), hf, p.2.1]
  cases ht : S.table view with
  | none =>
    have := p.2.2.2
    rw [ht] at this
    refine ⟨{}, by simp [this.1], ⟨by simp, by simp, by simp, by simp⟩, ?_, by simp⟩
    simp [Side.verify, ht]
  | some A =>
    have rd : S.reads = .table A := by
      unfold Side.table at ht
      split at ht
      · split at ht
        · obtain rfl := Option.some.inj ht; assumption
        · cases ht
      · cases ht
    obtain ⟨sound, an⟩ := hA A rd
    generalize htk : held.take (quorum S.members) = taken
    have sub : taken.Sublist held := htk ▸ List.take_sublist _ _
    have tl : taken.length = quorum S.members := by rw [← htk, List.length_take]; omega
    let g (x : ℕ × Bytes) : Bytes := (keysOf x.2 (A.len x.1)).getD []
    have each : ∀ y ∈ taken, (1 ≤ y.1 ∧ y.1 ≤ A.n) ∧ keysOf y.2 (A.len y.1) = some (g y) ∧ A.check view y.1 (g y) := fun y hy => by
      obtain ⟨i, hi, p⟩ := vote y (sub.subset hy)
      have := p.2.2.2
      rw [ht, ← hi] at this
      obtain ⟨k, hk, c⟩ := this
      have hk : keysOf y.2 (A.len y.1) = some k := hk
      have : i < S.members := p.2.2.1
      exact ⟨by omega, by simp [g, hk], by simpa [g, hk] using c⟩
    have range : ∀ j ∈ taken.map (·.1), 1 ≤ j ∧ j ≤ A.n := fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj; exact (each y hy).1
    have lens : (taken.map g).map List.length = (taken.map (·.1)).map A.len := by
      simp only [List.map_map]
      exact List.map_congr_left fun y hy => keysOf_length (each y hy).2.1
    have up : (taken.map (·.1)).Pairwise (· < ·) := List.pairwise_map.2 (rises.sublist sub)
    have f128 : A.f ≤ 128 := by have := sound.size; unfold faults at this; omega
    have short : ∀ b ∈ taken.map g, b.length < 2 ^ 32 := fun b hb => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      rw [keysOf_length (each y hy).2.1, Table.len, long]; split <;> omega
    obtain ⟨iff, sizes⟩ := sound.opens view _ _ range short
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (iff.2 ⟨by simp [tl, an], by simp [tl, an], up, fun x hx => by
      rw [List.zip_map', List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact (each y hy).2.2⟩)
    have back := parties_bitmap up fun j hj => ⟨(range j hj).1, (range j hj).2.trans sound.size.1⟩
    refine ⟨⟨some v.1, v.2, bitmap (taken.map (·.1)), (taken.map g).flatten⟩, ?_, ⟨?_, (sizes v hv).2, bitmap_length _, ?_⟩, ?_, fun _ => ⟨?_, taken.map g, rfl, ?_⟩⟩
    · simp only [allSome_map _ g taken fun y hy => (each y hy).2.1, Option.bind_some, hv, Option.map_some]
    · intro s hs
      obtain rfl : v.1 = s := Option.some.inj hs
      exact (sizes v hv).1
    · have late : ((taken.map (·.1)).filter (· ∉ A.dealers)).length ≤ A.f := by
        refine le_trans (List.Subperm.length_le (List.Nodup.subperm ((up.imp ne_of_lt).filter _) fun j hj => ?_)) sound.late
        obtain ⟨a, b⟩ := List.mem_filter.1 hj
        exact List.mem_filter.2 ⟨List.mem_range'_1.2 (by have := range j a; omega), b⟩
      show (taken.map g).flatten.length ≤ _
      rw [List.length_flatten, lens, len_sum, List.length_map, tl, maxFields, ← an, ← sound.size.2, quorum, ← sound.size.2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ late) _
    · rw [Side.verify, if_neg (by simp), ht]
      simp only [back]
      rw [if_pos fun j hj => (range j hj).2, (cut_iff A _ _ _).2 ⟨lens, rfl⟩, Option.bind_some, hv]
      simp
    · have up' : (held.map (·.1)).Pairwise (· < ·) := List.pairwise_map.2 rises
      have perm : (held.map (·.1)).Perm (l.map (·.1 + 1)) := by
        refine List.Subperm.perm_of_length_le (List.Nodup.subperm (up'.imp ne_of_lt) fun j hj => ?_) (by simp [len])
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
        rcases from_ y hy with z | ⟨x, hx, rfl⟩
        exacts [absurd z (by simp), List.mem_map.2 ⟨x, hx, rfl⟩]
      have sorted : held.map (·.1) = (l.map (·.1 + 1)).insertionSort (· ≤ ·) :=
        List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (up'.imp le_of_lt) (List.pairwise_insertionSort _ _)
          (perm.trans (List.perm_insertionSort _ _).symm)
      show parties (bitmap _) = _
      rw [back, ← sorted, ← htk, List.map_take]
    · show List.Forall₂ _ (parties (bitmap _)) _
      rw [back, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro y hy
      rcases from_ y (sub.subset hy) with z | ⟨x, hx, rfl⟩
      · exact absurd z (by simp)
      · exact ⟨x, hx, rfl, (hp x hx).2.1 ▸ field_of_keys (each _ hy).2.1⟩

end Refine.ChainFields
