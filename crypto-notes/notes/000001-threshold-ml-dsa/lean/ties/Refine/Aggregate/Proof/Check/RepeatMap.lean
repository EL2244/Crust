import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.Rounds
import Refine.Aggregate.Proof.Std

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP alloc.collections.btree.map

structure Lawful {T : Type} (inst : core.cmp.Ord T) (c : T → T → Ordering) : Prop where
  cmp x y : inst.cmp x y = ok (c x y)
  eq x y : c x y = .eq ↔ x = y
  gt x y : c x y = .gt → c y x = .lt
  trans x y z : c x y = .lt → c y z = .lt → c x z = .lt

variable {T V : Type} {inst : core.cmp.Ord T} {c : T → T → Ordering}

theorem repeat_split (h : Lawful inst c) (k : T) : ∀ l : List (T × V), (l.map Prod.fst).Pairwise (c · · = .lt) →
    ∃ a y b, split (inst.cmp k) l = ok (a, y, b) ∧ match y with
      | none => l = a ++ b ∧ (∀ x ∈ a, c x.1 k = .lt) ∧ ∀ x ∈ b, c k x.1 = .lt
      | some x => x ∈ l ∧ x.1 = k
  | [], _ => ⟨[], none, [], rfl, by simp⟩
  | x :: l, hl => by
    rw [List.map_cons, List.pairwise_cons] at hl
    rw [split, h.cmp]
    cases e : c k x.1 with
    | lt =>
      refine ⟨[], none, x :: l, by simp, rfl, by simp, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact e
      · exact h.trans _ _ _ e (hl.1 _ (List.mem_map_of_mem hz))
    | eq => exact ⟨[], some x, l, by simp, by simp, ((h.eq _ _).1 e).symm⟩
    | gt =>
      obtain ⟨a, y, b, hs, hy⟩ := repeat_split h k l hl.2
      refine ⟨x :: a, y, b, by simp [hs], ?_⟩
      cases y with
      | none =>
        refine ⟨by rw [hy.1]; rfl, fun z hz => ?_, hy.2.2⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact h.gt _ _ e
        · exact hy.2.1 z hz
      | some z => exact ⟨List.mem_cons_of_mem _ hy.1, hy.2⟩

def RepeatHolds (c : T → T → Ordering) (m : BTreeMap T V Global) (ks : List T) : Prop :=
  (m.items.map Prod.fst).Pairwise (c · · = .lt) ∧ ∀ x, x ∈ m.items.map Prod.fst ↔ x ∈ ks

theorem repeat_insert (h : Lawful inst c) (A) (m : BTreeMap T V Global) {ks : List T} (hm : RepeatHolds c m ks)
    (k : T) (v : V) : BTreeMap.insert A inst m k v ⦃ o m' =>
      (o = none ↔ k ∉ ks) ∧ (o = none → RepeatHolds c m' (ks ++ [k])) ⦄ := by
  obtain ⟨a, y, b, hs, hy⟩ := repeat_split h k m.items hm.1
  simp only [BTreeMap.insert, hs, bind_tc_ok]
  cases y with
  | some x =>
    have : k ∈ ks := (hm.2 k).1 (hy.2 ▸ List.mem_map_of_mem hy.1)
    simp [this]
  | none =>
    obtain ⟨e, ha, hb⟩ := hy
    have irr : c k k ≠ .lt := by rw [(h.eq k k).2 rfl]; simp
    have hk : k ∉ ks := fun hk => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ((hm.2 k).2 hk)
      rw [e] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact irr (ha x hx)
      · exact irr (hb x hx)
    have hp := hm.1
    have hq := hm.2
    rw [e, List.map_append] at hp hq
    rw [List.pairwise_append] at hp
    refine ⟨by simp [hk], fun _ => ⟨?_, fun x => ?_⟩⟩
    · simp only [Option.map_none, Option.getD_none, List.map_append, List.map_cons, List.pairwise_append,
        List.pairwise_cons]
      refine ⟨hp.1, ⟨fun z hz => ?_, hp.2.1⟩, fun x hx z hz => ?_⟩
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
        exact hb w hw
      · rcases List.mem_cons.1 hz with rfl | hz
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
          exact ha w hw
        · exact hp.2.2 x hx z hz
    · have := hq x
      simp only [Option.map_none, Option.getD_none, List.map_append, List.map_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at this ⊢
      tauto

def repeatLex (c : T → T → Ordering) : List T → List T → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: a, y :: b => if c x y = .eq then repeatLex c a b else c x y

theorem repeat_listCmp (h : Lawful inst c) : ∀ a b : List T,
    core.cmp.listCmp (fun x y => do let c ← inst.cmp x y; ok (some c)) a b = ok (some (repeatLex c a b))
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    rw [core.cmp.listCmp, repeatLex, h.cmp]
    by_cases e : c x y = .eq <;> simp [e, repeat_listCmp h a b]

theorem repeatLex_eq (h : Lawful inst c) : ∀ a b : List T, repeatLex c a b = .eq ↔ a = b
  | [], [] => by simp [repeatLex]
  | [], _ :: _ => by simp [repeatLex]
  | _ :: _, [] => by simp [repeatLex]
  | x :: a, y :: b => by
    rw [repeatLex]
    by_cases e : c x y = .eq
    · obtain rfl := (h.eq x y).1 e
      simp [e, repeatLex_eq h a b]
    · have : x ≠ y := fun q => e ((h.eq x y).2 q)
      simp [e, this]

theorem repeatLex_gt (h : Lawful inst c) : ∀ a b : List T, repeatLex c a b = .gt → repeatLex c b a = .lt
  | [], [] => by simp [repeatLex]
  | [], _ :: _ => by simp [repeatLex]
  | _ :: _, [] => by simp [repeatLex]
  | x :: a, y :: b => by
    rw [repeatLex, repeatLex]
    by_cases e : c x y = .eq
    · obtain rfl := (h.eq x y).1 e
      simpa [e] using repeatLex_gt h a b
    · rw [if_neg e]
      intro g
      simp [h.gt _ _ g]

theorem repeatLex_trans (h : Lawful inst c) : ∀ a b d : List T,
    repeatLex c a b = .lt → repeatLex c b d = .lt → repeatLex c a d = .lt
  | [], [], _ => by simp [repeatLex]
  | [], _ :: _, [] => by simp [repeatLex]
  | [], _ :: _, _ :: _ => by simp [repeatLex]
  | _ :: _, [], _ => by simp [repeatLex]
  | _ :: _, _ :: _, [] => by simp [repeatLex]
  | x :: a, y :: b, z :: d => by
    rw [repeatLex, repeatLex, repeatLex]
    by_cases e : c x y = .eq
    · obtain rfl := (h.eq x y).1 e
      by_cases f : c x z = .eq
      · simpa [e, f] using repeatLex_trans h a b d
      · simp [e, f]
    · by_cases f : c y z = .eq
      · obtain rfl := (h.eq y z).1 f
        rw [if_neg e, if_neg e]
        exact fun p _ => p
      · rw [if_neg e, if_neg f]
        intro p q
        simp [h.trans _ _ _ p q]

theorem repeat_array_cmp (h : Lawful inst c) {N : Usize} (a b : Std.Array T N) :
    Array.Insts.CoreCmpOrd.cmp inst a b = ok (repeatLex c a.val b.val) := by
  simp [Array.Insts.CoreCmpOrd.cmp, repeat_listCmp h]

theorem lawful_u8 : Lawful core.cmp.OrdU8 fun x y => compare x.val y.val where
  cmp _ _ := rfl
  eq x y := by rw [compare_eq_iff_eq]; exact ⟨fun e => UScalar.eq_of_val_eq e, fun e => e ▸ rfl⟩
  gt x y := by simp [compare_gt_iff_gt, compare_lt_iff_lt]
  trans x y z := by simp only [compare_lt_iff_lt]; omega

theorem lawful_u64 : Lawful core.cmp.OrdU64 fun x y => compare x.val y.val where
  cmp _ _ := rfl
  eq x y := by rw [compare_eq_iff_eq]; exact ⟨fun e => UScalar.eq_of_val_eq e, fun e => e ▸ rfl⟩
  gt x y := by simp [compare_gt_iff_gt, compare_lt_iff_lt]
  trans x y z := by simp only [compare_lt_iff_lt]; omega

end Refine.Aggregate.Check
