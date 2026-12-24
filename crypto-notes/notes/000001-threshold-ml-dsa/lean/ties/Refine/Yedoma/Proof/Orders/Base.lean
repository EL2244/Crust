import Refine.Yedoma.Statement.Items
import Refine.Yedoma.Proof.Basics
import Refine.SeedEngine.Proof.Name
import Rust.Std.Spec
/-! # Names, indexes and lists of an order -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)
open Refine.SeedEngine.Proof (Naming.le_mod_pow Naming.extend_known Naming.le_four_of)

/-! ## Readings lose nothing -/
theorem Name.of_inj {a b : items.Name} : Name.of a = Name.of b ↔ a = b := by
  cases a; cases b; simp [Name.of, UScalar.eq_equiv]
theorem New.of_inj {a b : items.New} : New.of a = New.of b ↔ a = b := by
  cases a; cases b; simp [New.of, UScalar.eq_equiv]
theorem Origin.of_inj {a b : items.Origin} : Origin.of a = Origin.of b ↔ a = b := by
  cases a; cases b; simp [Origin.of, UScalar.eq_equiv]
theorem Named.of_inj {a b : items.Named} : Named.of a = Named.of b ↔ a = b := by
  cases a <;> cases b <;> simp [Named.of, UScalar.eq_equiv, Name.of_inj]

@[step] theorem name_eq_spec (a b : items.Name) :
    items.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ Name.of a = Name.of b) ⦄ := by
  unfold items.Name.Insts.CoreCmpPartialEqName.eq
  rw [array_eq]
  cases a; cases b
  simp only [bind_tc_ok, decide_eq_true_eq]
  split <;> simp_all [Name.of, UScalar.eq_equiv]
@[step] theorem new_eq_spec (a b : items.New) :
    items.New.Insts.CoreCmpPartialEqNew.eq a b ⦃ r => (r = true ↔ New.of a = New.of b) ⦄ := by
  unfold items.New.Insts.CoreCmpPartialEqNew.eq
  split <;> simp_all [New.of, UScalar.eq_equiv]
@[step] theorem origin_eq_spec (a b : items.Origin) :
    items.Origin.Insts.CoreCmpPartialEqOrigin.eq a b ⦃ r => (r = true ↔ Origin.of a = Origin.of b) ⦄ := by
  unfold items.Origin.Insts.CoreCmpPartialEqOrigin.eq
  rw [array_eq]
  simp only [bind_tc_ok, decide_eq_true_eq]
  repeat' split
  all_goals simp_all [Origin.of, UScalar.eq_equiv]
@[step] theorem named_eq_spec (a b : items.Named) :
    items.Named.Insts.CoreCmpPartialEqNamed.eq a b ⦃ r => (r = true ↔ Named.of a = Named.of b) ⦄ := by
  unfold items.Named.Insts.CoreCmpPartialEqNamed.eq
  cases a <;> cases b
  · simp [read_discriminant, items.Named.read_discriminant, Named.of, lift, UScalar.eq_equiv]
  · simp [read_discriminant, items.Named.read_discriminant, Named.of]
  · simp [read_discriminant, items.Named.read_discriminant, Named.of]
  · simp only [read_discriminant, items.Named.read_discriminant, if_true]
    exact spec_mono (name_eq_spec _ _) fun r h => by simpa [Named.of] using h
theorem vec_clone_of {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hc x)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem order_clone (x : items.Order) : items.Order.Insts.CoreCloneClone.clone x = ok x := by
  have a (y : Array items.Named 2#usize) : (core.clone.CloneArray 2#usize items.Named.Insts.CoreCloneClone).clone y = ok y := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec items.Named.Insts.CoreCloneClone y fun _ _ => rfl)
    exact e
  simp [items.Order.Insts.CoreCloneClone.clone, lift, vec_clone_of items.New.Insts.CoreCloneClone fun _ => rfl, vec_clone_of _ a]

/-! ## The named parts -/
/-- The kind of the part on this side of an attempt. -/
def sideKind (i : ℕ) : profile.Kind := if i % 2 = 0 then .Kept else .Fresh
theorem Order.named_length (o : Order) : o.named.length = 2 * o.attempts.length := by
  simp only [Order.named, List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  omega
theorem named_get (l : List (Named × Named)) (i : ℕ) :
    (l.flatMap fun a => [(a.1, profile.Kind.Kept), (a.2, .Fresh)])[i]? =
      l[i / 2]?.map fun a => (if i % 2 = 0 then a.1 else a.2, sideKind i) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    rcases i with _ | _ | i
    · simp [sideKind]
    · simp [sideKind]
    · rw [List.flatMap_cons, show i + 1 + 1 = i + 2 from rfl, show (i + 2) / 2 = i / 2 + 1 by omega]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, ih, sideKind, Nat.add_mod_right]
/-- The part that the code reads at place i. -/
theorem named_read (x : items.Order) {i : ℕ} {a : Array items.Named 2#usize} {n : items.Named}
    (ha : x.attempts.val[i / 2]? = some a) (hn : a.val[i % 2]? = some n) : (Order.of x).named[i]? = some (Named.of n, sideKind i) := by
  rw [Order.named, named_get]
  simp only [Order.of, List.getElem?_map, ha, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h] at hn ⊢ <;> simp [hn]
theorem side_kind_spec (i : Usize) (h : i.val < 2) : Array.index_usize items.SIDES i ⦃ k => k = sideKind i.val ⦄ := by
  step as ⟨k, hk⟩
  have : i.val = 0 ∨ i.val = 1 := by omega
  rcases this with e | e <;> simp [hk, items.SIDES, e, sideKind]
/-- One read of a named part. -/
theorem read_named (x : items.Order) (i : Usize) (hi : i.val < 2 * x.attempts.val.length) {β : Type} (k : Usize → items.Named → Result β)
    (P : β → Prop) (h : ∀ j n, j.val = i.val % 2 → (Order.of x).named[i.val]? = some (Named.of n, sideKind i.val) → k j n ⦃ P ⦄) :
    (do let i1 ← i / 2#usize
        let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array items.Named 2#usize)) x.attempts i1
        let i2 ← i % 2#usize
        let n ← Array.index_usize a i2
        k i2 n) ⦃ P ⦄ := by
  step as ⟨i1, e1⟩
  step as ⟨a, ea⟩
  step as ⟨i2, e2⟩
  step as ⟨n, en⟩
  refine h i2 n e2 (named_read x (a := a) ?_ ?_)
  · rw [ea, ← e1, List.getElem?_eq_getElem]
  · rw [en, ← e2, List.getElem?_eq_getElem]

/-! ## Indexes and names -/
theorem small_lengths (x : items.Order) (h : (Order.of x).Small) :
    x.kept.val.length < 2 ^ 24 ∧ x.fresh.val.length < 2 ^ 24 ∧ x.attempts.val.length < 2 ^ 24 := by
  simpa [Order.Small, Order.of, lanes] using h
@[step] theorem index_spec (h64 : Words64) (x : items.Order) (h : (Order.of x).Small) (k : profile.Kind) (i : Usize) (hi : i.val < 2 ^ 40) :
    items.Order.index x k i ⦃ r => r.val = (Order.of x).index k i.val ⦄ := by
  have := small_lengths x h
  have hm : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from h64]
  unfold items.Order.index
  cases k
  · step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    simp [Order.index, Order.of, eb, ea]
  · simp [Order.index]
  · step as ⟨a, ea⟩
    simp [Order.index, Order.of, ea]
@[step] theorem gate_spec (h64 : Words64) (x : items.Order) (h : (Order.of x).Small) (i : Usize) (hi : i.val < 2 ^ 32) :
    items.Order.gate x i ⦃ r => r.val = (Order.of x).gate i.val ⦄ := by
  have := small_lengths x h
  have hm : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from h64]
  unfold items.Order.gate
  step as ⟨a, ea⟩
  refine spec_mono (index_spec h64 x h _ a (by simp at ea; omega)) fun r e => ?_
  simp [e, ea, Order.gate, Order.of]
theorem name_spec (h64 : Words64) (x : items.Order) (h : (Order.of x).Small) (g) (k side : Usize) (y) (hs : side.val < 2)
    (hy : (Order.of x).named[2 * k.val + side.val]? = some y) (hi : ∀ i, y.1 = .new i → i < 2 ^ 32) :
    items.Order.name x g k side ⦃ r => Name.of r = (Order.of x).nameOf g y ⦄ := by
  have hl : 2 * k.val + side.val < 2 * x.attempts.val.length := by
    have := (List.getElem?_eq_some_iff.1 hy).1
    rwa [Order.named_length, Order.of, List.length_map] at this
  unfold items.Order.name
  step as ⟨a, ea⟩
  step as ⟨n, en⟩
  have e := named_read x (i := 2 * k.val + side.val) (a := a) (n := n)
    (by rw [show (2 * k.val + side.val) / 2 = k.val by omega, ea, List.getElem?_eq_getElem])
    (by rw [show (2 * k.val + side.val) % 2 = side.val by omega, en, List.getElem?_eq_getElem])
  obtain rfl := Option.some.inj (hy.symm.trans e)
  cases n with
  | New j =>
    step with side_kind_spec as ⟨s, es⟩
    step with index_spec h64 x h s j (by have := hi j.val rfl; omega) as ⟨r, er⟩
    have : sideKind (2 * k.val + side.val) = sideKind side.val := by simp [sideKind]
    simp [Name.of, Order.nameOf, Named.of, er, es, this]
  | Carried c => simp [Order.nameOf, Named.of]

/-! ## Carried parts and their batches -/
theorem carried_length_le (o : Order) : o.carried.length ≤ 2 * o.attempts.length := o.named_length ▸ List.length_filterMap_le _ _
@[step] theorem carried_spec (x : items.Order) (h : (Order.of x).Small) :
    items.Order.carried x ⦃ r => r.val.map (fun a => (Name.of a.1, a.2)) = (Order.of x).carried ⦄ := by
  have := small_lengths x h
  have := usize_big
  unfold items.Order.carried items.Order.carried_loop
  step as ⟨n, en⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec _) => r.val.length ≤ k ∧ r.val.map (fun a => (Name.of a.1, a.2)) =
    ((Order.of x).named.take k).filterMap fun | (.carried x, k) => some (x, k) | _ => none) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e ⟨h1, h2⟩
    simp only [items.Order.carried_loop.body, e, bind_tc_ok]
    refine read_named x i (by simp at en; omega) (fun _ n => _) _ fun _ n _ hn => ?_
    rw [List.take_add_one, hn, List.filterMap_append, ← h2]
    cases n with
    | New _ => exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [Named.of]⟩
    | Carried c =>
      step as ⟨j, ej⟩
      step with side_kind_spec as ⟨s, es⟩
      step as ⟨r', er⟩
      exact ⟨r', rfl, by simp [er]; omega, by simp [er, Named.of, es, ej, sideKind]⟩
  · rintro it it' r e ⟨-, h2⟩
    simp only [items.Order.carried_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h2, List.take_of_length_le (by rw [Order.named_length]; simp [Order.of] at en ⊢; omega)]; rfl
@[step] theorem place_digest_spec (l : Slice Tag) (x : Tag) : items.place l x ⦃ r => r.val = l.val.idxOf x ⦄ := by
  unfold items.place items.place_loop
  refine index_loop _ (fun k (r : Usize) => r.val = if x ∈ l.val.take k then l.val.idxOf x else l.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e h
    have hi : i.val < l.val.length := by simpa using hi
    have t : x ∈ l.val.take (i.val + 1) ↔ x ∈ l.val.take i.val ∨ x = l.val[i.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.mem_append, List.mem_singleton]
    simp only [items.place_loop.body, e, bind_tc_ok]
    split <;> rename_i u
    · have u : r.val = l.val.length := by simpa using congrArg UScalar.val u
      have m : x ∉ l.val.take i.val := fun m => by
        have := List.idxOf_lt_length_of_mem (List.mem_of_mem_take m)
        rw [if_pos m] at h; omega
      step as ⟨a, ea⟩
      rw [array_eq]
      simp only [bind_tc_ok, decide_eq_true_eq]
      split <;> rename_i c
      · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [if_pos (t.2 (.inr (by rw [← c, ea])))]
        conv_rhs => rw [← List.take_append_drop i.val l.val, List.idxOf_append_of_notMem m, List.drop_eq_getElem_cons hi, ← ea, c]
        simp; omega
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (fun u => (t.1 u).elim m fun v => c (by rw [ea, v])), u]⟩
    · have m : x ∈ l.val.take i.val := by
        by_contra m
        rw [if_neg m] at h
        exact u (UScalar.eq_of_val_eq (by simpa using h))
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (t.2 (.inl m)), h, if_pos m]⟩
  · rintro it it' r e h
    simp only [items.place_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, List.take_of_length_le (by simp)]
    split <;> rename_i c
    · rfl
    · exact (List.idxOf_eq_length c).symm
/-- The batches of a list of carried parts. -/
def firsts (l : List (Name × profile.Kind)) : List Tag := l.foldl (fun l x => if x.1.batch ∈ l then l else l ++ [x.1.batch]) []
theorem firsts_concat (l x) : firsts (l ++ [x]) = if x.1.batch ∈ firsts l then firsts l else firsts l ++ [x.1.batch] := by
  unfold firsts; rw [List.foldl_append]; rfl
theorem firsts_facts (l) : (firsts l).length ≤ l.length ∧ ∀ x ∈ l, x.1.batch ∈ firsts l := by
  induction l using List.reverseRecOn with
  | nil => simp [firsts]
  | append_singleton l x ih =>
    rw [firsts_concat]
    split <;> rename_i c
    · exact ⟨by simp; omega, fun y hy => (List.mem_append.1 hy).elim (ih.2 y) fun e => by rw [List.mem_singleton.1 e]; exact c⟩
    · exact ⟨by simp; omega, fun y hy => (List.mem_append.1 hy).elim (fun e => List.mem_append_left _ (ih.2 y e))
        fun e => by rw [List.mem_singleton.1 e]; simp⟩
theorem batches_length_le (o : Order) : o.batches.length ≤ 2 * o.attempts.length := (firsts_facts _).1.trans (carried_length_le o)
@[step] theorem batches_spec (x : items.Order) (h : (Order.of x).Small) : items.Order.batches x ⦃ r => r.val = (Order.of x).batches ⦄ := by
  unfold items.Order.batches items.Order.batches_loop
  step as ⟨c, ec⟩
  refine index_loop _ (fun k (r : alloc.vec.Vec Tag) => r.val = firsts ((Order.of x).carried.take k)) _ _ _ _ (by simp) (by simp [firsts]) ?_ ?_
  · rintro i it it' r hi e h
    have hi : i.val < c.val.length := by simpa using hi
    have hl := (firsts_facts ((Order.of x).carried.take i.val)).1
    have hc := c.property
    rw [← h, List.length_take] at hl
    simp only [items.Order.batches_loop.body, e, bind_tc_ok]
    step as ⟨n, k, en⟩
    step as ⟨j, ej⟩
    have t : (Order.of x).carried.take (i.val + 1) = (Order.of x).carried.take i.val ++ [(Name.of n, k)] := by
      rw [List.take_add_one, ← ec, List.getElem?_map, List.getElem?_eq_getElem hi, ← en]; rfl
    rw [t, firsts_concat, ← h]
    split <;> rename_i u
    · step as ⟨n', k', en'⟩
      step as ⟨r', er⟩
      have m : n.batch ∉ r.val := by
        rw [← List.idxOf_eq_length_iff]; simpa [UScalar.eq_equiv, ej] using u
      obtain ⟨rfl, -⟩ := Prod.mk.inj (en.trans en'.symm)
      exact ⟨r', rfl, by rw [er]; exact (if_neg m).symm⟩
    · have m : n.batch ∈ r.val := by
        by_contra m
        exact u (by simpa [UScalar.eq_equiv, ej] using List.idxOf_eq_length m)
      exact (spec_ok _).2 ⟨_, rfl, (if_pos m).symm⟩
  · rintro it it' r e h
    simp only [items.Order.batches_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h, List.take_of_length_le (by rw [← ec]; simp)]; rfl

end Refine.Yedoma
