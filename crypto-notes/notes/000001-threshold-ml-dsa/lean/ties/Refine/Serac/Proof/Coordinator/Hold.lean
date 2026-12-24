import Refine.Serac.Proof.Coordinator.Messages
import Rust.Std.Extra.VecAppend
/-! # The pass of a batch of attempts -/
noncomputable section
namespace Refine.Serac.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open serac.coordinator (Coordinator Want)
open serac.profile (Profile)
open Refine.NunatakCores (Ident Stand out Due head Sizes tagSums Serves byPlace)
open Refine.NunatakCores.Proof.Coord (cout_length cout_mem cout_map cswap_spec Shorter head_length le_cast le_mod2 array_iff empties_spec)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
namespace Hosting

/-- Board.hold on the items and the spent names alone. -/
def holdP (key : Ident) (void : Bool) (P : List Known × List Ident) (x : (Option Ident × Ident) × ℕ) : List Known × List Ident :=
  let l := if x.1.1 = none then P.1 ++ [⟨x.1.2, x.2, .free, none, none'⟩] else P.1
  (placeOf l x.1.2).elim (l, P.2) fun i =>
    if void ∧ 0 < x.2 then (out l i, P.2 ++ [x.1.2]) else (l.modify i fun h => { h with state := if void then .free else .bound key }, P.2)
theorem hold_eq (key : Ident) (void : Bool) (b : Board) (x) : Board.hold key void b x =
    { b with items := (holdP key void (b.items, b.spent) x).1, spent := (holdP key void (b.items, b.spent) x).2 } := by
  unfold Board.hold holdP
  dsimp only
  split <;> (try dsimp only) <;> cases placeOf _ _ <;> simp only [Option.elim] <;> (try split) <;> rfl
theorem foldl_hold (key : Ident) (void : Bool) (L) (b : Board) : List.foldl (Board.hold key void) b L =
    { b with items := (L.foldl (holdP key void) (b.items, b.spent)).1, spent := (L.foldl (holdP key void) (b.items, b.spent)).2 } := by
  induction L generalizing b with
  | nil => rfl
  | cons x L ih => rw [List.foldl_cons, ih, hold_eq]; rfl

/-- The second pair has at most n entries more, no fewer spent names, and reduced sums if the first has. -/
def Grows (n : ℕ) (l : Items) (s : Names) (l' : Items) (s' : Names) : Prop :=
  l'.val.length + s'.val.length ≤ l.val.length + s.val.length + n ∧ s.val.length ≤ s'.val.length ∧
  ((∀ h ∈ l.val, RedSix h.sums.p.val) → ∀ h ∈ l'.val, RedSix h.sums.p.val)
theorem Grows.refl (l s) : Grows 0 l s l s := ⟨le_rfl, le_rfl, id⟩
theorem Grows.trans {a b l s l1 s1 l2 s2} (h : Grows a l s l1 s1) (h' : Grows b l1 s1 l2 s2) : Grows (a + b) l s l2 s2 :=
  ⟨by have := h.1; have := h'.1; omega, h.2.1.trans h'.2.1, fun x => h'.2.2 (h.2.2 x)⟩

theorem known_set (l : Items) (i : Usize) (hi : i.val < l.val.length) (st : pool.State) :
    (l.val.set i.val { l.val[i.val] with state := st }).map known = (l.val.map known).modify i.val fun h => { h with state := stand st } := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_map, List.getElem_set, List.getElem_modify]
  split
  · subst_vars; rfl
  · rfl

@[step] theorem remove_spec (l : Items) (x : order.Name) (list : Names) (h : list.val.length < Usize.max) :
    coordinator.remove l x list ⦃ l' list' => Grows 0 l list l' list' ∧ (l'.val.map known, list'.val.map nameId) =
      (placeOf (l.val.map known) (nameId x)).elim (l.val.map known, list.val.map nameId) fun i =>
        (out (l.val.map known) i, list.val.map nameId ++ [nameId x]) ⦄ := by
  unfold coordinator.remove
  step as ⟨o, h1, h2⟩
  simp only [deref_val] at h1 h2
  cases o with
  | none => exact (spec_ok _).2 ⟨.refl .., by rw [← h1]; rfl⟩
  | some i =>
    have hi := h2 i rfl
    obtain ⟨y, e1, e2⟩ := lastOf_some h1.symm
    simp only
    step with cswap_spec as ⟨k, l', hk, hl⟩
    step as ⟨list', hlist⟩
    have : nameId k.«name» = nameId x := by
      rw [← e2, hk]; simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at e1; rw [← e1]; rfl
    refine ⟨⟨by simp [hl, hlist, cout_length]; omega, by simp [hlist], fun r y m => r y (cout_mem (hl ▸ m))⟩, ?_⟩
    simp [← h1, hl, hlist, cout_map, this]

/-- The state at the place that find gives. -/
theorem put_spec (l : Items) (x : order.Name) (spent : Names) (st : pool.State) :
    (do let o ← coordinator.find (alloc.vec.Vec.deref l) x
        match o with
        | none => ok (x, l, spent)
        | some i => do
          let (k1, back) ← l.index_mut_usize i
          ok (x, back { k1 with state := st }, spent) : Result (order.Name × Items × Names)) ⦃ y l' s' => y = x ∧ s' = spent ∧
      Grows 0 l spent l' spent ∧ l'.val.map known = (placeOf (l.val.map known) (nameId x)).elim (l.val.map known) fun i =>
        (l.val.map known).modify i fun h => { h with state := stand st } ⦄ := by
  step as ⟨o, h5, h6⟩
  simp only [deref_val] at h5 h6
  cases o with
  | none => exact (spec_ok _).2 ⟨rfl, rfl, .refl .., by rw [← h5]; rfl⟩
  | some i =>
    have hi := h6 i rfl
    step as ⟨h, back, h7, h8⟩
    refine ⟨⟨by simp [h8], le_rfl, fun r y m => ?_⟩, ?_⟩
    · rw [h8, alloc.vec.Vec.set_val_eq] at m
      rcases List.mem_or_eq_of_mem_set m with m | rfl
      · exact r y m
      · exact r h (h7 ▸ List.getElem_mem hi)
    · rw [← h5, h8, h7, alloc.vec.Vec.set_val_eq]
      exact known_set l i hi _

theorem hold_spec (l : Items) (spent : Names) (g : Array U8 64#usize) (names : Slice (Option order.Name)) (void : Bool) (k part : Usize)
    (hk : k.val < 128) (hp : part.val < names.val.length) (hn : names.val.length ≤ 4) (hl : l.val.length + spent.val.length + 1 < Usize.max) :
    coordinator.hold l spent g names void k part ⦃ x l' spent' =>
      let old := names.val[part.val].map nameId
      nameId x = old.getD (bytes g.val, k.val * (names.val.length - 1) + part.val - 1) ∧ Grows 1 l spent l' spent' ∧
      (l'.val.map known, spent'.val.map nameId) =
        holdP (bytes g.val, k.val) void (l.val.map known, spent.val.map nameId) ((old, nameId x), part.val) ⦄ := by
  have := @usize_big
  unfold coordinator.hold
  step as ⟨s, hs⟩
  step as ⟨old, hold⟩
  have hs : s.val = names.val.length - 1 := by simpa using hs
  have hmul : k.val * s.val ≤ 128 * 3 := Nat.mul_le_mul hk.le (by omega)
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hmax : core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 1#usize ⦃ r => r.val = max i2.val 1 ⦄ :=
    spec_mono (core.cmp.Ord.max.trait_default_Usize.spec _ _) fun r hr => by rw [hr]; simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
  step with hmax as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hi4 : i4.val = k.val * (names.val.length - 1) + part.val - 1 := by rw [← hs]; omega
  simp only [lift, bind_tc_ok]
  rw [← hold, ← hi4]
  generalize hx : core.option.Option.unwrap_or old ({ batch := g, index := i4 } : order.Name) = x
  have h0 : nameId x = (old.map nameId).getD (bytes g.val, i4.val) := by rw [← hx]; cases old <;> rfl
  refine spec_bind (Pₘ := fun r : Items => Grows 1 l spent r spent ∧ r.val.map known =
    (if old.map nameId = none then l.val.map known ++ [⟨nameId x, part.val, .free, none, none'⟩] else l.val.map known)) ?_ ?_
  · cases old with
    | some y => exact (spec_ok _).2 ⟨⟨by omega, le_rfl, id⟩, by simp⟩
    | none =>
      simp only [Option.isNone_none, if_true]
      step as ⟨b, b1, b2⟩
      step as ⟨l3, h3⟩
      refine ⟨⟨by simp [h3]; omega, le_rfl, fun r y m => ?_⟩, by simp [h3, known, stand, b1]⟩
      rcases List.mem_append.1 (h3 ▸ m) with m | m
      · exact r y m
      · rw [List.mem_singleton.1 m]; exact b2
  rintro l2 ⟨h1, h2⟩
  have fin (st : pool.State) (c : ¬ (void = true ∧ 0 < part.val)) (e : stand st = if void then .free else .bound (bytes g.val, k.val)) :=
    spec_mono (put_spec l2 x spent st) (P₁ := fun r : order.Name × Items × Names =>
      nameId r.1 = (old.map nameId).getD (bytes g.val, i4.val) ∧ Grows 1 l spent r.2.1 r.2.2 ∧ (r.2.1.val.map known, r.2.2.val.map nameId) =
        holdP (bytes g.val, k.val) void (l.val.map known, spent.val.map nameId) ((old.map nameId, nameId r.1), part.val)) (by
      rintro ⟨y, l', s'⟩ ⟨rfl, rfl, a, b⟩
      refine ⟨h0, h1.trans a, ?_⟩
      unfold holdP
      dsimp only at b ⊢
      rw [← h2, b, e]
      cases placeOf _ _ <;> simp only [Option.elim, if_neg c])
  split
  · rename_i cv
    split
    · rename_i cp
      have := h1.1
      step as ⟨l3, sp, h4, h5⟩
      refine ⟨h0, h1.trans h4, ?_⟩
      unfold holdP
      dsimp only
      rw [← h2, h5]
      cases placeOf _ _ <;> simp only [Option.elim, if_pos (show void = true ∧ 0 < part.val from ⟨cv, by simpa using cp⟩)]
    · rename_i cp
      exact fin .Free (by simp at cp; simp [cp]) (by simp [cv, stand])
  · rename_i cv
    exact fin (.Bound g k) (by simp [cv]) (by simp [cv, stand])

/-- The parts of attempt k, each with its name and its number. -/
abbrev partsAt (names : List (List (Option Ident))) (g : Bytes) (k : ℕ) := (names[k]!.zip (namesOf names g k)).zipIdx

theorem hold_parts_spec (l : Items) (spent : Names) (g : Array U8 64#usize) (names : Slice (Option order.Name)) (void : Bool) (k : Usize)
    (all : List (List (Option Ident))) (hk : k.val < 128) (hk' : k.val < all.length) (ha : all[k.val] = names.val.map (·.map nameId))
    (hn : names.val.length ≤ 4) (hl : l.val.length + spent.val.length + 8 < Usize.max) :
    coordinator.hold_parts l spent g names void k ⦃ r l' spent' =>
      r.val.map nameId = namesOf all (bytes g.val) k.val ∧ Grows 4 l spent l' spent' ∧ (l'.val.map known, spent'.val.map nameId) =
        (partsAt all (bytes g.val) k.val).foldl (holdP (bytes g.val, k.val) void) (l.val.map known, spent.val.map nameId) ⦄ := by
  have := @usize_big
  unfold coordinator.hold_parts coordinator.hold_parts_loop
  have hN : (namesOf all (bytes g.val) k.val).length = names.val.length := by simp [namesOf, hk', ha]
  have hA : all[k.val]! = names.val.map (·.map nameId) := by simp [hk', ha]
  refine index_loop _ (fun j (x : Items × Names × Names) => x.2.2.val.map nameId = (namesOf all (bytes g.val) k.val).take j ∧
    Grows j l spent x.1 x.2.1 ∧ (x.1.val.map known, x.2.1.val.map nameId) = ((partsAt all (bytes g.val) k.val).take j).foldl
      (holdP (bytes g.val, k.val) void) (l.val.map known, spent.val.map nameId)) _ _ _ _ (by simp) ⟨by simp, .refl .., by simp⟩ ?_ ?_
  · rintro j it it' ⟨l1, sp1, r⟩ hj e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hj : j.val < names.val.length := by simpa using hj
    have := h2.1
    simp only [coordinator.hold_parts_loop.body, e, bind_tc_ok]
    step with hold_spec l1 sp1 g names void k j hk hj hn (by omega) as ⟨x, l2, sp2, a1, a2, a3⟩
    have hnl : r.val.length = j.val := by
      have := congrArg List.length h1
      simp only [List.length_map, List.length_take] at this
      omega
    step as ⟨r1, hr1⟩
    have hx : (namesOf all (bytes g.val) k.val)[j.val]'(by omega) = nameId x := by rw [a1]; simp [namesOf, hk', ha]
    have hp : (partsAt all (bytes g.val) k.val).take (j.val + 1) = (partsAt all (bytes g.val) k.val).take j.val ++
        [((names.val[j.val].map nameId, nameId x), j.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hA, hN, hj])]
      simp [hA, hx]
    refine ⟨_, rfl, ?_, h2.trans a2, ?_⟩
    · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hx, hr1, List.map_append, h1]; rfl
    · rw [hp, List.foldl_append, ← h3]; exact a3
  · rintro it it' ⟨l1, sp1, r⟩ e ⟨h1, h2, h3⟩
    simp only [coordinator.hold_parts_loop.body, e, bind_tc_ok]
    have hlen : (Slice.len names).val = names.val.length := by simp
    rw [hlen] at h1 h2 h3
    rw [List.take_of_length_le (by omega)] at h1
    rw [List.take_of_length_le (by simp [hA])] at h3
    exact (spec_ok _).2 ⟨_, rfl, h1, ⟨h2.1.trans (by omega), h2.2⟩, h3⟩

/-- All parts of the attempts in a list. -/
def holdAll (names : List (List (Option Ident))) (g : Bytes) (P : List Known × List Ident) (L : List ((Bool × List ℕ) × ℕ)) :=
  L.foldl (fun P a => (partsAt names g a.2).foldl (holdP (g, a.2) a.1.1) P) P
def dueOf (names : List (List (Option Ident))) (g : Bytes) (a : (Bool × List ℕ) × ℕ) : Due := ⟨(g, a.2), namesOf names g a.2, a.1.2⟩
abbrev seenOf (a : Bool × alloc.vec.Vec U32) : Bool × List ℕ := (a.1, nats a.2.val)

theorem hold_all_spec (l : Items) (spent : Names) (g : Array U8 64#usize) (o : Slice (alloc.vec.Vec (Option order.Name)))
    (s : Slice (Bool × alloc.vec.Vec U32)) (hc : s.val.length = o.val.length) (h128 : o.val.length ≤ 128) (hn : ∀ a ∈ o.val, a.val.length ≤ 4)
    (hl : l.val.length + spent.val.length < 2 ^ 30) :
    coordinator.hold_all l spent g o s ⦃ r l' spent' _ =>
      r.val.map due = ((s.val.map seenOf).zipIdx.filter (!·.1.1)).map (dueOf (partsOf o.val) (bytes g.val)) ∧ Grows 512 l spent l' spent' ∧
      (l'.val.map known, spent'.val.map nameId) =
        holdAll (partsOf o.val) (bytes g.val) (l.val.map known, spent.val.map nameId) (s.val.map seenOf).zipIdx ⦄ := by
  have := @usize_big
  unfold coordinator.hold_all coordinator.hold_all_loop
  set Z := (s.val.map seenOf).zipIdx with hZ
  have lZ : Z.length = o.val.length := by simp [hZ, hc]
  refine index_loop _ (fun k (x : Items × Names × Slice (Bool × alloc.vec.Vec U32) × alloc.vec.Vec coordinator.Ready) =>
    x.2.2.2.val.map due = ((Z.take k).filter (!·.1.1)).map (dueOf (partsOf o.val) (bytes g.val)) ∧ Grows (k * 4) l spent x.1 x.2.1 ∧
    (x.1.val.map known, x.2.1.val.map nameId) = holdAll (partsOf o.val) (bytes g.val) (l.val.map known, spent.val.map nameId) (Z.take k) ∧
    x.2.2.1.val.length = s.val.length ∧ ∀ j, k ≤ j → x.2.2.1.val[j]? = s.val[j]?) _ _ _ _ (by simp)
    ⟨by simp, by simpa using Grows.refl .., by simp [holdAll], rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨l1, sp1, s1, new⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have hk : k.val < o.val.length := by simpa using hk
    have hat : s1.val[k.val]'(by omega) = s.val[k.val] := by
      have := h5 k.val le_rfl
      rwa [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq] at this
    have g1 := h2.1
    simp only [coordinator.hold_all_loop.body, e, bind_tc_ok]
    step as ⟨void, d, hv⟩
    rw [hat] at hv
    step as ⟨v, ev⟩
    step with hold_parts_spec l1 sp1 g v.deref void k (partsOf o.val) (by omega) (by simpa [partsOf] using hk) (by simp [partsOf, ev])
      (by rw [deref_val, ev]; exact hn _ (List.getElem_mem hk)) (by omega) as ⟨names, l2, sp2, a1, a2, a3⟩
    have ht : Z.take (k.val + 1) = Z.take k.val ++ [((void, nats d.val), k.val)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp [hZ, ← hv]
    have c4 : (l2.val.map known, sp2.val.map nameId) =
        holdAll (partsOf o.val) (bytes g.val) (l.val.map known, spent.val.map nameId) (Z.take (k.val + 1)) := by
      rw [ht, holdAll, List.foldl_append]; rw [holdAll] at h3; rw [← h3]; exact a3
    have c5 : Grows ((k.val + 1) * 4) l spent l2 sp2 := by rw [Nat.add_mul]; exact h2.trans a2
    split
    · rename_i cv
      refine (spec_ok _).2 ⟨_, rfl, ?_, c5, c4, h4, fun j hj => h5 j (by omega)⟩
      rw [ht, List.filter_append, h1]; simp [cv]
    · rename_i cv
      step as ⟨b2, v1, back, d1, d2⟩
      rw [hat, ← hv] at d1
      cases d1
      simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      have hnew : new.val.length ≤ k.val := by
        have := congrArg List.length h1
        have h := List.length_filter_le (fun x : (Bool × List ℕ) × ℕ => !x.1.1) (Z.take k.val)
        simp only [List.length_map, List.length_take] at this h
        omega
      step as ⟨new1, d3⟩
      refine ⟨_, rfl, ?_, c5, c4, by simp [d2, h4], fun j hj => ?_⟩
      · rw [ht, List.filter_append, d3, List.map_append, h1, List.map_append]
        simp [cv, due, dueOf, a1]
      · simp only [d2, Slice.set_val_eq]
        rw [List.getElem?_set_ne (by omega)]; exact h5 j (by omega)
  · rintro it it' ⟨l1, sp1, s1, new⟩ e ⟨h1, h2, h3, -⟩
    simp only [coordinator.hold_all_loop.body, e, bind_tc_ok]
    have hl' : (Slice.len o).val = o.val.length := by simp
    rw [hl'] at h1 h2 h3
    rw [List.take_of_length_le (by omega)] at h1 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, ⟨h2.1.trans (by omega), h2.2⟩, h3⟩

theorem foldl_all (names g) (L : List ((Bool × List ℕ) × ℕ)) (b : Board) :
    L.foldl (fun b a => (partsAt names g a.2).foldl (Board.hold (g, a.2) a.1.1) b) b =
      { b with items := (holdAll names g (b.items, b.spent) L).1, spent := (holdAll names g (b.items, b.spent) L).2 } := by
  induction L generalizing b with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons, ih, foldl_hold]; rfl

@[step] theorem pour_spec (a b : alloc.vec.Vec coordinator.Ready) (h : a.val.length + b.val.length < Usize.max) :
    coordinator.pour a b ⦃ a' b' => a'.val = [] ∧ b'.val = b.val ++ a.val.reverse ⦄ := by
  unfold coordinator.pour coordinator.pour_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec coordinator.Ready × alloc.vec.Vec coordinator.Ready => x.1.val.length)
    (fun x => x.2.val ++ x.1.val.reverse = b.val ++ a.val.reverse) _ _ _ ?_ rfl
  rintro ⟨u, d⟩ h1
  dsimp only at h1
  simp only [coordinator.pour_loop.body]
  step as ⟨o, u', ho, hu⟩
  have len := congrArg List.length h1
  simp only [List.length_append, List.length_reverse] at len
  rcases List.eq_nil_or_concat u.val with e | ⟨L, x, e⟩
  · simp [ho, hu, e, ← h1]
  · have : o = some x := by simp [ho, e]
    subst this
    have : u.val.length = L.length + 1 := by simp [e]
    simp only
    step as ⟨d', hd'⟩
    simp [hu, hd', ← h1, e]

theorem bind_spec (c : Coordinator) (g : Array U8 64#usize) (o : Slice (alloc.vec.Vec (Option order.Name)))
    (s : alloc.vec.Vec (Bool × alloc.vec.Vec U32)) (hf : FitCoordinator c) (hr : Room (board c)) (hc : s.val.length = o.val.length)
    (h128 : o.val.length ≤ 128) (hn : ∀ a ∈ o.val, a.val.length = 1 + stages c.group.profile) (hd : ∀ a ∈ s.val, a.2.val.length = 1536) :
    Coordinator.bind c g o s ⦃ c' =>
      let Z := (s.val.map seenOf).zipIdx
      let P := holdAll (partsOf o.val) (bytes g.val) ((board c).items, (board c).spent) Z
      Becomes c c' { board c with
        items := P.1, spent := P.2, ready := ((Z.filter (!·.1.1)).map (dueOf (partsOf o.val) (bytes g.val))).reverse ++ (board c).ready,
        counts := { (board c).counts with void := (board c).counts.void + (s.val.map seenOf).countP (·.1) } } ⦄ := by
  have := @usize_big
  have st := hf.group.row.stages
  obtain ⟨r1, -, r2⟩ := hr
  simp only [board, counts, List.length_map] at r1 r2
  unfold Coordinator.bind
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with hold_all_spec c.items c.spent g o s.slice hc h128 (fun a m => by rw [hn a m]; omega) (by omega) as ⟨new, l', sp', s', a1, a2, a3⟩
  change _ = List.map _ (List.filter _ (s.val.map seenOf).zipIdx) at a1
  change _ = holdAll _ _ _ (s.val.map seenOf).zipIdx at a3
  have n1 : new.val.length = ((s.val.map seenOf).zipIdx.filter (!·.1.1)).length := by simpa using congrArg List.length a1
  have n2 := List.length_eq_length_filter_add (l := (s.val.map seenOf).zipIdx) (·.1.1)
  have n3 : (s.val.map seenOf).countP (·.1) = ((s.val.map seenOf).zipIdx.filter (·.1.1)).length := by
    rw [← List.countP_eq_length_filter]
    conv_lhs => rw [← List.zipIdx_map_fst 0 (s.val.map seenOf), List.countP_map]
    rfl
  rw [List.length_zipIdx, List.length_map] at n2
  step as ⟨i2, hi2⟩
  have hi3 : (UScalar.cast .U64 i2).val = (s.val.map seenOf).countP (·.1) := by
    rw [usize_cast_u64, hi2, vec_len_val, n3]; simp only [Slice.len_val, Slice.length]; omega
  step as ⟨i4, hi4⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  step as ⟨v2, v3, hv2, hv3⟩
  have fits : (v3.val ++ c.ready.val).length ≤ Usize.max := by simp [hv3]; omega
  simp only [alloc.vec.Vec.append, dif_pos fits, bind_tc_ok]
  have rd : (v3.val ++ c.ready.val).map due =
      (((s.val.map seenOf).zipIdx.filter (!·.1.1)).map (dueOf (partsOf o.val) (bytes g.val))).reverse ++ (board c).ready := by
    rw [List.map_append, hv3, ← a1]; simp [board]
  refine (spec_ok _).2 ⟨same_refl c, { hf with items := a2.2.2 hf.items, asked := ⟨hf.asked.1.trans a2.2.1, hf.asked.2⟩, ready := ?_ }, ?_⟩
  · intro a ha
    simp only [board, alloc.vec.Vec.from_val] at ha
    rw [rd] at ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
      have hx := (List.mem_filter.1 hx).1
      have hk : x.2 < o.val.length := by simpa [hc] using List.snd_lt_of_mem_zipIdx hx
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx hx)
      refine ⟨?_, ?_⟩
      · simpa [dueOf, namesOf, partsOf, hk] using hn _ (List.getElem_mem hk)
      · show x.1.2.length = _
        rw [← ey, nats_length]; exact hd y hy
    · exact hf.ready a h
  · rw [show (board c).items = c.items.val.map known from rfl, show (board c).spent = c.spent.val.map nameId from rfl, ← a3, ← rd, ← hi3]
    simp [board, counts, hi4]

end Hosting
end Refine.Serac.Proof.Coord
