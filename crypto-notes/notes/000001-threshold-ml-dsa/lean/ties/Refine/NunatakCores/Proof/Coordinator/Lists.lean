import Refine.NunatakCores.Statement.Coordinator
import Rust.Std.Spec
/-! # The coordinator's lists of items and attempts -/
noncomputable section
namespace Refine.NunatakCores.Proof.Coord
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.coordinator (Coordinator)
open seed_engine (Abort)
open Common (Bytes)

abbrev Items := alloc.vec.Vec coordinator.Known
abbrev Names := alloc.vec.Vec items.Name
/-- Takes the item with this name out, and lists it. -/
def taken (l : List Known) (list : List Ident) (x : Ident) : List Known × List Ident :=
  ((placeOf l x).bind fun i => l[i]?.map fun h => (out l i, list ++ [h.id])).getD (l, list)

theorem spend_eq (b : Board) (x : Ident) (g : Bytes) : b.spend x g =
    ({ b with items := (taken b.items b.spent x).1, spent := (taken b.items b.spent x).2 }, ((itemOf b.items x).map (·.g)).getD g) := by
  unfold Board.spend taken itemOf
  cases placeOf b.items x with
  | none => rfl
  | some i => cases e : b.items[i]? <;> simp [e]
theorem drop_eq (b : Board) (x : Ident) : b.drop x = { b with items := (taken b.items b.dropped x).1, dropped := (taken b.items b.dropped x).2 } := by
  unfold Board.drop taken
  cases placeOf b.items x with
  | none => rfl
  | some i => cases e : b.items[i]? <;> simp [e]
theorem cout_length {α : Type} (l : List α) (i : ℕ) : (out l i).length = l.length - 1 := by
  unfold out; cases l.getLast? <;> simp
theorem cout_mem {α : Type} {l : List α} {i : ℕ} {x : α} (h : x ∈ out l i) : x ∈ l := by
  unfold out at h
  have h := List.mem_of_mem_dropLast h
  cases e : l.getLast? with
  | none => simpa [e] using h
  | some y =>
    simp only [e, Option.elim] at h
    rcases List.mem_or_eq_of_mem_set h with h | rfl
    exacts [h, List.mem_of_getLast? e]
theorem cout_map {α β : Type} (f : α → β) (l : List α) (i : ℕ) : (out l i).map f = out (l.map f) i := by
  unfold out; cases e : l.getLast? <;> simp [e, List.map_dropLast, List.map_set]
theorem taken_length (l : List Known) (list : List Ident) (x : Ident) :
    (taken l list x).1.length + (taken l list x).2.length = l.length + list.length ∧ list.length ≤ (taken l list x).2.length := by
  unfold taken
  cases placeOf l x with
  | none => simp
  | some i =>
    cases e : l[i]? with
    | none => simp [e]
    | some h =>
      have := (List.getElem?_eq_some_iff.1 e).1
      simp [e, cout_length]; omega
theorem taken_mem {l : List Known} {list : List Ident} {x : Ident} {h : Known} (m : h ∈ (taken l list x).1) : h ∈ l := by
  unfold taken at m
  cases e0 : placeOf l x with
  | none => simpa [e0] using m
  | some i =>
    cases e : l[i]? with
    | none => simpa [e0, e] using m
    | some y => exact cout_mem (i := i) (by simpa [e0, e] using m)

theorem cname_eq (a b : items.Name) : items.Name.Insts.CoreCmpPartialEqName.eq a b ⦃ r => (r = true ↔ nameId a = nameId b) ⦄ := by
  unfold items.Name.Insts.CoreCmpPartialEqName.eq
  rw [array_eq]
  simp only [bind_tc_ok, nameId, Prod.mk.injEq, bytes_inj]
  have inj : a.batch.val = b.batch.val ↔ a.batch = b.batch := ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
  split <;> simp_all [UScalar.eq_equiv]
theorem cstate_eq (a b : pool.State) : pool.State.Insts.CoreCmpPartialEqState.eq a b ⦃ r => (r = true ↔ stand a = stand b) ⦄ := by
  unfold pool.State.Insts.CoreCmpPartialEqState.eq
  cases a <;> cases b <;> simp [stand, read_discriminant, pool.State.read_discriminant, array_eq]
  rename_i x _ y _
  have inj : x.val = y.val ↔ x = y := ⟨fun h => Aeneas.Std.Array.ext _ _ h, fun h => h ▸ rfl⟩
  split <;> simp_all [lift, UScalar.eq_equiv]
theorem cswap_spec {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.swap_remove Global v i ⦃ x r => x = v.val[i.val] ∧ r.val = out v.val i.val ⦄ := by
  have ne : v.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp [alloc.vec.Vec.swap_remove, h, out, List.getLast?_eq_some_getLast ne]

@[step] theorem find_spec' (l : Slice coordinator.Known) (x : items.Name) :
    coordinator.find l x ⦃ r => r.map (·.val) = placeOf (l.val.map known) (nameId x) ∧ ∀ i ∈ r, i.val < l.val.length ⦄ := by
  unfold coordinator.find coordinator.find_loop
  refine index_loop _ (fun k (o : Option Usize) => o.map (·.val) =
    ((List.range k).filter fun i => ∃ h ∈ (l.val.map known)[i]?, h.id = nameId x).getLast? ∧ ∀ i ∈ o, i.val < l.val.length) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.find_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step with cname_eq as ⟨b, hb⟩
    have hp : (∃ h ∈ (l.val.map known)[i.val]?, h.id = nameId x) ↔ b = true := by simp [hi, hb, hk, known]
    rw [List.range_succ, List.filter_append]
    split
    · rename_i c
      refine ⟨_, rfl, ?_, by simpa using hi⟩
      simp only [List.filter_cons, hp.2 c, decide_true, List.filter_nil]; simp
    · rename_i c
      refine ⟨_, rfl, ?_, h2⟩
      simp only [List.filter_cons, hp, c, List.filter_nil]; simpa using h1
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.find_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [placeOf] using h1, h2⟩
@[step] theorem free_spec (l : Slice coordinator.Known) (g : Array U8 64#usize) (k : Usize) :
    coordinator.free l g k ⦃ r => r.val.map known =
      (l.val.map known).map fun h => if h.state = .bound (bytes g.val, k.val) then { h with state := .free } else h ⦄ := by
  unfold coordinator.free coordinator.free_loop
  set F : Known → Known := fun h => if h.state = .bound (bytes g.val, k.val) then { h with state := .free } else h with hF
  refine index_loop _ (fun n (s : Slice coordinator.Known) => s.val.length = l.val.length ∧
    ∀ j, (s.val.map known)[j]? = if j < n then ((l.val.map known).map F)[j]? else (l.val.map known)[j]?) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [coordinator.free_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step with cstate_eq as ⟨b, hb⟩
    have hs : known x = known l.val[i.val] := by
      have := h2 i.val
      simpa [hi, h1, hx] using this
    split
    · rename_i c
      step as ⟨y, back, hy, hback⟩
      refine ⟨_, rfl, by simp [hback, h1], fun j => ?_⟩
      by_cases cj : j = i.val
      · subst cj
        have c' : (known x).state = .bound (bytes g.val, k.val) := hb.1 c
        simp only [hback, hy]
        simp [hi, h1, ← hs, hF, c', ← hx]
        simp [known, stand]
      · have := h2 j
        simp only [hback]
        rw [show (if j < i.val + 1 then ((l.val.map known).map F)[j]? else (l.val.map known)[j]?) =
          if j < i.val then ((l.val.map known).map F)[j]? else (l.val.map known)[j]? by split_ifs <;> first | rfl | omega, ← this]
        simp [List.getElem?_set_ne (Ne.symm cj)]
    · rename_i c
      refine ⟨_, rfl, h1, fun j => ?_⟩
      by_cases cj : j = i.val
      · subst cj
        have c' : ¬ (known x).state = .bound (bytes g.val, k.val) := fun h => c (hb.2 h)
        simp [hi, h1, ← hs, hF, c', ← hx]
      · rw [h2 j]; split_ifs <;> first | rfl | omega
  · rintro it it' s e ⟨h1, h2⟩
    simp only [coordinator.free_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, List.ext_getElem? fun j => ?_⟩
    rw [h2 j]; split_ifs with c
    · rfl
    · have : l.val.length ≤ j := by simpa using c
      simp [this]
@[step] theorem remove_spec (l : Items) (x : items.Name) (list : Names) (h : list.val.length < Usize.max) :
    coordinator.remove l x list ⦃ l' list' =>
      (l'.val.map known, list'.val.map nameId) = taken (l.val.map known) (list.val.map nameId) (nameId x) ⦄ := by
  unfold coordinator.remove
  step as ⟨o, h1, h2⟩
  simp only [deref_val] at h1 h2
  cases o with
  | none => simp [taken, ← h1]
  | some i =>
    have hi := h2 i rfl
    simp only
    step with cswap_spec as ⟨k, l', hk, hl⟩
    step as ⟨list', hlist⟩
    simp [taken, ← h1, hi, hl, hlist, hk, cout_map, known]
@[step] theorem remove_all_spec (l : Items) (xs : Slice items.Name) (list : Names) (h : l.val.length + list.val.length < Usize.max) :
    coordinator.remove_all l xs list ⦃ l' list' => (l'.val.map known, list'.val.map nameId) =
      (xs.val.map nameId).foldl (fun s x => taken s.1 s.2 x) (l.val.map known, list.val.map nameId) ⦄ := by
  unfold coordinator.remove_all coordinator.remove_all_loop
  refine index_loop _ (fun k (s : Items × Names) => s.1.val.length + s.2.val.length = l.val.length + list.val.length ∧
    (s.1.val.map known, s.2.val.map nameId) =
      ((xs.val.map nameId).take k).foldl (fun s x => taken s.1 s.2 x) (l.val.map known, list.val.map nameId)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨h1, h2⟩
    have hi : i.val < xs.val.length := by simpa using hi
    simp only [coordinator.remove_all_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2
    step as ⟨n, hn⟩
    step as ⟨a', b', hab⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · have := (taken_length (a.val.map known) (b.val.map nameId) (nameId n)).1
      rw [← hab] at this
      simpa [h1] using this
    · rw [List.take_add_one, List.foldl_append, ← h2]
      simp [hi, hab, ← hn]
  · rintro it it' ⟨a, b⟩ e ⟨-, h2⟩
    simp only [coordinator.remove_all_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by simpa [List.take_of_length_le] using h2⟩
theorem sweep_past (n i : ℕ) (b : Board) (h : b.items.length ≤ i) : Board.sweep n i b = b := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [Board.sweep, List.getElem?_eq_none h, ih (i + 1) (by omega)]
@[step] theorem remove_locked_spec (l : Items) (list : Names) (h : l.val.length + list.val.length < Usize.max) :
    coordinator.remove_locked l list ⦃ l' list' => ∀ b : Board, b.items = l.val.map known → b.dropped = list.val.map nameId →
      Board.sweep b.items.length 0 b = { b with items := l'.val.map known, dropped := list'.val.map nameId } ∧
      (∀ h ∈ l'.val, h ∈ l.val) ∧ list.val.length ≤ list'.val.length ⦄ := by
  unfold coordinator.remove_locked coordinator.remove_locked_loop
  refine loop.spec_decr_nat (fun x : Items × Names × Usize => x.1.val.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.1.val.length ∧ x.1.val.length + x.2.1.val.length = l.val.length + list.val.length ∧
      (∀ h ∈ x.1.val, h ∈ l.val) ∧ list.val.length ≤ x.2.1.val.length ∧
      ∀ b : Board, b.items = l.val.map known → b.dropped = list.val.map nameId → Board.sweep b.items.length 0 b =
        Board.sweep (x.1.val.length - x.2.2.val) x.2.2.val { b with items := x.1.val.map known, dropped := x.2.1.val.map nameId })
    _ _ _ ?_ ⟨by simp, rfl, fun _ h => h, le_rfl, fun b h1 h2 => by simp [← h1, ← h2, show l.val.length = b.items.length by simp [h1]]⟩
  rintro ⟨a, d, i⟩ ⟨h0, h1, h2, h3, h4⟩
  dsimp only at h0 h1 h2 h3 h4
  simp only [coordinator.remove_locked_loop.body]
  split
  · rename_i c
    have hi : i.val < a.val.length := by scalar_tac
    step as ⟨k, hk⟩
    step with cstate_eq as ⟨f, hf⟩
    obtain ⟨n, hn⟩ : ∃ n, a.val.length - i.val = n + 1 := ⟨a.val.length - i.val - 1, by omega⟩
    split
    · rename_i c'
      step with cswap_spec as ⟨k1, a', hk1, ha'⟩
      step as ⟨d', hd'⟩
      have la : a'.val.length = a.val.length - 1 := by rw [ha', cout_length]
      have s : stand a.val[i.val].state = .locked := hk ▸ hf.1 c'
      refine ⟨by omega, by simp [hd']; omega, fun x m => h2 x (cout_mem (ha' ▸ m)), by simp [hd']; omega, fun b e1 e2 => ?_, by omega⟩
      rw [h4 b e1 e2, hn, show a'.val.length - i.val = n by omega]
      simp [Board.sweep, hi, known, s, Option.filter, ha', hd', hk1, cout_map]
    · rename_i c'
      step as ⟨j, hj⟩
      have s : ¬ stand a.val[i.val].state = .locked := fun e => c' (hf.2 (hk ▸ e))
      refine ⟨by omega, h1, h2, h3, fun b e1 e2 => ?_, by omega⟩
      rw [h4 b e1 e2, hn, show a.val.length - j.val = n by omega, hj]
      simp [Board.sweep, hi, known, s, Option.filter]
  · rename_i c
    have hi : a.val.length ≤ i.val := by scalar_tac
    simp only [spec_ok]
    exact fun b e1 e2 => ⟨by rw [h4 b e1 e2, sweep_past _ _ _ (by simpa using hi)], h2, h3⟩
@[step] theorem forget_spec (l : Items) (list : Names) (h : l.val.length + list.val.length < Usize.max) :
    coordinator.forget l list ⦃ l' list' => l'.val = [] ∧ list'.val = list.val ++ l.val.reverse.map (·.«name») ⦄ := by
  unfold coordinator.forget coordinator.forget_loop
  refine loop.spec_decr_nat (fun x : Items × Names => x.1.val.length)
    (fun x => x.2.val ++ x.1.val.reverse.map (·.«name») = list.val ++ l.val.reverse.map (·.«name»)) _ _ _ ?_ rfl
  rintro ⟨a, d⟩ h1
  dsimp only at h1
  simp only [coordinator.forget_loop.body]
  step as ⟨o, a', ho, ha⟩
  have len := congrArg List.length h1
  simp only [List.length_append, List.length_map, List.length_reverse] at len
  rcases List.eq_nil_or_concat a.val with e | ⟨L, x, e⟩
  · rw [← h1]; simp [ho, ha, e]
  · have : o = some x := by simp [ho, e]
    subst this
    have : a.val.length = L.length + 1 := by simp [e]
    simp only
    step as ⟨d', hd'⟩
    rw [← h1]; simp [ha, hd', e]
@[step] theorem spend_spec' (l : Items) (spent : Names) (f : coordinator.Live) (stages : Usize) (h : spent.val.length < Usize.max)
    (hs : stages.val ≤ 6) (hn : f.of.names.val.length = 1 + stages.val) :
    coordinator.spend l spent f stages ⦃ l' spent' f' =>
      let x := (live f).of.names[f.sent.val % (stages.val + 1)]!
      (l'.val.map known, spent'.val.map nameId) = taken (l.val.map known) (spent.val.map nameId) x ∧
      f' = { f with g := f'.g } ∧ bytes f'.g.val = ((itemOf (l.val.map known) x).map (·.g)).getD (bytes f.g.val) ⦄ := by
  unfold coordinator.spend
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have lt : j.val < f.of.names.val.length := by rw [hj, hn, hi]; have := Nat.mod_lt f.sent.val (show 0 < stages.val + 1 by omega); omega
  step as ⟨n, hx⟩
  have ex : (live f).of.names[f.sent.val % (stages.val + 1)]! = nameId n := by
    rw [← hi, ← hj]; simp [live, due, lt, hx]
  step as ⟨o, h1, h2⟩
  simp only [deref_val] at h1 h2
  cases o with
  | none => simp [ex, taken, itemOf, ← h1]
  | some k =>
    have hk := h2 k rfl
    simp only
    step with cswap_spec as ⟨y, l', hy, hl⟩
    step as ⟨list', hlist⟩
    simp [ex, taken, itemOf, ← h1, hk, hl, hlist, hy, cout_map, known]
@[step] theorem pour_spec {α : Type} (a b : alloc.vec.Vec α) (h : a.val.length + b.val.length ≤ Usize.max) :
    coordinator.pour a b ⦃ a' b' => a'.val = [] ∧ b'.val = b.val ++ a.val.reverse ⦄ := by
  unfold coordinator.pour coordinator.pour_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec α × alloc.vec.Vec α => x.1.val.length)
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
@[step] theorem others_spec' (a : alloc.vec.Vec coordinator.Ready) (g : Array U8 64#usize) :
    coordinator.others a g ⦃ r a' => a'.val = [] ∧ r.val = (a.val.filter (·.batch ≠ g)).reverse ⦄ := by
  unfold coordinator.others coordinator.others_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec coordinator.Ready × alloc.vec.Vec coordinator.Ready => x.1.val.length)
    (fun x => x.2.val.length + x.1.val.length ≤ a.val.length ∧
      x.2.val ++ (x.1.val.filter (·.batch ≠ g)).reverse = (a.val.filter (·.batch ≠ g)).reverse) _ _ _ ?_ (by simp)
  rintro ⟨u, d⟩ ⟨h0, h1⟩
  dsimp only at h0 h1
  simp only [coordinator.others_loop.body]
  step as ⟨o, u', ho, hu⟩
  have := a.property
  rcases List.eq_nil_or_concat u.val with e | ⟨L, x, e⟩
  · rw [← h1]; simp [ho, hu, e]
  · have : o = some x := by simp [ho, e]
    subst this
    have lu : u.val.length = L.length + 1 := by simp [e]
    simp only [array_ne, bind_tc_ok]
    split
    · rename_i c
      step as ⟨d', hd'⟩
      rw [← h1]
      simp at c
      simp [hu, hd', e, List.filter_append, c]; omega
    · rename_i c
      rw [← h1]
      simp at c
      simp [hu, e, List.filter_append, c]; omega

end Refine.NunatakCores.Proof.Coord
