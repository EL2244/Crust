import Refine.SeedEngineFirm.Proof.Sheet.Run.Inputs
import Refine.SeedEngineFirm.Proof.Fit.Primes
/-! # Rows modulo p -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open Vectors (triples)
open Fit (slice_at vec_at slice_put Cells cells_loop nats_bang take_next at_mem)
open Prove (Grid IsGrid Shorts)
open seed_engine.firm.account (rows.split rows.end_rows rows.spend rows.spend_all rows.read_by)
variable {c : Scene} {p : Page} {st : store.Store} {l : Load} {s : Sheet} {a : program.firm.Load} {w : Making} {lin : List Fs}

/-- The first lane, the count, the first input and the factor of each dot whose inputs join rows. -/
abbrev Joins := List (ℕ × ℕ × ℕ × Fs)
def dotOf (c : Scene) (l : Load) (lin : List Fs) (y : (ℕ × ℕ × ℕ) × Dot) (w : Making) : Joins × Making :=
  let s := step c.P y.1.1; let f := (c.factor l y.1.2.1).s
  if c.Shared l y.1.1 y.2 then ([(y.1.2.2, s.count.val, (inputsOf c y.2 w).1, f)], (inputsOf c y.2 w).2) else
    ([], withGrid (innerOf c s.inner w).2 (c.grid y.2 (((lin.drop y.1.2.2).take s.count.val).map (· * Ring.inverse f)) none (innerOf c s.inner w).1))
def dotsIn (c : Scene) (L : List (ℕ × ℕ × ℕ)) : List ((ℕ × ℕ × ℕ) × Dot) := L.filterMap fun a => (step c.P a.1).dot.map (a, ·)
def dotsOf (c : Scene) (l : Load) (lin : List Fs) (L : List ((ℕ × ℕ × ℕ) × Dot)) (x : Joins × Making) : Joins × Making :=
  L.foldl (fun x y => (x.1 ++ (dotOf c l lin y x.2).1, (dotOf c l lin y x.2).2)) x
/-- Lane i has a row of its own among these dots. -/
def Free (c : Scene) (l : Load) (L : List ((ℕ × ℕ × ℕ) × Dot)) (i : ℕ) : Prop :=
  ∀ y ∈ L, c.Shared l y.1.1 y.2 ∨ i < y.1.2.2 ∨ y.1.2.2 + (step c.P y.1.1).count.val ≤ i
def spentOf (first : ℕ) (free : List ℕ) (later : Joins) : List (ℕ × ℕ × Fs) := later.flatMap fun y => (List.range y.2.1).map fun i =>
  (first + (if y.1 + i ∈ free then free.idxOf (y.1 + i) else 0), y.2.2.1 + i, y.2.2.2)
def ended (lin : List Fs) (free : List ℕ) (x : Joins × Making) : Making :=
  { x.2 with book.p := rowsOn x.2.book.p (free.map fun i => inP (lin.getD i 0)), book.spent := x.2.book.spent ++ spentOf x.2.book.p.lin.length free x.1 }
theorem run_bind {α β : Type} {m : Rowing α} {f : α → Rowing β} {w a w'} (h : m w = some (.ok a, w')) : (m >>= f) w = f a w' := by
  show (m w).bind _ = _
  rw [h]; rfl
theorem shortRows_eq (c : Scene) (l : Load) (lin : List Fs) (w : Making) : c.shortRows l lin w = some (.ok (), ended lin
    ((List.range l.count).filter fun i => Free c l (dotsIn c (l.places c.P)) i) (dotsOf c l lin (dotsIn c (l.places c.P)) ([], w))) := by
  have each {f : (ℕ × ℕ × ℕ) × Dot → Rowing Joins} (hf : ∀ y w, f y w = some (.ok (dotOf c l lin y w).1, (dotOf c l lin y w).2)) (L) (o : Joins) (w) :
      ∃ z, L.mapM f w = some (.ok z, (dotsOf c l lin L (o, w)).2) ∧ o ++ z.flatten = (dotsOf c l lin L (o, w)).1 := by
    induction L generalizing o w with
    | nil => exact ⟨[], rfl, by simp [dotsOf]⟩
    | cons y L ih =>
      obtain ⟨z, e1, e2⟩ := ih (o ++ (dotOf c l lin y w).1) (dotOf c l lin y w).2
      refine ⟨(dotOf c l lin y w).1 :: z, ?_, by rw [List.flatten_cons, ← List.append_assoc, e2]; rfl⟩
      rw [List.mapM_cons, run_bind (hf ..), run_bind e1]; rfl
  have main {f : (ℕ × ℕ × ℕ) × Dot → Rowing Joins} (hf : ∀ y w, f y w = some (.ok (dotOf c l lin y w).1, (dotOf c l lin y w).2)) {L k post}
      (h : ∀ z : List Joins, z.flatten = (dotsOf c l lin L ([], w)).1 → k z (dotsOf c l lin L ([], w)).2 = post) :
      ((L.mapM f >>= k : Rowing Unit)) w = post := by
    obtain ⟨z, e1, e2⟩ := each hf L [] w
    exact (run_bind e1).trans (h z e2)
  refine main (fun ⟨y, d⟩ w => ?_) fun z e => ?_
  · unfold dotOf
    dsimp only
    split
    · rfl
    · cases (step c.P y.1).inner <;> rfl
  · rw [List.filter_congr (p := fun i => decide (Free c l (dotsIn c (l.places c.P)) i)) (q := fun i => decide (∀ y ∈ dotsIn c (l.places c.P),
      c.Shared l y.1.1 y.2 ∨ i < y.1.2.2 ∨ y.1.2.2 + (step c.P y.1.1).count.val ≤ i)) fun _ _ => decide_eq_decide.2 .rfl]
    simp only [ended, ← show z.flatten = (dotsOf c l lin (dotsIn c (l.places c.P)) ([], w)).1 from e]
    rfl
theorem later_dot (y) (w : Making) : Later w (dotOf c l lin y w).2 := by
  unfold dotOf
  dsimp only
  split
  exacts [later_inputs .., (later_reads ..).trans (later_grid ..)]
theorem later_dots (L) (x : Joins × Making) : Later x.2 (dotsOf c l lin L x).2 := by
  induction L generalizing x with
  | nil => exact .refl _
  | cons y L ih => exact (later_dot (c := c) (l := l) (lin := lin) y x.2).trans (ih (x.1 ++ (dotOf c l lin y x.2).1, (dotOf c l lin y x.2).2))
theorem entries_spent (y : Book) (u : Rows P26) (L) : entries { y with p := u, spent := y.spent ++ L } + size y.p = entries y + size u + L.length := by
  simp only [entries, Book.sizes, size, List.flatten_cons, List.flatten_nil, List.sum_append, List.sum_cons, List.sum_nil, List.length_append]; omega
theorem entries_ended (free) (x : Joins × Making) : entries (ended lin free x).book =
    entries x.2.book + free.length + (spentOf x.2.book.p.lin.length free x.1).length := by
  have key (y : Book) (M : List P26) (L) : entries { y with p := rowsOn y.p M, spent := y.spent ++ L } = entries y + M.length + L.length := by
    have := entries_spent y (rowsOn y.p M) L
    rw [(size_rows y.p M).1, ← Nat.add_assoc, Nat.add_right_comm (entries y), Nat.add_right_comm _ (size y.p)] at this
    exact Nat.add_right_cancel this
  have := key x.2.book (free.map fun i => inP (lin.getD i 0)) (spentOf x.2.book.p.lin.length free x.1)
  rw [List.length_map] at this
  simpa only [ended] using this

/-! ## The calls -/
/-- The lanes that meet q wait for a row. -/
def Waits (row : List (Option Usize)) (n : ℕ) (q : ℕ → Prop) : Prop := row.length = n ∧ ∀ i < n, ((row[i]!).isSome ↔ q i)
def AreJoins (v : List (Usize × Usize × Usize × U32)) (L : Joins) : Prop :=
  List.Forall₂ (fun a y => a.1.val = y.1 ∧ a.2.1.val = y.2.1 ∧ a.2.2.1.val = y.2.2.1 ∧ IsS a.2.2.2 y.2.2.2) v L
theorem split_spec (x : Slice U32) (hx : Shorts x.val lin) (t n : Usize) (f : U32) {g} (hf : IsS f g) (row : Slice (Option Usize)) {q} (hr : Waits row.val lin.length q)
    (hn : t.val + n.val ≤ lin.length) : rows.split x t n f row ⦃ u r => Shorts u.val (((lin.drop t.val).take n.val).map (· * g)) ∧
      Waits r.val lin.length fun i => q i ∧ (i < t.val ∨ t.val + n.val ≤ i) ⦄ := by
  have lx : x.val.length = lin.length := by rw [← hx.2, List.length_map]
  have := x.property
  have := hr.1
  unfold rows.split firm.account.rows.split_loop
  step with fromElem_spec core.clone.CloneU32 0#u32 rfl n as ⟨z, hz⟩
  refine spec_bind (cells_loop (Is := fun _ _ => True) (Is' := IsS) (n := n.val) (u := fun _ => ()) (fun i => resS x.val[t.val + i]! * g)
    (fun v : alloc.vec.Vec U32 => v.val) (fun _ _ => True) (fun u => Cells IsS u.val n.val fun i => resS x.val[t.val + i]! * g) _ _ _ rfl ⟨by simp [hz], by simp⟩
    trivial ?_ fun it it' u e k _ => by simpa [firm.account.rows.split_loop.body, e] using k) fun u hu => ?_
  · intro i it it' u hi e lu _ _
    simp only [firm.account.rows.split_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨j, hj⟩
    rw [slice_at x j (by omega), bind_tc_ok, hj]
    step with fp.mul_spec _ f ⟨hx.1 _ (at_mem (i := t.val + i.val) (by omega)), rfl⟩ hf as ⟨m, hm⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨_, m, rfl, by simp [hb], hm⟩
  · step as ⟨j, hj⟩
    step as ⟨v, back, _, lv, hb⟩
    step with Polys.fill_spec (c := core.option.Option.Insts.CoreCloneClone core.clone.CloneUsize) v none rfl as ⟨v', hv⟩
    obtain ⟨k1, k2, k3⟩ := SeedEngineFirm.Proof.Fit.map_cells hu
    refine ⟨⟨k2, k3.trans (List.ext_getElem (by simp; omega) fun i a b => ?_)⟩, by simp [hb, hr.1], fun i hi => ?_⟩
    · have : i < n.val := by simpa using a
      simp only [← hx.2, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [getElem!_pos x.val (t.val + i) (by omega)]
    · dsimp only
      rw [hb, hv, ← hr.2 i hi, show v.val.length = n.val by simp at lv; omega, Slice.setSlice!_val]
      by_cases k1 : i < t.val
      · simp [List.getElem!_setSlice!_prefix _ _ _ _ k1, k1]
      by_cases k2 : t.val + n.val ≤ i
      · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by simpa using k2)]; simp [k2]
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]; simp [k1, k2]
theorem end_rows_spec (W : Words64) (r : check.prove.Rows fp.P) {y} (hr : IsRows fieldP r y) (hy : Fine y) (x : Slice U32) (hx : Shorts x.val lin)
    (row : Slice (Option Usize)) {q : ℕ → Prop} (hq : Waits row.val lin.length q) (b : size y + lin.length < 2 ^ 56) :
    rows.end_rows r x row ⦃ r' row' => IsRows fieldP r' (rowsOn y (((List.range lin.length).filter q).map fun i => inP (lin.getD i 0))) ∧
      row'.val.length = lin.length ∧ ∀ i < lin.length, (row'.val[i]!).map (·.val) =
        if q i then some (y.lin.length + ((List.range lin.length).filter q).idxOf i) else none ⦄ := by
  have lx : x.val.length = lin.length := by rw [← hx.2, List.length_map]
  unfold rows.end_rows firm.account.rows.end_rows_loop
  refine index_loop _ (fun k (z : check.prove.Rows fp.P × Slice (Option Usize)) => IsRows fieldP z.1 (rowsOn y (((List.range k).filter q).map fun i =>
    inP (lin.getD i 0))) ∧ z.2.val.length = lin.length ∧ (∀ i, k ≤ i → z.2.val[i]! = row.val[i]!) ∧ ∀ i < k, (z.2.val[i]!).map (·.val) =
      if q i then some (y.lin.length + ((List.range lin.length).filter q).idxOf i) else none) _ _ _ _ (by simp) ⟨hr, hq.1, fun _ _ => rfl, nofun⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨k1, k2, k3, k4⟩
    have hi : i.val < lin.length := by simpa [hq.1] using hi
    have now := hq.2 _ hi
    dsimp only at k1 k2 k3 k4
    simp only [firm.account.rows.end_rows_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at v i (by omega), k3 _ le_rfl, core.option.Option.is_some, now,
      List.range_succ, List.filter_append, List.map_append, rowsOn, List.foldl_append]
    split <;> rename_i k
    · have le := (List.length_filter_le (fun i => decide (q i)) (List.range i.val)).trans_eq List.length_range
      have sz := size_rows y (((List.range i.val).filter q).map fun i => inP (lin.getD i 0))
      rw [List.length_map] at sz
      rw [slice_at x i (by omega), bind_tc_ok, List.filter_cons_of_pos (by simpa using k)]
      step with fp.P.embed_spec _ (hx.1 _ (at_mem (i := i.val) (by omega))) as ⟨z, hz⟩
      step with Prove.row_of W wipesP k1 (((longer_rows ..).1 hy).room (by omega)) (a := z) (x := inP (lin.getD i.val 0))
        ⟨hz.1, by rw [← hx.2, SeedEngineFirm.Proof.Fit.getD_map resS (by omega)]; exact hz.2⟩ as ⟨n, u', hn, hu⟩
      rw [slice_put v i _ (by omega), bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hu, by simp [k2], fun j hj => ?_, fun j hj => ?_⟩
      · rw [← k3 j (by omega)]; simp [List.getElem!_eq_getElem?_getD, show i.val ≠ j by omega]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [← k4 j hj]; simp [List.getElem!_eq_getElem?_getD, hj.ne']
        · rw [Slice.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos k, Option.map_some, hn, sz.2,
            show lin.length = i.val + (lin.length - i.val - 1 + 1) by omega, List.range_add, List.filter_append, List.idxOf_append_of_notMem (by simp),
            List.range_succ_eq_map, List.map_cons, List.filter_cons_of_pos (by simpa using k)]; simp
    · refine (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by simpa using k)]; exact k1, k2, fun j hj => k3 j (by omega), fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact k4 j hj
      · rw [if_neg k, k3 _ le_rfl, Option.not_isSome_iff_eq_none.1 (mt now.1 k)]; rfl
  · rintro it it' ⟨u, v⟩ e ⟨k1, k2, -, k4⟩
    simp only [firm.account.rows.end_rows_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hq.1] using k1, k2, by simpa [hq.1] using k4⟩
/-- The rows, inputs and factors that are spent. -/
abbrev AreSpent (v : List (Usize × Usize × U32)) (L : List (ℕ × ℕ × Fs)) : Prop := List.Forall₂ (fun a c => a.1.val = c.1 ∧ a.2.1.val = c.2.1 ∧ IsS a.2.2 c.2.2) v L
theorem spend_all_spec (W : Words64) (v : alloc.vec.Vec (Usize × Usize × U32)) {L} (hv : AreSpent v.val L) (sh : firm.account.rows.Shorts) (first : Usize) {later free n}
    (hl : AreJoins sh.later.val later) (hn : sh.row.val.length = n) (row : ∀ i < n, (sh.row.val[i]!).map (·.val) = if i ∈ free then some (first.val + free.idxOf i) else none)
    (fit : ∀ y ∈ later, y.1 + y.2.1 ≤ n ∧ y.2.2.1 + y.2.1 < 2 ^ 40) (b : (L ++ spentOf first.val free later).length < 2 ^ 40) :
    rows.spend_all v sh first ⦃ r => AreSpent r.val (L ++ spentOf first.val free later) ⦄ := by
  have := umax W
  have := sh.row.property
  unfold rows.spend_all firm.account.rows.spend_all_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec _) => AreSpent u.val (L ++ spentOf first.val free (later.take k))) _ _ _ _ (by simp) (by simpa [spentOf] using hv) ?_
    fun it it' u e k => by simp only [firm.account.rows.spend_all_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, by simpa [hl.length_eq] using k⟩
  intro k it it' u hk e hu
  have hk : k.val < sh.later.val.length := by simpa using hk
  have hk' := hl.length_eq ▸ hk
  have rel := (List.forall₂_iff_get.1 hl).2 _ hk hk'
  have le := ((List.take_sublist (k.val + 1) later).flatMap fun y => (List.range y.2.1).map fun i =>
    (first.val + (if y.1 + i ∈ free then free.idxOf (y.1 + i) else 0), y.2.2.1 + i, y.2.2.2)).length_le
  simp only [firm.account.rows.spend_all_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at _ k hk, getElem!_pos sh.later.val k.val hk,
    List.take_succ_eq_append_getElem hk', spentOf, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, List.length_append, List.get_eq_getElem,
    List.length_map, List.length_range] at rel le b hu ⊢
  have fit := fit _ (List.getElem_mem hk')
  generalize later[k.val] = y at rel le fit ⊢
  generalize sh.later.val[k.val] = t at rel ⊢
  obtain ⟨t, len, fr, f⟩ := t
  obtain ⟨r1, r2, r3, r4⟩ := rel
  dsimp only at r1 r2 r3 r4
  simp only [rows.spend, firm.account.rows.spend_loop, uncurry_apply_pair, ← r1, ← r2, ← r3] at fit le ⊢
  have lu := @List.length_append _ L (spentOf first.val free (later.take k.val))
  rw [spentOf] at lu
  generalize L ++ _ = M at hu lu ⊢
  refine spec_bind (index_loop _ (fun i (z : alloc.vec.Vec _) => AreSpent z.val (M ++ (List.range i).map fun i =>
    (first.val + (if t.val + i ∈ free then free.idxOf (t.val + i) else 0), fr.val + i, y.2.2.2))) _ _ _ _ (by simp) (by simpa using hu) ?_ ?_)
    fun z hz => (spec_ok _).2 ⟨z, rfl, hz⟩
  · intro i it it' z hi e hz
    have lz := hz.length_eq
    simp only [firm.account.rows.spend_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.length_append, List.length_map, List.length_range] at lz ⊢
    step as ⟨j, hj⟩
    rw [slice_at _ j (by simp; omega), bind_tc_ok, deref_val, hj]
    simp only [Std.lift, bind_tc_ok]
    step as ⟨m, hm⟩
    step with alloc.vec.Vec.push_spec z _ (by omega) as ⟨z', hz'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hz', List.range_succ, List.map_append, ← List.append_assoc]
    refine List.rel_append hz (.cons ⟨?_, hm, r4⟩ .nil)
    have := row (t.val + i.val) (by omega)
    dsimp only
    generalize sh.row.val[t.val + i.val]! = o at this ⊢
    split at this <;> cases o <;> simp_all [core.option.Option.unwrap_or]
  · intro it it' z e hz
    simp only [firm.account.rows.spend_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
