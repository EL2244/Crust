import Gyre.Party.Proof.AlgebraLists
import Refine.Gyre.Proof.Early
import Refine.Gyre.Proof.LeadParts
/-! # coordinator.rs: the start of a batch -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles}

/-- The first two bytes of a record. -/
theorem pair_read (r : Str) (h : 2 ≤ (bytes r.val).length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) r 0#usize ⦃ x => x.val = (pairOf (bytes r.val)).1 ∧
      (UScalar.cast .U32 x).val = (pairOf (bytes r.val)).1 ⦄ ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) r 1#usize ⦃ x => x.val = (pairOf (bytes r.val)).2 ∧
      (UScalar.cast .U32 x).val = (pairOf (bytes r.val)).2 ⦄ := by
  have h : 2 ≤ r.val.length := by simpa using h
  have up (x : U8) : (UScalar.cast .U32 x).val = x.val := by simp
  have at' (j : ℕ) (hj : j < r.val.length) : ((bytes r.val).getD j 0).val = r.val[j].val := by
    simp [bytes, List.getD_eq_getElem?_getD, hj, byte]
  exact ⟨spec_mono (vec_get r _ (by simp; omega)) fun x e => by rw [up, pairOf, at' 0 (by omega), e]; exact ⟨rfl, rfl⟩,
    spec_mono (vec_get r _ (by simp; omega)) fun x e => by rw [up, pairOf, at' 1 (by omega), e]; exact ⟨rfl, rfl⟩⟩
theorem take_snoc {α : Type} (l : List α) (x : α) (n : ℕ) :
    (l ++ [x]).take n = if (l.take n).length < n then l.take n ++ [x] else l.take n := by
  rw [List.length_take]
  split
  · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]
  · exact List.take_append_of_le_length (by omega)
/-- The parties that a new batch may list. -/
def Fit (O : Party.Oracles) (x : Party.Task) (bk : Party.Book) (hs : List (Option Bytes)) (i : ℕ) : Prop :=
  ¬ bk.lied.getD (i - 1) false ∧ ¬ bk.silent.getD (i - 1) false ∧ ¬ bk.gone.getD (i - 1) false ∧
    ∃ h ∈ hs.getD (i - 1) none, h.length = Party.helloHead + Party.sigBytes ∧ O.validKey (Party.cut h 64 Party.kemBytes) ∧
      x.who.signed O i "gyre/hello" (Party.helloText O (x.name O) i (h.take Party.helloHead)) (h.drop Party.helloHead)
def listing (O : Party.Oracles) (x : Party.Task) (bk : Party.Book) (hs : List (Option Bytes)) (n : ℕ) : List ℕ :=
  ((Party.upTo n).filter (Fit O x bk hs)).take (x.who.T + x.who.f)
def filedAmong (bk : List Bytes) (l : List ℕ) : List Bytes := bk.filter fun r => (r.getD 0 0).val ∈ l ∧ (r.getD 1 0).val ∈ l
def opening (bk : Party.Book) (hs : List (Option Bytes)) (l : List ℕ) : Bytes :=
  Party.putParties l ++ l.flatMap (fun i => (hs.getD (i - 1) none).getD []) ++ (filedAmong bk.objections l).flatten
def blankLead (x : Party.Task) (bk : Party.Book) (B : Party.Batch) (l : List ℕ) : Party.Lead :=
  ⟨x, bk, B, l, [], [], [], [], l.map fun _ => 0, l.map fun _ => 0, l.map fun _ => false, l.map fun _ => false, Party.zeros 64, .none, [], [],
    (0, [], 0), .dealing, .stop, false, 0, [], ⟨[], []⟩, [], 0, [], (Party.zeros 64, .stop)⟩
theorem lead_eq (x : Party.Task) (bk : Party.Book) (hs) : Party.lead O x bk hs =
    if x.Valid O ∧ hs.length = x.who.keys.length ∧ bk.lied.length = hs.length then
      let l := listing O x bk hs x.who.keys.length
      (Party.batchOf O x (opening bk hs l)).map fun B => ((blankLead x bk B l).send (1 :: opening bk hs l) [] .dealing).2
    else none := by
  unfold Party.lead
  by_cases g : x.Valid O ∧ hs.length = x.who.keys.length ∧ bk.lied.length = hs.length
  · rw [if_pos g]; dsimp only; rw [if_neg (not_not.2 g), Option.map_eq_bind]
    generalize hl : List.take (x.who.T + x.who.f) (List.filter _ x.who.all) = l
    rw [show listing O x bk hs x.who.keys.length = l from hl ▸ congrArg _ (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)]
    rfl
  · rw [if_neg g]; dsimp only; rw [if_pos g]; rfl
theorem listing_among (x : Party.Task) (bk hs n) : Among (listing O x bk hs n) (Party.upTo n) ∧ ∀ i ∈ listing O x bk hs n, Fit O x bk hs i :=
  ⟨(among_upTo n).sub ((List.take_sublist ..).trans List.filter_sublist), fun _ hi => of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take hi)).2⟩
theorem hellos_length {x : Party.Task} {bk hs} {l : List ℕ} (h : ∀ i ∈ l, Fit O x bk hs i) :
    (l.flatMap fun i => (hs.getD (i - 1) none).getD []).length = l.length * 6259 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨-, -, -, b, hb, e, -⟩ := h i (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.length_append, ih fun j hj => h j (List.mem_cons_of_mem _ hj), Option.mem_def.1 hb, Option.getD_some, e]
    simp only [Party.helloHead, Party.sigBytes, List.length_cons]; ring
/-- The first message of a batch leaves the coordinator in order. -/
theorem blank_tidy {x : Party.Task} {bk : Party.Book} {hs B} (hv : x.Valid O) (hb : bk.Fits x.who.keys.length)
    (h : Party.batchOf O x (opening bk hs (listing O x bk hs x.who.keys.length)) = some B) {S A L : Prop} (hS : ¬ S) (hA : ¬ A) (hL : ¬ L) :
    B.listed = listing O x bk hs x.who.keys.length ∧ Tidy O ((blankLead x bk B (listing O x bk hs x.who.keys.length)).send
      (1 :: opening bk hs (listing O x bk hs x.who.keys.length)) [] .dealing).2 S A L := by
  obtain ⟨am, fit⟩ := listing_among (O := O) x bk hs x.who.keys.length
  generalize listing O x bk hs x.who.keys.length = l at h am fit
  have few : x.who.keys.length ≤ 128 := hv.1.2.2.2.1
  have len := am.length_le
  simp only [Party.upTo, List.length_range'] at len
  have hp : Party.parties (opening bk hs l) 0 x.who.all = some l := by
    have := Party.parties_putParties [] (l.flatMap (fun i => (hs.getD (i - 1) none).getD []) ++ (filedAmong bk.objections l).flatten)
      (within := x.who.all) (l := l) (by omega) am.1 fun i hi => by
        have := List.mem_range'_1.1 (am.2 i hi); exact ⟨by omega, by omega, am.2 i hi⟩
    simpa [opening] using this
  have key : B.listed = l := by
    cases hob : Party.objections O x.who l (opening bk hs l) (1 + l.length * 6260) with
    | none => rw [batchOf_none hp fun objs h' => by rw [hob] at h'; cases h'] at h; cases h
    | some objs =>
      by_cases hc : x.who.T ≤ l.length ∧ l.length ≤ x.who.T + x.who.f ∧ ∀ k < l.length, HelloAt O x.who (x.name O) l (opening bk hs l) k
      · rw [batchOf_some hp hob hc] at h
        cases h
        rfl
      · rw [batchOf_none hp fun _ _ hc' => hc hc'] at h; cases h
  have hl := batchOf_listed hv h
  obtain rfl := key
  refine ⟨rfl, ⟨hv, ⟨_, h⟩, hl.sane, hl.f, hl.within, hl.count, hl.len, hb, am.self, hl.count.1, List.length_map _, List.length_map _,
    List.length_map _, List.length_map _, ?_, ⟨_, rfl, rfl, rfl⟩, ⟨.nil, nofun⟩, among_nil _, among_nil _,
    among_nil _, among_nil _, Nat.zero_le _, among_nil _, nofun⟩, fun _ => ⟨rfl, .inl rfl, fun _ => rfl,
      ⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
        fun m => absurd rfl m⟩, fun m => absurd m hS, fun m => absurd m hA, fun m => absurd m hL, fun m => absurd rfl m⟩⟩
  · intro e he
    obtain rfl := List.mem_singleton.1 he
    exact ⟨nofun, .inl rfl, List.length_map _⟩
theorem hello_valid_spec (hA : Answers O) (c : task.Committee) (hk : Keyed c) (t : Array U8 64#usize) (i : U32) (hi : Entry c i.val)
    (o : Option Str) : coordinator.hello_valid c t i o ⦃ r => r = true ↔ ∃ h ∈ o.map (bytes ·.val),
      h.length = Party.helloHead + Party.sigBytes ∧ O.validKey (Party.cut h 64 Party.kemBytes) ∧
      (committee c).signed O i.val "gyre/hello" (Party.helloText O (bytes t.val) i.val (h.take Party.helloHead)) (h.drop Party.helloHead) ⦄ := by
  unfold coordinator.hello_valid
  cases o with
  | none => exact (spec_ok _).2 (by simp)
  | some v =>
    refine spec_bind (hello_bytes_spec hA) fun n en => ?_
    split
    · rename_i g
      have g : v.val.length = 6259 := by simpa [en] using congrArg UScalar.val g
      refine spec_mono (hello_holds_spec hA c hk t i hi _ _ (by simp [g])) fun r er => ?_
      have e : Party.cut (bytes v.val) 1632 4627 = (bytes v.val).drop 1632 := List.take_of_length_le (by simp [g])
      rw [er, deref_val]
      simp only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_add, e]
      simp [g, Party.cut, Party.helloHead, Party.sigBytes]
    · rename_i g
      exact (spec_ok _).2 ⟨nofun, fun ⟨h, e, l, _⟩ => absurd (UScalar.eq_of_val_eq (by cases e; simpa [en, Party.helloHead, Party.sigBytes] using l)) g⟩
theorem listed_loop (hA : Answers O) {x : task.Task} {m} (ht : TaskIs x m) (hv : m.Valid O) (b : coordinator.Book) (hellos : Slice (Option Str))
    (hb : (book b).Fits m.who.keys.length) (hl : hellos.val.length = m.who.keys.length) (nm : Array U8 64#usize) (hn : bytes nm.val = m.name O) :
    Coordinator.new_loop0 ⟨0#usize, hellos.len⟩ x.committee.f x.committee.t x.committee.label x.committee.origin x.committee.parent x.committee.keys
      x.committee.links b.lied b.silent b.gone hellos nm (alloc.vec.Vec.new U32) ⦃ v =>
        nats v.val = listing O m (book b) (hellos.val.map (·.map (bytes ·.val))) m.who.keys.length ⦄ := by
  unfold Coordinator.new_loop0
  have big := @usize_big
  obtain ⟨w1, w2, w3, w4, -⟩ := hv.1
  have hk : Keyed x.committee := Keyed.of_valid (ht.who ▸ hv.1)
  have eT : x.committee.t.val = m.who.T := by rw [ht.who]; rfl
  have ef : x.committee.f.val = m.who.f := by rw [ht.who]; rfl
  have ek : x.committee.keys.val.length = m.who.keys.length := by rw [ht.who]; simp [committee, strings]
  have l1 : b.lied.val.length = m.who.keys.length := hb.1
  have l2 : b.silent.val.length = m.who.keys.length := hb.2.1
  have l3 : b.gone.val.length = m.who.keys.length := hb.2.2.1
  refine index_loop _ (fun k (v : alloc.vec.Vec U32) => nats v.val = listing O m (book b) (hellos.val.map (·.map (bytes ·.val))) k)
    _ _ _ _ (by simp) (by simp [listing, Party.upTo, nats]) ?_ ?_
  · intro k it it' v hk' e hv'
    have hk' : k.val < m.who.keys.length := by simpa [hl] using hk'
    have lv : v.val.length = (listing O m (book b) (hellos.val.map (·.map (bytes ·.val))) k.val).length := by rw [← hv']; simp
    have nx : listing O m (book b) (hellos.val.map (·.map (bytes ·.val))) (k.val + 1) =
        if Fit O m (book b) (hellos.val.map (·.map (bytes ·.val))) (k.val + 1) ∧ v.val.length < m.who.T + m.who.f
        then nats v.val ++ [k.val + 1] else nats v.val := by
      rw [hv', lv]; unfold listing Party.upTo
      rw [List.range'_concat, List.filter_append, Nat.one_mul, Nat.add_comm 1]
      by_cases f : Fit O m (book b) (hellos.val.map (·.map (bytes ·.val))) (k.val + 1)
      · rw [List.filter_cons_of_pos (by exact decide_eq_true f), List.filter_nil, take_snoc]; simp only [f, true_and]
      · rw [List.filter_cons_of_neg (by simpa using f), List.filter_nil, List.append_nil, if_neg fun c => f c.1]
    have cast : (UScalar.cast .U32 k).val = k.val := by simp; omega
    simp only [Coordinator.new_loop0.body, e, lift, bind_tc_ok]
    refine spec_bind (vec_getD _ k false (by omega)) fun p ep => spec_bind (Pₘ := fun r : Span × Bool => r.1 = it' ∧ (r.2 = true ↔
      ¬ b.lied.val.getD k.val false ∧ ¬ b.silent.val.getD k.val false ∧ ¬ b.gone.val.getD k.val false ∧
      v.val.length < m.who.T + m.who.f)) ?_ fun ⟨_, fit⟩ ⟨e1, e2⟩ => ?_
    · split
      · rename_i g; exact (spec_ok _).2 ⟨rfl, nofun, fun c => absurd (ep ▸ g) c.1⟩
      rename_i g
      refine spec_bind (vec_getD _ k false (by omega)) fun q eq => ?_
      split
      · rename_i g2; exact (spec_ok _).2 ⟨rfl, nofun, fun c => absurd (eq ▸ g2) c.2.1⟩
      rename_i g2
      refine spec_bind (vec_getD _ k false (by omega)) fun u eu => ?_
      split
      · rename_i g3; rw [bind_tc_ok]; exact (spec_ok _).2 ⟨rfl, nofun, fun c => absurd (eu ▸ g3) c.2.2.1⟩
      · rename_i g3
        simp only [bind_assoc_eq, bind_tc_ok]
        step as ⟨s, es⟩
        rw [← ep, ← eq, ← eu]
        simp [g, g2, g3, UScalar.lt_equiv, es, eT, ef]
    dsimp only at e1 e2
    subst e1
    simp only [Std.uncurry_apply_pair]
    split
    · rename_i g
      step as ⟨i, ei⟩
      refine spec_bind (slice_get _ k (by omega)) fun o eo => spec_bind (hello_valid_spec hA x.committee hk nm i ⟨by omega, by omega⟩ o)
        fun ok' eh => ?_
      have at' : (hellos.val.map (·.map (bytes ·.val))).getD k.val none = o.map (bytes ·.val) := by
        simp [List.getD_eq_getElem?_getD, hl, hk', eo]
      rw [hn, ← ht.who, ei, cast, ← at'] at eh
      split
      · rename_i g2
        step as ⟨j, ej⟩
        refine spec_bind (vec_push _ _ (by have := (e2.1 g).2.2.2; omega)) fun v' ev => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [nx, if_pos ⟨⟨(e2.1 g).1, (e2.1 g).2.1, (e2.1 g).2.2.1, eh.1 g2⟩, (e2.1 g).2.2.2⟩, ev, nats_append]; simp [nats, ej, cast]
      · rename_i g2
        exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun c => g2 (eh.2 c.1.2.2.2)]⟩
    · rename_i g
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun c => g (e2.2 ⟨c.1.1, c.1.2.1, c.1.2.2.1, c.2⟩)]⟩
  · intro it it' v e hv'
    simp only [Coordinator.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hl] using hv'⟩
theorem put_hellos_spec {m : Party.Task} {bk} (out : Str) (v : alloc.vec.Vec U32) (hellos : Slice (Option Str)) (ho : out.val.length = 1)
    (few : v.val.length ≤ 128) (hv : ∀ i ∈ nats v.val, 1 ≤ i ∧ i ≤ hellos.val.length ∧ Fit O m bk (hellos.val.map (·.map (bytes ·.val))) i) :
    coordinator.put_hellos out v.deref hellos ⦃ r => bytes r.val = bytes out.val ++ Party.putParties (nats v.val) ++
      (nats v.val).flatMap fun i => ((hellos.val.map (·.map (bytes ·.val))).getD (i - 1) none).getD [] ⦄ := by
  unfold coordinator.put_hellos coordinator.put_hellos_loop
  have big := @usize_big
  refine spec_bind (put_parties_spec _ _ (by rw [deref_val]; omega)) fun o eo => ?_
  rw [deref_val] at eo
  have lo : o.val.length = 2 + v.val.length := by have := congrArg List.length eo; simp [Party.putParties] at this; omega
  refine index_loop _ (fun k (r : Str) => bytes r.val = bytes o.val ++ ((nats v.val).take k).flatMap fun i =>
    ((hellos.val.map (·.map (bytes ·.val))).getD (i - 1) none).getD []) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < v.val.length := by simpa using hk
    have hk2 : k.val < (nats v.val).length := by simpa using hk
    have up := hellos_length (l := (nats v.val).take (k.val + 1)) fun i hi => (hv i (List.mem_of_mem_take hi)).2.2
    rw [take_next _ hk2, List.flatMap_append, nats_get _ hk] at up ⊢
    have := hv _ (nats_mem hk)
    simp only [coordinator.put_hellos_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_get _ k (by rwa [deref_val])) fun p ep => ?_
    obtain rfl : p = v.val[k.val] := by simpa using ep
    refine less_one _ this.1 fun j ej => spec_bind (slice_get _ j (by omega)) fun h eh => ?_
    have at' : (hellos.val.map (·.map (bytes ·.val))).getD (v.val[k.val].val - 1) none = h.map (bytes ·.val) := by
      simp [List.getD_eq_getElem?_getD, ← ej, show j.val < hellos.val.length by omega, eh]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, at'] at up ⊢
    cases h with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simpa using hr⟩
    | some h =>
      have lr := congrArg List.length hr
      simp only [List.length_append, bytes_length, Option.map_some, Option.getD_some, List.length_take, List.length_cons, List.length_nil] at lr up
      have : (min k.val (nats v.val).length + (0 + 1)) * 6259 ≤ 128 * 6259 := Nat.mul_le_mul_right _ (by omega)
      exact spec_bind (Rust.extend_spec _ _ (by rw [deref_val]; omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, by simp [er, hr]⟩
  · intro it it' r e hr
    simp only [coordinator.put_hellos_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, eo, List.take_of_length_le (by simp)]⟩
theorem filed_loop (v : alloc.vec.Vec Str) (l : alloc.vec.Vec U32) (out : Str) (hv : Rising (strings v)) (ho : out.val.length ≤ 2 ^ 20) :
    Coordinator.new_loop1 ⟨0#usize, v.len⟩ v l out ⦃ r => bytes r.val = bytes out.val ++ (filedAmong (strings v) (nats l.val)).flatten ∧
      r.val.length < 2 ^ 31 ⦄ := by
  unfold Coordinator.new_loop1
  have big := @usize_big
  have few : v.val.length ≤ 65536 := by simpa [strings] using hv.length
  refine index_loop _ (fun k (r : Str) => bytes r.val = bytes out.val ++ (filedAmong ((strings v).take k) (nats l.val)).flatten ∧
    r.val.length ≤ 2 ^ 20 + k * 4629) _ _ _ _ (by simp) ⟨by simp [filedAmong], by simpa⟩ ?_ ?_
  · intro k it it' r hk e ⟨hr, lr⟩
    have hk : k.val < v.val.length := by simpa using hk
    have lk := hv.1 _ (List.mem_map_of_mem (List.getElem_mem hk))
    have tk : (strings v).take (k.val + 1) = (strings v).take k.val ++ [bytes v.val[k.val].val] := by
      rw [take_next _ (by simpa [strings] using hk)]; simp [strings]
    have rd := pair_read v.val[k.val] (by rw [lk]; omega)
    rw [tk, filedAmong, List.filter_append]
    simp only [Coordinator.new_loop1.body, e, lift, bind_tc_ok]
    refine spec_bind (vec_get _ k hk) fun x ex => ?_
    subst ex
    refine spec_bind rd.1 fun i ei => spec_bind (vec_get _ k hk) fun x ex => ?_
    subst ex
    refine spec_bind rd.2 fun j ej => spec_bind (place_in _ _) fun p ep => ?_
    rw [ei.2] at ep
    split
    · rename_i g
      refine spec_bind (place_in _ _) fun q eq => ?_
      rw [ej.2] at eq
      split
      · rename_i g2
        refine spec_bind (vec_get _ k hk) fun x ex => ?_
        subst ex
        simp only [bytes_length, Party.sigBytes] at lk
        refine spec_bind (Rust.extend_spec _ _ (by rw [deref_val]; omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, ?_, by simp [er]; omega⟩
        rw [List.filter_cons_of_pos (by exact decide_eq_true ⟨ep.1 g, eq.1 g2⟩)]; simp [er, hr, filedAmong]
      · rename_i g2
        exact (spec_ok _).2 ⟨_, rfl, by
          rw [List.filter_cons_of_neg fun c => g2 (eq.2 (of_decide_eq_true c).2)]; simpa [filedAmong] using hr,
          lr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)⟩
    · rename_i g
      exact (spec_ok _).2 ⟨_, rfl, by
        rw [List.filter_cons_of_neg fun c => g (ep.2 (of_decide_eq_true c).1)]; simpa [filedAmong] using hr,
        lr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _)⟩
  · intro it it' r e ⟨hr, lr⟩
    simp only [Coordinator.new_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hr, List.take_of_length_le (by simp [strings])], by simp at lr; omega⟩
theorem code_here (v : alloc.vec.Vec Str) (k : Usize) (g : k.val < v.val.length) (l : v.val[k.val].val.length = 4629) :
    coordinator.code_at v.deref k ⦃ r => r.val = keyOf (bytes v.val[k.val].val) ⦄ := by
  unfold coordinator.code_at
  dsimp only
  have l : 2 ≤ (bytes v.val[k.val].val).length := by rw [bytes_length, l]; omega
  rw [if_pos (by simpa [UScalar.lt_equiv] using g)]
  refine spec_bind (slice_get _ k (by rwa [deref_val])) fun x ex => ?_
  obtain rfl : x = v.val[k.val] := by simpa using ex
  refine spec_bind (pair_read _ l).1 fun i ei => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (slice_get _ k (by rwa [deref_val])) fun x ex => ?_
  obtain rfl : x = v.val[k.val] := by simpa using ex
  refine spec_bind (pair_read _ l).2 fun j ej => ?_
  exact spec_mono (code_spec _ _ (by simpa using i.hBounds) (by simpa using j.hBounds)) fun r er => by rw [er, ei.2, ej.2]; rfl
/-- Record `k` has its length, and stands above the one before it. -/
def RisesAt (l : List Bytes) (k : ℕ) : Prop := (l.getD k []).length = 4629 ∧
  (k ≠ 0 → (l.getD (k - 1) []).length = 4629 ∧ keyOf (l.getD (k - 1) []) < keyOf (l.getD k []))
theorem rising_at {l : List Bytes} : Rising l ↔ ∀ k < l.length, RisesAt l k := by
  refine ⟨fun h k hk => ⟨?_, fun z => ⟨?_, ?_⟩⟩, fun h => ⟨fun r hr => ?_, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩⟩
  · rw [List.getD_eq_getElem _ _ hk]; exact h.1 _ (List.getElem_mem hk)
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact h.1 _ (List.getElem_mem _)
  · rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.1 h.2 _ _ _ _ (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
    have := (h k hk).1
    rwa [List.getD_eq_getElem _ _ hk] at this
  · induction j with
    | zero => omega
    | succ j ih =>
      have up := ((h (j + 1) hj).2 (by omega)).2
      rw [List.getD_eq_getElem _ _ hj, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)] at up
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with c | rfl
      exacts [(ih (by omega) c).trans up, up]
theorem rises_spec (v : alloc.vec.Vec Str) (k : Usize) (hk : k.val < v.val.length) :
    coordinator.rises v.deref k ⦃ b => b = true ↔ RisesAt (strings v) k.val ⦄ := by
  unfold coordinator.rises RisesAt
  rw [strings_getD _ hk, bytes_length]
  refine spec_bind (slice_get _ k (by rwa [deref_val])) fun x ex => ?_
  obtain rfl : x = v.val[k.val] := by simpa using ex
  refine spec_bind objection_bytes_spec fun n en => ?_
  split <;> rename_i q
  · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.1; scalar_tac⟩
  have l : v.val[k.val].val.length = 4629 := by scalar_tac
  split <;> rename_i z
  · exact (spec_ok _).2 ⟨fun _ => ⟨l, fun c => absurd (by rw [z]; rfl) c⟩, fun _ => rfl⟩
  have z : k.val ≠ 0 := by scalar_tac
  have one (Q : Usize → Prop) (h : ∀ j : Usize, j.val = k.val - 1 → Q j) : k - 1#usize ⦃ Q ⦄ := by
    step as ⟨j, ej⟩; exact h j (by scalar_tac)
  refine spec_bind (one _ fun j ej => ej) fun j (ej : j.val = k.val - 1) => ?_
  have hj : j.val < v.val.length := by omega
  rw [← ej, strings_getD _ hj, bytes_length]
  refine spec_bind (slice_get _ j (by rwa [deref_val])) fun x ex => ?_
  obtain rfl : x = v.val[j.val] := by simpa using ex
  refine spec_bind objection_bytes_spec fun n' en' => ?_
  split <;> rename_i q'
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => by have := (h.2 z).1; scalar_tac⟩
  have l' : v.val[j.val].val.length = 4629 := by scalar_tac
  refine spec_bind (one _ fun j ej => ej) fun i (ei : i.val = k.val - 1) => ?_
  obtain rfl : i = j := by scalar_tac
  refine spec_bind (code_here v i hj l') fun a ea => spec_bind (code_here v k hk l) fun c ec => (spec_ok _).2 ?_
  rw [← ea, ← ec, decide_eq_true_iff, UScalar.lt_equiv]
  exact ⟨fun h => ⟨l, fun _ => ⟨l', h⟩⟩, fun h => (h.2 z).2⟩
theorem fits_spec (b : coordinator.Book) (n : Usize) : coordinator.Book.fits b n ⦃ r => r = true ↔ (book b).Fits n.val ⦄ := by
  unfold coordinator.Book.fits coordinator.Book.fits_loop
  refine spec_bind (Pₘ := fun y : Bool => y = true ↔ b.lied.val.length = n.val ∧ b.silent.val.length = n.val ∧ b.gone.val.length = n.val) ?_
    fun y ey => ?_
  · dsimp only
    split <;> rename_i q
    swap
    · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.1; scalar_tac⟩
    split <;> rename_i q'
    swap
    · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.2.1; scalar_tac⟩
    exact (spec_ok _).2 ⟨fun h => by have := of_decide_eq_true h; refine ⟨?_, ?_, ?_⟩ <;> scalar_tac,
      fun h => decide_eq_true (by have := h.2.2; scalar_tac)⟩
  refine spec_mono (all_loop _ (RisesAt (strings b.objections)) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro k it it' x _ hk e
    have hk : k.val < b.objections.val.length := by simpa using hk
    simp only [coordinator.Book.fits_loop.body, e, bind_tc_ok]
    refine spec_bind (rises_spec _ k hk) fun c ec => ?_
    split <;> rename_i q
    · exact (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, ec.1 q⟩, fun h => h.1⟩
    · exact (spec_ok _).2 ⟨_, rfl, nofun, fun h => absurd (ec.2 h.2) q⟩
  · intro it it' x e
    simp [coordinator.Book.fits_loop.body, e]
  have ll : (strings b.objections).length = b.objections.val.length := by simp [strings]
  rw [h, ey]
  exact ⟨fun g => ⟨g.1.1, g.1.2.1, g.1.2.2, rising_iff.1 (rising_at.2 fun k hk => g.2 k (by simp) (by rw [vec_len_val, ← ll]; exact hk))⟩,
    fun g => ⟨⟨g.1, g.2.1, g.2.2.1⟩, fun k _ hk => rising_at.1 (rising_iff.2 g.2.2.2) k (by rw [vec_len_val, ← ll] at hk; exact hk)⟩⟩
theorem new_done (hW : Words64) (hA : Answers O) (task m) (b : coordinator.Book) (hellos : Slice (Option Str)) (ht : TaskIs task m)
    (hg : b.record = OfRecord.record ∧ b.f = OfRecord.f) : Coordinator.new task b hellos ⦃ r =>
      (Serves O b m → Option.Rel (CInv O) r (Party.lead O m (book b) (hellos.val.map (·.map (bytes ·.val))))) ∧
        (¬ Serves O b m → r = none) ⦄ := by
  unfold Coordinator.new
  have ek : task.committee.keys.val.length = m.who.keys.length := by rw [ht.who]; simp [committee, strings]
  refine spec_bind (task_valid_spec task m ht hA) fun ok' hok => ?_
  cases ok'
  · rw [if_neg Bool.false_ne_true, lead_eq, if_neg fun c => by simpa using hok.2 c.1]; exact (spec_ok _).2 ⟨fun _ => .none, fun _ => rfl⟩
  have hv := hok.1 rfl
  rw [if_pos rfl]
  dsimp only
  by_cases hl : hellos.val.length = m.who.keys.length
  swap
  · rw [if_pos (by simpa [ek] using hl), lead_eq, if_neg fun c => hl (by simpa using c.2.1)]; exact (spec_ok _).2 ⟨fun _ => .none, fun _ => rfl⟩
  rw [if_neg (by simp [ek, hl])]
  refine spec_bind (fits_spec b _) fun ok2 hb => ?_
  rw [show (Slice.len hellos).val = m.who.keys.length by simpa using hl] at hb
  cases ok2
  · rw [if_neg Bool.false_ne_true]; exact (spec_ok _).2 ⟨fun s => (nomatch hb.2 s.2.2), fun _ => rfl⟩
  replace hb := hb.1 rfl
  rw [if_pos rfl, lead_eq, if_pos (c := _ ∧ _) ⟨hv, by simpa using hl, by simpa [hl] using hb.1⟩]
  dsimp only
  have hk : Keyed task.committee := Keyed.of_valid (ht.who ▸ hv.1)
  refine spec_bind (committee_name_spec _ hk hA) fun rc erc => ?_
  rw [← ht.who] at erc
  rw [array_ne, bind_tc_ok]
  split <;> rename_i q
  · exact (spec_ok _).2 ⟨fun e => absurd (array_bytes.1 (e.1.trans erc.symm)) (of_decide_eq_true q), fun _ => rfl⟩
  have ef : m.who.f = task.committee.f.val := by rw [ht.who]; rfl
  split <;> rename_i q'
  · exact (spec_ok _).2 ⟨fun e => by have := e.2.1; scalar_tac, fun _ => rfl⟩
  have bf : b.f = task.committee.f := by scalar_tac
  refine spec_mono ?_ fun _ h => ⟨fun _ => h, fun e => absurd ⟨not_not.1 (mt decide_eq_true q) ▸ erc, by rw [bf, ef], hb⟩ e⟩
  have hk2 : ∀ c ∈ task.target, Keyed c := fun c hc => Keyed.of_valid (hv.2.2.1 _ (by rw [ht.target]; exact Option.mem_map_of_mem _ hc)).1
  refine spec_bind (task_name_spec task m ht hk hk2 hA) fun nm en => spec_bind (listed_loop hA ht hv b hellos hb hl nm en) fun v ev => ?_
  obtain ⟨am, fit⟩ := listing_among (O := O) m (book b) (hellos.val.map (·.map (bytes ·.val))) m.who.keys.length
  have few : v.val.length ≤ 128 := by
    have := am.length_le; have := hv.1.2.2.2.1; rw [← ev] at *; simp [Party.upTo] at *; omega
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_hellos_spec (O := O) (m := m) (bk := book b) _ v hellos rfl few fun i hi => by
    rw [ev] at hi; have := List.mem_range'_1.1 (am.2 i hi); exact ⟨by omega, by omega, fit i hi⟩) fun o eo => ?_
  have lo : o.val.length ≤ 2 ^ 20 := by
    have := congrArg List.length eo
    rw [List.length_append, hellos_length (ev ▸ fit), byte_message] at this
    simp [Party.putParties] at this; omega
  refine spec_bind (filed_loop _ v o (rising_iff.2 hb.2.2.2) lo) fun st ⟨es, ls⟩ => ?_
  have es : bytes st.val = 1 :: opening (book b) (hellos.val.map (·.map (bytes ·.val))) (nats v.val) := by
    rw [es, eo, byte_message]; unfold message.START; simp [opening, book]; rfl
  have pos : 1 ≤ st.val.length := by have := congrArg List.length es; simp at this; omega
  step as ⟨s1, e1⟩
  refine spec_bind (shape_of_spec hW hA task m ht hv s1 (by rw [e1]; simp; omega)) fun sh hsh => ?_
  rw [e1, bytes_drop, es] at hsh
  rw [← ev]
  simp only [List.drop_succ_cons, List.drop_zero] at hsh
  generalize eB : Party.batchOf O m _ = r at hsh
  cases hsh
  swap
  · simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 .none
  rename_i sh B hB
  simp only [branch_some, bind_tc_ok, Option.map_some]
  refine spec_bind (Pₘ := fun r : Option gyre.task.Committee × Usize => r.1 = task.target ∧ r.2.val = m.target.elim 0 (·.keys.length)) ?_
    fun ⟨_, n⟩ ⟨q1, q2⟩ => ?_
  · rw [ht.target]
    cases task.target <;> exact (spec_ok _).2 ⟨rfl, by simp [committee, strings]⟩
  dsimp only at q1 q2
  subst q1
  simp only [Std.uncurry_apply_pair]
  step as ⟨a1, f1⟩; step as ⟨a2, f2⟩; step as ⟨a3, f3⟩; step as ⟨a4, f4⟩
  have z : bytes (Array.repeat 64#usize 0#u8).val = Party.zeros 64 := by simp [bytes, Party.zeros]; rfl
  refine spec_bind (send_spec (d := blankLead m (book b) B (nats v.val)) ?_ (by simp [blankLead]) hW _ _ _) fun ⟨_, c'⟩ ⟨_, p2, p3, p4⟩ => ?_
  · refine ⟨by simp, ht, rfl, hB, q2, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, z, z, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, holds_nil, ⟨rfl, rfl⟩,
      rfl, ⟨rfl, rfl⟩, hg, bf⟩ <;> simp [blankLead, f1, f2, f3, f4, nats, Function.comp_def]
  rw [es] at p2
  rw [ev] at eB p2 ⊢
  refine (spec_ok _).2 (.some ⟨p2, (blank_tidy hv hb eB ?_ ?_ ?_).2, ?_⟩)
  · simp [Summing, p4]
  · simp [Asking, p4]
  · simp [Past, p4]
  · unfold Prog; rw [p3, p4]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
end Refine.Gyre
