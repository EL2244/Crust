import Refine.GyreHelpedBatch.Proof.EngineBase
/-! # Reading the messages of a batch -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

theorem spec_both {α : Type} {m : Result α} {P Q : α → Prop} (h : m ⦃ P ⦄) (h' : m ⦃ Q ⦄) : m ⦃ x => P x ∧ Q x ⦄ := by
  obtain ⟨a, e, ha⟩ := WP.spec_imp_exists h
  rw [e] at h' ⊢
  exact (WP.spec_ok _).2 ⟨ha, (WP.spec_ok _).1 h'⟩
theorem spec_pair {α β : Type} {m : Result (α × β)} {P Q : α → β → Prop} (h : m ⦃ a b => P a b ⦄) (h' : m ⦃ a b => Q a b ⦄) :
    m ⦃ a b => P a b ∧ Q a b ⦄ := WP.spec_mono (spec_both h h') fun ⟨_, _⟩ h => h
theorem flat_inj {β : Type} (enc : β → Bytes) (S : β → Prop)
    (inj : ∀ x y a b, S x → S y → enc x ++ a = enc y ++ b → x = y ∧ a = b) :
    ∀ (xs ys : List β) (a b : Bytes), (∀ x ∈ xs, S x) → (∀ y ∈ ys, S y) → xs.length ≤ ys.length →
      xs.flatMap enc ++ a = ys.flatMap enc ++ b → xs = ys.take xs.length ∧ a = (ys.drop xs.length).flatMap enc ++ b
  | [], _, _, _, _, _, _, e => ⟨by simp, by simpa using e⟩
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | x :: xs, y :: ys, a, b, hx, hy, h, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨rfl, e'⟩ := inj _ _ _ _ (hx x List.mem_cons_self) (hy y List.mem_cons_self) e
    obtain ⟨h1, h2⟩ := flat_inj enc S inj xs ys a b (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (by simpa using h) e'
    exact ⟨by rw [List.length_cons, List.take_succ_cons, ← h1], by rw [List.length_cons, List.drop_succ_cons, h2]⟩
theorem ofFn_getD {β : Type} {M : ℕ} (l : List β) (d : β) (h : l.length = M) : (ofFn fun a : Fin M => l.getD a d) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i _ h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem Rows.snoc {l x} {a : alloc.vec.Vec U32} {y} (h : Rows l x) (h' : Holds a.val y) : Rows (l ++ [a]) (x ++ [y]) :=
  List.rel_append h (List.Forall₂.cons h' List.Forall₂.nil)
theorem strings_get {M : ℕ} {n : Usize} {l : List (Array U8 n)} {t : Fin M → Bytes} (h : Strings l (ofFn t)) (a : Fin M) :
    a.val < l.length ∧ bytes l[a.val]!.val = t a := by
  have hl : l.length = M := by simpa using congrArg List.length h
  refine ⟨by omega, ?_⟩
  have := congrArg (fun z => z[a.val]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem (show a.val < l.length by omega), Option.map_some, List.getElem?_ofFn,
    a.2, _root_.dite_true, Option.some.injEq] at this
  rw [getElem!_pos l a.val (by omega), this]

variable [Wide] {M : ℕ}
/-- The reader stands inside its message. -/
def Inside (r : wire.Reader) : Prop := r.bytes.val.length < 2 ^ 40 ∧ r.at.val ≤ r.bytes.val.length
theorem Inside.at {r} (h : Inside r) : At r (bytes (r.bytes.val.drop r.at.val)) := ⟨h.1, h.2, rfl⟩
theorem inside_of {r b} (h : At r b) : Inside r := ⟨h.1, h.2.1⟩
theorem bytes_inside (r : wire.Reader) (n : Usize) (h : Inside r) (hn : n.val < 2 ^ 40) :
    wire.Reader.impl.bytes r n ⦃ _ r' => Inside r' ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := Wide.max
  have h1' := h1
  unfold wire.Reader.impl.bytes
  step as ⟨i, hi⟩
  split
  · exact ⟨h1', h2⟩
  · step as ⟨j, hj⟩
    step as ⟨s, hs, _⟩
    step as ⟨k, hk⟩
    exact ⟨h1', by scalar_tac⟩
theorem number_inside (r : wire.Reader) (limit : Usize) (h : Inside r) : r.number limit ⦃ _ r' => Inside r' ⦄ := by
  obtain ⟨h1, h2⟩ := h
  have := Wide.max
  have h1' := h1
  unfold wire.Reader.number
  step as ⟨i, hi⟩
  split
  · exact ⟨h1', h2⟩
  · step as ⟨s, back, hs, hb⟩
    step as ⟨j, hj⟩
    step as ⟨t, ht, ht'⟩
    step as ⟨s2, hs2⟩
    step as ⟨k, hk⟩
    simp only [Std.lift, bind_tc_ok]
    split
    · exact ⟨h1', by scalar_tac⟩
    · exact ⟨h1', by scalar_tac⟩
theorem short_inside (r : wire.Reader) (h : Inside r) : r.short ⦃ _ r' => Inside r' ⦄ := by
  unfold wire.Reader.short
  step with spec_pair (bytes_spec r 32#usize h.at (by simp)) (bytes_inside r 32#usize h (by simp)) as ⟨x, r', hx, hi⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (WP.spec_ok _).2 hi
  | Ok s =>
    obtain ⟨y, rest', e1, e2, e3, e4⟩ := hx
    have hl : s.val.length = 32 := by rw [← bytes_length, e1]; exact e2
    simp only [branch_Ok, bind_tc_ok]
    step as ⟨t, back, ht, hb⟩
    step as ⟨u, hu⟩
    exact hi
theorem values_inside (r : wire.Reader) (n : Usize) (h : Inside r) (hn : n.val < 2 ^ 32) : r.values n ⦃ _ r' => Inside r' ⦄ := by
  have := Wide.max
  unfold wire.Reader.values
  step with number_inside r n h as ⟨x, r1, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (WP.spec_ok _).2 hx
  | Ok m =>
    simp only [branch_Ok, bind_tc_ok]
    split
    · exact (WP.spec_ok _).2 hx
    · step as ⟨i, hi⟩
      step as ⟨k, hk⟩
      have hk : k.val = (23 * n.val + 7) / 8 := by scalar_tac
      step with spec_pair (bytes_spec' r1 k hx.at (by omega)) (bytes_inside r1 k hx (by omega)) as ⟨x, r2, hy, hi⟩
      cases x with
      | Err e =>
        simp only [branch_Err, bind_tc_ok, residual_Err]
        exact (WP.spec_ok _).2 hi
      | Ok s =>
        obtain ⟨g1, g2, g3⟩ := hy
        have hs : s.val.length = (23 * n.val + 7) / 8 := by rw [← bytes_length, g1, List.length_take]; omega
        simp only [branch_Ok, bind_tc_ok]
        step with unpack_spec s n hs as ⟨v, hv⟩
        exact hi

theorem readDelivery_some {n : Fin M → ℕ} {b v t} (h : readDelivery n b = some (v, t)) :
    ∀ a, (v a).length = n a ∧ (t a).length = 32 := by
  obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 h
  intro a
  have := x.2 a
  rwa [e] at this

/-! ## Lists -/

theorem lists_eq (L : Fin M → List Fq) : (ofFn fun a => wire (L a)).flatten = (ofFn L).flatMap wire := by
  rw [List.flatMap_def, List.map_ofFn]; rfl
theorem wire_inj' : ∀ (x y : List Fq) (a b : Bytes), Small x → Small y → wire x ++ a = wire y ++ b → x = y ∧ a = b :=
  fun _ _ _ _ hx hy e => wire_append_inj hx hy e
theorem lists_loop_spec {b} (r : wire.Reader) (m n : Usize) (out) (h : At r b) (hM : m.val ≤ 128) (hn : n.val ≤ 64) (ho : out.val = []) :
    engine.lists_loop ⟨0#usize, m⟩ r n out true ⦃ s i out' ok' =>
      (ok' = true → ∃ (xs : List _) (rest : Bytes), xs.length = m.val ∧ (∀ x ∈ xs, List.length x = n.val) ∧ Rows out'.val xs ∧ b = xs.flatMap wire ++ rest ∧
        At ⟨s, i⟩ rest) ∧
      (ok' = false → ∀ (ys : List _) rest, ys.length = m.val → (∀ y ∈ ys, List.length y = n.val) → b ≠ ys.flatMap wire ++ rest) ⦄ := by
  have := Wide.max
  have small (x : List Fq) (hx : x.length = n.val) : Small x := by unfold GyreHelped.Small; omega
  unfold engine.lists_loop
  refine index_loop _ (fun k (s : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × Bool) => Inside s.1 ∧ s.2.1.val.length ≤ k ∧
      (s.2.2 = true → ∃ (xs : List _) (rest : Bytes), xs.length = k ∧ (∀ x ∈ xs, List.length x = n.val) ∧ Rows s.2.1.val xs ∧ b = xs.flatMap wire ++ rest ∧
        At s.1 rest) ∧
      (s.2.2 = false → ∀ (ys : List _) rest, ys.length = m.val → (∀ y ∈ ys, List.length y = n.val) → b ≠ ys.flatMap wire ++ rest)) _ _ _ _ (by simp)
    ⟨inside_of h, by simp [ho], fun _ => ⟨[], b, rfl, by simp, by rw [ho]; exact List.Forall₂.nil, rfl, h⟩, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r1, o1, k1⟩ hj e ⟨hi, hl, ht, hf⟩
    simp only [engine.lists_loop.body, e, bind_tc_ok] at *
    cases k1 with
    | false =>
      step with values_inside r1 n hi (by omega) as ⟨x, r2, hx⟩
      cases x with
      | Err _ => exact (WP.spec_ok _).2 ⟨_, rfl, hx, by simp; omega, by simp, fun _ => hf rfl⟩
      | Ok v =>
        simp only
        step as ⟨o2, h2⟩
        exact ⟨_, rfl, hx, by simp [h2]; omega, by simp, fun _ => hf rfl⟩
    | true =>
      obtain ⟨xs, rest, e1, e2, e3, rfl, e5⟩ := ht rfl
      step with spec_pair (values_spec r1 n e5 (by omega)) (values_inside r1 n hi (by omega)) as ⟨x, r2, hx, hi2⟩
      cases x with
      | Err _ =>
        refine (WP.spec_ok _).2 ⟨_, rfl, hi2, by simp; omega, by simp, fun _ ys rest' g1 g2 g3 => ?_⟩
        obtain ⟨-, c⟩ := flat_inj wire Small wire_inj' xs ys _ _ (fun x hx => small x (e2 x hx)) (fun x hx => small x (g2 x hx))
          (by omega) g3
        rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, List.append_assoc] at c
        exact hx.2 _ _ (g2 _ (List.getElem_mem _)) c
      | Ok v =>
        obtain ⟨y, rest2, f1, f2, rfl, f4⟩ := hx
        simp only
        step as ⟨o2, h2⟩
        refine ⟨_, rfl, hi2, by simp [h2]; omega, fun _ => ⟨xs ++ [y], rest2, by simp [e1], ?_, by rw [h2]; exact e3.snoc f1,
          by simp, f4⟩, by simp⟩
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact e2 x hx
        · rw [List.mem_singleton.1 hx]; exact f2
  · rintro it it' ⟨r1, o1, k1⟩ e ⟨hi, hl, ht, hf⟩
    simp only [engine.lists_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, ht, hf⟩
theorem readLists_none {n : ℕ} {b} (h : ∀ ys : List (List Fq), ys.length = M → (∀ y ∈ ys, y.length = n) → b ≠ le 4 M ++ ys.flatMap wire) :
    readLists M n b = none := by
  rw [readLists, read_none, Option.map_none]
  intro x e
  refine h (ofFn x.1) (by simp) (fun y hy => ?_) (by rw [← e, lists_eq])
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
  exact x.2 a
theorem lists_whole {b} (r : wire.Reader) (m n : Usize) (h : At r b) (hm : m.val = M) (hM : M ≤ 128) (hn : n.val ≤ 64) :
    engine.lists r m n ⦃ x r' => match x with
      | .Ok a => ∃ L rest, Rows a.val (ofFn L) ∧ (∀ j, (L j).length = n.val) ∧ At r' rest ∧
          readLists M n.val b = if rest = [] then some L else none
      | .Err e => e = .Malformed ∧ readLists M n.val b = none ⦄ := by
  have small (x : List Fq) (hx : x.length = n.val) : Small x := by unfold GyreHelped.Small; omega
  unfold engine.lists
  step with number_spec r m h as ⟨x, r1, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact ⟨hx.1, readLists_none fun ys _ _ e => hx.2 M _ ⟨by omega, by omega⟩ e⟩
  | Ok c =>
    obtain ⟨_, rest1, rfl, ⟨e1, e2⟩, rfl, e4⟩ := hx
    simp only [branch_Ok, bind_tc_ok]
    split
    · refine (WP.spec_ok _).2 ⟨rfl, readLists_none fun ys _ _ e => ?_⟩
      have := (le4_append_inj e2 (by omega) e).1
      scalar_tac
    · have hc : c.val = M := by scalar_tac
      step with lists_loop_spec r1 m n (alloc.vec.Vec.with_capacity _ m) e4 (by omega) hn rfl as ⟨s, i, o, k, ht, hf⟩
      cases k with
      | false =>
        refine (WP.spec_ok _).2 ⟨rfl, readLists_none fun ys g1 g2 e => hf rfl ys [] (by omega) g2 ?_⟩
        rw [hc] at e
        simpa using (le4_append_inj (by omega) (by omega) e).2
      | true =>
        obtain ⟨xs, rest, g1, g2, g3, rfl, g5⟩ := ht rfl
        have e0 := ofFn_getD xs [] (g1.trans hm)
        have len (j : Fin M) : (xs.getD j []).length = n.val := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact g2 _ (List.getElem_mem _)
        refine (WP.spec_ok _).2 ⟨fun a => xs.getD a [], rest, by rwa [e0], len, g5, ?_⟩
        split_ifs with h0
        · subst h0
          have := read_enc (enc := fun x : {x : Fin M → List Fq // ∀ a, (x a).length = n.val} =>
              le 4 M ++ (ofFn fun a => wire (x.1 a)).flatten) (x := ⟨fun a => xs.getD a [], len⟩) fun y e => by
            simp only [lists_eq, List.append_cancel_left_eq] at e
            have := (flat_inj wire Small wire_inj' _ _ [] [] (fun z hz => by
              obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz; exact small _ (y.2 a)) (fun z hz => by
              obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hz; exact small _ (len a)) (by simp) (by simpa using e)).1
            rw [List.take_of_length_le (by simp)] at this
            exact Subtype.ext (List.ofFn_injective this)
          simp only [lists_eq, e0] at this
          rw [readLists, hc, List.append_nil]
          simp only [lists_eq]
          rw [this]; rfl
        · refine readLists_none fun ys f1 f2 e => h0 ?_
          rw [hc] at e
          have := (flat_inj wire Small wire_inj' xs ys rest [] (fun x hx => small x (g2 x hx)) (fun x hx => small x (f2 x hx))
            (by omega) (by simpa using (le4_append_inj (by omega) (by omega) e).2)).2
          rwa [List.drop_of_length_le (by omega)] at this

/-! ## Lanes -/

theorem exists_lanes (κ : ℕ) : ∀ (n : ℕ) (l : List Fq), l.length = κ * n → ∃ o : List (Fin κ → Fq), o.length = n ∧ o.flatMap ofFn = l
  | 0, l, h => ⟨[], rfl, (List.eq_nil_of_length_eq_zero h).symm⟩
  | n + 1, l, h => by
    obtain ⟨o, h1, h2⟩ := exists_lanes κ n (l.drop κ) (by rw [List.length_drop, h, Nat.mul_succ]; omega)
    refine ⟨(fun s => (l.take κ).getD s 0) :: o, by simp [h1], ?_⟩
    rw [List.flatMap_cons, h2, ofFn_getD _ _ (by rw [List.length_take, h, Nat.mul_succ]; omega), List.take_append_drop]
theorem lanes_length {κ : ℕ} (o : List (Fin κ → Fq)) : (o.flatMap ofFn).length = κ * o.length := by
  induction o with
  | nil => rfl
  | cons a o ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons, Nat.mul_succ, add_comm]
theorem lanes_inj {κ : ℕ} : ∀ o o' : List (Fin κ → Fq), o.length = o'.length → o.flatMap ofFn = o'.flatMap ofFn → o = o'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: o, a' :: o', h, e => by
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    rw [List.ofFn_injective e1, lanes_inj o o' (by simpa using h) e2]
theorem lanes_whole {b} {κ n : ℕ} (r : wire.Reader) (i : Usize) (h : At r b) (hi : i.val = κ * n) (hκ : 1 ≤ κ) (hs : i.val < 2 ^ 32) :
    r.values i ⦃ x r' => match x with
      | .Ok a => ∃ o rest, o.length = n ∧ Holds a.val (o.flatMap ofFn) ∧ At r' rest ∧
          readLanes κ n b = if rest = [] then some o else none
      | .Err e => e = .Malformed ∧ readLanes κ n b = none ⦄ := by
  have small (o : List (Fin κ → Fq)) (ho : o.length = n) : Small (o.flatMap ofFn) := by
    rw [GyreHelped.Small, lanes_length, ho]; omega
  refine WP.spec_mono (values_spec r i h hs) ?_
  rintro ⟨_ | _, r'⟩ g
  · obtain ⟨y, rest, g1, g2, rfl, g4⟩ := g
    obtain ⟨o, o1, rfl⟩ := exists_lanes κ n y (g2.trans hi)
    refine ⟨o, rest, o1, g1, g4, ?_⟩
    split_ifs with h0
    · subst h0
      rw [readLanes, List.append_nil, show wire (o.flatMap ofFn) = (fun x : {x : List (Fin κ → Fq) // x.length = n} =>
        wire (x.1.flatMap ofFn)) ⟨o, o1⟩ from rfl, read_enc]
      · rfl
      · intro z e
        exact Subtype.ext (lanes_inj _ _ (z.2.trans o1.symm)
          (wire_append_inj (a := []) (b := []) (small _ z.2) (small _ o1) (by simpa using e)).1)
    · rw [readLanes, read_none, Option.map_none]
      intro z e
      exact h0 (wire_append_inj (a := []) (small _ z.2) (small _ o1) (by simpa using e)).2.symm
  · refine ⟨g.1, ?_⟩
    rw [readLanes, read_none, Option.map_none]
    intro z e
    exact g.2 (z.1.flatMap ofFn) [] (show _ = _ by rw [lanes_length, z.2, hi]) (by rw [← e, List.append_nil])

/-! ## Deliveries -/

/-- A list and a MAC in a message. -/
def part (x : List Fq × Bytes) : Bytes := wire x.1 ++ x.2
theorem routed_eq (v : Fin M → List Fq) (t : Fin M → Bytes) : routed v t = (ofFn fun a => (v a, t a)).flatMap part := by
  rw [routed, List.flatMap_def, List.map_ofFn]; rfl
theorem part_inj : ∀ (x y : List Fq × Bytes) (a b : Bytes), Small x.1 ∧ x.2.length = 32 → Small y.1 ∧ y.2.length = 32 →
    part x ++ a = part y ++ b → x = y ∧ a = b := by
  intro x y a b hx hy e
  simp only [part, List.append_assoc] at e
  obtain ⟨e1, e⟩ := wire_append_inj hx.1 hy.1 e
  obtain ⟨e2, e⟩ := List.append_inj e (hx.2.trans hy.2.symm)
  exact ⟨Prod.ext e1 e2, e⟩
/-- The parts have the due lengths. -/
def Due (n : ℕ → ℕ) (xs : List (List Fq × Bytes)) : Prop := ∀ i (h : i < xs.length), xs[i].1.length = n i ∧ xs[i].2.length = 32
theorem Due.small {n xs} (h : Due n xs) (hn : ∀ i < xs.length, n i < 2 ^ 32) : ∀ x ∈ xs, Small x.1 ∧ x.2.length = 32 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨by rw [GyreHelped.Small, (h i hi).1]; exact hn i hi, (h i hi).2⟩
theorem delivery_loop_spec {b} (r : wire.Reader) (m : Usize) (counts : Slice Usize) (vs ts) (h : At r b) (hM : m.val ≤ 128)
    (hc : counts.val.length = m.val) (hn : ∀ i < m.val, counts.val[i]!.val < 2 ^ 32) (hv : vs.val = []) (ht : ts.val = []) :
    engine.Helper.delivery_loop ⟨0#usize, m⟩ counts r vs ts true ⦃ s i vs' ts' ok' =>
      (ok' = true → ∃ (xs : List _) (rest : Bytes), xs.length = m.val ∧ Due (counts.val[·]!.val) xs ∧ Rows vs'.val (xs.map (·.1)) ∧
        Strings ts'.val (xs.map (·.2)) ∧ b = xs.flatMap part ++ rest ∧ At ⟨s, i⟩ rest) ∧
      (ok' = false → ∀ (ys : List _) rest, ys.length = m.val → Due (counts.val[·]!.val) ys → b ≠ ys.flatMap part ++ rest) ⦄ := by
  have := Wide.max
  unfold engine.Helper.delivery_loop
  refine index_loop _ (fun k (s : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool) =>
      Inside s.1 ∧ s.2.1.val.length ≤ k ∧ s.2.2.1.val.length ≤ k ∧
      (s.2.2.2 = true → ∃ (xs : List _) (rest : Bytes), xs.length = k ∧ Due (counts.val[·]!.val) xs ∧ Rows s.2.1.val (xs.map (·.1)) ∧
        Strings s.2.2.1.val (xs.map (·.2)) ∧ b = xs.flatMap part ++ rest ∧ At s.1 rest) ∧
      (s.2.2.2 = false → ∀ (ys : List _) rest, ys.length = m.val → Due (counts.val[·]!.val) ys → b ≠ ys.flatMap part ++ rest)) _ _ _ _ (by simp)
    ⟨inside_of h, by simp [hv], by simp [ht], fun _ => ⟨[], b, rfl, fun i hi => by simp at hi, by rw [hv]; exact List.Forall₂.nil,
      by rw [ht]; rfl, rfl, h⟩, by simp⟩ ?_ ?_
  · rintro j it it' ⟨r1, v1, t1, k1⟩ hj e ⟨hi, hl, hl', hT, hF⟩
    simp only [engine.Helper.delivery_loop.body, e, bind_tc_ok] at *
    step with slice_get counts j (by omega) as ⟨c, hcj⟩
    have hc32 : c.val < 2 ^ 32 := hcj ▸ hn j hj
    have fail (r2 : wire.Reader) (v2 : alloc.vec.Vec (alloc.vec.Vec U32)) (hi2 : Inside r2) (hv2 : v2.val.length ≤ j.val + 1)
        (no : ∀ (ys : List _) rest, ys.length = m.val → Due (counts.val[·]!.val) ys → b ≠ ys.flatMap part ++ rest) :
        (do let (r3, r4) ← wire.Reader.short r2
            match r3 with
            | core.result.Result.Ok d => do
              let macs1 ← alloc.vec.Vec.push t1 d
              ok (ControlFlow.cont (it', r4, v2, macs1, false))
            | core.result.Result.Err _ => ok (ControlFlow.cont (it', r4, v2, t1, false)) :
          Result (ControlFlow _ (Slice U8 × Usize × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool))) ⦃ r =>
          ∃ s' : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool,
            r = .cont (it', s') ∧ Inside s'.1 ∧ s'.2.1.val.length ≤ j.val + 1 ∧ s'.2.2.1.val.length ≤ j.val + 1 ∧ s'.2.2.2 = false ⦄ := by
      step with short_inside r2 hi2 as ⟨x, r4, hx⟩
      cases x with
      | Err _ => exact (WP.spec_ok _).2 ⟨_, rfl, hx, hv2, by simp; omega, rfl⟩
      | Ok d =>
        simp only
        step as ⟨t2, h2⟩
        exact ⟨_, rfl, hx, hv2, by simp [h2]; omega, rfl⟩
    have close {z} (no : ∀ (ys : List _) rest, ys.length = m.val → Due (counts.val[·]!.val) ys → b ≠ ys.flatMap part ++ rest)
        (hz : ∃ s' : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool,
            z = ControlFlow.cont (β := Slice U8 × Usize × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool)
              (it', s') ∧ Inside s'.1 ∧ s'.2.1.val.length ≤ j.val + 1 ∧ s'.2.2.1.val.length ≤ j.val + 1 ∧ s'.2.2.2 = false) :
        ∃ s' : wire.Reader × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool, z = ControlFlow.cont (β := Slice U8 × Usize × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec (Array U8 32#usize) × Bool)
          (it', s') ∧ Inside s'.1 ∧ s'.2.1.val.length ≤ j.val + 1 ∧ s'.2.2.1.val.length ≤ j.val + 1 ∧
          (s'.2.2.2 = true → ∃ (xs : List _) (rest : Bytes), xs.length = j.val + 1 ∧ Due (counts.val[·]!.val) xs ∧ Rows s'.2.1.val (xs.map (·.1)) ∧
            Strings s'.2.2.1.val (xs.map (·.2)) ∧ b = xs.flatMap part ++ rest ∧ At s'.1 rest) ∧
          (s'.2.2.2 = false → ∀ (ys : List _) rest, ys.length = m.val → Due (counts.val[·]!.val) ys → b ≠ ys.flatMap part ++ rest) := by
      obtain ⟨s', z1, z2, z3, z4, z5⟩ := hz
      exact ⟨s', z1, z2, z3, z4, by simp [z5], fun _ => no⟩
    cases k1 with
    | false =>
      step with values_inside r1 c hi hc32 as ⟨x, r2, hx⟩
      cases x with
      | Err _ =>
        simp only [bind_tc_ok]
        exact WP.spec_mono (fail r2 v1 hx (by omega) (hF rfl)) fun z hz => close (hF rfl) hz
      | Ok v =>
        simp only [bind_assoc]
        step as ⟨v2, h2⟩
        exact WP.spec_mono (fail r2 v2 hx (by simp [h2]; omega) (hF rfl)) fun z hz => close (hF rfl) hz
    | true =>
      obtain ⟨xs, rest, e1, e2, e3, e4, rfl, e6⟩ := hT rfl
      have cut (ys : List (List Fq × Bytes)) rest' (g1 : ys.length = m.val) (g2 : Due (counts.val[·]!.val) ys)
          (g3 : xs.flatMap part ++ rest = ys.flatMap part ++ rest') : ∃ (y : List Fq × Bytes) (tail : Bytes), y.1.length = c.val ∧
            y.2.length = 32 ∧ rest = wire y.1 ++ (y.2 ++ tail) := by
        obtain ⟨-, z⟩ := flat_inj part _ part_inj xs ys _ _ (e2.small fun i hi => hn i (by omega)) (g2.small fun i hi => hn i (by omega))
          (by omega) g3
        rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, part, List.append_assoc, List.append_assoc] at z
        have := g2 xs.length (by omega)
        exact ⟨_, _, by rw [this.1, hcj, e1], this.2, z⟩
      step with spec_pair (values_spec r1 c e6 hc32) (values_inside r1 c hi hc32) as ⟨x, r2, hx, hi2⟩
      cases x with
      | Err _ =>
        have no : ∀ (ys : List _) rest', ys.length = m.val → Due (counts.val[·]!.val) ys → xs.flatMap part ++ rest ≠ ys.flatMap part ++ rest' :=
          fun ys rest' g1 g2 g3 => by
            obtain ⟨y, tail, y1, -, y3⟩ := cut ys rest' g1 g2 g3
            exact hx.2 _ _ y1 y3
        simp only [bind_tc_ok]
        exact WP.spec_mono (fail r2 v1 hi2 (by omega) no) fun z hz => close no hz
      | Ok v =>
        obtain ⟨y, rest2, f1, f2, rfl, f4⟩ := hx
        simp only [bind_assoc]
        step as ⟨v2, h2⟩
        step with spec_pair (short_spec r2 f4) (short_inside r2 hi2) as ⟨x, r4, hx, hi4⟩
        cases x with
        | Err _ =>
          refine (WP.spec_ok _).2 ⟨_, rfl, hi4, by simp [h2]; omega, by simp; omega, by simp, fun _ ys rest' g1 g2 g3 => ?_⟩
          obtain ⟨y', tail, y1, y2, y3⟩ := cut ys rest' g1 g2 g3
          exact hx.2 _ tail y2 (wire_append_inj (by rw [GyreHelped.Small]; omega) (by rw [GyreHelped.Small]; omega) y3).2
        | Ok d =>
          obtain ⟨t, rest3, d1, d2, rfl, d4⟩ := hx
          simp only
          step as ⟨t2, h3⟩
          refine ⟨_, rfl, hi4, by simp [h2]; omega, by simp [h3]; omega, fun _ => ⟨xs ++ [(y, t)], rest3, by simp [e1], ?_,
            by rw [h2, List.map_append]; exact e3.snoc f1, by rw [h3]; simp only [Strings, List.map_append] at *; rw [e4]; simp [d1],
            by simp [part], d4⟩, by simp⟩
          intro i hi
          by_cases c' : i < xs.length
          · rw [List.getElem_append_left c']; exact e2 i c'
          · obtain rfl : i = xs.length := by simp at hi; omega
            rw [List.getElem_concat_length rfl]
            exact ⟨by rw [f2, hcj, e1], d2⟩
  · rintro it it' ⟨r1, v1, t1, k1⟩ e ⟨hi, hl, hl', hT, hF⟩
    simp only [engine.Helper.delivery_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hT, hF⟩

variable {P : Type} (I : shows.Program P)
theorem delivery_spec {n : Fin M → ℕ} (x : engine.Helper P) (b : Slice U8) (counts : Slice Usize) (hm : x.m.val = M) (hM : M ≤ 128)
    (hc : nats counts.val = ofFn n) (hn : ∀ a, n a < 2 ^ 32) (hb : Small b.val) : x.delivery I b counts ⦃ r =>
      Gives (fun a v => Rows a.1.val (ofFn v.1) ∧ Strings a.2.val (ofFn v.2)) r
        ((readDelivery n (bytes b.val)).elim (.error .Malformed) .ok) ⦄ := by
  have hl : counts.val.length = M := by simpa using congrArg List.length hc
  have hg (a : Fin M) : counts.val[a.val]!.val = n a := by
    have := congrArg (fun z => z[a.val]?) hc
    simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show a.val < counts.val.length by omega), Option.map_some,
      List.getElem?_ofFn, a.2, _root_.dite_true, Option.some.injEq] at this
    rw [getElem!_pos counts.val a.val (by omega), this]
  have h32 : ∀ i < M, counts.val[i]!.val < 2 ^ 32 := fun i hi => (hg ⟨i, hi⟩).symm ▸ hn ⟨i, hi⟩
  have due (z : {x : (Fin M → List Fq) × (Fin M → Bytes) // ∀ a, (x.1 a).length = n a ∧ (x.2 a).length = 32}) :
      Due (counts.val[·]!.val) (ofFn fun a => (z.1.1 a, z.1.2 a)) := fun i hi => by
    have hi' : i < M := by simpa using hi
    simp only [List.getElem_ofFn]
    exact ⟨(z.2 _).1.trans (hg ⟨i, hi'⟩).symm, (z.2 _).2⟩
  have none (h : ∀ ys : List _, ys.length = M → Due (counts.val[·]!.val) ys → bytes b.val ≠ ys.flatMap part) :
      readDelivery n (bytes b.val) = none := by
    rw [readDelivery, read_none, Option.map_none]
    intro z e
    exact h _ (by simp) (due z) (by rw [← e, routed_eq])
  unfold engine.Helper.delivery
  step as ⟨r, hr⟩
  step with delivery_loop_spec r x.m counts (alloc.vec.Vec.with_capacity _ x.m) (alloc.vec.Vec.with_capacity _ x.m) hr (by omega) (by omega) (fun i hi => h32 i (by omega)) rfl rfl as ⟨s, i, vs, ts, k, hT, hF⟩
  cases k with
  | false =>
    rw [none fun ys g1 g2 e => hF rfl ys [] (by omega) g2 (by simpa using e)]
    exact (WP.spec_ok _).2 rfl
  | true =>
    obtain ⟨xs, rest, e1, e2, e3, e4, e5, e6⟩ := hT rfl
    simp only [if_true]
    step with end_spec _ e6 as ⟨z, hz⟩
    have sm := e2.small fun i hi => h32 i (by omega)
    split_ifs at hz with h0
    · subst h0
      have e0 := ofFn_getD xs ([], []) (e1.trans hm)
      have len (a : Fin M) : ((xs.getD a ([], [])).1).length = n a ∧ ((xs.getD a ([], [])).2).length = 32 := by
        rw [List.getD_eq_getElem _ _ (by omega), ← hg]; exact e2 a (by omega)
      have := read_enc (enc := fun x : {x : (Fin M → List Fq) × (Fin M → Bytes) // ∀ a, (x.1 a).length = n a ∧ (x.2 a).length = 32} =>
          routed x.1.1 x.1.2) (x := ⟨(fun a => (xs.getD a ([], [])).1, fun a => (xs.getD a ([], [])).2), len⟩) fun y e => by
        simp only [routed_eq, Prod.mk.eta, e0] at e
        have := (flat_inj part _ part_inj _ xs [] [] ((due y).small fun i hi => h32 i (by simpa using hi)) sm (by simp; omega)
          (by simpa using e)).1
        rw [List.take_of_length_le (by simp; omega), ← e0] at this
        have := List.ofFn_injective this
        exact Subtype.ext (Prod.ext (funext fun a => congrArg Prod.fst (congrFun this a)) (funext fun a => congrArg Prod.snd (congrFun this a)))
      simp only [routed_eq, Prod.mk.eta, e0] at this
      rw [hz, readDelivery, e5, List.append_nil]
      simp only [routed_eq]
      rw [this]
      simp only [branch_Ok, bind_tc_ok]
      refine (WP.spec_ok _).2 ⟨?_, ?_⟩
      · rw [← e0, List.map_ofFn] at e3; exact e3
      · rw [← e0, List.map_ofFn] at e4; exact e4
    · rw [hz, none fun ys g1 g2 e => h0 ?_]
      · simp only [branch_Err, bind_tc_ok, residual_Err]; exact (WP.spec_ok _).2 rfl
      · have := (flat_inj part _ part_inj xs ys rest [] sm (g2.small fun i hi => h32 i (by omega)) (by omega)
          (by rw [← e5, e, List.append_nil])).2
        rwa [List.drop_of_length_le (by omega)] at this
end Refine.GyreHelpedBatch
