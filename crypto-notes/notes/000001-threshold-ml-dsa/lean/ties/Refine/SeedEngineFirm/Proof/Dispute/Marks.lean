import Refine.SeedEngineFirm.Proof.Dispute.Base
import Refine.SeedEngine.Proof.Plan.WideCodes
/-! # Sets of named parties, and lists of claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- The members of U with a bad rank under k. -/
def namesTo (U : ℕ) (bad : ℕ → Prop) (k : ℕ) : ℕ := ((((listed U).zipIdx.take k).filter fun a => bad a.2).map (2 ^ ·.1)).sum
theorem namesTo_all {U k : ℕ} (bad : ℕ → Prop) (h : (listed U).length ≤ k) : namesTo U bad k = names U bad := by
  rw [namesTo, List.take_of_length_le (by simpa using h), names]
theorem namesTo_succ {U k : ℕ} (bad : ℕ → Prop) (h : k < (listed U).length) :
    namesTo U bad (k + 1) = namesTo U bad k + if bad k then 2 ^ (listed U)[k] else 0 := by
  rw [namesTo, namesTo, List.take_succ_eq_append_getElem (by simpa using h), List.filter_append, List.map_append, List.sum_append]
  by_cases c : bad k <;> simp [c]
theorem namesTo_lt {U : ℕ} (bad : ℕ → Prop) : ∀ k (h : k < (listed U).length), namesTo U bad k < 2 ^ (listed U)[k]
  | 0, _ => by simp [namesTo]
  | k + 1, h => by
    have a := namesTo_lt bad k (Nat.lt_of_succ_lt h)
    have b : (listed U)[k] < (listed U)[k + 1] := List.pairwise_iff_getElem.1 (listed_sorted U) k (k + 1) (by omega) h (by omega)
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (show 0 < 2 by omega) (show (listed U)[k] + 1 ≤ _ from b))
    rw [namesTo_succ bad (show k < _ by omega), pow_succ]
    generalize 2 ^ (listed U)[k] = p at a
    split <;> omega
theorem names_congr {U : ℕ} {p q : ℕ → Prop} (h : ∀ j < (listed U).length, p j ↔ q j) : names U p = names U q := by
  unfold names
  congr 2
  exact List.filter_congr fun a m => by simpa using h a.2 (by have := List.mem_zipIdx' m; omega)
theorem names_pos {U j : ℕ} {bad : ℕ → Prop} (hj : j < (listed U).length) (h : bad j) : names U bad ≠ 0 := fun e => by
  have := List.sum_eq_zero_iff.1 e (2 ^ (listed U)[j]) (List.mem_map.2 ⟨((listed U)[j], j), List.mem_filter.2
    ⟨List.mem_zipIdx_iff_getElem?.2 (by simp), by simpa using h⟩, rfl⟩)
  simp at this
theorem one_lt_top {P} (L : Laws C P I) (hP : Valid P.terms) : 1 < C.top := by
  have c := L.shape.2.2.2.2.2.2.1
  have d := (degree_of hP).1.bounds.1
  have all : ∀ a ∈ [2 ^ deg P, SeedEngine.q, 1021, 2 ^ 22], 1 < a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Nat.one_lt_two_pow (by unfold deg; omega), by norm_num [SeedEngine.q], by norm_num, by norm_num⟩
  rw [L.sizes.2.1, List.getD_eq_getElem _ _ (by simpa using c)]
  exact all _ (List.getElem_mem _)
theorem small_narrow {P} (L : Laws C P I) : C.narrow C.small := by
  have e : (⟨.ofNat _ 22⟩ : Usize).val = 22 := by
    show 22 % 2 ^ System.Platform.numBits = 22
    rcases System.Platform.numBits_eq with h | h <;> rw [h]
  have h := L.known
  clear L
  cases h
  exacts [rfl, rfl, rfl, ⟨⟨.ofNat _ 22⟩, rfl, by omega, by omega⟩]
theorem array_eq_spec (a b : Array U64 8#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  rw [show core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok r by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq] using e]
  exact (spec_ok _).2 (h.trans this)
theorem names_all (U : ℕ) (h : U < 2 ^ 32) : ((listed U).map (2 ^ ·)).sum = U := by
  have : ∀ n, (((List.range n).filter U.testBit).map (2 ^ ·)).sum = U % 2 ^ n := fun n => by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih, Nat.mod_pow_succ, List.filter_singleton,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (U / 2 ^ n) with e | e <;> simp [e]
  rw [listed, this, Nat.mod_eq_of_lt h]
/-- One turn of a loop that names rank k if it is bad. -/
theorem mark {U : ℕ} {bad : ℕ → Prop} {k : ℕ} (h : k < (listed U).length) (b : Bool) (hb : b = true ↔ bad k) (j : Usize) (hj : j.val = (listed U)[k])
    (s : U32) (hs : s.val = namesTo U bad k) : (UScalar.cast_fromBool .U32 b <<< j : Result U32) ⦃ r => (s ||| r).val = namesTo U bad (k + 1) ⦄ := by
  have lt : j.val < 32 := hj ▸ (mem_listed.1 (List.getElem_mem h)).1
  have := namesTo_lt bad k h
  step as ⟨r, er⟩
  rw [namesTo_succ bad h, UScalar.val_or, er, hs, ← hj] at *
  cases b
  · simp [show ¬ bad k by simpa using hb]
  · have p := Nat.pow_lt_pow_right (show 1 < 2 by omega) lt
    simp only [show bad k by simpa using hb, if_true, UScalar.cast_fromBool_val_eq, Bool.toNat_true, Nat.shiftLeft_eq, one_mul, U32.size_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.or_comm, Nat.add_comm]
    simpa using (Nat.two_pow_add_eq_or_of_lt this 1).symm
theorem listed_at {U : ℕ} {l : alloc.vec.Vec Usize} (h : nats l.val = listed U) (k : Usize) (hk : k.val < (listed U).length) :
    Batch.Proof.cell l k ⦃ j => j.val = (listed U)[k.val] ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec l k (by simpa [← h] using hk)) fun j e => by simp [e, ← h, nats]

/-- The next step, which a named party gives as an error. -/
def either : core.result.Result firm.dispute.Next firm.dispute.Next → firm.dispute.Next
  | .Ok r | .Err r => r
/-- Claims by rank, in these forms. -/
def AreClaims (C : Dead R T) (forms : List Prop) (c : List (alloc.vec.Vec (sums.Value T))) (y : List (List R)) : Prop :=
  List.Forall₂ (fun a x => a.val.length = forms.length ∧ x.length = forms.length ∧
    ∀ k (h : k < a.val.length), IsValue C (forms.getD k True) a.val[k] (x.getD k 0)) c y
/-- All answers are there. -/
def Answered (x : Slice (Option (alloc.vec.Vec U8))) (y : List Bytes) : Prop :=
  x.val.map (·.map (bytes ·.val)) = y.map some ∧ ∀ a ∈ y, a.length < 2 ^ 56
theorem AreClaims.at {forms u y} (h : AreClaims C forms u y) {j : ℕ} (hj : j < u.length) : u[j].val.length = forms.length ∧
    (y.getD j []).length = forms.length ∧ ∀ k (hk : k < u[j].val.length), IsValue C (forms.getD k True) u[j].val[k] (cell y j k) := by
  have l := h.length_eq
  have := (List.forall₂_iff_get.1 h).2 j hj (l ▸ hj)
  unfold cell
  rwa [List.getD_eq_getElem y _ (l ▸ hj)]
theorem Answered.length {x y} (h : Answered x y) : x.val.length = y.length := by simpa using congrArg List.length h.1
theorem Answered.at {x y} (h : Answered x y) (j : Usize) (hj : j.val < y.length) :
    Slice.index_usize x j ⦃ o => walk.bytes o ⦃ s => bytes s.val = y[j.val]! ∧ s.val.length < 2 ^ 56 ⦄ ⦄ := by
  have l := h.length
  step as ⟨o, eo⟩
  have := congrArg (·[j.val]?) h.1
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show j.val < x.val.length by omega), ← eo, Option.map_some,
    Option.some.injEq] at this
  obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 this
  have b := h.2 _ (List.getElem_mem hj)
  exact (spec_ok _).2 ⟨by rw [getElem!_pos y _ hj]; simpa using e, by simpa [← e, bytes] using b⟩

theorem named_spec (U : U32) : walk.named U ⦃ r => r = if U.val = 0 then .Ok () else .Err (.End (.Named U)) ⦄ := by
  unfold walk.named
  by_cases h : U = 0#u32
  · simp [h]
  · simp [h, show U.val ≠ 0 from fun e => h (by scalar_tac)]
theorem total_spec {P} (L : Laws C P I) {x : Slice T} {y} (h : C.Are x.val y) : walk.total I x ⦃ r => C.Is r y.sum ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold walk.total walk.total_loop
  simp only [hz, bind_tc_ok]
  refine index_loop _ (fun k o => C.Is o (y.take k).sum) _ _ _ _ (by simp) zero ?_ ?_
  · intro k it it' o hk e ho
    have hk : k.val < x.val.length := by simpa using hk
    have hk' : k.val < y.length := Are.length h ▸ hk
    simp only [walk.total_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is h k hk) fun a ha => spec_bind (L.whole.plus' ho ha) fun b hb => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem hk', List.sum_append, List.sum_singleton, ← List.getD_eq_getElem _ 0 hk']
  · intro it it' o e ho
    simp only [walk.total_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Are.length h] using ho⟩
theorem column_eq (y : List (List R)) (k : ℕ) : column y k = (List.range y.length).map (cell y · k) :=
  List.ext_getElem (by simp [column]) fun j h _ => by simp [column, cell, List.getElem?_eq_getElem (show j < y.length by simpa [column] using h)]
theorem column_length (y : List (List R)) (k : ℕ) : (column y k).length = y.length := by simp [column]
theorem column_spec {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {y} (h : AreClaims C forms c.val y) (k : Usize) (hk : k.val < forms.length) :
    walk.column I c k ⦃ r => C.Are r.val (column y k.val) ⦄ := by
  unfold walk.column walk.column_loop
  refine spec_mono (SeedEngineFirm.Proof.list_loop _ C.el (cell y · k.val) C.good _ _ rfl ?_ ?_) fun r hr =>
    ⟨hr.2, by rw [hr.1, column_eq, ← h.length_eq]; simp⟩
  · intro j it it' u hj e lu
    have hj : j.val < c.val.length := by simpa using hj
    obtain ⟨l, -, hv⟩ := h.at hj
    simp only [walk.column_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    subst ea
    step as ⟨z, ez⟩
    step as ⟨u', eu⟩
    exact ⟨u', _, rfl, eu, ez ▸ (hv _ _).1.2, ez ▸ (hv _ _).1.1⟩
  · intro it it' u e
    simp [walk.column_loop.body, e]

/-! ## Reading -/
/-- The values of the first forms and the place after them. -/
def readTo (C : Dead R T) (x : Bytes) : List Prop → Option ℕ → Option (List R × ℕ)
  | [], a => a.map ([], ·)
  | w :: l, a => (nextValue C w x a).bind fun y => (readTo C x l (a.map (· + C.size w))).map fun z => (y :: z.1, z.2)
theorem readTo_snoc (x : Bytes) (l : List Prop) (w : Prop) (a : Option ℕ) : readTo C x (l ++ [w]) a = (readTo C x l a).bind fun z =>
    (nextValue C w x (some z.2)).map fun y => (z.1 ++ [y], z.2 + C.size w) := by
  induction l generalizing a with
  | nil => cases a <;> simp [readTo, nextValue, nextBytes, Option.map_eq_bind, Function.comp_def]
  | cons u l ih => simp [readTo, ih, Option.bind_assoc, Option.bind_map, Option.map_bind, Function.comp_def]
theorem take_short {P} (L : Laws C P I) (w : Prop) {x : Bytes} (h : x.length ≠ C.size w) : C.take w x = none := by
  unfold Dead.take Dead.size at *
  split
  · next k =>
    rw [if_pos k] at h
    cases e : decode C.whole 1 x with
    | none => rfl
    | some _ => exact absurd (Codes.length_of_decode' L.shape.2.2.2.2.2.2.2.2.ok e) h
  · next k => rw [if_neg k] at h; simp [h]
theorem takeAll_eq {P} (L : Laws C P I) (x : Bytes) : ∀ (l : List Prop) (a : ℕ), a ≤ x.length → C.takeAll l (x.drop a) =
    (readTo C x l (some a)).bind fun z => if z.2 = x.length then some z.1 else none
  | [], a, h => by simp only [Dead.takeAll, readTo, List.drop_eq_nil_iff, Option.map_some, Option.bind_some]; exact if_congr (by omega) rfl rfl
  | w :: l, a, h => by
    rw [Dead.takeAll, readTo, nextValue, nextBytes, Option.bind_some]
    split
    · next k => simp [List.drop_drop, takeAll_eq L x l (a + C.size w) k, Option.bind_assoc, Option.map_bind, Option.bind_map, Function.comp_def]
    · next k => simp [take_short L w (show ((x.drop a).take (C.size w)).length ≠ _ by simp; omega)]
theorem readTo_length {x : Bytes} : ∀ {l a z}, readTo C x l a = some z → z.1.length = l.length
  | [], a, z, e => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e; rfl
  | w :: l, a, z, e => by
    obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨u, e', rfl⟩ := Option.map_eq_some_iff.1 e
    simp [readTo_length e']
variable {P : Plan} {base : field.Base}
theorem value_whole (L : Laws C P I) {a y} (h : C.Is a y) : sums.Value.impl.whole I a ⦃ r => IsValue C True r y ⦄ :=
  (spec_ok _).2 ⟨h, by simp [nats]⟩
theorem value_spec (W : Words64) (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) (whole : Bool) {w : Prop} (e : whole = true ↔ w) {r x a}
    (h : Reads r x a) : walk.value I base whole r x ⦃ y r' => (∃ z, IsValue C w y z ∧ ∀ z' ∈ nextValue C w (bytes x.val) a, z = z') ∧
      Reads r' x ((nextValue C w (bytes x.val) a).bind fun _ => a.map (· + C.size w)) ⦄ := by
  unfold walk.value
  split
  · next k =>
    obtain rfl : w = True := eq_true (e.1 k)
    refine spec_bind (reader_whole W L h) fun ⟨t, r'⟩ ⟨g, h1, h2⟩ => spec_bind (value_whole L ⟨g, rfl⟩) fun y hy => (spec_ok _).2 ⟨⟨_, hy, h1⟩, h2⟩
  · next k =>
    obtain rfl : w = False := eq_false fun c => k (e.2 c)
    refine spec_bind (reader_small L hP hb h) fun ⟨t, r'⟩ ⟨⟨z, hz, h1⟩, h2⟩ => ?_
    refine spec_bind (value_small L hP hb ((L.smalls hP _ hb).near _ _ hz).1) fun y hy => (spec_ok _).2 ⟨⟨z, ⟨hy.2, ?_⟩, h1⟩, h2⟩
    simpa [hy.1] using hz
theorem read_one_spec (W : Words64) (L : Laws C P I) (hP : Valid P.terms) (hb : IsBase C P base) (x : Slice U8) (whole : Slice Bool) {forms : List Prop}
    (hf : List.Forall₂ (fun (c : Bool) p => c = true ↔ p) whole.val forms) : walk.read_one I base x whole ⦃ row good =>
      row.val.length = forms.length ∧ (good = true ↔ C.takeAll forms (bytes x.val) ≠ none) ∧ ∀ z ∈ C.takeAll forms (bytes x.val),
        z.length = forms.length ∧ ∀ k (h : k < row.val.length), IsValue C (forms.getD k True) row.val[k] (z.getD k 0) ⦄ := by
  have lf := hf.length_eq
  unfold walk.read_one walk.read_one_loop
  refine spec_bind (reader_new x) fun r hr => ?_
  refine spec_bind (index_loop _ (fun k (s : field.Reader × alloc.vec.Vec (sums.Value T)) => s.2.val.length = k ∧
    Reads s.1 x ((readTo C (bytes x.val) (forms.take k) (some 0)).map (·.2)) ∧ ∀ z ∈ readTo C (bytes x.val) (forms.take k) (some 0),
      ∀ j (h : j < s.2.val.length), IsValue C (forms.getD j True) s.2.val[j] (z.1.getD j 0))
    (fun s => s.2.val.length = forms.length ∧ Reads s.1 x ((readTo C (bytes x.val) forms (some 0)).map (·.2)) ∧
      ∀ z ∈ readTo C (bytes x.val) forms (some 0), ∀ j (h : j < s.2.val.length), IsValue C (forms.getD j True) s.2.val[j] (z.1.getD j 0))
    _ _ _ (by simp) ⟨rfl, hr, fun _ _ j h => by simp at h⟩ ?_ ?_) ?_
  · rintro k it it' ⟨r, row⟩ hk e ⟨l, h1, h2⟩
    have hk : k.val < whole.val.length := by simpa using hk
    have hk' : k.val < forms.length := lf ▸ hk
    dsimp only at l h1 h2
    simp only [walk.read_one_loop.body, e, bind_tc_ok]
    step as ⟨c, ec⟩
    refine spec_bind (value_spec W L hP hb c (w := forms[k.val]) (by rw [ec]; exact (List.forall₂_iff_get.1 hf).2 _ hk hk') h1) ?_
    rintro ⟨y, r'⟩ ⟨⟨z, hz, ez⟩, h3⟩
    step as ⟨row', er⟩
    rw [List.take_succ_eq_append_getElem hk', readTo_snoc]
    refine ⟨_, rfl, by simp [er, l], ?_, fun q eq j hj => ?_⟩
    · convert h3 using 1
      cases readTo C (bytes x.val) (forms.take k.val) (some 0) <;> simp [nextValue, nextBytes, Option.map_eq_bind, Option.bind_assoc]
    · obtain ⟨u, eu, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨y', ey, rfl⟩ := Option.map_eq_some_iff.1 eq
      have lu : u.1.length = k.val := by rw [readTo_length eu]; simp; omega
      simp only [er, List.length_append, List.length_singleton] at hj ⊢
      by_cases c : j < row.val.length
      · rw [List.getElem_append_left c, List.getD_append _ _ _ _ (by omega)]; exact h2 u eu j c
      · obtain rfl : j = k.val := by omega
        rw [List.getElem_append_right (by omega), List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ hk']
        simpa [lu, l, ez y' (by simpa [eu] using ey)] using hz
  · rintro it it' ⟨r, row⟩ e h
    simp only [walk.read_one_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [lf] using h⟩
  rintro ⟨r, row⟩ ⟨l, h1, h2⟩
  have e := takeAll_eq L (bytes x.val) forms 0 (by simp)
  rw [List.drop_zero] at e
  refine spec_bind (reader_ends h1) fun g hg => (spec_ok _).2 ⟨l, ?_, fun z ez => ?_⟩
  · rw [hg, e]; cases readTo C (bytes x.val) forms (some 0) <;> simp [bytes]
  · rw [e] at ez
    obtain ⟨u, eu, ez⟩ := Option.bind_eq_some_iff.1 ez
    split at ez
    · obtain rfl := Option.some.inj ez; exact ⟨readTo_length eu, h2 u eu⟩
    · cases ez

end Refine.SeedEngineFirm.Dispute
