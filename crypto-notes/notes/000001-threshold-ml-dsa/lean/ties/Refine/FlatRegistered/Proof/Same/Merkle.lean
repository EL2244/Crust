-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Reader
import Refine.Flat203.Proof.Trees
import Rust.FlatVerifyRegistered.Funs.Tree
/-! # Trees: batches of calls, the count of siblings, and the root above opened rows -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result ControlFlow Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Flat Refine.Flat203
  aggregate_flat_verify_registered
open Aggregate.Flat3 (Frame Srt Val Dig dig)
open oracle.plain.keyed (Start)

/-- Positions as numbers. -/
abbrev spots (l : List U32) : List ℕ := l.map (·.val)
theorem spots_getD (l : List U32) {i : ℕ} (h : i < l.length) : (spots l).getD i 0 = l[i].val := by simp [h]

theorem low_bit (j i : U32) (h : i.val = (j &&& 1#u32).val) : i = 0#u32 ↔ j.val % 2 = 0 := by
  have : i.val = j.val % 2 := by rw [h, UScalar.val_and, ← Nat.and_one_is_mod]; rfl
  constructor <;> intro _ <;> scalar_tac
theorem has_sibling_spec (ix : Slice U32) (i : Usize) (hi : i.val < ix.val.length) :
    tree.has_sibling ix i ⦃ b => b = true ↔ Both (spots ix.val) i.val ⦄ := by
  unfold tree.has_sibling
  step as ⟨j, hj⟩
  step as ⟨b, hb⟩
  have e0 : (spots ix.val).getD i.val 0 = j.val := by rw [spots_getD _ hi, hj]
  have hl := low_bit j b hb
  rw [Both, e0, List.length_map]
  split
  · rename_i e
    have e' := hl.1 e
    step as ⟨i3, h3⟩
    split
    · rename_i c
      have c' : i.val + 1 < ix.val.length := by scalar_tac
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      have e7 : i7 = j := by rw [h7, hj]
      subst e7
      step as ⟨i8, h8⟩
      have e6 : i6 = ix.val[i.val + 1] := by simp only [h6, h5]
      rw [decide_eq_true_iff, spots_getD _ c', ← e6]
      exact ⟨fun x => ⟨e', c', by rw [x, h8]⟩, fun ⟨_, _, x⟩ => by scalar_tac⟩
    · rename_i c
      rw [WP.spec_ok]
      exact iff_of_false (by simp) fun ⟨_, x, _⟩ => c (by scalar_tac)
  · rename_i e
    rw [WP.spec_ok]
    exact iff_of_false (by simp) fun x => e (hl.2 x.1)
theorem parents_spec (ix : Slice U32) (hx : ix.val.length ≤ 2 ^ 16) : tree.parents ix ⦃ r =>
    spots r.1.val = (parents (spots ix.val)).1 ∧ r.2.val = (parents (spots ix.val)).2 ∧ r.1.val.length ≤ ix.val.length ∧
      r.2.val ≤ ix.val.length ⦄ := by
  unfold tree.parents tree.parents_loop
  apply loop.spec_decr_nat (fun q => ix.val.length - q.2.2.val)
    (fun q => q.2.2.val ≤ ix.val.length ∧ q.1.val.length ≤ q.2.2.val ∧ q.2.1.val ≤ q.2.2.val ∧
      parents (spots ix.val) = (spots q.1.val ++ (parents ((spots ix.val).drop q.2.2.val)).1,
        q.2.1.val + (parents ((spots ix.val).drop q.2.2.val)).2))
  · rintro ⟨above, alone, i⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    unfold tree.parents_loop.body
    simp only []
    split
    · rename_i hlt
      have hi : i.val < ix.val.length := by scalar_tac
      step with has_sibling_spec ix i hi as ⟨both, hb⟩
      step as ⟨j, hj⟩
      step as ⟨up, hu⟩
      step as ⟨above1, ha⟩
      have eu : up.val = (spots ix.val).getD i.val 0 / 2 := by rw [spots_getD _ hi, ← hj, hu, Nat.shiftRight_one]
      cases both with
      | true =>
        have hB := hb.1 rfl
        have := hB.2.1
        rw [List.length_map] at this
        step*
        have e : i7.val = i.val + 2 := by simp_all
        have e' : alone1.val = alone.val := by simp_all
        refine ⟨by omega, by simp [ha]; omega, by omega, ?_, by omega⟩
        rw [h4, parents_both hB, e, e', ha, ← eu]
        simp
      | false =>
        step*
        have e : i7.val = i.val + 1 := by simp_all
        have e' : alone1.val = alone.val + 1 := by simp_all
        refine ⟨by omega, by simp [ha]; omega, by omega, ?_, by omega⟩
        rw [h4, parents_one (by simpa using hi) (fun x => by simpa using hb.2 x), e, e', ha, ← eu]
        simp; omega
    · rename_i hge
      rw [WP.spec_ok]
      rw [List.drop_of_length_le (by rw [List.length_map]; scalar_tac)] at h4
      simp only [h4, parents]
      exact ⟨by simp, rfl, by omega, by omega⟩
  · simp
theorem siblings_spec (depth : Usize) (ix : Slice U32) (hd : depth.val ≤ 255) (hx : ix.val.length ≤ 2 ^ 16) :
    tree.siblings depth ix ⦃ r => r.val = siblings depth.val (spots ix.val) ∧ r.val ≤ depth.val * ix.val.length ⦄ := by
  unfold tree.siblings tree.siblings_loop
  step as ⟨v, hv⟩
  have hv' : v.val = ix.val := by rw [hv]; rfl
  refine Rust.range_loop _ depth.val (fun i (x : alloc.vec.Vec U32 × Usize) => x.1.val.length ≤ ix.val.length ∧
    x.2.val ≤ i * ix.val.length ∧ siblings depth.val (spots ix.val) = x.2.val + siblings (depth.val - i) (spots x.1.val))
    _ _ _ rfl (by simp) (by simp [hv']) ?_ ?_
  · rintro i it it' ⟨a, n⟩ hi e ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    simp only [tree.siblings_loop.body, e, bind_tc_ok]
    step with parents_spec a.deref (by rw [Rust.deref_val]; omega) as ⟨above, alone, p1, p2, p3, p4⟩
    simp only [Rust.deref_val] at p1 p2 p3 p4
    have : i.val * ix.val.length ≤ 255 * 2 ^ 16 := Nat.mul_le_mul (by omega) hx
    have := Rust.usize_big
    step as ⟨n', hn⟩
    refine ⟨_, rfl, p3.trans h1, by show n'.val ≤ _; rw [Nat.succ_mul]; omega, ?_⟩
    show _ = n'.val + siblings _ (spots above.val)
    rw [h3, show depth.val - i.val = depth.val - (i.val + 1) + 1 by omega, siblings, hn, p1, p2, Nat.add_assoc]
  · rintro it ⟨a, n⟩ e ⟨-, h2, h3⟩
    simp only [tree.siblings_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa [siblings] using h3.symm, h2⟩
theorem rising_spec (ix : Slice U32) : tree.rising ix ⦃ b => b = true ↔ (spots ix.val).IsChain (· < ·) ⦄ := by
  unfold tree.rising tree.rising_loop
  have key : (spots ix.val).IsChain (· < ·) ↔ ∀ j, 1 ≤ j → j < ix.val.length → ix.val[j - 1]!.val < ix.val[j]!.val := by
    rw [List.isChain_iff_getElem]
    refine ⟨fun h j h1 h2 => ?_, fun h j hj => ?_⟩
    · have := h (j - 1) (by simp; omega)
      rw [getElem!_pos ix.val _ (by omega), getElem!_pos ix.val _ h2]
      simpa [Nat.sub_add_cancel h1] using this
    · have hj' : j + 1 < ix.val.length := by simpa using hj
      have := h (j + 1) (by omega) hj'
      rw [getElem!_pos ix.val _ (by omega), getElem!_pos ix.val _ hj'] at this
      simpa using this
  rw [key]
  refine Rust.span_loop Rust.stepsSize _ (fun i (x : Bool) => x = true ↔ ∀ j, 1 ≤ j → j < i → ix.val[j - 1]!.val < ix.val[j]!.val)
    _ _ _ _ (by simp; omega) ?_ ?_
  · intro i it it' x h1 hi e hI
    have h1' : 1 ≤ i.val := h1
    have hi' : i.val < ix.val.length := by simpa using hi
    simp only [tree.rising_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    refine .inl ⟨_, rfl, ?_⟩
    have eu : u = ix.val[i.val - 1]! := by rw [getElem!_pos ix.val _ (by omega)]; simp only [hu, e1]
    have ev : v = ix.val[i.val]! := by rw [hv, getElem!_pos]
    rw [Bool.and_eq_true, hI, decide_eq_true_iff, eu, ev]
    refine ⟨fun ⟨p, q⟩ j a b => ?_, fun p => ⟨fun j a b => p j a (by omega), p _ h1' (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 b with c | rfl
    · exact p j a c
    · exact q
  · intro it it' x e hI
    simp only [tree.rising_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, hI.trans ⟨fun p j a b => p j a (lt_max_of_lt_right (by simpa using b)), fun p j a b => p j a ?_⟩⟩
    rcases lt_max_iff.1 b with c | c
    · exact absurd c (by simp; omega)
    · simpa using c
theorem numbered_spec (first count : Usize) (h : first.val + count.val ≤ 2 ^ 32) (h' : first.val + count.val ≤ Usize.max) :
    tree.numbered first count ⦃ r => spots r.val = List.range' first.val count.val ⦄ := by
  unfold tree.numbered tree.numbered_loop
  refine Rust.range_loop _ count.val (fun i (x : alloc.vec.Vec U32) => spots x.val = List.range' first.val i)
    _ _ _ rfl (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hI
    have hl : x.val.length = i.val := by simpa using congrArg List.length hI
    simp only [tree.numbered_loop.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step as ⟨x', hx⟩
    refine ⟨_, rfl, ?_⟩
    rw [hx, spots, List.map_append, List.range'_concat, ← hI]
    congr 1
    rw [List.map_singleton, List.singleton_inj, UScalar.cast_val_eq, hj, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
  · intro it x e hI
    simp only [tree.numbered_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, hI⟩

variable [X : Ext] [F : Frame] (hF : F.hw = hw) {g : Cell Srt → Val} {start : Start} {t : U8}
  (hT : TreeBy X.sha512 (labelOf start) (fn start.key) g (byte t))

omit X in
/-- Digests with their positions. -/
def known (ix : List U32) (ds : List Digest) : List (ℕ × Dig) := List.zipWith (fun x d => (x.val, fn d)) ix ds
omit X in
theorem known_length {ix : List U32} {ds : List Digest} (h : ds.length = ix.length) : (known ix ds).length = ix.length := by
  simp [known, h]
omit X in
theorem known_get {ix : List U32} {ds : List Digest} {i : ℕ} (h : i < (known ix ds).length) (h1 : i < ix.length)
    (h2 : i < ds.length) : (known ix ds)[i] = (ix[i].val, fn ds[i]) := by simp [known]
omit X in
theorem known_fst {ix : List U32} {ds : List Digest} (h : ds.length = ix.length) : (known ix ds).map Prod.fst = spots ix :=
  List.ext_getElem (by simp [known, h]) fun i h1 h2 => by simp [known]
omit X F in
theorem leaf_val (x : U32) : (Aggregate.Iop.CompileOuter.leaf x.val).val = x.val := Nat.mod_eq_of_lt (by scalar_tac)
omit X F in
theorem ofNat_byte (x : U8) : (Fin.ofNat 256 x.val : Fin 256) = byte x := Fin.ext (Nat.mod_eq_of_lt (by scalar_tac))
omit X F in
theorem rows_at {α : Type} (n : ℕ) (f : α → List Word) : ∀ (P : List α) (j : ℕ) (hj : j < P.length), (∀ x, (f x).length = n) →
    ((P.flatMap f).drop (n * j)).take n = f P[j]
  | x :: P, 0, _, h => by simp [← h x]
  | x :: P, j + 1, hj, h => by
    rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, ← h x, List.drop_left, h x,
      rows_at n f P j (by simpa using hj) h, List.getElem_cons_succ]
include hF

omit X in
theorem ofFn_dig (a : Digest) : List.ofFn (fn a : Dig) = wds a.val := Oracle.ofFn_fn a hF.symm
omit X in
theorem ofFn_digOf {w : List Word} (h : w.length = hw) : List.ofFn (digOf w) = w :=
  List.ext_getElem (by simp [hF, h]) fun i h1 h2 => by simp [digOf, h2]
omit X in
theorem dig_inj {a b : Digest} (h : (fn a : Dig) = fn b) : a = b := by
  have e := (ofFn_dig hF a).symm.trans ((congrArg List.ofFn h).trans (ofFn_dig hF b))
  have inj : Function.Injective wd := fun x y e => UScalar.eq_of_val_eq (congrArg Fin.val e)
  have e' : a.val = b.val := List.map_injective_iff.2 inj e
  exact (Array.eq_iff a b).2 e'
include hT

/-- A batch of rows. -/
theorem leaf_calls_spec (ix : Slice U32) (rows : Slice U64) (width : Usize)
    (hr : ix.val.length * width.val ≤ rows.val.length) (hw' : width.val < 2 ^ 16) :
    oracle.plain.keyed.tree_calls start t 0#u8 ix rows width ⦃ out => out.val.length = ix.val.length ∧
      known ix.val out.val = (rowsAt (spots ix.val) width.val (wds rows.val)).map (leafOf g t.val) ⦄ := by
  refine WP.spec_mono (tree_calls_spec start t 0#u8 ix rows width hr hw') fun out ⟨hl, ho⟩ => ⟨hl, ?_⟩
  refine List.ext_getElem (by simp [known, rowsAt, hl]) fun j h1 h2 => ?_
  have hj : j < ix.val.length := by rwa [known_length hl] at h1
  rw [known_get h1 hj (by omega)]
  simp only [rowsAt, List.getElem_map, List.getElem_range, leafOf, spots_getD _ hj, ofNat_byte]
  refine Prod.ext rfl (funext fun q => ?_)
  have hc : (Aggregate.Reader.cut (((wds rows.val).drop (width.val * j)).take width.val)).1 = _ :=
    cut_val ((List.length_take_le _ _).trans (hw'.le.trans (by norm_num)))
  refine .trans ?_ (hT.1 _ _ (by rw [hc]; exact (List.length_take_le _ _).trans_lt hw') q).symm
  rw [hc, leaf_val]
  have := ho j hj q (hF ▸ q.isLt)
  rwa [getElem!_pos ix.val j hj, getElem!_pos out.val j (by omega)] at this
/-- A batch of nodes, whose inputs P lie in the words pairs. -/
theorem node_calls_spec (height : U8) (h0 : height.val ≠ 0) (ix : Slice U32) (pairs : Slice U64) (width : Usize)
    (hw' : width.val = 2 * hw) (P : List (ℕ × Dig × Dig)) (h1 : spots ix.val = P.map Prod.fst)
    (h2 : wds pairs.val = P.flatMap fun x => List.ofFn x.2.1 ++ List.ofFn x.2.2) :
    oracle.plain.keyed.tree_calls start t height ix pairs width ⦃ out => out.val.length = ix.val.length ∧
      known ix.val out.val = P.map (nodeOf g t.val height.val) ⦄ := by
  have := hw_range
  have l1 : ix.val.length = P.length := by simpa using congrArg List.length h1
  have lf : ∀ x : ℕ × Dig × Dig, (List.ofFn x.2.1 ++ List.ofFn x.2.2).length = width.val := fun x => by
    rw [List.length_append, List.length_ofFn, List.length_ofFn, hF, hw', Nat.two_mul]
  have l2 : pairs.val.length = P.length * width.val := by
    rw [← wds_length, h2, List.length_flatMap, List.map_congr_left (g := fun _ => width.val) fun x _ => lf x, List.map_const',
      List.sum_replicate_nat]
  refine WP.spec_mono (tree_calls_spec start t height ix pairs width (by rw [l1, l2]) (by omega)) fun out ⟨hl, ho⟩ => ⟨hl, ?_⟩
  refine List.ext_getElem (by simp [known, hl, l1]) fun j j1 j2 => ?_
  have hj : j < ix.val.length := by rwa [known_length hl] at j1
  have e1 : ix.val[j].val = (P[j]'(by omega)).1 := by
    have := congrArg (·[j]?) h1
    simpa [hj, show j < P.length by omega] using this
  rw [known_get j1 hj (by omega)]
  simp only [List.getElem_map, nodeOf, ofNat_byte]
  refine Prod.ext e1 (funext fun q => ?_)
  refine .trans ?_ (hT.2 (byte height) _ _ _ (fun x => h0 (congrArg Fin.val x)) q).symm
  rw [← e1, leaf_val]
  have := ho j hj q (hF ▸ q.isLt)
  rwa [getElem!_pos ix.val j hj, getElem!_pos out.val j (by omega), h2, rows_at _ _ P j (by omega) lf] at this
theorem leaves_from_spec (first : Usize) (words : Slice U64) (width : Usize) (h1 : 1 ≤ width.val) (hw' : width.val < 2 ^ 16)
    (h : first.val + words.val.length / width.val < 2 ^ 32) : tree.leaves_from start t first words width ⦃ out =>
      out.val.length = words.val.length / width.val ∧ ∀ j < out.val.length, fn out.val[j]! =
        (leafOf g t.val (first.val + j, ((wds words.val).drop (width.val * j)).take width.val)).2 ⦄ := by
  have := Rust.usize_big
  unfold tree.leaves_from
  step as ⟨n, hn⟩
  have hn' : n.val = words.val.length / width.val := by simpa using hn
  step with numbered_spec first n (by omega) (by omega) as ⟨v, hv⟩
  have lv : v.val.length = n.val := by simpa using congrArg List.length hv
  refine WP.spec_mono (leaf_calls_spec hF hT v.deref words width
    (by rw [Rust.deref_val, lv, hn']; exact Nat.div_mul_le_self _ _) hw') fun out ⟨hl, ho⟩ => ?_
  rw [Rust.deref_val] at hl ho
  refine ⟨by omega, fun j hj => ?_⟩
  have := congrArg (·[j]?) ho
  simp only [List.getElem?_eq_getElem (show j < (known v.val out.val).length by rw [known_length hl]; omega),
    known_get _ (by omega : j < v.val.length) hj, hv, rowsAt, List.getElem?_map, List.length_range',
    List.getElem?_range (show j < n.val by omega), Option.map_some, Option.some.injEq] at this
  rw [getElem!_pos out.val _ hj, ← show (List.range' first.val n.val).getD j 0 = first.val + j by simp [show j < n.val by omega],
    ← this]
theorem parents_of_spec (height first : Usize) (h0 : 1 ≤ height.val) (h1 : height.val ≤ 255) (below : Slice Digest)
    (hb : below.val.length ≤ 2 ^ 28) (h : first.val + below.val.length / 2 < 2 ^ 32) :
    tree.parents_of start t height first below ⦃ out => out.val.length = below.val.length / 2 ∧ ∀ j < out.val.length,
      fn out.val[j]! = (nodeOf g t.val height.val (first.val + j, fn below.val[2 * j]!, fn below.val[2 * j + 1]!)).2 ⦄ := by
  have := Rust.usize_big
  have := hw_range
  have hD : transcript.whole.DIGEST.val = hw := by rw [DIGEST_eq]; rfl
  unfold tree.parents_of
  step as ⟨n, hn⟩
  have hn' : n.val = below.val.length / 2 := by simpa using hn
  step with numbered_spec first n (by omega) (by omega) as ⟨v, hv⟩
  have lv : v.val.length = n.val := by simpa using congrArg List.length hv
  have lf : (below.val.flatMap (·.val)).length = below.val.length * hw := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => hw) fun x _ => by simp, List.map_const',
      List.sum_replicate_nat]
  unfold core.slice.SliceArray.as_flattened
  have : below.val.length * hw ≤ 2 ^ 28 * 6 := Nat.mul_le_mul hb hw_range.2
  rw [dif_pos (by rw [lf]; omega)]
  simp only [lift, bind_tc_ok]
  step as ⟨w, e⟩
  have ew : w.val = 2 * hw := by rw [e, hD]
  have eh : (UScalar.cast .U8 height).val = height.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
  refine WP.spec_mono (tree_calls_spec start t _ v.deref _ w (by
    simp only [Rust.deref_val, Slice.from_val, lf, lv, ew]; nlinarith [Nat.div_mul_le_self below.val.length 2]) (by omega))
    fun out ⟨hl, ho⟩ => ?_
  simp only [Rust.deref_val, Slice.from_val] at hl ho
  refine ⟨by omega, fun j hj => funext fun q => ?_⟩
  have ej : v.val[j]!.val = first.val + j := by
    have := congrArg (·[j]?) hv
    rw [getElem!_pos v.val _ (by omega)]
    simpa [show j < v.val.length by omega, show j < n.val by omega] using this
  have eb : ((wds (below.val.flatMap (·.val))).drop (w.val * j)).take w.val =
      List.ofFn (fn below.val[2 * j]! : Dig) ++ List.ofFn (fn below.val[2 * j + 1]! : Dig) := by
    have lw : ∀ x : Digest, (wds x.val).length = hw := fun x => by simp
    rw [wds, List.map_flatMap, ew, Nat.two_mul hw, List.take_add, List.drop_drop, ofFn_dig hF, ofFn_dig hF,
      getElem!_pos below.val (2 * j) (by omega), getElem!_pos below.val (2 * j + 1) (by omega),
      ← rows_at hw (fun x : Digest => wds x.val) below.val (2 * j) (by omega) lw,
      ← rows_at hw (fun x : Digest => wds x.val) below.val (2 * j + 1) (by omega) lw]
    congr 3 <;> ring
  have := ho j (by omega) q (hF ▸ q.isLt)
  rw [eb, ej] at this
  simp only [nodeOf, ofNat_byte, ← eh]
  refine .trans ?_ (hT.2 (byte (UScalar.cast .U8 height)) _ _ _
    (fun x => by have := congrArg Fin.val x; rw [byte_val, eh] at this; simp at this; omega) q).symm
  rw [show (Aggregate.Iop.CompileOuter.leaf (first.val + j)).val = first.val + j from Nat.mod_eq_of_lt (by omega)]
  exact this

omit X F hF hT in
theorem hint_spec (s : Slice U64) : tree.Sent.hint ⟨s⟩ ⦃ o s' => match o with
    | some w => hw ≤ s.val.length ∧ w.val = s.val.take hw ∧ s'.rest.val = s.val.drop hw
    | none => s.val.length < hw ⦄ := by
  unfold tree.Sent.hint
  rw [DIGEST_eq]
  refine WP.spec_bind (core.slice.Slice.split_at_checked_spec s HW) fun o ho => ?_
  rcases o with _ | ⟨w, rest⟩
  · simp only [Rust.branch_none, Rust.from_residual_eq, bind_tc_ok, WP.spec_ok, WP.uncurry']
    exact ho
  · simp only [Rust.branch_some, bind_tc_ok]
    exact (WP.spec_ok _).2 ho
omit X F hF hT in
theorem order_spec (ds : Slice Digest) (i : Usize) (b : U32) (flat : alloc.vec.Vec U64) (other : Slice U64)
    (hi : i.val < ds.val.length) (ho : other.val.length = hw) (hf : flat.val.length ≤ 2 ^ 20) :
    (if b = 0#u32 then do
        let a1 ← ds.index_usize i
        let s2 ← lift a1.to_slice
        let pairs2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 flat s2
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 other
      else do
        let pairs2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 flat other
        let a1 ← ds.index_usize i
        let s2 ← lift a1.to_slice
        alloc.vec.Vec.extend_from_slice core.clone.CloneU64 pairs2 s2 : Result (alloc.vec.Vec U64))
      ⦃ v => v.val = if b = 0#u32 then flat.val ++ (ds.val[i.val].val ++ other.val)
        else flat.val ++ (other.val ++ ds.val[i.val].val) ⦄ := by
  have hd : ds.val[i.val].val.length = hw := by simp
  have := hw_range
  have := Rust.usize_big
  split
  · step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have e : s.val = ds.val[i.val].val := by simp [hs, ha]
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) flat s (by rw [e, hd]; omega) as ⟨p, hp⟩
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) p other
      (by rw [hp, List.length_append, e, hd, ho]; omega) as ⟨q, hq⟩
    rw [hq, hp, e, List.append_assoc]
  · step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) flat other (by rw [ho]; omega) as ⟨p, hp⟩
    step as ⟨a, ha⟩
    step as ⟨s, hs⟩
    have e : s.val = ds.val[i.val].val := by simp [hs, ha]
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) p s
      (by rw [hp, List.length_append, e, hd, ho]; omega) as ⟨q, hq⟩
    rw [hq, hp, e, List.append_assoc]

omit X hF hT in
/-- The places and the words of the inputs P of nodes. -/
def Inputs (above : List U32) (flat : List U64) (P : List (ℕ × Dig × Dig)) : Prop :=
  spots above = P.map Prod.fst ∧ wds flat = P.flatMap fun x => List.ofFn x.2.1 ++ List.ofFn x.2.2
omit X hF hT in
theorem Inputs.push {above flat P} (h : Inputs above flat P) {u : U32} {a b : List U64} {x : ℕ × Dig × Dig} (h1 : u.val = x.1)
    (h2 : wds a = List.ofFn x.2.1) (h3 : wds b = List.ofFn x.2.2) : Inputs (above ++ [u]) (flat ++ (a ++ b)) (P ++ [x]) :=
  ⟨by rw [spots, List.map_append, List.map_append, ← h.1, List.map_singleton, List.map_singleton, h1],
    by rw [Oracle.wds_append, Oracle.wds_append, h.2, h2, h3, List.flatMap_append, List.flatMap_singleton]⟩
omit X hT in
theorem beside_eq (a : ℕ × Dig) (w : List Word) : besideOf a w = if hw ≤ w.length then
    some ((a.1 / 2, if a.1 % 2 = 0 then (a.2, digOf (w.take hw)) else (digOf (w.take hw), a.2)), w.drop hw) else none := by
  rw [besideOf, ← hF]
omit X hT in
theorem paired_spec (s : tree.Sent) (ix : Slice U32) (ds : Slice Digest) (hl : ds.val.length = ix.val.length)
    (hx : ix.val.length ≤ 2 ^ 16) : s.paired ix ds ⦃ o s' => match o with
      | some x => ∃ P, pairedOf (known ix.val ds.val) (wds s.rest.val) = some (P, wds s'.rest.val) ∧ Inputs x.1.val x.2.val P ∧
        x.1.val.length ≤ ix.val.length
      | none => pairedOf (known ix.val ds.val) (wds s.rest.val) = none ⦄ := by
  have := hw_range
  have := Rust.usize_big
  have hD : transcript.whole.DIGEST.val = hw := by rw [DIGEST_eq]; rfl
  have hk := known_length (F := F) hl
  unfold tree.Sent.paired tree.Sent.paired_loop
  step as ⟨i1, e1⟩
  step as ⟨i3, e3⟩
  apply loop.spec_decr_nat (fun q => ix.val.length - q.2.2.2.val)
    (fun q => ∃ P, Inputs q.2.1.val q.2.2.1.val P ∧ q.2.1.val.length ≤ q.2.2.2.val ∧ q.2.2.1.val.length ≤ 12 * q.2.2.2.val ∧
      q.2.2.2.val ≤ ix.val.length ∧ pairedOf (known ix.val ds.val) (wds s.rest.val) =
        (pairedOf ((known ix.val ds.val).drop q.2.2.2.val) (wds q.1.val)).map fun x => (P ++ x.1, x.2))
  · rintro ⟨rest, above, flat, i⟩ ⟨P, hP, h1, h2, h3, he⟩
    simp only at hP h1 h2 h3 he ⊢
    unfold tree.Sent.paired_loop.body
    simp only []
    split
    · rename_i hlt
      have hi : i.val < ix.val.length := by scalar_tac
      have hd : ds.val[i.val].val.length = hw := by simp
      have hki := known_get (F := F) (ix := ix.val) (ds := ds.val) (i := i.val) (by omega) hi (by omega)
      step with has_sibling_spec ix i hi as ⟨both, hb⟩
      rw [← known_fst (F := F) hl] at hb
      split
      · rename_i e
        have hB := hb.1 e
        have hi1 : i.val + 1 < ix.val.length := by simpa [hk] using hB.2.1
        have h0 : ix.val[i.val].val % 2 = 0 := by simpa [known_fst hl, hi] using hB.1
        step as ⟨i2, e2⟩
        step as ⟨a, ha⟩
        have ea : a = ds.val[i.val + 1] := by simp only [ha, e2]
        simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeFullSlice.index, bind_tc_ok]
        step as ⟨j, hj⟩
        step as ⟨up, hu⟩
        step as ⟨above1, hab⟩
        step as ⟨j', hj'⟩
        step as ⟨b, hb'⟩
        step with order_spec ds i b flat a.to_slice (by omega) (by simp) (by omega) as ⟨flat1, hf⟩
        step as ⟨i7, e7⟩
        step as ⟨i8, e8⟩
        step as ⟨i9, e9⟩
        have e10 : i9.val = i.val + 2 := by simp at e7; omega
        rw [if_pos ((low_bit j' b hb').2 (hj' ▸ h0))] at hf
        refine ⟨⟨P ++ [(ix.val[i.val].val / 2, fn ds.val[i.val], fn ds.val[i.val + 1])], ?_, by simp [hab]; omega,
          by simp [hf]; omega, by omega, ?_⟩, by omega⟩
        · rw [hab, hf]
          exact hP.push (by rw [hu, hj, Nat.shiftRight_one]) (ofFn_dig hF _).symm
            (by rw [ea, Array.val_to_slice]; exact (ofFn_dig hF _).symm)
        · rw [e10, he, paired_both hB (by omega), hki, known_get _ hi1 (by omega), Option.map_map]
          simp [Function.comp_def]
      · rename_i e
        rw [paired_one (by omega) (fun x => e (hb.2 x)), hki, beside_eq hF, wds_length] at he
        step with hint_spec rest as ⟨o, s1, ho⟩
        cases o with
        | none =>
          simp only [Rust.branch_none, Rust.from_residual_eq, bind_tc_ok, WP.spec_ok, WP.uncurry']
          rw [he, if_neg (by simp only at ho; omega)]
          rfl
        | some w =>
          obtain ⟨w1, w2, w3⟩ := ho
          have lw : w.val.length = hw := by rw [w2, List.length_take]; omega
          have ew : wds w.val = List.ofFn (digOf ((wds rest.val).take hw)) := by
            rw [ofFn_digOf hF (by simp; omega), w2]; exact List.map_take
          simp only [Rust.branch_some, bind_tc_ok]
          step as ⟨j, hj⟩
          step as ⟨up, hu⟩
          step as ⟨above1, hab⟩
          step as ⟨j', hj'⟩
          step as ⟨b, hb'⟩
          step with order_spec ds i b flat w (by omega) lw (by omega) as ⟨flat1, hf⟩
          step as ⟨i7, e7⟩
          step as ⟨i8, e8⟩
          step as ⟨i9, e9⟩
          have e10 : i9.val = i.val + 1 := by simp at e7; omega
          have hbit := low_bit j' b hb'
          rw [hj'] at hbit
          rw [if_pos w1, Option.bind_some, Option.map_map] at he
          refine ⟨⟨P ++ [(ix.val[i.val].val / 2, if ix.val[i.val].val % 2 = 0
            then (fn ds.val[i.val], digOf ((wds rest.val).take hw)) else (digOf ((wds rest.val).take hw), fn ds.val[i.val]))],
            ?_, by simp [hab]; omega, by rw [hf]; split <;> simp [lw] <;> omega, by omega, ?_⟩, by omega⟩
          · rw [hab, hf]
            by_cases c : ix.val[i.val].val % 2 = 0
            · rw [if_pos (hbit.2 c), if_pos c]
              exact hP.push (by rw [hu, hj, Nat.shiftRight_one]) (ofFn_dig hF _).symm ew
            · rw [if_neg (mt hbit.1 c), if_neg c]
              exact hP.push (by rw [hu, hj, Nat.shiftRight_one]) ew (ofFn_dig hF _).symm
          · rw [e10, he, w3, show wds (rest.val.drop hw) = (wds rest.val).drop hw from List.map_drop]
            simp [Function.comp_def]
    · rename_i hge
      rw [WP.spec_ok]
      rw [List.drop_of_length_le (by rw [hk]; scalar_tac)] at he
      exact ⟨P, by simpa [pairedOf] using he, hP, by show above.val.length ≤ _; omega⟩
  · exact ⟨[], ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩

theorem climb_spec (s : tree.Sent) (depth : Usize) (ix : Slice U32) (ds : alloc.vec.Vec Digest) (hd : depth.val ≤ 255)
    (hl : ds.val.length = ix.val.length) (hx : ix.val.length ≤ 2 ^ 16) : s.climb start (t, depth) (ix, ds) ⦃ r _ =>
      ∀ root : Digest, r = some root ↔
        climbOf g t.val depth.val 1 (known ix.val ds.val) (wds s.rest.val) = some ([(0, fn root)], []) ⦄ := by
  have hD : transcript.whole.DIGEST.val = hw := by rw [DIGEST_eq]; rfl
  have := hw_range
  unfold tree.Sent.climb tree.Sent.climb_loop
  simp only []
  step as ⟨v, hv⟩
  have hv' : v.val = ix.val := by rw [hv]; rfl
  step as ⟨e, he⟩
  refine Rust.span_loop Rust.stepsSize _ (fun h (x : tree.Sent × alloc.vec.Vec U32 × alloc.vec.Vec Digest) =>
    x.2.2.val.length = x.2.1.val.length ∧ x.2.1.val.length ≤ 2 ^ 16 ∧
      climbOf g t.val depth.val 1 (known ix.val ds.val) (wds s.rest.val) =
        climbOf g t.val (depth.val + 1 - h) h (known x.2.1.val x.2.2.val) (wds x.1.rest.val)) _ _ _ _
    ⟨by rw [hv', hl], by rw [hv']; exact hx, by rw [hv']; rfl⟩ ?_ ?_
  · rintro h it it' ⟨s1, a, k⟩ h1 h2 e' ⟨l1, l2, hc⟩
    simp only at l1 l2 hc
    have h1' : 1 ≤ h.val := h1
    rw [show depth.val + 1 - h.val = depth.val + 1 - (h.val + 1) + 1 by omega, climbOf] at hc
    simp only [tree.Sent.climb_loop.body, e', bind_tc_ok]
    step with paired_spec hF s1 a.deref k.deref (by simpa using l1) (by simpa using l2) as ⟨o, s2, ho⟩
    simp only [Rust.deref_val] at ho
    cases o with
    | none =>
      simp only [Rust.branch_none, Rust.from_residual_eq, bind_tc_ok, WP.spec_ok]
      exact .inr ⟨_, rfl, fun root => by rw [hc, show pairedOf _ _ = none from ho]; simp⟩
    | some x =>
      obtain ⟨above, flat⟩ := x
      obtain ⟨P, p1, p2, p3⟩ := ho
      simp only [Rust.branch_some, bind_tc_ok, lift]
      step as ⟨w, ew⟩
      have eh : (UScalar.cast .U8 h).val = h.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)
      step with node_calls_spec hF hT (UScalar.cast .U8 h) (by omega) above.deref flat.deref w (by rw [ew, hD]) P
        (by simpa using p2.1) (by simpa using p2.2) as ⟨out, o1, o2⟩
      simp only [Rust.deref_val, eh] at o1 o2
      exact .inl ⟨_, rfl, o1, p3.trans l2, by rw [hc, p1, Option.bind_some, o2]⟩
  · rintro it it' ⟨s1, a, k⟩ e' ⟨l1, l2, hc⟩
    simp only at l1 l2 hc
    rw [show depth.val + 1 - max (1#usize).val e.val = 0 by rw [he]; simp, climbOf] at hc
    simp only [tree.Sent.climb_loop.body, e', bind_tc_ok, hc, Option.some.injEq, Prod.mk.injEq]
    have no : ∀ {root : Digest}, known a.val k.val = [(0, fn root)] → a.val.length = 1 ∧ a.val[0]!.val = 0 ∧ k.val[0]! = root :=
      fun {root} x => by
        have la : a.val.length = 1 := by rw [← known_length l1, x]; rfl
        have := known_get (F := F) (ix := a.val) (ds := k.val) (i := 0) (by rw [x]; simp) (by omega) (by omega)
        simp only [x, List.getElem_cons_zero, Prod.mk.injEq] at this
        rw [getElem!_pos a.val 0 (by omega), getElem!_pos k.val 0 (by omega)]
        exact ⟨la, this.1.symm, (dig_inj hF this.2).symm⟩
    split
    · rename_i c1
      have la : a.val.length = 1 := by scalar_tac
      step as ⟨x, ex⟩
      split
      · rename_i c2
        step as ⟨b, eb⟩
        split
        · rename_i c3
          step as ⟨d, ed⟩
          refine ⟨_, rfl, fun root => ⟨fun q => ⟨?_, by simp_all [wds]⟩, fun q => ?_⟩⟩
          · refine List.ext_getElem (by rw [known_length l1, la]; rfl) fun j j1 j2 => ?_
            obtain rfl : j = 0 := by simpa using j2
            rw [known_get j1 (by omega) (by omega), ← ex, ← ed, c2, Option.some.inj q]
            rfl
          · rw [← (no q.1).2.2, ed, getElem!_pos]
        · exact (WP.spec_ok _).2 ⟨_, rfl, fun root => iff_of_false (by simp) fun q => by simp_all [wds]⟩
      · rename_i c2
        refine (WP.spec_ok _).2 ⟨_, rfl, fun root => iff_of_false (by simp) fun q => c2 (UScalar.eq_of_val_eq ?_)⟩
        rw [ex, ← getElem!_pos a.val 0 (by omega)]
        exact (no q.1).2.1
    · rename_i c1
      exact (WP.spec_ok _).2 ⟨_, rfl, fun root => iff_of_false (by simp) fun q => c1 (by have := (no q.1).1; scalar_tac)⟩

/-- **The root above opened rows.** -/
theorem root_spec' (depth : Usize) (ix : Slice U32) (rows : Slice U64) (width : Usize) (sibs : Slice U64)
    (hd : depth.val ≤ 255) (hx : ix.val.length ≤ 2 ^ 16) (hw' : width.val < 2 ^ 16) :
    tree.root start t depth ix rows width sibs ⦃ r => ∀ root : Digest, r = some root ↔
      (spots ix.val).IsChain (· < ·) ∧ rows.val.length = ix.val.length * width.val ∧
        Opens g t.val depth.val width.val (spots ix.val) (wds rows.val) (wds sibs.val) (fn root) ⦄ := by
  have := Rust.usize_big
  have : ix.val.length * width.val ≤ 2 ^ 16 * (2 ^ 16 - 1) := Nat.mul_le_mul hx (by omega)
  unfold tree.root
  step with rising_spec ix as ⟨b, hb⟩
  split
  · rename_i c
    step as ⟨n, hn⟩
    have hn' : n.val = ix.val.length * width.val := by simpa using hn
    split
    · rename_i c'
      exact (WP.spec_ok _).2 fun root => iff_of_false (by simp) fun q => by have := q.2.1; scalar_tac
    · rename_i c'
      have hr : rows.val.length = ix.val.length * width.val := by scalar_tac
      step with leaf_calls_spec hF hT ix rows width hr.ge hw' as ⟨ds, l1, l2⟩
      step with climb_spec hF hT ⟨sibs⟩ depth ix ds hd l1 hx as ⟨o, s, ho⟩
      intro root
      rw [and_iff_right (hb.1 c), and_iff_right hr, Opens, ← l2]
      exact ho root
  · rename_i c
    exact (WP.spec_ok _).2 fun root => iff_of_false (by simp) fun q => c (hb.2 q.1)

omit hF hT F in
theorem root_spec {c : Ctx} {start : Start} {t : U8} (h : StartIs c start t) (depth : Usize) (ix : Slice U32)
    (rows : Slice U64) (width : Usize) (sibs : Slice U64) (hd : depth.val ≤ 255) (hx : ix.val.length ≤ 2 ^ 16)
    (hw' : width.val < 2 ^ 16) (hi : (spots ix.val).IsChain (· < ·)) (hr : rows.val.length = ix.val.length * width.val) :
    tree.root start t depth ix rows width sibs ⦃ r => ∀ root : Digest, r = some root ↔
      Opens (F := c.F) c.g t.val depth.val width.val (spots ix.val) (wds rows.val) (wds sibs.val) (fn root) ⦄ :=
  WP.spec_mono (root_spec' (F := c.F) c.hw h depth ix rows width sibs hd hx hw') fun _ hr' root => by
    rw [hr' root, and_iff_right hi, and_iff_right hr]

end Refine.FlatRegistered.Code
