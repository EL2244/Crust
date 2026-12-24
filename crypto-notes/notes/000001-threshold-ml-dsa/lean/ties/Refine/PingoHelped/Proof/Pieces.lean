import Refine.PingoHelped.Proof.Pieces.Count
/-! # All draws of a party -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (HoldsPair)
open Refine.Pingo.Sto (cell co z Z64 bang_set cell_set sget aget vget uget vmut umut z_add z_mul z_sub z_val)
open Refine.Mldsa (Took cshakeHead)
open ControlFlow
namespace Pc
open Refine.Pingo.Run (coeffs)

theorem runs_then {α β γ : Type} {x : Result α} {f : α → Result γ} {o : Option β} {Q : α → β → Prop} {R : γ → β → Prop} (h : Runs x o Q)
    (h' : ∀ a y, Q a y → f a ⦃ r => R r y ⦄) : Runs (x >>= f) o R := by
  simpa using h.map (g := id) fun a y _ q => h' a y q
theorem fold_unit (P : ℕ → Prop) [DecidablePred P] (l : List ℕ) : l.foldlM (fun (_ : Unit) m => if P m then some () else none) () = if ∀ m ∈ l, P m then some () else none := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases c : P a <;> simp [List.foldlM_cons, c, ih]
theorem coeffs_get (y : Pair) (c : ℕ) (hc : c < 2816) : (coeffs y)[c]? = some (co (c / 256) (c % 256) y) := by
  rw [show co (c / 256) (c % 256) y = _ from Refine.Pingo.Sto.co_fin y ⟨_, by omega⟩ ⟨_, by omega⟩, Pieces.coeff, coeffs]
  split
  · rename_i q
    have q : c / 256 < 5 := q
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; omega), List.getElem?_ofFn, dif_pos (by omega)]
    exact congrArg (fun i => some (y.1 i)) (Fin.ext (show c = 256 * (c / 256) + c % 256 by omega))
  · rename_i q
    have q : ¬ c / 256 < 5 := q
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn, List.getElem?_ofFn, dif_pos (by omega)]
    exact congrArg (fun i => some (y.2 i)) (Fin.ext (show c - 5 * 256 = 256 * (c / 256 - 5) + c % 256 by omega))
theorem zeros32 : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) (Array.repeat 256#usize 0#i32) 11#usize ⦃ v => v.val.length = 11 ⦄ :=
  spec_mono (Refine.Pingo.Sto.grid_spec (fun _ => rfl) _ _) fun _ q => q.1
theorem zeros64 : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) (Array.repeat 256#usize 0#i64) 11#usize ⦃ v =>
    v.val.length = 11 ∧ Sums v.val 0 ⦄ :=
  spec_mono (Refine.Pingo.Sto.grid_spec (fun _ => rfl) _ _) fun _ q => ⟨q.1, fun j hj i hi => by rw [q.2 j hj i hi]; simp [z]⟩
theorem mut32 (v : alloc.vec.Vec Row32) : ∃ s back, alloc.vec.Vec.deref_mut v = (s, back) ∧ s.val = v.val ∧ ∀ t : Slice Row32, (back t).val = t.val :=
  ⟨_, _, rfl, rfl, fun _ => rfl⟩

variable (k : Keyed) (sets : Slice U64)
def part (l : List (ℕ × ℕ)) (c : ℕ → ℕ) : Pair := (((l.map (·.1)).filter (·.testBit k.i)).map fun G => (c G : ℤ) • pc k G).sum
def carry (l : List (ℕ × ℕ)) : Pair := ((l.filter (·.2 = k.i)).map fun y => pc k y.1).sum
def shareOn (l : List (ℕ × ℕ)) (a : ℕ) : Pair := part k l fun G => k.x.line.lcm / size (G &&& (sets.val[a]!).val)
def weightOn (l : List (ℕ × ℕ)) (a : ℕ) : Pair := part k l fun G => wt k.x.line (size G) (size (G &&& (sets.val[a]!).val))
/-- The state after the pieces of the list l. -/
structure After (l : List (ℕ × ℕ)) (o : pieces.Drawn) : Prop where
  fit : Fit o.shares.val sets.length ∧ o.carried.val.val.length = 2816
  good : o.good = true ↔ ∀ y ∈ l, y.1.testBit k.i → (k.piece y.1).isSome
  sums : o.good = true → At o.shares.val sets.length (shareOn k sets l) (weightOn k sets l) ∧ Flat o.carried.val.val (carry k l)
theorem part_snoc (l y c) : part k (l ++ [y]) c = part k l c + if y.1.testBit k.i then (c y.1 : ℤ) • pc k y.1 else 0 := by
  unfold part; split <;> simp [*]
theorem carry_snoc (l y) : carry k (l ++ [y]) = carry k l + if y.2 = k.i then pc k y.1 else 0 := by
  unfold carry; split <;> simp [*]

theorem clone64 : (core.clone.CloneArray 256#usize core.clone.CloneI64).clone (Array.repeat 256#usize 0#i64) = ok (Array.repeat 256#usize 0#i64) := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 256#usize 0#i64) fun _ _ => rfl)
  exact e
theorem sums_spec (n : Usize) : pieces.sums n ⦃ r => ∃ v, r = .Ok v ∧ Fit v.val n.val ∧ At v.val n.val 0 0 ⦄ := by
  have zero : pingo.memory.zeros (core.clone.CloneArray 256#usize core.clone.CloneI64) 11#usize (Array.repeat 256#usize 0#i64) ⦃ r =>
      ∃ v, r = .Ok v ∧ v.val.length = 11 ∧ Sums v.val 0 ⦄ := by
    obtain ⟨u, eu, hu⟩ := spec_imp_exists zeros64
    obtain ⟨u', eu', hu'⟩ := spec_imp_exists (Refine.Pingo.Rp.zeros_spec (core.clone.CloneArray 256#usize core.clone.CloneI64) (Array.repeat 256#usize 0#i64) 11#usize clone64)
    obtain rfl : u' = u := by simpa using eu'.symm.trans eu
    exact spec_mono (Refine.Pingo.Mem.zeros_spec _ 11#usize _ clone64) fun _ ⟨v, e, hv⟩ => ⟨v, e, by rw [hv, ← hu']; exact hu⟩
  have one : pieces.sum ⦃ r => ∃ x y : alloc.vec.Vec _, r = .Ok ⟨(x, y)⟩ ∧ (x.val.length = 11 ∧ Sums x.val 0) ∧ y.val.length = 11 ∧ Sums y.val 0 ⦄ := by
    unfold pieces.sum
    simp only [Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, Refine.Pingo.Dr.eleven, bind_tc_ok, zeroize.Zeroizing.new]
    refine spec_bind zero ?_
    rintro _ ⟨x, rfl, hx⟩
    simp only [Refine.Pingo.branch_ok, bind_tc_ok]
    refine spec_bind zero ?_
    rintro _ ⟨y, rfl, hy⟩
    simp only [Refine.Pingo.branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨x, y, rfl, hx, hy⟩
  unfold pieces.sums pieces.sums_loop
  simp only [Refine.Pingo.Mem.space_eq, Refine.Pingo.branch_ok, bind_tc_ok]
  refine index_loop _ (fun n (v : alloc.vec.Vec Both) => Fit v.val n ∧ At v.val n 0 0) _ _ _ _ (by simp)
    ⟨⟨rfl, by simp⟩, fun _ q => by simp at q⟩ ?_ ?_
  · rintro a it it' v ha q ⟨⟨f1, f2⟩, f3⟩
    simp only [pieces.sums_loop.body, q, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind one ?_
    rintro _ ⟨x, y, rfl, ⟨x1, x2⟩, y1, y2⟩
    simp only [Refine.Pingo.branch_ok, bind_tc_ok]
    step as ⟨u, eu⟩
    have get (c : ℕ) (hc : c < a.val + 1) : u.val[c]! = if c < a.val then v.val[c]! else ⟨(x, y)⟩ := by
      rw [eu, getElem!_pos _ _ (by simp; omega)]
      split
      · rw [List.getElem_append_left (by omega), getElem!_pos]
      · rw [List.getElem_append_right (by omega)]; simp
    refine ⟨_, rfl, ⟨by simp [eu, f1], fun c hc => ?_⟩, fun c hc => ?_⟩ <;> rw [get c hc] <;> split
    exacts [f2 c ‹_›, ⟨x1, y1⟩, f3 c ‹_›, ⟨x2, y2⟩]
  · rintro it it' v q f
    simp only [pieces.sums_loop.body, q, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, _, rfl, f⟩

variable {k sets} (hw : Words64) {p : rows.Plan} (hp : IsPlan p k.x) (hv : k.x.Valid) (ho : k.x.line ∈ online) {w} (hl : IsLaws w k.x.line)
  {h} (hh : IsHeld h k) (i : Usize) (hi : i.val = k.i) (hn : k.i < k.x.row.N) (hs : ∀ A ∈ nats sets.val, k.x.CanBeActive A ∧ A.testBit k.i)
include hw hp hv ho hl hh hi hn hs
theorem add_pieces_runs (out : pieces.Drawn) (h0 : After k sets [] out) :
    Runs (pieces.Laws.add_pieces w p h i sets out) (if k.Ends then some () else none) fun o _ => o.1 = .Ok () ∧ After k sets k.x.pieces o.2 := by
  have sm := hv.small
  have N := sm.row.2.2.1
  obtain ⟨-, la, -, -, -, -, -, -, lp, -, -, -, -, lL, -⟩ := listed hw p k.x hp hv
  unfold pieces.Laws.add_pieces
  simp only [rows.Plan.impl.row, Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, Refine.Pingo.Dr.eleven, bind_tc_ok, zeroize.Zeroizing.new]
  refine Runs.step (spec_mono lp ?_)
  rintro _ ⟨v, rfl, ev⟩
  simp only [Refine.Pingo.branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with zeros32 as ⟨x0, l0⟩
  refine runs_then (Q := fun o _ => After k sets k.x.pieces o) ?_ fun o _ q => (spec_ok _).2 ⟨rfl, q⟩
  unfold pieces.Laws.add_pieces_loop0
  have lv : v.val.length = k.x.pieces.length := by rw [← ev, List.length_map]
  have e : (if k.Ends then some () else none) = (List.range' (0#usize).val (v.len.val - (0#usize).val)).foldlM (fun (_ : Unit) m =>
      if (k.x.pieces[m]!).1.testBit k.i → k.x.line.stock → Rich (k.pieceFlow (k.x.pieces[m]!).1) then some () else none) () := by
    rw [fold_unit]
    refine if_congr ⟨fun q m hm t s => q s _ ?_, fun q s G hG => ?_⟩ rfl rfl
    · have hm : m < k.x.pieces.length := by simp at hm; omega
      exact List.mem_filter.2 ⟨(carrier_holds k sm (Refine.Pingo.Sto.bang_mem hm)).1, t⟩
    · obtain ⟨a, t⟩ := List.mem_filter.1 hG
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem a
      have hm' : m < k.x.pieces.length := by rwa [Plan.pieces, List.length_mapIdx]
      have : (k.x.pieces[m]!).1 = k.x.holders[m] := by rw [getElem!_pos k.x.pieces _ hm']; simp [Plan.pieces]
      exact this ▸ q m (by simp; omega) (this ▸ t) s
  rw [e]
  refine Runs.index_loop _ _ (fun m (s : pieces.Drawn × zeroize.Zeroizing (alloc.vec.Vec Row32)) _ => After k sets (k.x.pieces.take m) s.1 ∧ s.2.val.val.length = 11)
    _ _ _ _ _ (by simp) ⟨h0, l0⟩ ?_ ?_
  · rintro m it it' ⟨o, X⟩ - - hm e ⟨a, lX⟩
    have hm : m.val < k.x.pieces.length := by simpa [lv] using hm
    dsimp only at a lX
    simp only [pieces.Laws.add_pieces_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine Runs.step ?_; step as ⟨y0, eG⟩
    obtain ⟨G, c⟩ := y0
    simp only [uncurry_apply_pair]
    have ey : k.x.pieces[m.val] = (G.val, c.val) := by simp [← ev, ← eG]
    have car := carrier_holds k sm (ey ▸ List.getElem_mem hm : (G.val, c.val) ∈ k.x.pieces)
    rw [getElem!_pos k.x.pieces _ hm, List.take_succ_eq_append_getElem hm, ey]
    refine Runs.step ?_; step with Refine.Pingo.Sto.bit_spec G i (by omega) as ⟨b, eb⟩
    rw [hi] at eb
    split
    · rename_i t
      have t := eb.1 t
      obtain ⟨s, bk, es, s1, s2⟩ := mut32 X.val
      simp only [es, uncurry_apply_pair, t, forall_const]
      refine runs_then (piece_runs hh hl G t s (s1 ▸ lX) la) ?_
      rintro ⟨g, x⟩ - ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have sz := (sm.holders.2.2 _ car.1).2.2.trans (sm.level.2.1.trans (sm.level.2.2.2.trans N))
      simp only [uncurry_apply_pair]
      step with shares_spec sets G hp.1 hw (drawable (.inl ho)) lL o.shares a.fit.1 ⟨bk x⟩ (s2 x ▸ g1) sz
        (fun A hA => ⟨size_pos (by omega) t (hs _ (List.mem_map_of_mem hA)).2, size_and ..⟩) as ⟨u, u1, u2⟩
      have good : (o.good && g) = true ↔ ∀ y ∈ k.x.pieces.take m.val ++ [(G.val, c.val)], y.1.testBit k.i → (k.piece y.1).isSome := by
        rw [Bool.and_eq_true, a.good, g2]; simp [or_imp, forall_and, t]
      have has (q : g = true) : Has32 (bk x).val (pc k G.val) := by
        obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (g2.1 q)
        rw [s2, pc, ey]; exact g3 y ey
      have sh (q : (o.good && g) = true) : At u.val sets.length (shareOn k sets (k.x.pieces.take m.val ++ [(G.val, c.val)]))
          (weightOn k sets (k.x.pieces.take m.val ++ [(G.val, c.val)])) := by
        rw [Bool.and_eq_true] at q
        have := u2 _ _ _ (a.sums q.1).1 (has q.2)
        intro n hn
        simpa only [shareOn, weightOn, part_snoc, t, if_true] using this n hn
      split
      · rename_i cp
        simp only [Refine.Pingo.Sto.size_eq, bind_tc_ok]
        step with carry_spec o.carried a.fit.2 ⟨bk x⟩ (s2 x ▸ g1) as ⟨y, y1, y2⟩
        refine ⟨_, rfl, ⟨⟨u1, y1⟩, good, fun q => ⟨sh q, ?_⟩⟩, s2 x ▸ g1⟩
        rw [Bool.and_eq_true] at q
        rw [carry_snoc, if_pos (by rw [← hi, cp])]
        exact y2 _ _ (a.sums q.1).2 (has q.2)
      · rename_i cp
        refine (spec_ok _).2 ⟨_, rfl, ⟨⟨u1, a.fit.2⟩, good, fun q => ⟨sh q, ?_⟩⟩, s2 x ▸ g1⟩
        rw [Bool.and_eq_true] at q
        rw [carry_snoc, if_neg fun q => cp (UScalar.eq_of_val_eq (q.trans hi.symm)), add_zero]
        exact (a.sums q.1).2
    · rename_i t
      have t : ¬ G.val.testBit k.i := fun q => t (eb.2 q)
      rw [if_pos fun q => (t q).elim]
      refine Runs.ok ⟨_, rfl, ⟨a.fit, by rw [a.good]; simp [or_imp, forall_and, t], fun q => ⟨fun n hn => ?_, ?_⟩⟩, lX⟩
      · simpa only [shareOn, weightOn, part_snoc, t, if_false, add_zero, Bool.false_eq_true] using (a.sums q).1 n hn
      · rw [carry_snoc, if_neg fun q : c.val = k.i => t (q ▸ car.2), add_zero]; exact (a.sums q).2
  · rintro it it' ⟨o, X⟩ - e ⟨a, -⟩
    simp only [pieces.Laws.add_pieces_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lv])] at a⟩

omit hw in
theorem add_noises_spec (s : Usize) (h3 : s.val < k.x.line.estimates.length) (out : pieces.Drawn) (h0 : Fit out.shares.val sets.length) :
    pieces.Laws.add_noises w p h i s sets out ⦃ r => ∃ o, r = (.Ok (), o) ∧ let e := k.x.line.estimates[s.val]
      o.carried = out.carried ∧ Fit o.shares.val sets.length ∧ (o.good = true ↔ out.good = true ∧ ∀ G ∈ k.groups e.1, (k.noise e.2.1 G).isSome) ∧
      (o.good = true → ∀ S R, At out.shares.val sets.length S R →
        At o.shares.val sets.length S fun a => R a + noises k (sets.val[a]!).val e (lex (range k.x.row.N) e.1)) ⦄ := by
  have N := hv.small.row.2.2.1
  have d := drawable (.inl ho)
  have s3 : s.val < 3 := h3.trans_le d.2.1
  obtain ⟨d1, d2, d3, -⟩ := d.2.2 _ (List.getElem_mem h3)
  have en : p.row.base.n.val = k.x.row.N := hp.1.1.2.1
  unfold pieces.Laws.add_noises
  simp only [rows.Plan.impl.row, Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, Refine.Pingo.Dr.eleven, bind_tc_ok, zeroize.Zeroizing.new]
  step with slot_spec hp.1 s s3 as ⟨x, x1, _, _⟩
  rw [List.getD_eq_getElem _ _ h3] at x1
  refine spec_bind (Refine.Pingo.try_subsets_spec p.row.base.n x.size (by omega) (by omega) (by rw [x1, en]; exact d3)) ?_
  rintro _ ⟨v, rfl, ev⟩
  rw [x1, en] at ev
  simp only [Refine.Pingo.branch_ok, bind_tc_ok]
  step with zeros32 as ⟨x0, l0⟩
  refine spec_bind ?_ fun o q => (spec_ok _).2 ⟨o, rfl, q⟩
  unfold pieces.Laws.add_noises_loop
  generalize ee : k.x.line.estimates[s.val] = e at *
  generalize eL : lex (range k.x.row.N) e.1 = L at ev ⊢
  have lv : v.val.length = L.length := by rw [← ev]; simp [nats]
  refine index_loop _ (fun m (y : pieces.Drawn × zeroize.Zeroizing (alloc.vec.Vec Row32)) => y.2.val.val.length = 11 ∧ y.1.carried = out.carried ∧
    Fit y.1.shares.val sets.length ∧ (y.1.good = true ↔ out.good = true ∧ ∀ G ∈ L.take m, G.testBit k.i → (k.noise e.2.1 G).isSome) ∧
    (y.1.good = true → ∀ S R, At out.shares.val sets.length S R →
      At y.1.shares.val sets.length S fun a => R a + noises k (sets.val[a]!).val e (L.take m))) _ _ _ _ (by simp)
    ⟨l0, rfl, h0, by simp, fun _ S R q => by simpa [noises] using q⟩ ?_ ?_
  · rintro m it it' ⟨o, X⟩ hm q ⟨lX, a1, a2, a3, a4⟩
    have hm : m.val < L.length := by simpa [lv] using hm
    dsimp only at lX a1 a2 a3 a4
    simp only [pieces.Laws.add_noises_loop.body, q, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨G, eG⟩
    have eG : L[m.val] = G.val := by simp [← ev, nats, eG]
    rw [List.take_succ_eq_append_getElem hm, eG]
    step with Refine.Pingo.Sto.bit_spec G i (by omega) as ⟨b, eb⟩
    rw [hi] at eb
    split
    · rename_i t
      have t := eb.1 t
      obtain ⟨y, bk, es, s1, s2⟩ := mut32 X.val
      simp only [es, uncurry_apply_pair]
      refine spec_bind (noise_spec hh hl G t y (s1 ▸ lX) s h3) ?_
      rintro ⟨g, x⟩ ⟨g1, g2, g3⟩
      rw [ee] at g2 g3
      have sz : size G.val = e.1 := size_lex (N := k.x.row.N) (by omega) (by rw [eL, ← eG]; exact List.getElem_mem hm)
      simp only [uncurry_apply_pair]
      refine spec_bind (add_noise_spec sets G (bk x).deref (by simpa [s2] using g1) hp.1 s s3 { o with good := o.good && g } a2 fun A hA =>
        ⟨size_pos (by omega) t (hs _ (List.mem_map_of_mem hA)).2, (size_and ..).trans (by omega)⟩) fun u ⟨u1, u2, u3, u4⟩ => (spec_ok _).2 ?_
      dsimp only at u1 u2 u4
      rw [List.getD_eq_getElem _ _ h3, ee] at u4
      refine ⟨_, rfl, s2 x ▸ g1, u1.trans a1, u3, by rw [u2, Bool.and_eq_true, a3, g2]; simp [or_imp, forall_and, t, and_assoc], fun c S R f => ?_⟩
      rw [u2, Bool.and_eq_true] at c
      obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (g2.1 c.2)
      have := u4 _ _ y (a4 c.1 S R f) (by simpa [s2] using g3 y ey)
      intro n hn
      simpa [noises, t, ey, add_assoc] using this n hn
    · rename_i t
      have t : ¬ G.val.testBit k.i := fun q => t (eb.2 q)
      exact (spec_ok _).2 ⟨_, rfl, lX, a1, a2, by rw [a3]; simp [or_imp, forall_and, t], fun c S R f => by simpa [noises, t] using a4 c S R f⟩
  · rintro it it' ⟨o, X⟩ q ⟨-, a1, a2, a3, a4⟩
    simp only [pieces.Laws.add_noises_loop.body, q, bind_tc_ok, uncurry_apply_pair]
    rw [List.take_of_length_le (by simp [lv])] at a3 a4
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, by rw [a3, Keyed.groups, eL]; simp, a4⟩
end Pc
open Pc

/-- All draws of a party. -/
theorem draw_runs (hw : Words64) {p : rows.Plan} {k : Keyed} (hp : IsPlan p k.x) (hv : k.x.Valid) (ho : k.x.line ∈ online) {w}
    (e : pieces.Laws.new p.row = ok w) {h} (hh : IsHeld h k) (i : Usize) (hi : i.val = k.i) (hn : k.i < k.x.row.N) (sets : Slice U64)
    (hs : ∀ A ∈ nats sets.val, k.x.CanBeActive A ∧ A.testBit k.i) :
    Runs (pieces.Laws.draw w p h i sets) (if k.Ends then some () else none) fun q _ => ∃ r, q = .Ok r ∧ (r.good = true ↔ k.Good) ∧
      r.shares.length = sets.length ∧ (k.Good → (∀ (a : ℕ) z A, r.shares.val[a]? = some z → (nats sets.val)[a]? = some A →
        IsLong z.val.1.val (Pieces.coeff (k.share A)) ∧ IsLong z.val.2.val (k.rest A) ∧ ∀ j t, |Pieces.coeff (k.share A) j t| < 2 ^ 49) ∧
        ints r.carried.val.val = Refine.Pingo.Run.coeffs k.carried ∧ ∀ c ∈ r.carried.val.val, |c.val| < 2 ^ 49) := by
  have d := drawable (.inl ho)
  have sm := hv.small
  have hl : IsLaws w k.x.line := by simpa [e] using laws_spec hp.1 d
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, lL, -⟩ := listed hw p k.x hp hv
  unfold pieces.Laws.draw
  refine Runs.step (spec_mono (sums_spec sets.len) ?_)
  rintro _ ⟨v, rfl, v1, v2⟩
  simp only [Refine.Pingo.Sto.size_eq, bind_tc_ok, zeroize.Zeroizing.new, Refine.Pingo.branch_ok]
  refine Runs.step ?_; step with Refine.Pingo.Rp.zeros_spec core.clone.CloneI64 0#i64 2816#usize rfl as ⟨c0, ec⟩
  refine runs_then (add_pieces_runs hw hp hv ho hl hh i hi hn hs ⟨v, ⟨c0⟩, true⟩ ⟨⟨v1, by rw [ec, List.length_replicate]⟩, by simp, fun _ => ⟨v2, fun c hc => ?_⟩⟩) ?_
  · rw [ec, getElem!_pos (List.replicate 2816 0#i64) c (by rwa [List.length_replicate]), List.getElem_replicate]; simp [z, carry]
  rintro ⟨_, o⟩ - ⟨rfl, a⟩
  dsimp only at a
  simp only [uncurry_apply_pair, Refine.Pingo.branch_ok, bind_tc_ok]
  have ln := hl.2.length_eq
  have second : pieces.Laws.all_noises w p h i sets o ⦃ r => ∃ u, r = (.Ok (), u) ∧
      u.carried = o.carried ∧ Fit u.shares.val sets.length ∧ (u.good = true ↔ k.Good) ∧ (u.good = true → At u.shares.val sets.length
        (fun a => k.share (sets.val[a]!).val) fun a => k.known (sets.val[a]!).val) ⦄ := by
    unfold pieces.Laws.all_noises pieces.Laws.all_noises_loop
    refine index_loop _ (fun n (u : pieces.Drawn) => u.carried = o.carried ∧ Fit u.shares.val sets.length ∧
      (u.good = true ↔ o.good = true ∧ ∀ e ∈ k.x.line.estimates.take n, ∀ G ∈ k.groups e.1, (k.noise e.2.1 G).isSome) ∧
      (u.good = true → At u.shares.val sets.length (shareOn k sets k.x.pieces) fun a => weightOn k sets k.x.pieces a +
        ((k.x.line.estimates.take n).map fun e => noises k (sets.val[a]!).val e (lex (range k.x.row.N) e.1)).sum)) _ _ _ _ (by simp)
      ⟨rfl, a.fit.1, by simp, fun q => by simpa using (a.sums q).1⟩ ?_ ?_
    · rintro s it it' u hm q ⟨a1, a2, a3, a4⟩
      have hm : s.val < k.x.line.estimates.length := by simpa [ln] using hm
      simp only [pieces.Laws.all_noises_loop.body, q, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind (add_noises_spec hp hv ho hl hh i hi hn hs s hm u a2) ?_
      rintro _ ⟨y, rfl, y1, y2, y3, y4⟩
      simp only [uncurry_apply_pair, Refine.Pingo.branch_ok, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, y1.trans a1, y2, ?_, fun g => ?_⟩
      · rw [y3, a3, List.take_succ_eq_append_getElem hm]; simp only [List.mem_append, List.mem_singleton, or_imp, forall_and, forall_eq, and_assoc]
      · simpa only [List.take_succ_eq_append_getElem hm, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc]
          using y4 g _ _ (a4 (y3.1 g).1)
    · rintro it it' u q ⟨a1, a2, a3, a4⟩
      simp only [pieces.Laws.all_noises_loop.body, q, bind_tc_ok, uncurry_apply_pair]
      rw [List.take_of_length_le (by simp [ln])] at a3 a4
      have fst : k.x.pieces.map (·.1) = k.x.holders := List.ext_getElem (by simp [Plan.pieces]) fun _ _ _ => by simp [Plan.pieces]
      refine (spec_ok _).2 ⟨_, rfl, _, rfl, a1, a2, ?_, fun g n hm => ?_⟩
      · rw [a3, a.good, Keyed.Good, Keyed.mine, ← fst]; simp
      · have m := hs (sets.val[n]!).val (List.mem_map_of_mem (Refine.Pingo.Sto.bang_mem hm))
        have := a4 g n hm
        dsimp only at this ⊢
        rw [known_eq k sm hn d.2.1 m.1.1 m.2]
        simpa only [shareOn, weightOn, part, fst, Keyed.share, Keyed.mine, pc] using this
  refine spec_bind second ?_
  rintro _ ⟨u, rfl, u1, u2, u3, u4⟩
  simp only [uncurry_apply_pair, Refine.Pingo.branch_ok, bind_tc_ok]
  unfold pieces.Laws.draw_loop
  refine spec_bind (sets_loop (·.shares.val) _ id (fun y : pieces.Drawn => y.carried = u.carried ∧ y.good = u.good)
    (fun _ b b' => b'.val.1 = b.val.1 ∧ ∀ S R, Sums b.val.1.val S → Sums b.val.2.val R → ∀ j < 11, ∀ t < 256,
      |(k.x.line.lcm : ℤ) * co j t R + 2 ^ 19| < 2 ^ 63 → z (cell b'.val.2.val j t) = ((co j t S - (k.x.line.lcm * co j t R + 2 ^ 19) / 2 ^ 20 : ℤ) : Z64))
    sets.len u u2 ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro n it it' y hn q f g
    have fl : y.shares.val.length = sets.len.val := f.1
    obtain ⟨f1, f2⟩ := f.2 n.val hn
    simp only [pieces.Laws.draw_loop.body, q, bind_tc_ok, uncurry_apply_pair, rows.Plan.impl.row, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with lL as ⟨L, eL⟩
    step with umut y.shares n (by omega) as ⟨b, back, eb, eb'⟩
    obtain ⟨⟨x, x1⟩⟩ := b
    obtain ⟨t, bk, et, t1, t2⟩ := mut_vec x1
    rw [← eb] at f1 f2
    simp only [pieces.finish, et, lift, bind_tc_ok, uncurry_apply_pair, bind_assoc]
    step with less_spec L x.deref (by simpa using f1) t (t1 ▸ f2) as ⟨r, r1, r2⟩
    refine ⟨_, ⟨(x, bk r)⟩, rfl, g.1, g.2, eb' _, f1, t2 r ▸ r1, by rw [← eb], fun S R hS hR => ?_⟩
    rw [← eb] at hS hR
    rw [t2, ← eL]; exact r2 S R (by simpa using hS) (t1 ▸ hR)
  · intro it it' y q
    simp only [pieces.Laws.draw_loop.body, q, bind_tc_ok, uncurry_apply_pair, id]
  rintro y ⟨y', ey, ⟨y1, y2⟩, f, t⟩
  obtain rfl : y = y' := ey
  refine (spec_ok _).2 ⟨_, rfl, by rw [y2, u3], f.1, fun g => ⟨fun n b A hb hA => ?_, ?_⟩⟩
  · have hn : n < sets.val.length := by simpa [nats] using (List.getElem?_eq_some_iff.1 hA).1
    have eA : (sets.val[n]!).val = A := by rw [getElem!_pos sets.val _ hn]; simpa [nats, hn] using hA
    have eb : y.shares.val[n]! = b := by rw [List.getElem!_eq_getElem?_getD, show y.shares.val[n]? = some b from hb]; rfl
    obtain ⟨s1, s2⟩ := u4 (u3.2 g) n hn
    obtain ⟨t1, t2⟩ := t n hn
    obtain ⟨f1, f2⟩ := f.2 n hn
    dsimp only at s1 s2 t1 t2 f1 f2
    rw [eA] at s1 s2
    rw [eb] at t1 t2 f1 f2
    have b1 (j : Fin 11) (c : Fin 256) := share_le k sm ho A j c
    have b2 (j : Fin 11) (c : Fin 256) := known_le k ho A j c
    simp only [Refine.Pingo.Sto.co_fin] at b1 b2
    refine ⟨⟨f1, fun j => Refine.Pingo.Rp.ints_of (by simp) fun c => z_val ?_ ((b1 j c).trans_lt (by norm_num))⟩,
      ⟨f2, fun j => Refine.Pingo.Rp.ints_of (by simp) fun c => z_val ?_ ?_⟩, fun j c => (b1 j c).trans_lt (by norm_num)⟩
    · rw [← Refine.Pingo.Sto.co_fin, t1]; exact s1 j j.2 c c.2
    · have := abs_lt.1 (b2 j c)
      have := t2 _ _ s1 s2 j j.2 c c.2 (by rw [Refine.Pingo.Sto.co_fin, abs_lt]; omega)
      simp only [Refine.Pingo.Sto.co_fin] at this
      exact this
    · have := abs_lt.1 (b2 j c)
      have := abs_le.1 (b1 j c)
      rw [Keyed.rest, abs_lt]; omega
  · have og : o.good = true := a.good.2 fun y hy q => g.1 _ (List.mem_filter.2 ⟨(carrier_holds k sm hy).1, q⟩)
    have fl := (a.sums og).2
    have lc := a.fit.2
    rw [y1, u1]
    have val (c : ℕ) (hc : c < 2816) : (o.carried.val.val[c]'(by omega)).val = co (c / 256) (c % 256) k.carried := by
      rw [← getElem!_pos _ c (by omega)]; exact z_val (fl c hc) ((carried_le k sm ho ..).trans_lt (by norm_num))
    refine ⟨List.ext_getElem? fun c => ?_, fun x hx => ?_⟩
    · by_cases hc : c < 2816
      · rw [coeffs_get _ _ hc, ← val c hc, ints, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [List.getElem?_eq_none (by simp [ints]; omega), List.getElem?_eq_none (by simp only [Refine.Pingo.Run.coeffs, List.length_append, List.length_ofFn]; omega)]
    · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
      rw [val c (by omega)]; exact (carried_le k sm ho ..).trans_lt (by norm_num)

end Refine.PingoHelped
