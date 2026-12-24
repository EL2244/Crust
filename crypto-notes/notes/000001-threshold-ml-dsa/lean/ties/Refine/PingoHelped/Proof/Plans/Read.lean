import Refine.PingoHelped.Proof.Plans.ReadText
/-! # Plan::read -/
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
open Refine.Pingo
open ControlFlow

theorem IsLine.mark {r l l'} (h : IsLine r l) (h' : IsLine r l') : l.mark = l'.mark := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, k, s, -, c, -⟩ := h
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, k', s', -, c', -⟩ := h'
  simp only [Line.mark, Line.numbers, List.cons_append, List.take_succ_cons, List.take_zero, ← k, ← k', ← s, ← s', ← c, ← c', List.cons.injEq, true_and, and_true]
  omega
theorem IsPlan.same {p x y} (h : IsPlan p x) (h' : IsPlan p y) (hx : x.line ∈ allLines) (hy : y.line ∈ allLines) : x = y := by
  obtain ⟨l, a, c, v, n, f⟩ := x; obtain ⟨l', a', c', v', n', f'⟩ := y
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  rw [Plan.mk.injEq]
  exact ⟨mark_inj _ hx _ hy (h1.mark g1), h2.symm.trans g2, h3.symm.trans g3, h4.symm.trans g4, h5.symm.trans g5, h6.symm.trans g6⟩
theorem Built.at {V p y x} (h : Built V p y) (hp : IsPlan p x) (hx : x.line ∈ allLines) (hV : ∀ z, V z → z.Valid) :
    y = if V x then .Ok p else .Err .Refused :=
  h.trans (if_congr ⟨fun ⟨z, a, b⟩ => hp.same a hx (hV z b).line ▸ b, fun b => ⟨x, hp, b⟩⟩ rfl rfl)

theorem words_spec (hw : Words64) (s : Slice U8) (n : Usize) (hn : n.val ≤ 25) (h : s.val.length = 8 * n.val) :
    rows.words s n ⦃ v => nats v.val = listsOf n.val (bytes s.val) ⦄ := by
  have := hw.max
  unfold rows.words rows.words_loop0
  refine index_loop _ (fun m (v : alloc.vec.Vec U64) => nats v.val = listsOf m (bytes s.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro m it it' v hm e q
    have hm : m.val < n.val := hm
    have lv : v.val.length = m.val := by simpa [nats, listsOf] using congrArg List.length q
    simp only [rows.words_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have inner : rows.words_loop0_loop0 ⟨0#usize, 8#usize⟩ s m 0#u64 ⦃ x => x.val = number (((bytes s.val).drop (8 * m.val)).take 8) ⦄ := by
      unfold rows.words_loop0_loop0
      refine index_loop _ (fun b (x : U64) => x.val = number (((bytes s.val).drop (8 * m.val)).take b)) _ _ _ _ (by simp) (by simp [number]) ?_ ?_
      · rintro b it it' x hb e hs
        have hb : b.val < 8 := hb
        simp only [rows.words_loop0_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair]
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨y, hy⟩
        step as ⟨i5, e5⟩
        step as ⟨z, hz, _⟩
        refine ⟨_, rfl, ?_⟩
        have y8 : y.val < 256 := by scalar_tac
        have c : (UScalar.cast .U64 y).val = y.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
        have lt := number_lt (((bytes s.val).drop (8 * m.val)).take b.val)
        have ln : (((bytes s.val).drop (8 * m.val)).take b.val).length = b.val := by simp; omega
        have p : 2 ^ (8 * b.val) = 256 ^ b.val := by rw [pow_mul]; rfl
        have q : 256 ^ b.val * y.val < 2 ^ 64 := by
          have : 256 ^ b.val ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith
        rw [ln] at lt
        rw [UScalar.val_or, hs, hz, e5, c, Nat.shiftLeft_eq, p, mul_comm y.val, Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using q), Nat.or_comm, ← p,
          ← Nat.two_pow_add_eq_or_of_lt (by rwa [p]), List.take_succ_eq_append_getElem (by simp; omega), number, number, List.map_append, Nat.ofDigits_append]
        simp [p, hy, e2, e1, bytes, byte_val, add_comm, show b.val ≤ s.val.length - 8 * m.val by omega]
      · rintro it it' x e h
        simp only [rows.words_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    step with inner as ⟨x, hx⟩
    step as ⟨w, hw'⟩
    exact ⟨_, rfl, by rw [hw', nats_append, q, listsOf, listsOf, List.range_succ, List.map_append]; simp [nats, hx]⟩
  · rintro it it' v e q
    simp only [rows.words_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q⟩

/-- The row that a search has found among the plans L for the head h. -/
def Found (h : Bytes) (L : List Plan) : Option rows.Row → Prop
  | none => ∀ y ∈ L, y.fixed ≠ h
  | some r => ∃ y ∈ L, y.fixed = h ∧ IsLine r y.line
theorem Found.snoc {h L o} (f : Found h L o) (y : Plan) {r} (hr : IsLine r y.line) : Found h (L ++ [y]) (if y.fixed = h then some r else o) := by
  split
  · exact ⟨y, by simp, ‹_›, hr⟩
  · cases o with
    | none => exact fun z m => (List.mem_append.1 m).elim (f z) fun e => List.mem_singleton.1 e ▸ ‹_›
    | some r' => obtain ⟨z, m, g⟩ := f; exact ⟨z, by simp [m], g⟩
theorem vec_ext {T : Type} {u v : alloc.vec.Vec T} (h : u.val = v.val) : u = v := by
  obtain ⟨u⟩ := u; obtain ⟨v⟩ := v; exact congrArg _ ((Slice.eq_iff ..).2 h)
theorem bare_eq (r a) : rows.Plan.bare r a (Std.Array.empty U64).to_slice = ok ⟨r, a, false, .new _, 0#usize, 0#u8⟩ := by
  obtain ⟨v, e, h⟩ := spec_imp_exists (show alloc.slice.Slice.to_vec core.clone.CloneU64 (Std.Array.empty U64).to_slice ⦃ v => v.val = [] ⦄ by
    step as ⟨v, hv⟩; exact (congrArg (·.val) hv).symm)
  rw [rows.Plan.bare, e, bind_tc_ok, show v = .new _ from vec_ext h]
theorem slice_full (s : Slice U8) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) s () = ok s := rfl

variable (hw : Words64) (hb : ∀ p x, IsPlan p x → x.line.Fine → x.lists.length ≤ 25 → rows.Plan.bytes p ⦃ v => bytes v.val = x.head ⦄)
include hb
theorem head_test {γ} (p x) (hp : IsPlan p x) (f : x.line ∈ allLines) (e : x.lists = []) (head : Slice U8) (k : Bool → Result γ) (Q : γ → Prop)
    (h : k (decide (x.fixed = bytes head.val)) ⦃ Q ⦄) : (do
      let v ← rows.Plan.bytes p
      let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 v.deref head
      k b) ⦃ Q ⦄ := by
  refine spec_bind (hb p x hp (fine_all _ f) (by simp [e])) fun v hv => ?_
  rw [slice_eq, bind_tc_ok, show decide (v.deref.val = head.val) = decide (x.fixed = bytes head.val) by
    rw [decide_eq_decide, ← bytes_inj, deref_val, hv, Plan.head, e]; simp]
  exact h
theorem first_loop (head : Slice U8) (a : Usize) (f : U8) (c : Bool) (all : alloc.vec.Vec rows.Row) (L : List Line) (hL : ∀ l ∈ L, l ∈ allLines)
    (h : List.Forall₂ IsLine all.val L) : rows.Plan.read_loop0 ⟨0#usize, all.len⟩ head a f c all none ⦃
      Found (bytes head.val) (L.map (⟨·, if f.val = 0 then a.val else 0, c, [], 0, f.val⟩)) ⦄ := by
  unfold rows.Plan.read_loop0
  have len := h.length_eq
  refine index_loop _ (fun n o => Found (bytes head.val) ((L.take n).map (⟨·, if f.val = 0 then a.val else 0, c, [], 0, f.val⟩)) o) _ _ _ _ (by simp)
    (by simp [Found]) ?_ ?_
  · rintro i it it' o hi e q
    have hi : i.val < all.val.length := by simpa using hi
    simp only [rows.Plan.read_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, bare_eq, Kg.vec_full, slice_full]
    step as ⟨r, hr⟩
    have hl : IsLine r L[i.val] := hr ▸ List.Forall₂.get h hi (len ▸ hi)
    refine spec_bind (Pₘ := fun u : Usize => u.val = if f.val = 0 then a.val else 0) (by
      split <;> rename_i g <;> simp [show (f.val = 0) = _ from propext ⟨fun e => (by scalar_tac : f = 0#u8), fun e => by simp [e]⟩, g]) fun u hu => ?_
    refine head_test hb _ ⟨L[i.val], if f.val = 0 then a.val else 0, c, [], 0, f.val⟩ ⟨hl, hu, rfl, rfl, rfl, rfl⟩ (hL _ (List.getElem_mem _)) rfl head _ _ ?_
    have := q.snoc ⟨L[i.val], if f.val = 0 then a.val else 0, c, [], 0, f.val⟩ hl
    rw [List.take_succ_eq_append_getElem (len ▸ hi), List.map_append, List.map_singleton]
    generalize (⟨L[i.val], if f.val = 0 then a.val else 0, c, [], 0, f.val⟩ : Plan) = y at this ⊢
    simp only [decide_eq_true_eq]
    split <;> rename_i g
    · step as ⟨r', hr'⟩
      rw [if_pos g, hr, ← hr'] at this; exact ⟨_, rfl, this⟩
    · rw [if_neg g] at this; exact (spec_ok _).2 ⟨_, rfl, this⟩
  · rintro it it' o e q
    simp only [rows.Plan.read_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [len])] at q⟩
theorem second_loop (head : Slice U8) (a b : Usize) (all) (e0 : rows.DEALT_ROWS = ok all) (h : List.Forall₂ IsLine all.val dealtLines) (L o)
    (ho : Found (bytes head.val) L o) : rows.Plan.read_loop1 ⟨0#usize, all.to_slice.len⟩ head a o b ⦃
      Found (bytes head.val) (L ++ dealtLines.map (⟨·, a.val, false, [], b.val, 0⟩)) ⦄ := by
  unfold rows.Plan.read_loop1
  have len := h.length_eq
  refine index_loop _ (fun n o => Found (bytes head.val) (L ++ (dealtLines.take n).map (⟨·, a.val, false, [], b.val, 0⟩)) o) _ _ _ _ (by simp)
    (by simpa using ho) ?_ ?_
  · rintro i it it' o hi e q
    have hi : i.val < all.val.length := by simpa using hi
    simp only [rows.Plan.read_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, bare_eq, Kg.vec_full, slice_full, e0]
    step as ⟨r, hr⟩
    have hl : IsLine r dealtLines[i.val] := hr ▸ List.Forall₂.get h hi (len ▸ hi)
    refine head_test hb _ ⟨dealtLines[i.val], a.val, false, [], b.val, 0⟩ ⟨hl, rfl, rfl, rfl, rfl, rfl⟩
      (mem_all.2 (.inr (.inr (List.getElem_mem _)))) rfl head _ _ ?_
    have := q.snoc ⟨dealtLines[i.val], a.val, false, [], b.val, 0⟩ hl
    rw [List.take_succ_eq_append_getElem (len ▸ hi), List.map_append, ← List.append_assoc]
    simp only [decide_eq_true_eq]
    split <;> rename_i g
    · step as ⟨r', hr'⟩
      rw [if_pos g, hr, ← hr'] at this; exact ⟨_, rfl, this⟩
    · rw [if_neg g] at this; exact (spec_ok _).2 ⟨_, rfl, this⟩
  · rintro it it' o e q
    simp only [rows.Plan.read_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← len])] at q⟩
include hw
theorem reads_of (ht : Tables) (hB : Builds) (r s) (h : Left r s) : rows.Plan.read r ⦃ y r' => r'.b = r.b ∧ match (planned s).run with
    | some (.ok x) => ∃ p, y = .Ok p ∧ IsPlan p x.1 ∧ Left r' x.2
    | some (.error e) => y = .Err e
    | none => False ⦄ := by
  have := hw.max
  obtain ⟨d1, d2, d3⟩ := dealt_iff
  rw [planned_run]
  unfold rows.Plan.read
  have fx : rows.FIXED ⦃ n => n.val = 354 ⦄ := by unfold rows.FIXED; step*
  step with fx as ⟨n, hn⟩
  have tk := take_reads h n
  rw [Reading, run_take, hn] at tk
  refine spec_bind tk ?_
  rintro ⟨head | e, r2⟩ ⟨b2, q⟩ <;> split_ifs at q ⊢ with l354 <;> first | exact q.elim | skip
  swap
  · cases (show e = _ from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨b2, rfl⟩
  obtain ⟨⟨eh, lh⟩, l2⟩ := q
  dsimp only at eh lh l2 b2
  rw [← eh] at lh ⊢
  rw [bytes_length] at lh
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  have one (i : ℕ) (hi : i < 354) : number (((bytes head.val).drop i).take 1) = (head.val[i]).val := by
    rw [List.drop_eq_getElem_cons (by simpa [lh] using hi)]; simp [number, bytes, byte_val]
  have two (i : ℕ) (hi : i + 1 < 354) (x y : U8) (hx : x = head.val[i]) (hy : y = head.val[i + 1]) (z : Usize)
      (hz : z.val = (UScalar.cast .Usize y).val <<< 8 % Usize.size) : (UScalar.cast .Usize x ||| z).val = number (((bytes head.val).drop i).take 2) := by
    have ha := x.hBounds; have hb := y.hBounds
    simp only [UScalarTy.numBits] at ha hb
    have c (u : U8) : (UScalar.cast .Usize u).val = u.val := by simp
    have w : System.Platform.numBits = 64 := hw
    rw [List.drop_eq_getElem_cons (by simp [lh]; omega), List.drop_eq_getElem_cons (by simp [lh]; omega), UScalar.val_or, hz, c, c, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w]; omega), Nat.or_comm, mul_comm y.val, ← Nat.two_pow_add_eq_or_of_lt ha]
    simp [number, bytes, byte_val, Nat.ofDigits, hx, hy]; omega
  step as ⟨x4, e4⟩
  step as ⟨x5, e5⟩
  step as ⟨z5, ez, _⟩
  · rw [show System.Platform.numBits = 64 from hw]; decide
  have ea := two 4 (by omega) x4 x5 e4 e5 z5 ez
  generalize UScalar.cast .Usize x4 ||| z5 = a at ea ⊢
  step as ⟨x0, e0⟩
  refine spec_bind (Pₘ := fun f : U8 => f.val = if number (((bytes head.val).drop 0).take 1) = 5 then number (((bytes head.val).drop 1).take 1) else 0) ?_
    fun f ef => ?_
  · rw [one 0 (by omega), one 1 (by omega), ← e0]
    split <;> rename_i g
    · step as ⟨u, eu⟩; rw [if_pos (by simp [g, rows.AHEAD]), eu]
    · rw [if_neg fun c => g (by unfold rows.AHEAD; scalar_tac)]; simp
  have f0 : f = 0#u8 ↔ f.val = 0 := ⟨fun e => by simp [e], fun e => by scalar_tac⟩
  refine spec_bind (Pₘ := fun c : Bool => c = if f.val = 0 then decide (128 ≤ number (((bytes head.val).drop 1).take 1)) else false) ?_ fun c ec => ?_
  · split <;> rename_i g
    · step as ⟨u, eu⟩
      rw [if_pos (f0.1 g), one 1 (by omega), ← eu]
      have : ∀ v : BitVec 8, ((⟨v⟩ : U8) &&& 128#u8 != 0#u8) = decide (128 ≤ v.toNat) := by decide +kernel
      unfold rows.CLOSED; exact this u.bv
    · rw [if_neg (mt f0.2 g)]; simp
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec rows.Row => List.Forall₂ IsLine v.val (if f.val = 0 then online else aheadLines)) ?_ fun all hall => ?_
  · split <;> rename_i g
    · step with ht.1 as ⟨u, eu⟩
      rw [if_pos (f0.1 g)]
      refine spec_mono (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun v hv => ?_
      rwa [show v.val = u.val from (congrArg (·.val) hv).symm.trans (by simp)]
    · rw [if_neg (mt f0.2 g)]; exact ht.2.1
  refine spec_bind (first_loop hb head a f c all _ (fun l m => mem_all.2 (by split at m; exacts [.inl m, .inr (.inl m)])) hall) fun o ho => ?_
  step as ⟨x6, e6⟩
  step as ⟨x7, e7⟩
  obtain ⟨D, eD, hD⟩ := spec_imp_exists ht.2.2.1
  rw [eD, bind_tc_ok]
  step as ⟨z7, ez7, _⟩
  · rw [show System.Platform.numBits = 64 from hw]; decide
  have eb := two 6 (by omega) x6 x7 e6 e7 z7 ez7
  generalize UScalar.cast .Usize x6 ||| z7 = b at eb ⊢
  refine spec_bind (second_loop hb head a b D eD hD _ o ho) fun o' ho' => ?_
  have ch : choicesOf (bytes head.val) = (if f.val = 0 then online else aheadLines).map (⟨·, if f.val = 0 then a.val else 0, c, [], 0, f.val⟩) ++
      dealtLines.map (⟨·, a.val, false, [], b.val, 0⟩) := by
    rw [choicesOf, ← ef, ← ea, ← eb, choices]
    by_cases g : f.val = 0
    · simp only [ec, g, if_true]
    · simp only [ec, g, if_false]
  rw [← ch] at ho'
  rcases o' with _ | row
  · rw [List.find?_eq_none.2 fun y m => by simpa using ho' y m]
    simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨b2, rfl⟩
  obtain ⟨y, m, ey, hy⟩ := ho'
  rw [show (choicesOf (bytes head.val)).find? (·.fixed = bytes head.val) = some y from ey ▸ choice_find (ey ▸ m)]
  have yl := choice_line m
  have fy := fine_all _ yl
  rw [choicesOf, ← ef, ← ea, ← eb, mem_choices] at m
  simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.elim]
  have hd : row.dealt = y.line.dealt := hy.2.2.2.2.2.1
  split <;> rename_i g
  · have m : y.line ∈ dealtLines ∧ y = ⟨y.line, a.val, false, [], b.val, 0⟩ := by
      rcases m with m | m | m
      exacts [absurd (d1 _ m.2.1) (by simp [← hd, g]), absurd (d2 _ m.2.1) (by simp [← hd, g]), m]
    have k0 : y.line.count = 0 := by simp [Line.count, (fy.2.2.2.1 (hd ▸ g)).1]
    refine spec_bind (hB hw row a b 0#u8 (.new _)).2.2.1 fun z hz => (spec_ok _).2 ⟨b2, ?_⟩
    have hp : IsPlan ⟨row, a, false, .new _, b, 0#u8⟩ y := by rw [m.2]; exact ⟨hy, rfl, rfl, rfl, rfl, rfl⟩
    have same : ({ y with lists := listsOf y.line.count ((s.drop 354).take (8 * y.line.count)) } : Plan) = y := by rw [k0, m.2]; rfl
    rw [same, k0, if_pos (by simp), hz.at hp yl fun _ v => .inr (.inr v)]
    have : y.Valid ↔ y.Dealt := ⟨fun v => v.elim (fun v => absurd (d1 _ v.1) (by simp [← hd, g])) fun v =>
      v.elim (fun v => absurd (d2 _ v.1) (by simp [← hd, g])) id, fun v => .inr (.inr v)⟩
    by_cases v : y.Dealt
    · rw [if_pos v, if_pos (this.2 v)]; exact ⟨_, rfl, hp, l2⟩
    · rw [if_neg v, if_neg (mt this.1 v)]
  have nd : y.line ∉ dealtLines := fun c => g (hd ▸ d3 _ c)
  have cnt : rows.Row.lists row ⦃ n => n.val = y.line.count ∧ n.val ≤ 25 ⦄ := by
    obtain ⟨⟨-, -, a3, a4, -⟩, k, -⟩ := hy
    have := fy.1
    unfold rows.Row.lists Line.count
    rw [← k]
    split <;> simp_all <;> omega
  step with cnt as ⟨n1, en1, _⟩
  step as ⟨n8, en8⟩
  have tk := take_reads l2 n8
  rw [Reading, run_take, en8, en1] at tk
  refine spec_bind tk ?_
  rintro ⟨sets | e, r5⟩ ⟨b5, q⟩ <;> split_ifs at q with l8 <;> first | exact q.elim | skip
  swap
  · cases (show e = _ from q); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 ⟨b5.trans b2, by rw [if_neg l8]⟩
  obtain ⟨⟨es, ls⟩, l5⟩ := q
  dsimp only at es ls l5 b5
  rw [if_pos l8, ← es]
  rw [← es, bytes_length] at ls
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with cnt as ⟨n2, en2, _⟩
  step with words_spec hw sets n2 (by omega) (by omega) as ⟨v, hv⟩
  rw [en2] at hv
  rw [← hv]
  split <;> rename_i gf
  · have fn : f.val ≠ 0 := fun e => by simp [f0.2 e] at gf
    have m := (m.resolve_left fun c => fn c.1).resolve_right fun c => nd c.1
    have hp : IsPlan ⟨row, 0#usize, false, v, 0#usize, f⟩ { y with lists := nats v.val } := by rw [m.2.2]; exact ⟨hy, rfl, rfl, rfl, rfl, rfl⟩
    refine spec_bind (hB hw row a b f v).2.1 fun z hz => (spec_ok _).2 ⟨b5.trans b2, ?_⟩
    rw [hz.at hp yl fun _ v => .inr (.inl v)]
    have : Plan.Valid { y with lists := nats v.val } ↔ Plan.Ahead { y with lists := nats v.val } :=
      ⟨fun w => w.elim (fun w => absurd (hp.2.2.2.2.2.trans w.2.1) fn) fun w => w.resolve_right fun w => nd w.1, fun w => .inr (.inl w)⟩
    by_cases w : Plan.Ahead { y with lists := nats v.val }
    · rw [if_pos w, if_pos (this.2 w)]; exact ⟨_, rfl, hp, l5⟩
    · rw [if_neg w, if_neg (mt this.1 w)]
  have fz : f.val = 0 := by simpa using gf
  have m := (m.resolve_right fun c => c.elim (fun c => c.1 fz) fun c => nd c.1).2
  rw [if_pos fz] at ec
  rw [← ec] at m
  have hp : IsPlan ⟨row, a, false, v, 0#usize, 0#u8⟩ ⟨y.line, a.val, false, nats v.val, 0, 0⟩ := ⟨hy, rfl, rfl, rfl, rfl, rfl⟩
  have ex : ({ y with lists := nats v.val } : Plan) = ⟨y.line, a.val, c, nats v.val, 0, 0⟩ := by rw [m.2]
  have on : Plan.Valid ⟨y.line, a.val, c, nats v.val, 0, 0⟩ ↔ Plan.Online ⟨y.line, a.val, c, nats v.val, 0, 0⟩ :=
    ⟨fun w => w.elim id fun w => w.elim (fun w => absurd w.2.1 (by simp)) fun w => absurd w.1 nd, .inl⟩
  rw [ex]
  refine spec_bind (hB hw row a b f v).1 fun z hz => ?_
  rw [hz.at hp yl fun _ v => .inl v]
  by_cases w : Plan.Online ⟨y.line, a.val, false, nats v.val, 0, 0⟩
  swap
  · rw [if_neg w, if_neg fun u => w (by obtain ⟨u1, u2, u3, u4, u5, u6, -⟩ := on.1 u; exact ⟨u1, u2, u3, u4, u5, u6, by simp⟩)]
    simp only [branch_err, bind_tc_ok, residual_err]; exact (spec_ok _).2 ⟨b5.trans b2, rfl⟩
  rw [if_pos w]
  simp only [branch_ok, bind_tc_ok]
  cases c
  · rw [if_neg (by simp), if_pos (on.2 w)]; exact (spec_ok _).2 ⟨b5.trans b2, _, rfl, hp, l5⟩
  rw [if_pos rfl]
  have hc : IsPlan ⟨row, a, true, v, 0#usize, 0#u8⟩ ⟨y.line, a.val, true, nats v.val, 0, 0⟩ := ⟨hy, rfl, rfl, rfl, rfl, rfl⟩
  refine spec_bind ((hB hw row a b f v).2.2.2 _ _ hp (.inl w)) fun z hz => (spec_ok _).2 ⟨b5.trans b2, ?_⟩
  rw [hz.at hc yl fun _ v => .inl v]
  by_cases u : Plan.Online ⟨y.line, a.val, true, nats v.val, 0, 0⟩
  · rw [if_pos u, if_pos (on.2 u)]; exact ⟨_, rfl, hc, l5⟩
  · rw [if_neg u, if_neg (mt on.1 u)]

end Refine.PingoHelped
