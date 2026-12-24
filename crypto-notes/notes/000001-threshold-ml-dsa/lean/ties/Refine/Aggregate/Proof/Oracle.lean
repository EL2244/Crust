import Aggregate.Outer.Statement.Compile
import Refine.Aggregate.Proof.Laws
import Refine.Aggregate.Proof.OracleBytes
open Aggregate.Iop.Compile aggregate_verify aggregate_verify.oracle.plain

namespace Refine.Aggregate
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Reader aggregate_verify
open Aggregate.Outer (keyCell)
open Aggregate.Iop.Entries (Bytes)
open aggregate_verify.oracle.plain (Chain)

namespace Oracle
variable [X : aggregate_verify.Ext] {G : In → Val}

omit X in
theorem cut_val {l : List Word} (h : l.length ≤ Nw) : (cut l).1 = l := List.take_of_length_le h
omit X in
theorem fn_noKey : (fn oracle.plain.NO_KEY : Fin 8 → Word) = 0 := by
  funext j
  unfold oracle.plain.NO_KEY
  fin_cases j <;> rfl

theorem Gives.word (h : Frames X.sha512 G) {c : In} {j : ℕ} {d : Array U64 8#usize} (hd : Gives (frame c j) d) (i : ℕ)
    (hi : i < 8) (w : Fin 110) (e : w.val = 8 * j + i) (hw : w.val < width c) : wd d.val[i]! = G c w := by
  rw [h c w hw, hd i hi, show w.val / 8 = j by omega, show w.val % 8 = i by omega]
theorem Gives.cv (h : Frames X.sha512 G) {c : In} {d : Array U64 8#usize} (hd : Gives (frame c 0) d) (hw : 8 ≤ width c) :
    fn d = Aggregate.Reader.cv (G c) := funext fun j => hd.word h j j.isLt _ (by simp) (j.isLt.trans_le hw)

theorem list_id_spec (h : Frames X.sha512 G) (ws : Slice U64) (hl : ws.val.length ≤ Nw) :
    oracle.plain.list_id ws ⦃ d => fn d = cv (G (none, .keys (cut (wds ws.val)))) ⦄ := by
  unfold oracle.plain.list_id
  simp only [lift, bind_tc_ok]
  refine spec_mono (call_spec _ "aggregate/id" (by unfold oracle.plain.ID; decide) (by unfold oracle.plain.ID; simp) _ _ ws
    (hl.trans (by norm_num))) fun d hd => Gives.cv h ?_ le_rfl
  rw [frame, cut_val (by simpa using hl), wds_length]
  rwa [fn_noKey, cast64] at hd

theorem statement_key_spec (h : Frames X.sha512 G) (b : U8) (ws : Slice U64) (hl : ws.val.length ≤ Nw) :
    oracle.plain.statement_key b ws ⦃ d => fn d = cv (G (none, .round (byte b) 0 0 (cut (wds ws.val)))) ⦄ := by
  unfold oracle.plain.statement_key
  have hn : Nw < 2 ^ 20 := by norm_num
  step with counted_spec ws.len 0#u16 b (by simp; omega) as ⟨i, hi⟩
  refine spec_mono (call_spec _ "aggregate/outer-key" (by unfold oracle.plain.KEY; decide)
    (by unfold oracle.plain.KEY; simp) _ _ ws (by omega)) fun d hd => Gives.cv h ?_ (by simp [width])
  rw [frame, cut_val (by simpa using hl), wds_length]
  rw [fn_noKey, hi] at hd
  simpa [le] using hd

theorem tree_spec (key : Array U64 8#usize) (x : U64) (tree height : U8) (words : Usize) (hw : words.val < 2 ^ 16)
    (head : U64) (e : head.val = x.val % 2 ^ 32 + 2 ^ 32 * height.val + 2 ^ 40 * tree.val + 2 ^ 48 * words.val)
    (body : Slice U64) (hb : body.val.length = words.val) :
    oracle.plain.tree_call key head body ⦃ d => Gives (begun "aggregate/outer-tree" (fn key) ++ le 4 (leaf x.val) ++
      [byte height, byte tree] ++ le 2 words.val ++ bytesOf (wds body.val)) d ⦄ := by
  unfold oracle.plain.tree_call
  refine spec_mono (call_spec _ "aggregate/outer-tree" (by unfold oracle.plain.TREE; decide)
    (by unfold oracle.plain.TREE; simp) key head body (by omega)) fun d hd => ?_
  have h1 : height.val < 256 ^ 1 := by scalar_tac
  have h2 : tree.val < 256 ^ 1 := by scalar_tac
  have h3 : x.val % 2 ^ 32 < 256 ^ 4 := Nat.mod_lt _ (by norm_num)
  have hh : le 8 head.val = le 4 (x.val % 2 ^ 32) ++ ([byte height] ++ ([byte tree] ++ le 2 words.val)) := by
    rw [e, show x.val % 2 ^ 32 + 2 ^ 32 * height.val + 2 ^ 40 * tree.val + 2 ^ 48 * words.val =
      x.val % 2 ^ 32 + 256 ^ 4 * (height.val + 256 ^ 1 * (tree.val + 256 ^ 1 * words.val)) by ring,
      show 8 = 4 + (1 + (1 + 2)) from rfl, le_add _ _ _ _ h3, le_add _ _ _ _ h1, le_add _ _ _ _ h2, le_byte, le_byte]
  rw [hh] at hd
  simpa only [List.append_assoc, List.cons_append, List.nil_append, leaf, Fin.val_ofNat] using hd

theorem placed_cell (h : Frames X.sha512 G) (key : Array U64 8#usize) (x : U64) (tree height : U8) (words : Usize)
    (hw : if height = 0#u8 then words.val < 2 ^ 16 else words.val = 8) (rows : List U64) (j : ℕ) (body : List U64)
    (hb : body = (rows.drop (j * words.val)).take words.val) (hl : body.length = words.val) {d : Array U64 8#usize}
    (hd : Gives (begun "aggregate/outer-tree" (fn key) ++ le 4 (leaf x.val) ++ [byte height, byte tree] ++
      le 2 words.val ++ bytesOf (wds body)) d) {a : Array U64 4#usize} (ha : ∀ i < 4, a.val[i]! = d.val[i]!) :
    fn a = dig (G (keyCell (fn key) (placedCell tree height words.val (wds rows) j x))) := by
  have hr : ((wds rows).drop (j * words.val)).take words.val = wds body := by
    rw [hb, wds, wds, List.map_take, List.map_drop]
  have key' : ∀ c, Gives (frame c 0) d → 8 ≤ width c → fn a = dig (G c) := fun c hc w => funext fun i => by
    have := i.isLt
    show wd a.val[i.val]! = _
    rw [ha i i.isLt]
    exact hc.word h i (by omega) _ (by simp) (by simp; omega)
  unfold placedCell
  simp only [hr]
  split
  · rename_i c
    rw [if_pos c] at hw
    have hc : (cut (wds body)).1 = wds body := cut_val (by rw [wds_length, hl]; exact hw.le.trans (by norm_num))
    refine key' (some (fn key), _) ?_ (by simp only [width, hc, wds_length, hl, if_pos hw, le_refl])
    rw [frame, hc, wds_length, hl]
    subst c
    exact hd
  · rename_i c
    rw [if_neg c] at hw
    have hh : byte height ≠ 0 := fun e => c (UScalar.eq_of_val_eq (congrArg Fin.val e))
    refine key' (some (fn key), _) ?_ (by simp only [width, if_neg hh, le_refl])
    have e : (List.ofFn fun i : Fin 4 => (wds body).getD i 0) ++ (List.ofFn fun i : Fin 4 => (wds body).getD (4 + i) 0) =
        wds body := by
      have : (wds body).length = 8 := by rw [wds_length, hl, hw]
      generalize wds body = l at this
      match l, this with
      | [_, _, _, _, _, _, _, _], _ => rfl
    rw [frame, e]
    rw [hw, show le 2 8 = [8, 0] by decide] at hd
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hd

theorem placed_spec (h : Frames X.sha512 G) (c : oracle.plain.Chain) (tree height : U8) (words : Usize) (index rows : Slice U64)
    (hr : index.val.length * words.val ≤ rows.val.length)
    (hw : if height = 0#u8 then words.val < 2 ^ 16 else words.val = 8) :
    Chain.placed c (tree, height) words index rows ⦃ out => out.val.map fn = index.val.mapIdx fun j x =>
      dig (G (keyCell (fn c.key) (placedCell tree height words.val (wds rows.val) j x))) ⦄ := by
  have hw' : words.val < 2 ^ 16 := by split at hw <;> omega
  have h1 : height.val < 2 ^ 8 := by scalar_tac
  have h2 : tree.val < 2 ^ 8 := by scalar_tac
  unfold Chain.placed Chain.placed_as Chain.placed_as_loop
  simp only [uncurry_apply_pair]
  step as ⟨i, hi⟩
  · cases System.Platform.numBits_eq <;> simp [*]
  have hi' : i.val = 2 ^ 16 := by
    rw [hi]; exact Nat.mod_eq_of_lt (by have := Rust.usize_big; scalar_tac)
  step
  refine Rust.range_loop _ index.val.length (fun k (s : alloc.vec.Vec (Array U64 4#usize)) => s.val.map fn =
    (index.val.take k).mapIdx fun j x => dig (G (keyCell (fn c.key) (placedCell tree height words.val (wds rows.val) j x))))
    _ _ _ (by simp) (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e hI
    have hl := congrArg List.length hI
    simp only [List.length_map, List.length_mapIdx, List.length_take] at hl
    have hm : (j.val + 1) * words.val ≤ rows.val.length := (Nat.mul_le_mul_right _ hj).trans hr
    rw [Nat.add_mul, Nat.one_mul] at hm
    simp only [Chain.placed_as_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step with shift_spec (core.convert.num.FromU64U8.from height) 32#i32 32 rfl (by norm_num) (by rw [from8]; omega)
      as ⟨i4, e4⟩
    step with shift_spec (core.convert.num.FromU64U8.from tree) 40#i32 40 rfl (by norm_num) (by rw [from8]; omega)
      as ⟨i7, e7⟩
    step with shift_spec (UScalar.cast .U64 words) 48#i32 48 rfl (by norm_num) (by rw [cast64]; omega) as ⟨i10, e10⟩
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    step as ⟨body, hb, lb⟩
    have hx32 : x.val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    step with tree_spec c.key x tree height words hw'
      (core.convert.num.FromU64U32.from (UScalar.cast .U32 x) ||| i4 ||| i7 ||| i10) (by
      rw [UScalar.val_or, UScalar.val_or, UScalar.val_or, e4, e7, e10, from32, from8, from8, cast64, UScalar.cast_val_eq]
      show ((x.val % 2 ^ 32 ||| _) ||| _) ||| _ = _
      rw [or_shift _ hx32, or_shift (k := 40) _ (by omega), or_shift (k := 48) _ (by omega)]) body (by scalar_tac) as ⟨d, hd⟩
    step with first_spec 4#usize (by simp) d as ⟨a, ha⟩
    step as ⟨s', hs⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs, List.map_append, hI, List.take_succ_eq_append_getElem hj, List.mapIdx_append, ← hx]
    congr 1
    simp only [List.map_cons, List.map_nil, List.mapIdx_cons, List.mapIdx_nil, List.length_take, Nat.zero_add,
      Nat.min_eq_left hj.le]
    rw [placed_cell h c.key x tree height words hw rows.val j.val body.val (by
      rw [hb, List.slice, e11, e13, e12, Nat.add_sub_cancel_left]) (by scalar_tac) hd ha]
  · intro it s e hI
    simp only [Chain.placed_as_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

def Ended (G : In → Val) (κ : Fin 8 → Word) (c : oracle.plain.Chain) (l : Link) (ch : Compile.Chain Srt) : Prop :=
  ch.cls = l.cls ∧ c.round.val = ch.num.val + 1 ∧ fn c.cv = cv l.val ∧ l.val = G (some κ, ch.last) ∧
    (∀ j, bytes c.last.val ++ le 4 j = frame (some κ, ch.last) j) ∧ c.last.val.length ≤ 2 ^ 30 ∧
    8 * c.block.val + c.read.val = l.read ∧ c.read.val ≤ 8 ∧
    (c.read.val < 8 → Gives (frame (some κ, ch.last) c.block.val) c.out)

def Rep (G : In → Val) (κ : Fin 8 → Word) (c : oracle.plain.Chain) (l : Link) : Prop :=
  fn c.key = κ ∧ byte c.class = l.cls ∧ wds c.open.val = l.msg ∧ (c.fresh = true ↔ l.Fresh) ∧
    match l.past with
    | none => c.round.val = 0 ∧ (fn c.cv : Fin 8 → Word) = 0
    | some ch => Ended G κ c l ch

omit X in
theorem last_round (ch : Compile.Chain Srt) : ∃ cls i k m, ch.last = .round cls i k m := by
  cases ch <;> exact ⟨_, _, _, _, rfl⟩
omit X in
theorem width_last (κ : Fin 8 → Word) (ch : Compile.Chain Srt) : width (some κ, ch.last) = 110 := by
  obtain ⟨_, _, _, _, e⟩ := last_round ch
  rw [e]; rfl
omit X in
theorem key_last (κ : Fin 8 → Word) (ch : Compile.Chain Srt) : keyCell κ ch.last = (some κ, ch.last) := by
  obtain ⟨_, _, _, _, e⟩ := last_round ch
  rw [e]; rfl

theorem Rep.next {κ c l} (h : Rep G κ c l) (hn : l.next.num.val + 1 < 2 ^ 16) :
    l.next.last = .round (byte c.class) l.next.num (fn c.cv) (cut l.msg) ∧ l.next.num.val = c.round.val ∧
      l.next.cls = l.cls := by
  obtain ⟨-, h2, -, -, h5⟩ := h
  obtain ⟨cls, past, val, read, msg⟩ := l
  cases past with
  | none => exact ⟨by rw [h2, h5.2]; rfl, h5.1.symm, rfl⟩
  | some ch =>
    obtain ⟨e1, e2, e3, -⟩ := h5
    refine ⟨by rw [h2, e3, ← e1]; rfl, ?_, e1⟩
    have hr : c.round.val < 2 ^ 16 := by scalar_tac
    show (ch.num.val + 1) % 2 ^ 16 = _
    rw [e2]
    exact Nat.mod_eq_of_lt (by omega)

theorem end_round_spec (h : Frames X.sha512 G) {κ c l} (hc : Rep G κ c l) (hl : l.msg.length ≤ Nw)
    (hn : l.next.num.val + 1 < 2 ^ 16) :
    Chain.end_round c ⦃ c' => Rep G κ c' (l.closed (G (some κ, l.next.last)) 8) ∧ c'.fresh = false ⦄ := by
  obtain ⟨n1, n2, n3⟩ := hc.next hn
  obtain ⟨h1, h2, h3, -, -⟩ := hc
  have hN : Nw < 2 ^ 20 := by norm_num
  have lo : c.open.val.length = l.msg.length := by rw [← h3, wds_length]
  unfold Chain.end_round
  step with counted_spec c.open.len c.round c.class (by simp; omega) as ⟨i, hi⟩
  step with begun_spec oracle.plain.ROUND "aggregate/outer-round" (by unfold oracle.plain.ROUND; decide)
    (by unfold oracle.plain.ROUND; simp) as ⟨v, hv, lv⟩
  simp only [lift, bind_tc_ok]
  step as ⟨v1, e1⟩
  have l1 := congrArg List.length e1
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length, Array.val_to_slice] at l1
  step with zero_words_spec as ⟨z, hz⟩
  have z3 : z.val ≤ 3 := by rw [hz, zeros]; split <;> omega
  step as ⟨s1, hs, ls⟩
  step as ⟨v2, e2⟩
  have l2 := congrArg List.length e2
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length] at l2
  have lc : c.cv.val.length = 8 := by simp
  have ls' : s1.val.length = z.val := ls
  step with put_spec v2 c.open.deref (by rw [Rust.deref_val]; omega) as ⟨v3, e3⟩
  have l3 := congrArg List.length e3
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length, Rust.deref_val] at l3
  have hf : ∀ j, bytes v3.val ++ le 4 j = frame (some κ, l.next.last) j := fun j => by
    have hs' : wds s1.val = List.replicate (zeros l.msg.length) 0 := by
      rw [hs, ← lo, ← show z.val = zeros c.open.val.length from hz]
      interval_cases z.val <;> rfl
    rw [n1, frame, cut_val hl, e3, e2, e1, hv, hi, h1, hs', Rust.deref_val, h3, n2, ofFn_fn (k := 8) c.cv rfl,
      bytesOf_append, bytesOf_append, ← lo]
    simp only [List.append_assoc, Array.val_to_slice, alloc.vec.Vec.len_val]
  step with output_spec v3.deref 0#u32 (by rw [Rust.deref_val]; omega) as ⟨d, hd⟩
  step as ⟨r, hr⟩
  rw [Rust.deref_val] at hd
  refine ⟨h1, h2, rfl, by simp [Link.Fresh, Link.closed], n3, by rw [n2]; simpa using hr,
    Gives.cv h (hf 0 ▸ hd) (by rw [width_last]; norm_num), rfl, hf, by show v3.val.length ≤ _; omega, rfl, le_rfl,
    fun x => absurd x (lt_irrefl 8)⟩

theorem draw_spec (h : Frames X.sha512 G) {κ c l} (hc : Rep G κ c l) (hf : c.fresh = false) (hr : l.read < 110) :
    Chain.squeeze c ⦃ w c' => wd w = l.val ⟨l.read, hr⟩ ∧ Rep G κ c' { l with read := l.read + 1 } ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨cls, past, val, read, msg⟩ := l
  cases past with
  | none => exact absurd (h4.2 (.inl rfl)) (by simp [hf])
  | some ch =>
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := h5
  dsimp only at e4 e7 hr ⊢
  unfold Chain.squeeze
  simp only [hf, Bool.false_eq_true, if_false, bind_tc_ok]
  have fin : ∀ (a : Array U64 8#usize) (b : U32) (p : Usize), Gives (frame (some κ, ch.last) b.val) a → p.val < 8 →
      8 * b.val + p.val = read → (do
        let i2 ← p + 1#usize
        let i3 ← i2 - 1#usize
        let i4 ← Array.index_usize a i3
        ok (i4, { c with out := a, block := b, read := i2, fresh := false })) ⦃ w c' => wd w = val ⟨read, hr⟩ ∧
          Rep G κ c' ⟨cls, some ch, val, read + 1, msg⟩ ⦄ := by
    intro a b p ha hp e
    step as ⟨i2, f2⟩
    step as ⟨i3, f3⟩
    step as ⟨w, hw⟩
    have e3' : i3.val = p.val := by omega
    refine ⟨?_, h1, h2, h3, hf ▸ h4, e1, e2, e3, e4, e5, e6, by show 8 * b.val + i2.val = read + 1; omega,
      by show i2.val ≤ 8; omega, fun _ => ha⟩
    rw [e4, ← ha.word h p.val hp ⟨read, hr⟩ e.symm (by rw [width_last]; exact hr), hw,
      getElem!_pos a.val p.val (by simpa using hp)]
    simp only [e3']
  split
  · rename_i c8
    have c8 : c.read.val = 8 := by rw [c8]; rfl
    step as ⟨b, hb⟩
    step with output_spec c.last.deref b (by rw [Rust.deref_val]; exact e6) as ⟨a, ha⟩
    rw [Rust.deref_val, e5] at ha
    exact fin a b 0#usize ha (by simp) (by simp; omega)
  · rename_i c8
    have c8 : c.read.val ≠ 8 := fun e => c8 (UScalar.eq_of_val_eq e)
    simp only [bind_tc_ok]
    exact fin _ _ _ (e9 (by omega)) (by omega) e7

end Oracle
open Refine.Aggregate.Oracle

theorem implements [X : aggregate_verify.Ext] {G : In → Val} (h : Frames X.sha512 G) (κ : Fin 8 → Word) :
    ∃ I : Implements X fun c => G (keyCell κ c), I.key = κ ∧
      ∀ b ws, I.named b ws ↔ cv (G (none, .round b 0 0 (cut ws))) = κ := by
  have hm := Rust.usize_big
  have hN : Nw < 2 ^ 20 := by norm_num
  refine ⟨{ Rep := Aggregate.Oracle.Rep G κ, key := κ, named := fun b ws => cv (G (none, .round b 0 0 (cut ws))) = κ
            root := ?_, absorb := ?_, absorb_words := ?_, squeeze_fresh := ?_, squeeze_next := ?_
            root_id := fun ws hl => list_id_spec h ws hl
            statement_key := fun b ws hn hl => spec_mono (statement_key_spec h b ws hl) fun d hd => hd.trans hn
            placed := fun tree height words index rows hc hr hw => hc.1 ▸ placed_spec h _ tree height words index rows hr hw },
    rfl, fun _ _ => Iff.rfl⟩
  · intro k b hk
    unfold Chain.keyed
    refine (spec_ok _).2 ⟨hk, rfl, rfl, by simp [Link.Fresh], rfl, funext fun j => ?_⟩
    fin_cases j <;> rfl
  · intro c l w ⟨h1, h2, h3, h4, h5⟩ hl
    have lo : c.open.val.length = l.msg.length := by rw [← h3, wds_length]
    unfold Chain.absorb
    step as ⟨v, hv⟩
    exact ⟨h1, h2, by rw [hv, wds_append, h3]; rfl, by simp [Link.Fresh], h5⟩
  · intro c l ws ⟨h1, h2, h3, h4, h5⟩ hl
    have lo : c.open.val.length = l.msg.length := by rw [← h3, wds_length]
    unfold Chain.absorb_words
    step as ⟨b, hb⟩
    step with Rust.extend_spec' core.clone.CloneU64 (fun _ => rfl) c.open ws (by scalar_tac) as ⟨v, hv⟩
    refine ⟨h1, h2, by rw [hv, wds_append, h3], ?_, h5⟩
    have e : wds ws.val = [] ↔ ws.length = 0 := by rw [← List.length_eq_zero_iff, wds_length]
    simp only [Bool.or_eq_true, decide_eq_true_eq, h4, hb, Link.Fresh, ne_eq, List.append_eq_nil_iff, e]
    tauto
  · intro c l hc hf hl hn
    have hc' : c.fresh = true := hc.2.2.2.1.2 hf
    obtain ⟨c1, e1, r1, f1⟩ := spec_imp_exists (end_round_spec h hc hl hn)
    have e : Chain.squeeze c = Chain.squeeze c1 := by
      unfold Chain.squeeze
      simp only [hc', f1, e1, if_true, Bool.false_eq_true, if_false, bind_tc_ok]
    rw [e, key_last]
    exact draw_spec h r1 f1 (show 8 < 110 by norm_num)
  · intro c l hc hf hr
    exact draw_spec h hc (Bool.eq_false_iff.2 fun x => hf (hc.2.2.2.1.1 x)) hr

end Refine.Aggregate
