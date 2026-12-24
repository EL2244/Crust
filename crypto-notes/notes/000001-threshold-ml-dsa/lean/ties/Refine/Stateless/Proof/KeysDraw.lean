import Refine.Stateless.Proof.KeysWrite
import Refine.Stateless.Proof.StartBase
import Refine.Nunatak.Proof.BodiesLoops
/-! # The dealer's draws -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust nunatak_stateless _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (RustTag Rule IsKey slice_read vec_read vec_write at_array set_at below_iff nats_iff clone32 vec_zeroize_spec)

theorem arr_at {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (v : T) (h : i.val < N.val) (j : ℕ) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  rw [Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using h)]
@[step] theorem key_from_spec (s : mldsa.keccak.Stream) {f i} (h : Mldsa.Gives s f i) :
    keys.key_from s ⦃ k s' => bytes k.val = Mldsa.read f i 32 ∧ Mldsa.Gives s' f (i + 32) ⦄ := by
  unfold keys.key_from
  step as ⟨x, back, ex, eb⟩
  step as ⟨s', y, l, e, g⟩
  have lx : x.val.length = 32 := by simp [ex]
  rw [lx] at l e g
  exact ⟨by rw [eb, copied _ _ l, e], g⟩
theorem four_keys {β : Type} (body : Span × mldsa.keccak.Stream × Std.Array (Std.Array U8 32#usize) 4#usize → Result (ControlFlow _ β))
    (fin : mldsa.keccak.Stream → Std.Array (Std.Array U8 32#usize) 4#usize → β) {f i} (s a) (h : Mldsa.Gives s f i)
    (hs : ∀ j it it' s a, nextOf it = ok (some j, it') → body (it, s, a) = do
      let (k, s') ← keys.key_from s; let a' ← Std.Array.update a j k; ok (cont (it', s', a')))
    (hd : ∀ it it' s a, nextOf it = ok (none, it') → body (it, s, a) = ok (done (fin s a))) :
    loop body (⟨0#usize, params.PARTIES⟩, s, a) ⦃ r => ∃ s' a', r = fin s' a' ∧ Mldsa.Gives s' f (i + 128) ∧
      ∀ j < 4, bytes (a'.val[j]!).val = Mldsa.read f (i + 32 * j) 32 ⦄ := by
  have h4 := parties
  refine index_loop _ (fun n (x : mldsa.keccak.Stream × Std.Array (Std.Array U8 32#usize) 4#usize) =>
    Mldsa.Gives x.1 f (i + 32 * n) ∧ ∀ j < n, bytes (x.2.val[j]!).val = Mldsa.read f (i + 32 * j) 32) _ _ _ _ (by simp)
    (by simpa using h) ?_ ?_
  · rintro j it it' ⟨s, a⟩ hj e ⟨g, hI⟩
    rw [hs j it it' s a e]
    step as ⟨k, s', ek, g'⟩
    step as ⟨a', ea⟩
    refine ⟨_, rfl, g', fun m hm => ?_⟩
    rw [ea, arr_at _ _ _ (by simp; omega)]
    split_ifs with c
    exacts [c ▸ ek, hI m (by omega)]
  · rintro it it' ⟨s, a⟩ e ⟨g, hI⟩
    rw [hd it it' s a e, h4] at *
    exact (spec_ok _).2 ⟨_, rfl, s, a, rfl, g, hI⟩
/-- The place of the pair key of two parties in the order of the dealing. -/
def pairAt (i l : ℕ) : ℕ := min i l * (7 - min i l) / 2 + (max i l - min i l - 1)
abbrev Pairs := Std.Array (Std.Array (Std.Array U8 32#usize) 4#usize) 4#usize
def Paired (f : ℕ → Fin 256) (B : ℕ) (P : ℕ → ℕ → Prop) [∀ x y, Decidable (P x y)] (a : Pairs) : Prop := ∀ x < 4, ∀ y < 4,
  bytes ((a.val[x]!).val[y]!).val = if x ≠ y ∧ P x y then Mldsa.read f (B + 32 * pairAt x y) 32 else List.replicate 32 0
theorem pair_row {f B} (i j : Usize) (s a) (hi : i.val < 4) (hj : j.val = i.val + 1) (h : Mldsa.Gives s f (B + 32 * pairAt i.val j.val))
    (ha : Paired f B (fun x y => min x y < i.val) a) : keys.Dealing.draw_loop3_loop0 ⟨j, params.PARTIES⟩ s a i ⦃ s' a' =>
      Mldsa.Gives s' f (B + 32 * pairAt (i.val + 1) (i.val + 2)) ∧ Paired f B (fun x y => min x y < i.val + 1) a' ⦄ := by
  have h4 := parties
  unfold keys.Dealing.draw_loop3_loop0
  refine index_loop _ (fun n (x : mldsa.keccak.Stream × Pairs) => i.val < n ∧ Mldsa.Gives x.1 f (B + 32 * pairAt i.val n) ∧
    Paired f B (fun x y => min x y < i.val ∨ min x y = i.val ∧ max x y < n) x.2) _ _ _ _ (by omega)
    ⟨by omega, h, fun x hx y hy => (ha x hx y hy).trans (if_congr (by omega) rfl rfl)⟩ ?_ ?_
  · rintro l it it' ⟨s, a⟩ hl e ⟨il, g, hI⟩
    simp only [keys.Dealing.draw_loop3_loop0.body, e, bind_tc_ok]
    dsimp only at g hI
    rw [h4] at hl
    step as ⟨k, s', ek, g'⟩
    step as ⟨r, back, er, eb⟩
    step as ⟨r', er'⟩
    step with at_array as ⟨u, eu⟩
    step with at_array as ⟨k', ek'⟩
    step as ⟨w, back', ew, eb'⟩
    step as ⟨w', ew'⟩
    have kk : k' = k := by rw [ek', eu, eb, arr_at _ _ _ hi, if_pos rfl, er', arr_at _ _ _ hl, if_pos rfl]
    refine ⟨_, rfl, by omega, by rwa [show B + 32 * pairAt i.val (l.val + 1) = B + 32 * pairAt i.val l.val + 32 by
      unfold pairAt; rw [min_eq_left il.le, max_eq_right il.le, min_eq_left (by omega), max_eq_right (by omega)]; omega],
      fun x hx y hy => ?_⟩
    have r0 : r = a.val[i.val]! := by rw [er, getElem!_pos]
    have w0 : w = a.val[l.val]! := by rw [ew, ← getElem!_pos, eb, arr_at _ _ _ hi, if_neg (by omega)]
    dsimp only
    rw [eb', arr_at _ _ _ hl, eb, arr_at _ _ _ hi, ew', er', kk, w0, r0]
    by_cases c1 : x = l.val
    · rw [if_pos c1, arr_at _ _ _ hi]
      by_cases c2 : y = i.val
      · rw [if_pos c2, if_pos (by omega), ek, c1, c2]; unfold pairAt; rw [min_comm, max_comm]
      · rw [if_neg c2, ← c1, hI x hx y hy]; exact if_congr (by omega) rfl rfl
    · rw [if_neg c1]
      by_cases c3 : x = i.val
      · rw [if_pos c3, arr_at _ _ _ hl]
        by_cases c2 : y = l.val
        · rw [if_pos c2, if_pos (by omega), ek, c3, c2]
        · rw [if_neg c2, ← c3, hI x hx y hy]; exact if_congr (by omega) rfl rfl
      · rw [if_neg c3, hI x hx y hy]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨s, a⟩ e ⟨-, g, hI⟩
    simp only [keys.Dealing.draw_loop3_loop0.body, e, bind_tc_ok]
    rw [h4] at g hI
    refine (spec_ok _).2 ⟨_, rfl, ?_, fun x hx y hy => (hI x hx y hy).trans (if_congr (by omega) rfl rfl)⟩
    rwa [show pairAt (i.val + 1) (i.val + 2) = pairAt i.val 4 by generalize i.val = m at hi; interval_cases m <;> rfl]
theorem pair_rows {f B} (s a) (h : Mldsa.Gives s f B) (ha : Paired f B (fun _ _ => False) a) :
    keys.Dealing.draw_loop3 ⟨0#usize, params.PARTIES⟩ s a ⦃ s' a' => Mldsa.Gives s' f (B + 192) ∧ Paired f B (fun _ _ => True) a' ⦄ := by
  have h4 := parties
  unfold keys.Dealing.draw_loop3
  refine index_loop _ (fun n (x : mldsa.keccak.Stream × Pairs) => Mldsa.Gives x.1 f (B + 32 * pairAt n (n + 1)) ∧
    Paired f B (fun x y => min x y < n) x.2) _ _ _ _ (by simp)
    ⟨h, fun x hx y hy => (ha x hx y hy).trans (if_congr (by simp) rfl rfl)⟩ ?_ ?_
  · rintro i it it' ⟨s, a⟩ hi e ⟨g, hI⟩
    simp only [keys.Dealing.draw_loop3.body, e, bind_tc_ok]
    step as ⟨j, ej⟩
    step with pair_row (f := f) (B := B) i j s a (by omega) ej (ej ▸ g) hI as ⟨s', a', g', hI'⟩
    exact ⟨_, rfl, g', hI'⟩
  · rintro it it' ⟨s, a⟩ e ⟨g, hI⟩
    simp only [keys.Dealing.draw_loop3.body, e, bind_tc_ok]
    rw [h4] at g hI
    exact (spec_ok _).2 ⟨_, rfl, g, fun x hx y hy => (hI x hx y hy).trans (if_congr (by simp; omega) rfl rfl)⟩

/-- The piece that the stream gives at turn j. -/
def drawn (f : ℕ → Fin 256) (j : ℕ) : KeyPiece :=
  (fun i => Rule.modq.kept f 0 (2816 * j + i), fun i => Rule.modq.kept f 0 (2816 * j + 1280 + i))
theorem isPiece_iff {l : List U32} {s : KeyPiece} : IsPiece l s ↔ l.length = 2816 ∧
    (∀ i : Fin (5 * 256), (l[i.val]!).val = (s.1 i).val) ∧ ∀ i : Fin (6 * 256), (l[1280 + i.val]!).val = (s.2 i).val := by
  have t (i : Fin (5 * 256)) : (l.take 1280)[i.val]! = l[i.val]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show i.val < 1280 from i.isLt)]
  have d (i : ℕ) : (l.drop 1280)[i]! = l[1280 + i]! := by simp [List.getElem!_eq_getElem?_getD]
  simp only [IsPiece, Nunatak.IsPair, below_iff, t, d, List.length_take, List.length_drop]
  exact ⟨fun h => ⟨by omega, h.1.2, h.2.2⟩, fun h => ⟨⟨by omega, h.2.1⟩, by omega, h.2.2⟩⟩
/-- The draws of the dealer. -/
structure IsDealing (d : keys.Dealing) (piece : Party → KeyPiece) (key : ℕ → Bytes) : Prop where
  pieces : ∀ j : Party, IsPiece (d.pieces.val[j.val]!).val (piece j)
  keys : ∀ j < 4, bytes (d.seeds.val[j]!).val = key j ∧ bytes (d.cookies.val[j]!).val = key (10 + j)
  pairs : ∀ x < 4, ∀ y < 4, bytes ((d.pair.val[x]!).val[y]!).val = if x ≠ y then key (4 + pairAt x y) else List.replicate 32 0
theorem three_pieces [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) {f} (st) (three' : Usize) (e3 : three'.val = 3)
    (g : Mldsa.Gives st f 0) (serves : Rule.modq.Serves f 0 (3 * 2816)) (a : Std.Array (alloc.vec.Vec U32) 4#usize)
    (ha : ∀ j < 4, (a.val[j]!).val.length = 2816) :
    keys.Dealing.draw_loop0 ⟨0#usize, three'⟩ st a ⦃ s' a' => Mldsa.Gives s' f (Rule.modq.place f 0 8448) ∧
      (∀ j < 4, (a'.val[j]!).val.length = 2816) ∧
      ∀ j < 3, ∀ i < 2816, ((a'.val[j]!).val[i]!).val = Rule.modq.kept f 0 (2816 * j + i) ⦄ := by
  unfold keys.Dealing.draw_loop0
  refine index_loop _ (fun n (x : mldsa.keccak.Stream × Std.Array (alloc.vec.Vec U32) 4#usize) =>
    Mldsa.Gives x.1 f (Rule.modq.place f 0 (2816 * n)) ∧ (∀ j < 4, (x.2.val[j]!).val.length = 2816) ∧
    ∀ j < n, ∀ i < 2816, ((x.2.val[j]!).val[i]!).val = Rule.modq.kept f 0 (2816 * j + i)) _ _ _ _ (by simp)
    ⟨g, ha, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s, a⟩ hj e ⟨g, l, hI⟩
    simp only [keys.Dealing.draw_loop0.body, e, bind_tc_ok]
    dsimp only at g l hI
    step as ⟨w, back, ew, eb⟩
    step with deref_mut_spec w as ⟨u, ub, eu, eub⟩
    have lu : u.val.length = 2816 := by rw [eu, ew, ← getElem!_pos]; exact l _ (by omega)
    have sv : Rule.modq.Serves f (Rule.modq.place f 0 (2816 * j.val)) u.val.length := by
      rw [lu]; exact Rule.Serves.drop (serves.mono (by omega))
    step with hT.uniform s f _ u g sv as ⟨s', y, ey, g'⟩
    rw [lu, Rule.place_add] at g'
    obtain ⟨ly, hy⟩ := nats_iff.1 ey
    refine ⟨_, rfl, g', fun m hm => ?_, fun m hm i hi => ?_⟩ <;> dsimp only <;> rw [eb, arr_at _ _ _ (by simp; omega)] <;>
      split_ifs with c
    · rw [eub, ly, lu]
    · exact l m hm
    · rw [eub, hy ⟨i, by omega⟩, Rule.kept_add, c]
    · exact hI m (by omega) i hi
  · rintro it it' ⟨s, a⟩ e hI
    simp only [keys.Dealing.draw_loop0.body, e, bind_tc_ok]
    rw [show three'.val = 3 by omega] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem last_piece (n5 : Usize) (m5 : n5.val = 2816) (v : Slice U32) (a7 : Std.Array (alloc.vec.Vec U32) 4#usize)
    (lv : v.val.length = 2816) (l7 : ∀ j < 4, (a7.val[j]!).val.length = 2816) (vs : ∀ i < 2816, (v.val[i]!).val < q)
    (small : ∀ j < 3, ∀ i < 2816, ((a7.val[j]!).val[i]!).val < q) : keys.Dealing.draw_loop1 ⟨0#usize, n5⟩ v a7 ⦃ a => (∀ j < 3, a.val[j]! = a7.val[j]!) ∧
    (a.val[3]!).val.length = 2816 ∧ ∀ i < 2816, ((a.val[3]!).val[i]!).val < q ∧ (((a.val[3]!).val[i]!).val : Fq) =
      (v.val[i]!).val - ((a7.val[0]!).val[i]!).val - ((a7.val[1]!).val[i]!).val - ((a7.val[2]!).val[i]!).val ⦄ := by
  unfold keys.Dealing.draw_loop1
  refine index_loop _ (fun n (a : Std.Array (alloc.vec.Vec U32) 4#usize) => (∀ j < 3, a.val[j]! = a7.val[j]!) ∧
    (a.val[3]!).val.length = 2816 ∧ ∀ i < n, ((a.val[3]!).val[i]!).val < q ∧ (((a.val[3]!).val[i]!).val : Fq) =
      (v.val[i]!).val - ((a7.val[0]!).val[i]!).val - ((a7.val[1]!).val[i]!).val - ((a7.val[2]!).val[i]!).val) _ _ _ _
    (by simp) ⟨fun _ _ => rfl, l7 3 (by omega), by simp⟩ ?_ ?_
  · rintro i it it' a hi e ⟨same, l, hI⟩
    simp only [keys.Dealing.draw_loop1.body, e, bind_tc_ok]
    rw [m5] at hi
    have l0 := l7 0 (by omega); have l1 := l7 1 (by omega); have l2 := l7 2 (by omega)
    step with slice_read as ⟨x, ex⟩
    step with at_array as ⟨w0, e0⟩
    obtain rfl : w0 = a7.val[0]! := e0.trans (same 0 (by omega))
    step with vec_read as ⟨x0, f0⟩
    step with Mldsa.sub_spec x x0 (ex ▸ vs _ hi) (f0 ▸ small 0 (by omega) _ hi) as ⟨d0, b0, c0⟩
    step with at_array as ⟨w1, e1⟩
    obtain rfl : w1 = a7.val[1]! := e1.trans (same 1 (by omega))
    step with vec_read as ⟨x1, f1⟩
    step with Mldsa.sub_spec d0 x1 b0 (f1 ▸ small 1 (by omega) _ hi) as ⟨d1, b1, c1⟩
    step with at_array as ⟨w2, e2⟩
    obtain rfl : w2 = a7.val[2]! := e2.trans (same 2 (by omega))
    step with vec_read as ⟨x2, f2⟩
    step with Mldsa.sub_spec d1 x2 b1 (f2 ▸ small 2 (by omega) _ hi) as ⟨d2, b2, c2⟩
    step as ⟨w, back, ew, eb⟩
    have w3 : w = a.val[3]! := by rw [ew, getElem!_pos]
    step with vec_write w i (by rw [w3]; omega) as ⟨_, back', _, eb'⟩
    have at3 (j : ℕ) : (back (back' d2)).val[j]! = if j = 3 then back' d2 else a.val[j]! := by
      rw [eb, arr_at _ _ _ (by simp)]; rfl
    refine ⟨_, rfl, fun j hj => by rw [at3, if_neg (by omega), same j hj], by rw [at3, if_pos rfl, eb', List.length_set, w3, l],
      fun m hm => ?_⟩
    rw [at3, if_pos rfl, eb', set_at _ _ _ _ (by rw [w3]; omega), w3]
    split_ifs with c
    · exact ⟨b2, by rw [c2, c1, c0, c, ex, f0, f1, f2]⟩
    · exact hI m (by omega)
  · rintro it it' a e hI
    simp only [keys.Dealing.draw_loop1.body, e, bind_tc_ok]
    rw [m5] at hI
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
theorem draw_spec [nunatak_stateless.Ext] {T : Streams} (hT : Draws T) (seed : Std.Array U8 32#usize)
    (tr : Std.Array U8 64#usize) (v : Slice U32) {s : KeyPiece} (hv : IsPiece v.val s) :
    let f := T.prf (bytes seed.val) (ascii "dealing") (bytes tr.val)
    keys.Dealing.draw seed tr v ⦃ d => IsDealing d
      (fun j => if j.val < 3 then drawn f j else s - drawn f 0 - drawn f 1 - drawn f 2)
      fun n => Mldsa.read f (Rule.modq.place f 0 8448 + 32 * n) 32 ⦄ := by
  intro f
  have h4 := parties
  have serves : Rule.modq.Serves f 0 (3 * 2816) := hT.dealing _ _ (by simp) (by simp)
  obtain ⟨lv, v1, v2⟩ := isPiece_iff.1 hv
  unfold keys.Dealing.draw
  step as ⟨p, ep⟩
  step as ⟨x, ex⟩
  step with hT.prf seed p x (by simp [Brief, ep]) (by simp [Brief, ex]) as ⟨st, g⟩
  rw [show bytes p.val = ascii "dealing" by rw [ep]; rfl, show bytes x.val = bytes tr.val by rw [ex]; simp] at g
  step as ⟨n0, m0⟩
  step as ⟨z0, y0⟩
  step as ⟨n1, m1⟩
  step as ⟨z1, y1⟩
  step as ⟨n2, m2⟩
  step as ⟨z2, y2⟩
  step as ⟨n3, m3⟩
  step as ⟨z3, y3⟩
  step as ⟨three', e3⟩
  have len (z : alloc.vec.Vec U32) (n : Usize) (y : z.val = List.replicate n.val 0#u32) (m : n.val = 2816) :
      z.val.length = 2816 := by rw [y, List.length_replicate, m]
  step with three_pieces hT st three' (by omega) g serves (Std.Array.make 4#usize [z0, z1, z2, z3]) (fun j hj => by
    interval_cases j
    exacts [len z0 n0 y0 m0, len z1 n1 y1 m1, len z2 n2 y2 m2, len z3 n3 y3 m3]) as ⟨st1, a7, g1, l7, h7⟩
  step as ⟨n5, m5⟩
  have small (j : ℕ) (hj : j < 3) (i : ℕ) (hi : i < 2816) : ((a7.val[j]!).val[i]!).val < q := by
    rw [h7 j hj i hi]; exact serves.lt (by omega)
  have vs (i : ℕ) (hi : i < 2816) : (v.val[i]!).val < q := by
    by_cases c : i < 1280
    · rw [v1 ⟨i, c⟩]; exact ZMod.val_lt _
    · have := v2 ⟨i - 1280, by omega⟩
      rw [show 1280 + (i - 1280) = i by omega] at this
      rw [this]; exact ZMod.val_lt _
  step with last_piece n5 m5 v a7 lv l7 vs small as ⟨a8, same, l8, h8⟩
  refine spec_bind (four_keys _ Prod.mk st1 _ g1 (fun j it it' s a e => by simp [keys.Dealing.draw_loop2.body, e])
    fun it it' s a e => by simp [keys.Dealing.draw_loop2.body, e]) ?_
  rintro _ ⟨st2, a9, rfl, g2, h9⟩
  step with pair_rows st2 (.repeat 4#usize (.repeat 4#usize (.repeat 32#usize 0#u8))) g2 (fun x hx y hy => by
    rw [if_neg (by simp)]; interval_cases x <;> interval_cases y <;> rfl) as ⟨st3, a10, g3, h10⟩
  refine spec_bind (four_keys _ (fun _ a => a) st3 _ g3 (fun j it it' s a e => by simp [keys.Dealing.draw_loop4.body, e])
    fun it it' s a e => by simp [keys.Dealing.draw_loop4.body, e]) ?_
  rintro _ ⟨st4, a11, rfl, -, h11⟩
  refine (spec_ok _).2 ⟨fun j => isPiece_iff.2 ?_, fun j hj => ⟨h9 j hj,
    (h11 j hj).trans (congrArg (Mldsa.read f · 32) (by simp only [f]; omega))⟩, fun x hx y hy => ?_⟩
  · have cast (j) (hj : j < 3) (i) (hi : i < 2816) :
        ((Rule.modq.kept f 0 (2816 * j + i) : ℕ) : Fq).val = Rule.modq.kept f 0 (2816 * j + i) :=
      ZMod.val_cast_of_lt (serves.lt (by omega))
    dsimp only
    split_ifs with c
    · rw [same _ c]
      refine ⟨l7 _ j.isLt, fun i => ?_, fun i => ?_⟩ <;> have := i.isLt
      · rw [h7 _ c _ (by omega), drawn, cast _ c _ (by omega)]
      · rw [h7 _ c _ (by omega), drawn]; dsimp only; rw [Nat.add_assoc (2816 * j.val), cast _ c _ (by omega)]
    · rw [show j.val = 3 by omega]
      refine ⟨l8, fun i => ?_, fun i => ?_⟩ <;> have := i.isLt
      · refine Nunatak.val_of_cast (h8 _ (by omega)).1 ?_
        rw [(h8 _ (by omega)).2, v1, h7 0 (by omega) _ (by omega), h7 1 (by omega) _ (by omega), h7 2 (by omega) _ (by omega),
          ZMod.natCast_zmod_val]; rfl
      · refine Nunatak.val_of_cast (h8 _ (by omega)).1 ?_
        rw [(h8 _ (by omega)).2, v2, h7 0 (by omega) _ (by omega), h7 1 (by omega) _ (by omega), h7 2 (by omega) _ (by omega),
          ZMod.natCast_zmod_val]; simp only [drawn, ← Nat.add_assoc]; rfl
  · refine (h10 x hx y hy).trans (if_congr (by simp) (congrArg (Mldsa.read f · 32) (by simp only [f]; omega)) rfl)

end Refine.Stateless.Stored
