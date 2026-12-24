import Refine.Freshet.Proof.Prepare.Label
import Refine.RangeKeys.Proof.Form
/-! # lot.rs: the forming of a lot and the opening of a key lot -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open ControlFlow
open Refine.Nilas (int IntsL)
open Refine.RangeKeys (get_set! list_ext! fq_get append_get! take_get! drop_get! rowsOf_row q_val turn_q turn_bits round_bits image_of
  put_body_spec put_pad_spec range_map_get cut_get cut_length sto)

theorem lot_splice {α : Type} [Inhabited α] {r r' t : List α} {p w : ℕ} (hl : r'.length = r.length) (hp : p + w ≤ r.length)
    (ht : t.length = w) (h : ∀ c, r'[c]! = if p ≤ c ∧ c < p + w then t[c - p]! else r[c]!) :
    r' = r.take p ++ t ++ r.drop (p + w) := by
  refine list_ext! (by simp; omega) fun c _ => ?_
  rw [h]
  simp only [append_get!, List.length_append, List.length_take, ht, min_eq_left (show p ≤ r.length by omega), drop_get!]
  split_ifs <;> try omega
  · rfl
  · rw [take_get! _ _ _ (by omega)]
  · exact congrArg (fun n : ℕ => r[n]!) (by omega)

/-- The coefficient that place c of slot u holds, among n slots. -/
def slotCoeff (n u c : ℕ) : ℕ := 256 * (c / 256 * n + u) + c % 256
theorem slotCoeff_eq {n u i j p c : ℕ} (h2 : 2 ≤ n) (h5 : n ≤ 5) (hu : u < n) (hj : j < 256) (hc : p ≤ c) :
    slotCoeff n u (c - p) = 256 * i + j ↔ u = i % n ∧ c = p + 256 * (i / n) + j := by
  unfold slotCoeff
  interval_cases n <;> omega
/-- The first k coefficients of x stand in the rows from place p on, and the other places are as in s. -/
def LotWritten (s : List (alloc.vec.Vec U32)) (p : ℕ) (x : IntsL) (k : ℕ) (r : Slice (alloc.vec.Vec U32)) : Prop :=
  r.val.length = s.length ∧ AllRed r.val ∧ ∀ u < s.length, (r.val[u]!).val.length = (s[u]!).val.length ∧ ∀ c : ℕ,
    (fq (r.val[u]!).val)[c]! = if p ≤ c ∧ slotCoeff s.length u (c - p) < k then ((int x.val (slotCoeff s.length u (c - p)) : ℤ) : Fq)
      else (fq (s[u]!).val)[c]!

theorem form_inner (s : List (alloc.vec.Vec U32)) (v : Slice (alloc.vec.Vec U32)) (p : Usize) (y : setting.Setting) (d : label.Drawn)
    (i : Usize) (hx : Small q 5 d.x1.val) (hi : i.val < 5) (hn : y.slots.val = s.length) (h2 : 2 ≤ s.length) (h5 : s.length ≤ 5)
    (hl : ∀ u < s.length, p.val + 256 * (i.val / s.length + 1) ≤ (s[u]!).val.length) (h : LotWritten s p d.x1 (256 * i.val) v) :
    lot.form_loop0_loop0 ⟨0#usize, 256#usize⟩ v p y d i ⦃ r => r.2 = (y, d) ∧ LotWritten s p d.x1 (256 * (i.val + 1)) r.1 ⦄ := by
  unfold lot.form_loop0_loop0
  refine index_loop _ (fun k r => LotWritten s p d.x1 (256 * i.val + k) r) _ 0#usize 256#usize v (by simp) h ?_ ?_
  · rintro j it it' r hj hn' ⟨l1, l2, l3⟩
    have hj' : j.val < 256 := hj
    unfold lot.form_loop0_loop0.body
    dsimp only
    simp only [hn', bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨z, hz⟩
    have ez : z.val = int d.x1.val (256 * i.val + j.val) := by
      rw [int, show (256 * i.val + j.val) / 256 = i.val by omega, show (256 * i.val + j.val) % 256 = j.val by omega, ← hc, hz]
    apply spec_bind (Refine.Mldsa.from_signed_spec z (ez ▸ hx _ (by omega)))
    intro w hw
    have hw' : (w.val : ℤ) = z.val % (q : ℕ) := hw
    have w1 : w.val < q := by rw [q_val] at hw' ⊢; omega
    have w2 : (w.val : Fq) = (z.val : Fq) := by rw [← Int.cast_natCast, hw', ZMod.intCast_mod]
    step as ⟨u, hu⟩
    rw [hn] at hu
    have lu : u.val < s.length := hu ▸ Nat.mod_lt _ (by omega)
    step as ⟨row, back, e1, e2⟩
    have er : row = r.val[u.val]! := by rw [e1, getElem!_pos]
    have lr : row.val.length = (s[u.val]!).val.length := er ▸ (l3 _ lu).1
    have := hl _ lu
    have : row.val.length ≤ Usize.max := row.property
    step as ⟨i3, h3⟩
    rw [hn] at h3
    step as ⟨i4, h4⟩
    step as ⟨i5, h5'⟩
    step as ⟨i6, h6⟩
    step as ⟨_, back1, _, e3⟩
    have es : (back (back1 w)).val = r.val.set u.val (row.set i6 w) := by rw [e2, e3]; simp
    refine ⟨_, rfl, by simp [es, l1], fun t ht => ?_, fun u' hu' => ?_⟩
    · rcases List.mem_or_eq_of_mem_set (es ▸ ht) with e | e
      · exact l2 t e
      · rw [e, alloc.vec.Vec.set_val_eq, er]; exact (l2.row _).set _ w1
    have key : ∀ c, p.val ≤ c → (slotCoeff s.length u' (c - p.val) = 256 * i.val + j.val ↔ u' = u.val ∧ c = i6.val) := fun c hc => by
      rw [h6, h5', h4, h3, hu]
      exact slotCoeff_eq h2 h5 hu' hj' hc
    rw [es, get_set! _ _ _ _ (by omega)]
    split
    · rename_i e
      subst e
      rw [alloc.vec.Vec.set_val_eq]
      refine ⟨by simp [lr], fun c => ?_⟩
      rw [fq_get, get_set! _ _ _ _ (by omega)]
      split
      · rename_i e
        have := (key c (by omega)).2 ⟨rfl, e⟩
        rw [if_pos ⟨by omega, by omega⟩, w2, ez, this]
      · rename_i e
        rw [← fq_get, er, (l3 _ lu).2]
        refine if_congr (and_congr_right fun a => ?_) rfl rfl
        have := key c a
        omega
    · rename_i e
      refine ⟨(l3 _ hu').1, fun c => ?_⟩
      rw [(l3 _ hu').2]
      refine if_congr (and_congr_right fun a => ?_) rfl rfl
      have := key c a
      omega
  · intro it it' r hn' hs
    unfold lot.form_loop0_loop0.body
    dsimp only
    simp only [hn', bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl, hs⟩

theorem form_outer (v : Slice (alloc.vec.Vec U32)) (p : Usize) (y : setting.Setting) {s : Setting} (hy : SettingIs y s) (d : label.Drawn)
    (t : Lot) (hx : Small q 5 d.x1.val) (ht : t.x.1 = intVec 5 d.x1.val) (hv : AllRed v.val) (hn : v.val.length = s.slots)
    (hz : ∀ r ∈ rowsOf v.val, cut r p.val s.width = .replicate s.width 0) :
    lot.form_loop0 ⟨0#usize, nilas.suite.L⟩ v p y d ⦃ r y' d' => y' = y ∧ d' = d ∧ AllRed r.val ∧
      rowsOf r.val = (rowsOf v.val).mapIdx fun u r => r.take p.val ++ t.atSlot s u ++ r.drop (p.val + s.width) ⦄ := by
  unfold lot.form_loop0
  have hL : nilas.suite.L.val = 5 := by simp [nilas.suite.L]
  obtain ⟨-, -, -, -, -, n2, n5, -, -, -, g1, -, g5, -⟩ := hy.ok.sizes
  have hw : s.width = 256 * s.groups := rfl
  have hz' : ∀ u < v.val.length, cut (fq (v.val[u]!).val) p.val s.width = .replicate s.width 0 := fun u hu =>
    hz _ (List.mem_map_of_mem (Refine.QuorumLock.get_mem hu))
  have hl : ∀ u < v.val.length, p.val + s.width ≤ (v.val[u]!).val.length := fun u hu => by
    have := congrArg List.length (hz' u hu)
    rw [cut_length, List.length_replicate, Refine.RangeKeys.fq_length] at this; omega
  refine index_loop _ (fun k r => r.2 = (y, d) ∧ LotWritten v.val p d.x1 (256 * k) r.1) _ 0#usize _ _ (by simp)
    ⟨rfl, rfl, hv, fun u _ => ⟨rfl, fun c => (if_neg (by simp)).symm⟩⟩ ?_ ?_
  · rintro i it it' ⟨r, _, _⟩ hi hn' ⟨⟨⟩, h⟩
    unfold lot.form_loop0.body
    dsimp only
    simp only [hn', bind_tc_ok]
    have : i.val / v.val.length < s.groups := by rw [hn]; exact Nat.div_lt_of_lt_mul (by omega)
    apply spec_bind (form_inner v.val r p y d i hx (hL ▸ hi) (hy.slots.trans hn.symm) (by omega) (by omega)
      (fun u hu => by have := hl u hu; omega) h)
    rintro ⟨r', _, _⟩ ⟨⟨⟩, h'⟩
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl, h'⟩
  · rintro it it' ⟨r, _, _⟩ hn' ⟨⟨⟩, l1, l2, l3⟩
    unfold lot.form_loop0.body
    dsimp only at l1 l2 l3 ⊢
    simp only [hn', bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, rfl, rfl, l2, list_ext! (by simp [l1]) fun u hu => ?_⟩
    have hu' : u < v.val.length := by simpa [l1] using hu
    rw [getElem!_pos (List.mapIdx _ _) _ (by simpa using hu'), List.getElem_mapIdx, ← getElem!_pos (rowsOf v.val), rowsOf_row, rowsOf_row]
    refine lot_splice (by simpa using (l3 u hu').1) (by simpa using hl u hu') (by rw [Lot.atSlot, List.length_map, List.length_range]) fun c => ?_
    have m1 : (List.ofFn (modq t.x.1)).length = 1280 := List.length_ofFn
    have m2 : ∀ k < 1280, (List.ofFn (modq t.x.1))[k]! = ((int d.x1.val k : ℤ) : Fq) := fun k hk => by
      rw [getElem!_pos (List.ofFn _) _ (m1 ▸ hk), List.getElem_ofFn]; simp only [ht, modq, intVec]
    rw [(l3 u hu').2, hL, hn, Lot.atSlot]
    generalize List.ofFn (modq t.x.1) = m at m1 m2
    by_cases a : p.val ≤ c ∧ c < p.val + s.width
    · rw [if_pos a, range_map_get _ (by omega), ← slotCoeff]
      split
      · rw [m2 _ (by omega)]
      · have := cut_get (fq (v.val[u]!).val) p.val s.width (c - p.val) (by omega)
        rw [hz' u hu', show p.val + (c - p.val) = c by omega, getElem!_pos (List.replicate _ _) _ (by simp; omega),
          List.getElem_replicate] at this
        rw [← this, getElem!_neg m _ (by omega)]; rfl
    · rw [if_neg a, if_neg]
      rintro ⟨a1, a2⟩
      have := Nat.mul_le_mul_right s.slots (show s.groups ≤ (c - p.val) / 256 by omega)
      rw [slotCoeff] at a2; rw [Nat.mul_comm] at g5; omega

theorem weights_eq_ints (w : Std.Array I32 6#usize) (m : Fin 6) : weights w m = (ints w.val)[m.val]! := by
  have : m.val < w.val.length := by simp
  simp [weights, ints, this]
theorem wipe_lot_opening {N : Usize} (a : Std.Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ :=
  Refine.Nilas.array_zeroize_spec _ (h := ⟨fun _ => .ret trivial⟩) a
theorem wipe_lot_image (a : WordsK) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ :=
  Refine.Nilas.array_zeroize_spec _ (h := ⟨fun b => Refine.Nilas.array_zeroize_spec _ (h := ⟨fun _ => .ret trivial⟩) b⟩) a
theorem lot_seed_len : shape.SEED_LEN = ok 51#usize := by
  refine Refine.RangeKeys.eq_ok ?_
  have : shape.SEED.val = 17 := by simp [shape.SEED]
  unfold shape.SEED_LEN
  step as ⟨r, hr⟩
  scalar_tac

variable [X : Ext]
/-- The call writes the values of lot a at the slots over zeros, from place p on. -/
@[step] theorem form_spec (U : At X O grp g) {x : shape.Shape} (hx : (shapeOf x).Fits g) (sid : A64) (i : U8) (a : Usize) (seed : Slice U8)
    (rows : Slice (alloc.vec.Vec U32)) (p : Usize) (h : Short seed.val) (hr : AllRed rows.val) (hn : rows.val.length = g.s.slots)
    (hz : ∀ r ∈ rowsOf rows.val, cut r p.val g.s.width = .replicate g.s.width 0) :
    lot.form grp x sid i a seed rows p ⦃ y rows' => let t := form O g (shapeOf x) (bytes sid.val) i.val a.val (bytes seed.val)
      bytes y.body.val = t.body ∧ bytes y.digest.val = t.digest ∧ bytes y.drawn.bytes.val = t.op ∧ Red y.drawn.values.val ∧
      y.drawn.values.val.length = 17 ∧ fq y.drawn.values.val = t.vals ∧
      y.body.val.length = (if a.val < (shapeOf x).keyLots then 4416 else 192 * g.s.bits) ∧ AllRed rows'.val ∧
      rowsOf rows'.val = (rowsOf rows.val).mapIdx fun u r => r.take p.val ++ t.atSlot g.s u ++ r.drop (p.val + g.s.width) ⦄ := by
  unfold lot.form
  have hs := U.group.setting
  have big := usize_big
  have hK : nilas.suite.K.val = 6 := by simp [nilas.suite.K]
  step with key_lots_spec U.wide U.group hx as ⟨ks, hks⟩
  generalize ht : form O g (shapeOf x) (bytes sid.val) i.val a.val (bytes seed.val) = t
  simp only [form, ← hks] at ht
  by_cases c : a.val < ks.val
  · have w1 : weights setting.KEY_FIRST = ![1, 7, 0, 0, 0, 0] := by unfold setting.KEY_FIRST; decide
    have w2 : weights setting.KEY_SECOND = ![1, 3, 0, 0, 0, 0] := by unfold setting.KEY_SECOND; decide
    rw [if_pos c] at ht
    rw [if_pos (by scalar_tac)]
    simp only [bind_tc_ok, uncurry_apply_pair]
    step with label_draw_spec U.runs U.wide sid i a seed setting.KEY_FIRST setting.KEY_SECOND h (by rw [w1]; decide)
      (by rw [w2]; decide) as ⟨d, m1, m2, d1, d2, d3, d4, d5⟩
    rw [w1, w2] at d1 d2 d5
    step with form_outer rows p _ hs d t m1 (by rw [← ht, ← d1]) hr hn hz as ⟨r, y', d', e1, e2, r1, r2⟩
    subst e1 e2
    step with image_of _ _ _ _ U.group.a m1 m2 as ⟨w, a1, a2⟩
    simp only [if_true]
    apply spec_bind (Pₘ := fun y : WordsK × alloc.vec.Vec U8 × A64 => bytes y.2.1.val = t.body ∧ bytes y.2.2.val = t.digest)
    · step with Refine.RangeKeys.seed_bytes_spec _ 0#usize (by rwa [deref_val]) (by rw [deref_val, d4]; simp) as ⟨op, hop⟩
      have eo : bytes op.to_slice.val = seedBytes (fq d'.values.val) := by
        rw [to_slice_val, hop, deref_val, cut, List.drop_zero, List.take_of_length_le (by simp [d4])]
      simp only [lift, bind_tc_ok]
      step with label_commit_spec U.runs U.wide sid i a op.to_slice (by simp [Short]) as ⟨cm, pad, c1, c2⟩
      step with wipe_lot_opening
      step with turn_q pad w 0#u16 c1 a1 (by simp) as ⟨sum, b1, b2⟩
      step with put_body_spec (alloc.vec.Vec.new U8) sum.to_slice _ nilas.vector.Q_BITS hK (by simp [nilas.vector.Q_BITS]) (by simp)
        (by rwa [to_slice_val]) (by simp; omega) as ⟨body, hb⟩
      rw [hb, to_slice_val, b2, ← ht, ← d5, ← eo, ← c2, ← d1, a2]; simp [rot_zero]
    rintro ⟨_, body, cm⟩ ⟨eb, ec⟩
    step with wipe_lot_image
    refine ⟨eb, ec, by rw [← ht, d2], d3, d4, by rw [← ht, d5], ?_, r1, r2⟩
    rw [← hks, if_pos c, ← bytes_length, eb, ← ht, bodyBytes, bitPack, List.length_ofFn]
  · have w1 : weights setting.NONCE_FIRST = ![1, 7, 49, 346, 519, 0] := by unfold setting.NONCE_FIRST; decide
    have w2 : weights grp.setting.nonce_second = ![1, 7, 49, (g.s.last : ℤ), 0, 0] := funext fun m => by
      rw [weights_eq_ints, hs.second]; fin_cases m <;> rfl
    have l1 : g.s.last ≤ 160 := by unfold Setting.last; split_ifs <;> omega
    have b0 : 1 ≤ grp.setting.bits.val ∧ grp.setting.bits.val ≤ 23 := by
      have := hs.ok.sizes.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have := hs.bits; omega
    rw [if_neg c, ← hs.bits] at ht
    rw [if_neg (by scalar_tac)]
    simp only [bind_tc_ok, uncurry_apply_pair]
    step with label_draw_spec U.runs U.wide sid i a seed setting.NONCE_FIRST grp.setting.nonce_second h (by rw [w1]; decide)
      (fun m => by rw [w2]; fin_cases m <;> simp; omega) as ⟨d, m1, m2, d1, d2, d3, d4, d5⟩
    rw [w1, w2] at d1 d2 d5
    step with form_outer rows p _ hs d t m1 (by rw [← ht, ← d1]) hr hn hz as ⟨r, y', d', e1, e2, r1, r2⟩
    subst e1 e2
    step with image_of _ _ _ _ U.group.a m1 m2 as ⟨w, a1, a2⟩
    simp only [lift, bind_tc_ok, Bool.false_eq_true, if_false, bind_assoc_eq]
    step with label_cover_spec U.runs U.wide sid i a d'.bytes.to_slice _ (by simp [Short]) b0.1 b0.2 as ⟨pad, c1, c2⟩
    step with round_bits w _ b0.1 b0.2 a1 as ⟨w', a3, a4⟩
    step with turn_bits pad w' 0#u16 _ b0.1 b0.2 a3 (by simp) as ⟨sum, b1, b2⟩
    step with put_pad_spec (alloc.vec.Vec.new U8) sum.to_slice _ _ hK b0.1 b0.2 (by simp) (by rwa [to_slice_val]) (by simp; omega)
      as ⟨body, hb⟩
    step with wipe_lot_image
    have eb : bytes body.val = t.body := by
      rw [hb, to_slice_val, b2, ← ht, ← d2, ← to_slice_val d'.bytes, ← c2, ← d1, a4, a2]; simp [rot_zero]
    refine ⟨eb, by rw [← ht]; exact Refine.RangeKeys.bytes_zeros' _, by rw [← ht, d2], d3, d4, by rw [← ht, d5], ?_, r1, r2⟩
    rw [← hks, if_neg c, ← bytes_length, eb, ← ht, padBytes, bitPack, List.length_ofFn, hs.bits]; omega

@[step] theorem open_key_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (a : Usize) (ds op : Slice U8) (sum : WordsK)
    (hd : 64 * (a.val + 1) ≤ ds.val.length) (ho : 51 ≤ op.val.length) (hs : Within q 6 sum.val) :
    lot.open_key sid i a ds op sum ⦃ r y => let o := (bytes op.val).take 51; let c := commit O (bytes sid.val) i.val a.val o
      Within q 6 y.val ∧ modQ 6 y.val = modQ 6 sum.val - c.2 ∧
      r = if SeedsFit o ∧ cut (bytes ds.val) (64 * a.val) 64 = c.1 then .Ok () else .Err .Opening ⦄ := by
  unfold lot.open_key
  have hm : lot.MINUS.val = 256 := by simp [lot.MINUS]
  have : ds.val.length ≤ Usize.max := ds.property
  obtain ⟨s, e, s1, s2⟩ := spec_imp_exists (sto op 51#usize ho)
  simp only [lot_seed_len, e, bind_tc_ok]
  have es : bytes s.val = (bytes op.val).take 51 := by rw [s1, bytes_take]; rfl
  step with label_commit_spec hX hw sid i a s (by rw [Short, s2]; simp) as ⟨d, pad, c1, c2⟩
  step with turn_q sum pad lot.MINUS hs c1 (by omega) as ⟨y, y1, y2⟩
  rw [hm, Refine.RangeKeys.rot_half, ← sub_eq_add_neg] at y2
  step as ⟨b, hb⟩
  rw [← es, ← c2]
  split
  · step as ⟨j, hj⟩
    step with Refine.RangeKeys.digest_at_spec as ⟨t, ht⟩
    rw [hj] at ht
    split
    · exact (WP.spec_ok _).2 ⟨y1, y2, (if_pos ⟨hb.1 ‹_›, ht.1 ‹_›⟩).symm⟩
    · exact (WP.spec_ok _).2 ⟨y1, y2, (if_neg fun c => ‹¬ t = true› (ht.2 c.2)).symm⟩
  · exact (WP.spec_ok _).2 ⟨y1, y2, (if_neg fun c => ‹¬ b = true› (hb.2 c.1)).symm⟩

end Refine.Freshet.Prepare
