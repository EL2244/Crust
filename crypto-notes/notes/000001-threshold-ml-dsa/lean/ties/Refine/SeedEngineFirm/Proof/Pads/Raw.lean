import Refine.SeedEngineFirm.Statement.Pads
import Refine.SeedEngineFirm.Proof.Loops
import Refine.SeedEngine.Proof.Pads.Start
import Refine.SeedEngine.Proof.Long
import Refine.SeedEngine.Proof.Hash
/-! # The blocks of the streams of pads -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256 pad)
open Refine.Mldsa (st read cshakeHead Gives)
open Start Reader

/-- The end of a block of KMAC after n bytes of input. -/
def closing (n : ℕ) : Bytes := [0, 1, 4] ++ List.replicate (132 - n) 0 ++ [0x80]
/-- KMACXOF256 on up to 132 bytes of input. -/
theorem kmac_short (key label x : Bytes) (hk : key.length = 32) (hx : x.length ≤ 132) (j : ℕ) : kmacXof256 key x label j =
    readByte (keccakF^[j / 136 + 1] (xorBlock (keyed label key) (x ++ closing x.length))) (j % 136) :=
  kmac_last key label x _ hk (by simp [closing]; omega) (fun H hH => by
    have : (H ++ (x ++ [0, 1])).length % 136 = x.length + 2 := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
    simp only [pad, this, closing]
    rw [if_neg (by omega), show 136 - (x.length + 2) - 2 = 132 - x.length by omega]; simp) j
namespace Pads

abbrev KeyBlock := Between [1, 136, 2, 1, 0] (List.replicate 99 0) 32
theorem keyed_spec (s : lanes.States) (b : Array U8 136#usize) (keys : Slice (Array U8 32#usize)) (a z : Usize) (haz : a.val ≤ z.val)
    (h4 : z.val ≤ a.val + 4) (hz : z.val ≤ keys.val.length) (hb : KeyBlock b) : firm.pads.keyed s b keys a z ⦃ s' b' => KeyBlock b' ∧
      Fed s s' (fun l => keyBlock (bytes (keys.val[a.val + l]!).val)) (z.val - a.val) ⦄ := by
  unfold firm.pads.keyed firm.pads.keyed_loop
  refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize) => a.val ≤ i ∧ KeyBlock q.2 ∧
    Fed s q.1 (fun l => keyBlock (bytes (keys.val[a.val + l]!).val)) (i - a.val)) _ _ _ _ haz ⟨le_rfl, hb, by simpa using Fed.zero _ _⟩ ?_ ?_
  · rintro i it it' ⟨s1, b1⟩ hi e ⟨h0, h1, h2⟩
    simp only [firm.pads.keyed_loop.body, e, bind_tc_ok]
    step as ⟨u, back, _, hu, hback⟩
    step as ⟨k, hk⟩
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨j, hj⟩
    step as ⟨s2, hs⟩
    have e' := h1.set (b' := back w) (w := k.val) (i := 5) rfl (by simp) (by rw [hback, hw, hv, to_slice_val])
    refine ⟨_, rfl, by omega, ⟨_, by simp, e'⟩, ?_⟩
    rw [show i.val + 1 - a.val = j.val + 1 by omega]
    refine (hj ▸ h2 : Fed s s1 _ j.val).next hs ?_
    rw [e', show a.val + j.val = i.val by omega, getElem!_pos keys.val _ (by omega), hk, keyBlock]
  · rintro it it' ⟨s1, b1⟩ e ⟨-, h1, h2⟩
    simp only [firm.pads.keyed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem named_spec (s : lanes.States) (b : Array U8 136#usize) (sets : Slice U32) (a z : Usize) (x y : Bytes) (hx : x.length = 64)
    (haz : a.val ≤ z.val) (h4 : z.val ≤ a.val + 4) (hz : z.val ≤ sets.val.length) (hb : Between x y 4 b) :
    firm.pads.named s b sets a z ⦃ s' b' => Between x y 4 b' ∧
      Fed s s' (fun l => x ++ le 4 (nats sets.val)[a.val + l]! ++ y) (z.val - a.val) ⦄ := by
  unfold firm.pads.named firm.pads.named_loop
  refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize) => a.val ≤ i ∧ Between x y 4 q.2 ∧
    Fed s q.1 (fun l => x ++ le 4 (nats sets.val)[a.val + l]! ++ y) (i - a.val)) _ _ _ _ haz ⟨le_rfl, hb, by simpa using Fed.zero _ _⟩ ?_ ?_
  · rintro i it it' ⟨s1, b1⟩ hi e ⟨h0, h1, h2⟩
    simp only [firm.pads.named_loop.body, e, bind_tc_ok]
    step as ⟨u, back, _, hu, hback⟩
    step as ⟨k, hk⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨w, hw⟩
    step as ⟨j, hj⟩
    step as ⟨s2, hs⟩
    have e' := h1.set (b' := back w) (w := (core.num.U32.to_le_bytes k).val) (i := 64) hx (by simp) (by rw [hback, hw, to_slice_val])
    refine ⟨_, rfl, by omega, ⟨_, by simp, e'⟩, ?_⟩
    rw [show i.val + 1 - a.val = j.val + 1 by omega]
    refine (hj ▸ h2 : Fed s s1 _ j.val).next hs ?_
    rw [e', show a.val + j.val = i.val by omega, nats_get _ _ (by omega), u32_to_le, hk]
  · rintro it it' ⟨s1, b1⟩ e ⟨-, h1, h2⟩
    simp only [firm.pads.named_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem lay_spec (s : lanes.States) (l : Usize) (x : Slice U8) (hl : l.val < 4) (hx : x.val.length = 136) :
    firm.pads.lay s l x ⦃ r => bytes r.val = read (readByte (side s l.val)) 0 136 ⦄ := by
  unfold firm.pads.lay firm.pads.lay_loop
  have hw := words_val
  refine index_loop _ (fun k (o : Slice U8) => o.val.length = 136 ∧ (bytes o.val).take (8 * k) = read (readByte (side s l.val)) 0 (8 * k))
    _ _ _ _ (by simp) ⟨hx, by simp [Refine.Mldsa.read]⟩ ?_ ?_
  · rintro w it it' o hw' e ⟨h1, h2⟩
    simp only [firm.pads.lay_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s1, back, hs1, hs1', hb⟩
    step as ⟨z, hz⟩
    step as ⟨i3, hi3⟩
    have hx : bytes (core.num.U64.to_le_bytes i3).val = read (readByte (side s l.val)) (8 * w.val) 8 := by
      rw [← side_bytes s l.val w.val (by omega), hi3, hz, getElem!_pos s.words.val _ (by simp; omega), getElem!_pos _ l.val (by simp; omega)]
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s3, hs3⟩
    have hn : (bytes s3.val).length = 8 := by simp [hs3]
    refine ⟨_, rfl, by rw [hb, Slice.setSlice!_val, put_length _ _ _ (by simp at hn; omega), h1], ?_⟩
    rw [hb, Slice.setSlice!_val, put_bytes, hi, show 8 * (w.val + 1) = 8 * w.val + (bytes s3.val).length by omega, put_take _ _ _ (by simp at hn ⊢; omega), h2, hn,
      read_add, hs3, to_slice_val, hx, Nat.zero_add]
  · rintro it it' p e ⟨h1, h2⟩
    simp only [firm.pads.lay_loop.body, e, bind_tc_ok]
    rw [hw, List.take_of_length_le (by simp [h1])] at h2
    exact (spec_ok _).2 ⟨_, rfl, h2⟩
/-- The vector has n blocks, and its first k are those of t. -/
def Begun (t : Tape) (n k : ℕ) (v : alloc.vec.Vec U8) : Prop := v.val.length = 136 * n ∧ (bytes v.val).take (136 * k) = read t 0 (136 * k)
theorem lay_all_spec (W : Words64) (s : lanes.States) (x : Slice (alloc.vec.Vec U8)) (a z b : Usize) (t : ℕ → Tape) (n : ℕ) (haz : a.val ≤ z.val)
    (h4 : z.val ≤ a.val + 4) (hz : z.val ≤ x.val.length) (hb : b.val < n) (hn : n < 2 ^ 50)
    (h : ∀ l, a.val ≤ l → l < z.val → Begun (t l) n b.val x.val[l]! ∧ read (t l) (136 * b.val) 136 = read (readByte (side s (l - a.val))) 0 136) :
    firm.pads.lay_all s x a z b ⦃ r => r.val.length = x.val.length ∧ (∀ l, a.val ≤ l → l < z.val → Begun (t l) n (b.val + 1) r.val[l]!) ∧
      ∀ l, l < a.val ∨ z.val ≤ l → r.val[l]! = x.val[l]! ⦄ := by
  unfold firm.pads.lay_all firm.pads.lay_all_loop
  have hw := words_val
  have hm := usize_max W
  refine spec_mono (set_loop (·.val) _ (fun l v => Begun (t l) n (b.val + 1) v) (fun _ => True) a z x haz hz trivial ?_ ?_) fun r h => ⟨h.1, h.2.2⟩
  · intro l it it' y h1 h2 e hl _ hy
    obtain ⟨⟨k1, k2⟩, k3⟩ := h _ h1 h2
    rw [← hy, getElem!_pos _ _ (by omega)] at k1 k2
    simp only [firm.pads.lay_all_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨v, back, hv, hback⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    have e2 : i2.val = 136 * b.val := by rw [hi2, hi1, hw]
    have e5 : i5.val = 136 * b.val + 136 := by rw [hi5, hi3, hi4, hw]; ring
    subst hv
    step as ⟨u, back1, hu, hu', hback1⟩
    step with lay_spec s i u (by omega) (by simp at hu'; omega) as ⟨u1, hu1⟩
    have hn : u1.val.length = 136 := by rw [← bytes_length, hu1, read_length]
    refine ⟨_, back1 u1, rfl, by rw [hback, Slice.set_val_eq], by rw [hback1, vec_setSlice, put_length _ _ _ (by omega), k1], ?_⟩
    rw [hback1, vec_setSlice, put_bytes, e2, show 136 * (b.val + 1) = 136 * b.val + (bytes u1.val).length by simp [hn]; ring,
      put_take _ _ _ (by simp; omega), k2, bytes_length, hn, read_add, Nat.zero_add, k3, hu1, hi]
  · intro it it' y e
    simp [firm.pads.lay_all_loop.body, e]
theorem squeezed_spec (W : Words64) (s : lanes.States) (x : alloc.vec.Vec (alloc.vec.Vec U8)) (a z n : Usize) (t : ℕ → Tape) (haz : a.val ≤ z.val)
    (h4 : z.val ≤ a.val + 4) (hx : x.val.length = a.val) (hz : z.val < 2 ^ 40) (hn : n.val < 2 ^ 50)
    (h : ∀ l, a.val ≤ l → l < z.val → ∀ j, t l j = readByte (keccakF^[j / 136 + 1] (side s (l - a.val))) (j % 136)) :
    firm.pads.squeezed s x a z n ⦃ _ r => r.val.length = z.val ∧ (∀ l < a.val, r.val[l]! = x.val[l]!) ∧
      ∀ l, a.val ≤ l → l < z.val → bytes (r.val[l]!).val = read (t l) 0 (136 * n.val) ⦄ := by
  unfold firm.pads.squeezed
  have hw := words_val
  have hm := usize_max W
  have first : firm.pads.squeezed_loop0 ⟨a, z⟩ x n ⦃ r => ∃ l, r.val = x.val ++ l ∧
      List.Forall₂ (fun (v : alloc.vec.Vec U8) _ => v.val.length = 136 * n.val) l (List.range' a.val (z.val - a.val)) ⦄ := by
    unfold firm.pads.squeezed_loop0
    refine spec_mono (push_loop (·.val) _ (fun _ v => v.val.length = 136 * n.val) (fun _ _ => True) a z x haz trivial ?_ ?_) fun r h => h.2
    · intro i it it' y _ hi e hl _
      simp only [firm.pads.squeezed_loop0.body, e, bind_tc_ok]
      step as ⟨i0, h0⟩
      step as ⟨i1, h1⟩
      step as ⟨v, hv, hv'⟩
      step as ⟨y1, hy⟩
      exact ⟨_, v, rfl, hy, by simp only [alloc.vec.Vec.length] at hv'; rw [hv', h1, h0, hw]⟩
    · intro it it' y e
      simp [firm.pads.squeezed_loop0.body, e]
  step with first as ⟨l, y, hy, hl⟩
  have ll : l.length = z.val - a.val := by simpa using hl.length_eq
  unfold firm.pads.squeezed_loop1
  refine index_loop _ (fun b (q : lanes.States × alloc.vec.Vec (alloc.vec.Vec U8)) => (∀ l < 4, side q.1 l = keccakF^[b] (side s l)) ∧
    q.2.val.length = z.val ∧ (∀ l < a.val, q.2.val[l]! = x.val[l]!) ∧ ∀ l, a.val ≤ l → l < z.val → Begun (t l) n.val b q.2.val[l]!)
    _ _ _ _ (by simp) ⟨by simp, by simp [hy]; omega, fun j hj => by simp [hy, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (hx ▸ hj)],
      fun j h1 h2 => ⟨?_, by simp [Refine.Mldsa.read]⟩⟩ ?_ ?_
  · have := (List.forall₂_iff_get.1 hl).2 (j - a.val) (by omega) (by simp; omega)
    rw [getElem!_pos _ _ (by simp [hy]; omega)]
    simpa [hy, List.getElem_append_right (show x.val.length ≤ j by omega), hx] using this
  · rintro b it it' ⟨s1, y1⟩ hb e ⟨h1, h2, h3, h5⟩
    dsimp only at h1 h2 h3 h5
    simp only [firm.pads.squeezed_loop1.body, e, bind_tc_ok]
    step as ⟨s2, hs⟩
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with lay_all_spec W s2 y1.slice a z b t n.val haz h4 h2.ge hb hn (fun j k1 k2 => ⟨h5 j k1 k2, read_congr fun k hk => by
      rw [h j k1 k2, hs _ (by omega), h1 _ (by omega), show (136 * b.val + k) / 136 = b.val by omega, show (136 * b.val + k) % 136 = 0 + k by omega,
        Function.iterate_succ_apply']⟩) as ⟨r, r1, r2, r3⟩
    exact ⟨_, rfl, fun j hj => by rw [hs j hj, h1 j hj, Function.iterate_succ_apply'], r1.trans h2,
      fun j hj => (r3 j (.inl hj)).trans (h3 j hj), r2⟩
  · rintro it it' ⟨s1, y1⟩ e ⟨-, h2, h3, h5⟩
    simp only [firm.pads.squeezed_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2, h3, fun j k1 k2 => ?_⟩
    obtain ⟨k3, k4⟩ := h5 j k1 k2
    rwa [List.take_of_length_le (by rw [bytes_length, k3])] at k4
/-- The sponges start after the label, and the block of input holds x, a set and y. -/
structure Ready (p : firm.pads.Pass) (label x y : Bytes) : Prop where
  start : st p.start = absorb 136 (cshakeHead kmacName label)
  block : Between x (y ++ closing (68 + y.length)) 4 p.block
/-- The stream of key number l. -/
def tapeOf (keys : Slice (Array U8 32#usize)) (sets : Slice U32) (label x y : Bytes) (l : ℕ) : Tape :=
  kmacXof256 (bytes (keys.val[l]!).val) (x ++ le 4 (nats sets.val)[l]! ++ y) label
theorem group_spec (W : Words64) (p : firm.pads.Pass) (keys : Slice (Array U8 32#usize)) (sets : Slice U32) (k n : Usize)
    (v : alloc.vec.Vec (alloc.vec.Vec U8)) {label x y : Bytes} (hp : Ready p label x y) (hk : KeyBlock p.key) (hx : x.length = 64) (hy : y.length ≤ 64)
    (h1 : keys.val.length ≤ sets.val.length) (h2 : keys.val.length < 2 ^ 32) (h3 : 4 * k.val < keys.val.length) (hv : v.val.length = 4 * k.val)
    (hn : n.val < 2 ^ 50) : firm.pads.Pass.group p keys sets k n v ⦃ p' r => Ready p' label x y ∧ KeyBlock p'.key ∧
      r.val.length = min keys.val.length (4 * (k.val + 1)) ∧ (∀ l < 4 * k.val, r.val[l]! = v.val[l]!) ∧
      ∀ l, 4 * k.val ≤ l → l < r.val.length → bytes (r.val[l]!).val = read (tapeOf keys sets label x y l) 0 (136 * n.val) ⦄ := by
  unfold firm.pads.Pass.group
  have h4 := lanes_val
  have hm := usize_max W
  step as ⟨a, ha⟩
  rw [h4] at ha
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨z, hz⟩
  have ez : z.val = min keys.val.length (4 * (k.val + 1)) := by scalar_tac
  step as ⟨s, hs⟩
  step with keyed_spec s p.key keys a z (by omega) (by omega) (by omega) hk as ⟨s1, b1, k1, k2⟩
  step as ⟨s2, hs2⟩
  step with named_spec s2 p.block sets a z x _ hx (by omega) (by omega) (by omega) hp.block as ⟨s3, b3, k3, k4⟩
  step with squeezed_spec W s3 v a z n (tapeOf keys sets label x y) (by omega) (by omega) (by omega) (by omega) hn (fun l l1 l2 j => by
    rw [tapeOf, kmac_short _ _ _ (by simp) (by simp; omega), k4 _ (by omega), if_pos (by omega), hs2 _ (by omega), k2 _ (by omega),
      if_pos (by omega), hs _ (by omega), hp.start]
    dsimp only
    rw [show a.val + (l - a.val) = l by omega, keyed,
      show (x ++ le 4 (nats sets.val)[l]! ++ y).length = 68 + y.length by simp; omega, List.append_assoc _ y]) as ⟨s4, r, r1, r2, r3⟩
  exact ⟨⟨hp.start, k3⟩, k1, by omega, fun l hl => r2 l (by omega), fun l l1 l2 => r3 l (by omega) (by omega)⟩
theorem all_spec (W : Words64) (p : firm.pads.Pass) (keys : Slice (Array U8 32#usize)) (sets : Slice U32) (n : Usize) {label x y : Bytes}
    (hp : Ready p label x y) (hk : p.key = Array.repeat 136#usize 0#u8) (hx : x.length = 64) (hy : y.length ≤ 64)
    (h1 : keys.val.length ≤ sets.val.length) (h2 : keys.val.length < 2 ^ 32) (hn : n.val < 2 ^ 50) :
    firm.pads.Pass.all p keys sets n ⦃ r p' => Ready p' label x y ∧ r.val.length = keys.val.length ∧
      ∀ l < keys.val.length, bytes (r.val[l]!).val = read (tapeOf keys sets label x y l) 0 (136 * n.val) ⦄ := by
  unfold firm.pads.Pass.all
  have h4 := lanes_val
  step as ⟨s, back, _, hs, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨c, hc⟩
  have main : firm.pads.Pass.all_loop ⟨0#usize, c⟩ { p with key := back s2 } keys sets n (alloc.vec.Vec.with_capacity _ keys.len) ⦃ p' r =>
      Ready p' label x y ∧ r.val.length = keys.val.length ∧
      ∀ l < keys.val.length, bytes (r.val[l]!).val = read (tapeOf keys sets label x y l) 0 (136 * n.val) ⦄ := by
    unfold firm.pads.Pass.all_loop
    have ec : c.val = (keys.val.length + 3) / 4 := by rw [hc, h4]; simp
    refine index_loop _ (fun k (q : firm.pads.Pass × alloc.vec.Vec (alloc.vec.Vec U8)) => Ready q.1 label x y ∧ KeyBlock q.1.key ∧
      q.2.val.length = min keys.val.length (4 * k) ∧
      ∀ l < q.2.val.length, bytes (q.2.val[l]!).val = read (tapeOf keys sets label x y l) 0 (136 * n.val)) _ _ _ _ (by simp)
      ⟨⟨hp.start, hp.block⟩, ⟨List.replicate 32 0, by simp, by dsimp only; rw [hback, hs2, hs1, hk, key_block, keyBlock]⟩, by simp, by simp⟩ ?_ ?_
    · rintro k it it' ⟨q, v⟩ hk e ⟨k1, k2, k3, k4⟩
      dsimp only at k1 k2 k3 k4
      simp only [firm.pads.Pass.all_loop.body, e, bind_tc_ok]
      step with group_spec W q keys sets k n v k1 k2 hx hy h1 h2 (by omega) (by omega) hn as ⟨q1, r, r1, r2, r3, r4, r5⟩
      refine ⟨_, rfl, r1, r2, r3, fun l hl => ?_⟩
      by_cases c : l < 4 * k.val
      · dsimp only; rw [r4 l c]; exact k4 l (by omega)
      · exact r5 l (by omega) hl
    · rintro it it' ⟨q, v⟩ e ⟨k1, -, k3, k4⟩
      simp only [firm.pads.Pass.all_loop.body, e, bind_tc_ok]
      dsimp only at k3 k4
      exact (spec_ok _).2 ⟨_, rfl, k1, by omega, fun l hl => k4 l (by omega)⟩
  step with main as ⟨q, r, r1, r2, r3⟩
  exact spec_bind (wipe_bytes q.key) fun _ _ => (spec_ok _).2 ⟨⟨r1.start, r1.block⟩, r2, r3⟩

end Pads
end Refine.SeedEngineFirm.Proof
