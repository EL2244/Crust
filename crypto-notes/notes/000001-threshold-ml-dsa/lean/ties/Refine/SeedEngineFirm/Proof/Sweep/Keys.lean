import Refine.SeedEngineFirm.Proof.Sweep.Kit
import Refine.SeedEngine.Proof.Pieces.Sinks
/-! # The keys of the streams, and the blocks that a pass reads -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Reader

theorem keys_in (seeds : alloc.vec.Vec (Array U8 32#usize)) (these : Slice Usize) (s : lanes.States) (key : Array U8 136#usize) (A : State)
    (h4 : these.val.length ≤ 4) (ha : ∀ a ∈ these.val, a.val < seeds.val.length) (hs : ∀ l < 4, side s l = A)
    (hk : ∃ x, x.length = 32 ∧ bytes key.val = keyBlock x) : firm.sweep.derive_loop0 ⟨0#usize, these.len⟩ seeds these s key ⦃ r _ =>
      ∀ l < these.val.length, side r l = xorBlock A (keyBlock (bytes (seeds.val[(these.val[l]!).val]!).val)) ⦄ := by
  unfold firm.sweep.derive_loop0
  refine index_loop _ (fun k (q : lanes.States × Array U8 136#usize) => (∃ x, x.length = 32 ∧ bytes q.2.val = keyBlock x) ∧
    ∀ l < 4, side q.1 l = if l < k then xorBlock A (keyBlock (bytes (seeds.val[(these.val[l]!).val]!).val)) else A) _ _ _ _ (by simp)
    ⟨hk, by simpa using hs⟩ ?_ ?_
  · rintro l it it' ⟨r, b⟩ hl e ⟨⟨x, hx, h1⟩, h2⟩
    have hl : l.val < these.val.length := hl
    dsimp only at h1 h2
    simp only [firm.sweep.derive_loop0.body, e, bind_tc_ok]
    step as ⟨s1, back, hs1, hs1', hb⟩
    refine spec_bind (at_slice these l hl) fun i hi => spec_bind (cell_spec seeds i (hi ▸ get_of_all ha hl)) fun y hy => ?_
    step as ⟨s2, hs2⟩
    step as ⟨s3, hs3⟩
    have e1 : bytes (back s3).val = keyBlock (bytes (seeds.val[(these.val[l.val]!).val]!).val) := by
      rw [hb, put_mid _ x _ _ s3.val 5 h1 rfl (by simp [hs3, hs2, hx]), hs3, hs2, to_slice_val, hy, hi]
      rfl
    step with states_absorb_spec r l (back s3) (by omega) as ⟨r1, hr1⟩
    refine ⟨_, rfl, ⟨_, by simp, e1⟩, fun y hy => ?_⟩
    rw [hr1 y hy, h2 y hy, e1]
    by_cases c : y = l.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), c]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, b⟩ e ⟨h1, h2⟩
    simp only [firm.sweep.derive_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by rw [h2 l (by omega), if_pos (by simpa using hl)]⟩
theorem sets_in (sets : alloc.vec.Vec U32) (these : Slice Usize) (s : lanes.States) (input : Array U8 136#usize) (setup rid : Bytes)
    (h4 : these.val.length ≤ 4) (ha : ∀ a ∈ these.val, a.val < sets.val.length) (hl : setup.length = 64)
    (hk : ∃ x, x.length = 4 ∧ bytes input.val = inputBlock setup x rid) : firm.sweep.derive_loop1 ⟨0#usize, these.len⟩ sets these s input ⦃ r =>
      ∀ l < these.val.length, side r l = xorBlock (side s l) (inputBlock setup (le 4 (sets.val[(these.val[l]!).val]!).val) rid) ⦄ := by
  unfold firm.sweep.derive_loop1
  refine index_loop _ (fun k (q : lanes.States × Array U8 136#usize) => (∃ x, x.length = 4 ∧ bytes q.2.val = inputBlock setup x rid) ∧
    ∀ l < 4, side q.1 l = if l < k then xorBlock (side s l) (inputBlock setup (le 4 (sets.val[(these.val[l]!).val]!).val) rid) else side s l)
    _ _ _ _ (by simp) ⟨hk, by simp⟩ ?_ ?_
  · rintro l it it' ⟨r, b⟩ hl' e ⟨⟨x, hx, h1⟩, h2⟩
    have hl' : l.val < these.val.length := hl'
    dsimp only at h1 h2
    simp only [firm.sweep.derive_loop1.body, e, bind_tc_ok]
    step as ⟨s1, back, hs1, hs1', hb⟩
    refine spec_bind (at_slice these l hl') fun i hi => spec_bind (cell_spec sets i (hi ▸ get_of_all ha hl')) fun y hy => ?_
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s3, hs3⟩
    have e1 : bytes (back s3).val = inputBlock setup (le 4 (sets.val[(these.val[l.val]!).val]!).val) rid := by
      rw [hb, put_mid _ x _ _ _ _ h1 hl (by simp [hs3, hx]), hs3, to_slice_val, u32_to_le, hy, hi]
      rfl
    step with states_absorb_spec r l (back s3) (by omega) as ⟨r1, hr1⟩
    refine ⟨_, rfl, ⟨_, by simp, e1⟩, fun y hy => ?_⟩
    rw [hr1 y hy, h2 y hy, e1]
    by_cases c : y = l.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), c]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, b⟩ e ⟨h1, h2⟩
    simp only [firm.sweep.derive_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by rw [h2 l (by omega), if_pos (by simpa using hl)]⟩
theorem key_out (s : lanes.States) (out : Slice (Array U8 64#usize)) (l : Usize) (hl : l.val < 4) (ha : l.val < out.val.length) :
    firm.sweep.derive_loop2_loop0 ⟨0#usize, 8#usize⟩ s out l ⦃ r o => r = s ∧ o.val.length = out.val.length ∧
      bytes (o.val[l.val]!).val = read (readByte (side s l.val)) 0 64 ∧ ∀ i ≠ l.val, o.val[i]! = out.val[i]! ⦄ := by
  unfold firm.sweep.derive_loop2_loop0
  refine index_loop _ (fun k (o : Slice (Array U8 64#usize)) => o.val.length = out.val.length ∧
    (bytes (o.val[l.val]!).val).take (8 * k) = read (readByte (side s l.val)) 0 (8 * k) ∧
    ∀ i ≠ l.val, o.val[i]! = out.val[i]!) _ _ _ _ (by simp) ⟨rfl, by simp [Refine.Mldsa.read], fun _ _ => rfl⟩ ?_ ?_
  · rintro w it it' o hw e ⟨h1, h2, h3⟩
    have hw' : w.val < 8 := by simpa using hw
    simp only [firm.sweep.derive_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨y, back0, hy, hb0⟩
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
    have ey : o.val[l.val]! = y := by rw [hy, getElem!_pos o.val _ (by omega)]
    refine ⟨_, rfl, by simp [hb0, h1], ?_, fun i hi => ?_⟩
    · rw [hb0, Slice.set_val_eq, get_set _ (by omega), if_pos rfl, hb, put_bytes, hi,
        show 8 * (w.val + 1) = 8 * w.val + (bytes s3.val).length by omega, put_take _ _ _ (by simp at hn ⊢; omega), ← ey, h2, hn,
        read_add, hs3, to_slice_val, hx, Nat.zero_add]
    · rw [← h3 i hi, hb0, Slice.set_val_eq, get_set _ (by omega), if_neg hi]
  · rintro it it' p e ⟨h1, h2, h3⟩
    simp only [firm.sweep.derive_loop2_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h3⟩
theorem keys_out (s : lanes.States) (out : Slice (Array U8 64#usize)) (here : Usize) (h4 : here.val ≤ 4) (ha : out.val.length = 4) :
    firm.sweep.derive_loop2 ⟨0#usize, here⟩ s out ⦃ _ o => o.val.length = 4 ∧ ∀ l < here.val, bytes (o.val[l]!).val = read (readByte (side s l)) 0 64 ⦄ := by
  unfold firm.sweep.derive_loop2
  refine index_loop _ (fun k (q : lanes.States × Slice (Array U8 64#usize)) => q.1 = s ∧ q.2.val.length = 4 ∧
    ∀ l < k, bytes (q.2.val[l]!).val = read (readByte (side s l)) 0 64) _ _ _ _ (by simp) ⟨rfl, ha, by simp⟩ ?_ ?_
  · rintro l it it' ⟨r, o⟩ hl e ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    simp only [firm.sweep.derive_loop2.body, e, bind_tc_ok]
    step with key_out r o l (by omega) (by omega) as ⟨r1, o1, e1, e2, e3, e4⟩
    refine ⟨_, rfl, e1, e2.trans h1, fun i hi => ?_⟩
    by_cases c : i = l.val
    · rw [c]; exact e3
    · rw [← h2 i (by omega)]; exact congrArg (fun z : Array U8 64#usize => bytes z.val) (e4 i c)
  · rintro it it' ⟨r, o⟩ e ⟨-, h1, h2⟩
    simp only [firm.sweep.derive_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem derive_spec {k : keys.Keys} (hk : Keyed k) {label : String} (start : Array U64 25#usize)
    (hs : st start = absorb 136 (cshakeHead (text "KMAC") (text label))) (nm : Array U8 64#usize) (these : Slice Usize) (h4 : these.val.length ≤ 4)
    (ha : ∀ a ∈ these.val, a.val < k.sets.val.length) (s : lanes.States) (out : Slice (Array U8 64#usize)) (ho : out.val.length = 4) :
    firm.sweep.derive k start nm these s out ⦃ _ o => o.val.length = 4 ∧
      ∀ l < these.val.length, bytes (o.val[l]!).val = streamKey label k (bytes nm.val) (these.val[l]!).val ⦄ := by
  unfold firm.sweep.derive
  step as ⟨k0, kb, hk0, hk0', hkb⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨n0, b1, hn0, hn0', hb1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  step as ⟨s6, b2, hs6, hs6', hb2⟩
  step as ⟨s7, hs7⟩
  step as ⟨s8, hs8⟩
  step as ⟨s9, b3, hs9, hs9', hb3⟩
  step as ⟨s10, hs10⟩
  step as ⟨s11, hs11⟩
  have e1 : bytes (b1 s5).val = bytes k.«name».val ++ List.replicate 4 0 ++ List.replicate 64 0 ++ List.replicate 4 0 := by
    rw [hb1, put_mid [] (List.replicate 64 0) (List.replicate 72 0) _ s5.val 0 (by decide +kernel) rfl (by simp [hs5, hs4]), hs5, hs4, to_slice_val]
    simp
  have e2 : bytes (b2 s8).val = bytes k.«name».val ++ List.replicate 4 0 ++ bytes nm.val ++ List.replicate 4 0 ++ [] := by
    rw [hb2, put_mid _ _ _ _ s8.val 68 e1 (by simp) (by simp [hs8, hs7]), hs8, hs7, to_slice_val, List.append_nil]
  have e3 : bytes (b3 s11).val = inputBlock (bytes k.«name».val) (List.replicate 4 0) (bytes nm.val) := by
    rw [hb3, put_mid _ _ _ _ s11.val 132 e2 (by simp) (by simp [hs11, hs10]), hs11, hs10, to_slice_val, inputBlock, List.append_nil,
      List.append_assoc _ (bytes nm.val), show bytes lanes.INPUT_TAIL.val = [0, 1, 0x04, 0x80] by unfold lanes.INPUT_TAIL; rfl]
  have e4 : bytes (kb s2).val = keyBlock (List.replicate 32 0) := by
    rw [hkb, put_mid [] (List.replicate 5 0) (List.replicate 131 0) _ s2.val 0 (by decide +kernel) rfl (by simp [hs2, hs1]), hs2, hs1, to_slice_val,
      show bytes lanes.KEY_HEAD.val = [1, 136, 2, 1, 0] by unfold lanes.KEY_HEAD; rfl]
    decide +kernel
  step with states_start_spec s start as ⟨r1, hr1⟩
  step with keys_in k.seeds these r1 (kb s2) _ h4 (hk.seeds ▸ ha) hr1 ⟨_, by simp, e4⟩ as ⟨r2, k2, hr2⟩
  step with permute_spec r2 as ⟨r3, hr3⟩
  step with sets_in k.sets these r3 (b3 s11) _ _ h4 ha (by simp) ⟨_, by simp, e3⟩ as ⟨r4, hr4⟩
  step with permute_spec r4 as ⟨r5, hr5⟩
  step with keys_out r5 out these.len h4 ho as ⟨r6, o1, ho1, ho2⟩
  refine spec_bind (wipe_bytes k2) fun _ _ => (spec_ok _).2 ⟨ho1, fun l hl => (ho2 l hl).trans (read_congr fun j hj => ?_)⟩
  have lt := get_of_all ha hl
  have es : (keyList k.seeds)[(these.val[l]!).val]! = bytes (k.seeds.val[(these.val[l]!).val]!).val := by
    rw [keyList, getElem!_pos _ _ (by rw [List.length_map, hk.seeds]; exact lt), List.getElem_map, getElem!_pos k.seeds.val _ (hk.seeds ▸ lt)]
  rw [prf, es, Gr.nats_at, kmac_132 _ _ _ (by simp) (by simp), hr5 l (by omega), hr4 l hl, hr3 l (by omega), hr2 l hl, hs, Nat.zero_add,
    Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), inputBlock, ← List.append_assoc]
  rfl

theorem lend_all {T : Type} {N : Usize} (a : Array T N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)) a ()
      ⦃ s back => s.val = a.val ∧ ∀ t : Slice T, t.val.length = N.val → (back t).val = t.val ⦄ := by
  have : (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)).index_mut a.to_slice () = ok (a.to_slice, fun t => t) := rfl
  simp +contextual [core.array.Array.index_mut, this, Array.from_slice]
/-- The keys of the four seeds around number n are there, unless n is the first of them. -/
def HasKeys (label : String) (k : keys.Keys) (nm : Bytes) (used : List Usize) (d : firm.sweep.Derived) (n : ℕ) : Prop :=
  st d.start = absorb 136 (cshakeHead (text "KMAC") (text label)) ∧ ∀ j < used.length, j / 4 * 4 < n → n ≤ j / 4 * 4 + 4 →
    bytes (d.kappa.val.val[j % 4]!).val = streamKey label k nm (used[j]!).val
theorem turn_keys (W : Words64) {k : keys.Keys} (hk : Keyed k) {label : String} (nm : Array U8 64#usize) (used : Slice Usize)
    (hu : ∀ a ∈ used.val, a.val < k.sets.val.length) (n : Usize) (hn : n.val < used.val.length) (h : used.val.length ≤ 2 ^ 22) (d : firm.sweep.Derived)
    (hd : HasKeys label k (bytes nm.val) used.val d n.val) :
    firm.sweep.Derived.turn d k nm used n ⦃ r => HasKeys label k (bytes nm.val) used.val r (n.val + 1) ⦄ := by
  have := umax W
  have l4 := lanes_val
  unfold firm.sweep.Derived.turn
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok, l4]
  split <;> rename_i c
  · have c : n.val % 4 = 0 := by simpa using c
    step as ⟨i1, e1⟩
    step as ⟨b, eb⟩
    have eb : b.val = min used.val.length (n.val + 4) := by rw [eb]; simp [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
    refine spec_bind (range_slice used n b (by omega) (by omega)) fun s ⟨g1, l1⟩ => ?_
    rw [z_lend, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (lend_all _) fun ⟨s1, back⟩ ⟨g2, hb⟩ => ?_
    refine spec_bind (derive_spec hk d.start hd.1 nm s (by omega) (fun a ha => hu a (List.mem_of_mem_drop (List.mem_of_mem_take (g1 ▸ ha)))) d.states s1
      (by simp [g2])) fun ⟨_, o⟩ ⟨lo, go⟩ => (spec_ok _).2 ⟨hd.1, fun j hj h1 h2 => ?_⟩
    have := go (j % 4) (by omega)
    rw [g1, get_part _ _ (by omega), show n.val + j % 4 = j by omega] at this
    rw [← this, ← hb o lo]
  · have c : n.val % 4 ≠ 0 := by simpa using c
    exact (spec_ok _).2 ⟨hd.1, fun j hj h1 h2 => hd.2 j hj (by omega) (by omega)⟩

/-- The cipher is there for streams of AES, under the first half of the key. -/
def Ciphers (form : keys.Long) (key : Bytes) : Option ext.Cipher → Prop
  | some c => form = .Aes ∧ bytes c.key = key.take 32
  | none => form = .Keccak
theorem cipher_spec [X : Ext] {aes} (A : Aes X aes) (form : keys.Long) (key : Array U8 64#usize) :
    firm.sweep.cipher form key ⦃ Ciphers form (bytes key.val) ⦄ := by
  unfold firm.sweep.cipher
  cases form
  · rw [aes_aes, bind_tc_ok, if_pos rfl]
    step as ⟨s, hs, ls⟩
    refine spec_bind (cipher_new A s ls) fun c hc => (spec_ok _).2 ⟨rfl, by rw [hc, hs, ← bytes_take]; simp [List.slice]⟩
  · rw [keccak_aes, bind_tc_ok, if_neg (by simp)]
    exact (spec_ok _).2 rfl

/-- All bytes of the blocks. -/
def flat (f : firm.sweep.Fill) : List U8 := f.val.val.flatMap (·.val)
/-- From block a on, the blocks hold count blocks of the stream t from block first on. -/
def Loaded (t : Tape) (f : firm.sweep.Fill) (a first count : ℕ) : Prop :=
  a + count ≤ f.val.val.length ∧ ((bytes (flat f)).drop (16 * a)).take (16 * count) = read t (16 * first) (16 * count)
theorem fill_keeps (W : Words64) (t : Tape) (first count all : ℕ) (h : count ≤ all) (ha : all < 2 ^ 59) :
    Keeps firm.sweep.Fill.Insts.Seed_engineExtSink t first count fun n f => f.val.val.length = all ∧ Loaded t f 0 first n := by
  rintro f place b n - hn ⟨lf, -, g⟩ hb
  have := umax W
  have lb : b.val.length = 16 * n := by simpa [read_length] using congrArg List.length hb
  show firm.sweep.Fill.Insts.Seed_engineExtSink.take f place b ⦃ _ ⦄
  unfold firm.sweep.Fill.Insts.Seed_engineExtSink.take
  rw [z_lend, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (Polys.lend_vec _) fun ⟨s, back⟩ ⟨g1, b1⟩ => ?_
  obtain ⟨⟨s1, back1⟩, e1, l1, g2⟩ := spec_imp_exists (Pieces.flat16_mut s (by rw [g1]; omega))
  have v1 : s1.val = flat f := by
    obtain ⟨u, eu, hu⟩ := spec_imp_exists (Pieces.flat16 s (by rw [g1]; omega))
    rw [core.slice.SliceArray.as_flattened_mut, eu, bind_tc_ok, ok.injEq, Prod.mk.injEq] at e1
    rw [← e1.1, hu, g1, flat]
  rw [uncurry_apply_pair, e1, bind_tc_ok, uncurry_apply_pair]
  rw [g1] at l1 g2
  step as ⟨i, ei⟩
  step as ⟨i1, ei1⟩
  step as ⟨i3, ei3⟩
  have ei3 : i3.val = i1.val + b.val.length := ei3
  step as ⟨s2, back2, _, l2, g3⟩
  have l2 : s2.val.length = i3.val - i.val := l2
  refine spec_bind (Polys.copy_spec _ s2 b (by omega)) fun s3 e3 => (spec_ok _).2 ?_
  obtain ⟨l4, g4⟩ := g2 (back2 s3) (by rw [g3]; simp [l1])
  refine ⟨by rw [b1, l4, lf], by rw [b1, l4]; omega, ?_⟩
  rw [flat, b1, g4, g3, e3, Slice.setSlice!_val, put_bytes, v1, ei, Nat.mul_zero, List.drop_zero, Nat.mul_add, ← lb, ← bytes_length b.val, put_take _ _ _ (by simp [← v1]; omega),
    bytes_length, lb, read_add, hb, ← g, Nat.mul_add]
  rfl
theorem Loaded.part {t f a first count} (h : Loaded t f a first count) {i n : ℕ} (hn : i + n ≤ 16 * count) :
    16 * a + i + n ≤ (flat f).length ∧ bytes (((flat f).drop (16 * a + i)).take n) = read t (16 * first + i) n := by
  have l : (flat f).length = 16 * f.val.val.length := flat_length _
  have := h.1
  refine ⟨by omega, ?_⟩
  rw [bytes_take, bytes_drop]
  refine part_eq_read _ _ _ _ _ (by simp; omega) fun j hj => ?_
  have := congrArg (·.getD (i + j) 0) h.2
  simp only [getD_read _ _ _ _ (show i + j < 16 * count by omega)] at this
  rw [add_assoc, add_assoc, ← this]
  simp [List.getD_eq_getElem?_getD, show i + j < 16 * count by omega]

end Refine.SeedEngineFirm.Proof.Pass
