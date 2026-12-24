import Refine.SeedEngine.Proof.Long.Base
/-! # The keys of long streams -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Reader
namespace Reader
theorem put_mid (x y z : Bytes) (l s : List U8) (i : ℕ) (h : bytes l = x ++ y ++ z) (hi : x.length = i) (hs : y.length = s.length) :
    bytes (l.setSlice! i s) = x ++ bytes s ++ z := by
  rw [put_bytes, h, setSlice_mid _ _ _ _ _ hi (by simpa using hs)]
/-- The block of input for a set. -/
def inputBlock (setup x rid : Bytes) : Bytes := setup ++ x ++ (rid ++ [0, 1, 0x04, 0x80])
theorem keys_in (seeds : Slice (Array U8 32#usize)) (s : lanes.States) (key : Array U8 136#usize) (a here : Usize) (A : State)
    (h4 : here.val ≤ 4) (ha : a.val + here.val ≤ seeds.val.length) (hs : ∀ l < 4, side s l = A)
    (hk : ∃ x, x.length = 32 ∧ bytes key.val = keyBlock x) :
    long.keys_loop0_loop0 ⟨0#usize, here⟩ seeds s key a ⦃ r key' => (∃ x, x.length = 32 ∧ bytes key'.val = keyBlock x) ∧
      ∀ l < here.val, side r l = xorBlock A (keyBlock (bytes (seeds.val[a.val + l]!).val)) ⦄ := by
  unfold long.keys_loop0_loop0
  refine index_loop _ (fun k (q : lanes.States × Array U8 136#usize) => (∃ x, x.length = 32 ∧ bytes q.2.val = keyBlock x) ∧
    ∀ l < 4, side q.1 l = if l < k then xorBlock A (keyBlock (bytes (seeds.val[a.val + l]!).val)) else A) _ _ _ _ (by simp)
    ⟨hk, by simpa using hs⟩ ?_ ?_
  · rintro l it it' ⟨r, b⟩ hl e ⟨⟨x, hx, h1⟩, h2⟩
    dsimp only at h1 h2
    simp only [long.keys_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨s1, back, hs1, hs1', hb⟩
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    step as ⟨s2, hs2⟩
    step as ⟨s3, hs3⟩
    have e1 : bytes (back s3).val = keyBlock (bytes (seeds.val[a.val + l.val]!).val) := by
      rw [hb, put_mid _ x _ _ s3.val 5 h1 rfl (by simp [hs3, hs2, hx]), hs3, hs2, to_slice_val, hy, ← hi, getElem!_pos seeds.val _ (by omega)]
      rfl
    step with states_absorb_spec r l (back s3) (by omega) as ⟨r1, hr1⟩
    refine ⟨_, rfl, ⟨_, by simp, e1⟩, fun y hy => ?_⟩
    rw [hr1 y hy, h2 y hy, e1]
    by_cases c : y = l.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), c]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, b⟩ e ⟨h1, h2⟩
    simp only [long.keys_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun l hl => by rw [h2 l (by omega), if_pos hl]⟩
theorem sets_in (sets : Slice U32) (s : lanes.States) (input : Array U8 136#usize) (a here : Usize) (setup rid : Bytes)
    (h4 : here.val ≤ 4) (ha : a.val + here.val ≤ sets.val.length) (hl : setup.length = 64)
    (hk : ∃ x, x.length = 4 ∧ bytes input.val = inputBlock setup x rid) :
    long.keys_loop0_loop1 ⟨0#usize, here⟩ sets s input a ⦃ r input' => (∃ x, x.length = 4 ∧ bytes input'.val = inputBlock setup x rid) ∧
      ∀ l < here.val, side r l = xorBlock (side s l) (inputBlock setup (le 4 (sets.val[a.val + l]!).val) rid) ⦄ := by
  unfold long.keys_loop0_loop1
  refine index_loop _ (fun k (q : lanes.States × Array U8 136#usize) => (∃ x, x.length = 4 ∧ bytes q.2.val = inputBlock setup x rid) ∧
    ∀ l < 4, side q.1 l = if l < k then xorBlock (side s l) (inputBlock setup (le 4 (sets.val[a.val + l]!).val) rid) else side s l)
    _ _ _ _ (by simp) ⟨hk, by simp⟩ ?_ ?_
  · rintro l it it' ⟨r, b⟩ hl' e ⟨⟨x, hx, h1⟩, h2⟩
    dsimp only at h1 h2
    simp only [long.keys_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨s1, back, hs1, hs1', hb⟩
    step as ⟨i, hi⟩
    step as ⟨y, hy⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s3, hs3⟩
    have e1 : bytes (back s3).val = inputBlock setup (le 4 (sets.val[a.val + l.val]!).val) rid := by
      rw [hb, put_mid _ x _ _ _ _ h1 hl (by simp [hs3, hx]), hs3, to_slice_val, u32_to_le, hy, ← hi, getElem!_pos sets.val _ (by omega)]
      rfl
    step with states_absorb_spec r l (back s3) (by omega) as ⟨r1, hr1⟩
    refine ⟨_, rfl, ⟨_, by simp, e1⟩, fun y hy => ?_⟩
    rw [hr1 y hy, h2 y hy, e1]
    by_cases c : y = l.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), c]
    · rw [if_neg c]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, b⟩ e ⟨h1, h2⟩
    simp only [long.keys_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun l hl => by rw [h2 l (by omega), if_pos hl]⟩
theorem key_out (s : lanes.States) (out : alloc.vec.Vec (Array U8 64#usize)) (a l : Usize) (hl : l.val < 4)
    (ha : a.val + l.val < out.val.length) :
    long.keys_loop0_loop2_loop0 ⟨0#usize, 8#usize⟩ s out a l ⦃ r o => r = s ∧ o.val.length = out.val.length ∧
      bytes (o.val[a.val + l.val]!).val = read (readByte (side s l.val)) 0 64 ∧ ∀ i ≠ a.val + l.val, o.val[i]! = out.val[i]! ⦄ := by
  unfold long.keys_loop0_loop2_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec (Array U8 64#usize)) => o.val.length = out.val.length ∧
    (bytes (o.val[a.val + l.val]!).val).take (8 * k) = read (readByte (side s l.val)) 0 (8 * k) ∧
    ∀ i ≠ a.val + l.val, o.val[i]! = out.val[i]!) _ _ _ _ (by simp) ⟨rfl, by simp [Refine.Mldsa.read], fun _ _ => rfl⟩ ?_ ?_
  · rintro w it it' o hw e ⟨h1, h2, h3⟩
    have hw' : w.val < 8 := by simpa using hw
    simp only [long.keys_loop0_loop2_loop0.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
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
    have ey : o.val[a.val + l.val]! = y := by rw [hy, ← hj, getElem!_pos o.val _ (by omega)]
    refine ⟨_, rfl, by simp [hb0, h1], ?_, fun i hi => ?_⟩
    · rw [hb0, alloc.vec.Vec.set_val_eq, ← hj, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, hb, put_bytes, hi,
        show 8 * (w.val + 1) = 8 * w.val + (bytes s3.val).length by omega, put_take _ _ _ (by simp at hn ⊢; omega), ← ey, h2, hn,
        read_add, hs3, to_slice_val, hx, Nat.zero_add]
    · rw [← h3 i hi, hb0, alloc.vec.Vec.set_val_eq]
      simp [List.getElem!_eq_getElem?_getD, hj, Ne.symm hi]
  · rintro it it' p e ⟨h1, h2, h3⟩
    simp only [long.keys_loop0_loop2_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h3⟩
theorem keys_out (s : lanes.States) (out : alloc.vec.Vec (Array U8 64#usize)) (a here : Usize) (K : ℕ → Bytes) (h4 : here.val ≤ 4)
    (ha : a.val + here.val ≤ out.val.length) (h0 : ∀ i < a.val, bytes (out.val[i]!).val = K i)
    (hK : ∀ l < here.val, K (a.val + l) = read (readByte (side s l)) 0 64) :
    long.keys_loop0_loop2 ⟨0#usize, here⟩ s out a ⦃ _ o => o.val.length = out.val.length ∧
      ∀ i < a.val + here.val, bytes (o.val[i]!).val = K i ⦄ := by
  unfold long.keys_loop0_loop2
  refine index_loop _ (fun k (q : lanes.States × alloc.vec.Vec (Array U8 64#usize)) => q.1 = s ∧ q.2.val.length = out.val.length ∧
    ∀ i < a.val + k, bytes (q.2.val[i]!).val = K i) _ _ _ _ (by simp) ⟨rfl, rfl, h0⟩ ?_ ?_
  · rintro l it it' ⟨r, o⟩ hl e ⟨rfl, h1, h2⟩
    dsimp only at h1 h2 hK
    simp only [long.keys_loop0_loop2.body, e, bind_tc_ok]
    step with key_out r o a l (by omega) (by omega) as ⟨r1, o1, e1, e2, e3, e4⟩
    refine ⟨_, rfl, e1, e2.trans h1, fun i hi => ?_⟩
    by_cases c : i = a.val + l.val
    · rw [c, hK _ hl]; exact e3
    · rw [← h2 i (by omega)]; exact congrArg (fun z : Array U8 64#usize => bytes z.val) (e4 i c)
  · rintro it it' ⟨r, o⟩ e ⟨-, h1, h2⟩
    simp only [long.keys_loop0_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem keys_loop (W : Words64) (seeds : Slice (Array U8 32#usize)) (sets : Slice U32) (start : Array U64 25#usize) (s : lanes.States)
    (out : alloc.vec.Vec (Array U8 64#usize)) (key input : Array U8 136#usize) (label setup rid : Bytes)
    (h : seeds.val.length ≤ sets.val.length) (hn : seeds.val.length < 2 ^ 60) (ho : out.val.length = seeds.val.length)
    (hs : st start = absorb 136 (cshakeHead kmacName label)) (h1 : setup.length = 64) (h2 : rid.length = 64)
    (hk : ∃ x, x.length = 32 ∧ bytes key.val = keyBlock x) (hi : ∃ x, x.length = 4 ∧ bytes input.val = inputBlock setup x rid) :
    long.keys_loop0 seeds sets start s out key input 0#usize ⦃ o _ => o.val.length = seeds.val.length ∧ ∀ i < seeds.val.length,
      bytes (o.val[i]!).val = read (kmacXof256 (bytes (seeds.val[i]!).val) (setup ++ le 4 (sets.val[i]!).val ++ rid) label) 0 64 ⦄ := by
  unfold long.keys_loop0
  have h4 := lanes_val
  have hm := usize_max W
  refine loop.spec_decr_nat (fun q => seeds.val.length - q.2.2.2.2.val)
    (fun q => q.2.1.val.length = seeds.val.length ∧ (∃ x, x.length = 32 ∧ bytes q.2.2.1.val = keyBlock x) ∧
      (∃ x, x.length = 4 ∧ bytes q.2.2.2.1.val = inputBlock setup x rid) ∧ ∀ i < seeds.val.length, i < q.2.2.2.2.val →
      bytes (q.2.1.val[i]!).val = read (kmacXof256 (bytes (seeds.val[i]!).val) (setup ++ le 4 (sets.val[i]!).val ++ rid) label) 0 64)
    _ _ _ ?_ ⟨ho, hk, hi, by simp⟩
  rintro ⟨r, o, k1, n1, a⟩ ⟨i1, i2, i3, i4⟩
  dsimp only at i1 i2 i3 i4 ⊢
  unfold long.keys_loop0.body
  dsimp only
  split
  · rename_i hd
    have hd' : a.val < seeds.val.length := by scalar_tac
    step as ⟨x, hx⟩
    refine spec_bind (Pₘ := fun (y : Usize) => y.val = min (seeds.val.length - a.val) 4) ?_ fun here hh => ?_
    · split
      · step as ⟨y, hy⟩; scalar_tac
      · rw [spec_ok]; scalar_tac
    step with states_start_spec r start as ⟨r1, hr1⟩
    step with keys_in seeds r1 k1 a here _ (by omega) (by omega) hr1 i2 as ⟨r2, k2, x2, hx2, hk2, hr2⟩
    step with permute_spec r2 as ⟨r3, hr3⟩
    step with sets_in sets r3 n1 a here setup rid (by omega) (by omega) h1 i3 as ⟨r4, n2, x4, hx4, hn2, hr4⟩
    step with permute_spec r4 as ⟨r5, hr5⟩
    step with keys_out r5 o a here
      (fun i => read (kmacXof256 (bytes (seeds.val[i]!).val) (setup ++ le 4 (sets.val[i]!).val ++ rid) label) 0 64) (by omega) (by omega)
      (fun i hi => i4 i (by omega) hi) (fun l hl => read_congr fun j hj => by
        rw [kmac_132 _ _ _ (by simp) (by simp [h1, h2]), hr5 l (by omega), hr4 l hl, hr3 l (by omega), hr2 l hl, hs, Nat.zero_add,
          Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), inputBlock, ← List.append_assoc]
        rfl) as ⟨r6, o1, ho1, ho2⟩
    step as ⟨a1, ha1⟩
    exact ⟨ho1.trans i1, ⟨x2, hx2, hk2⟩, ⟨x4, hx4, hn2⟩, fun i hi hi' => ho2 i (by omega), by omega⟩
  · rename_i hd
    have : seeds.val.length ≤ a.val := by scalar_tac
    exact (spec_ok _).2 ⟨i1, fun i hi => i4 i hi (by omega)⟩
theorem use_prefix (u : program.Use) : long.prefix u ⦃ r => st r = absorb 136 (cshakeHead kmacName (text (useLabel u))) ⦄ := by
  have main : ∀ s : String, (text s).length < 32 →
      lanes.prefix (Rust.toStr "KMAC") (Rust.toStr s) ⦃ r => st r = absorb 136 (cshakeHead kmacName (text s)) ⦄ := fun s hs => by
    have := prefix_spec (Rust.toStr "KMAC") (Rust.toStr s) (toStr_short (by decide)) (toStr_short hs)
    rwa [text_kmac, text_toStr hs] at this
  cases u <;> exact main _ (by decide)
theorem wipe_each {Z : Type} (f : Z → Result Z) (h : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih => unfold zeroize.each; exact spec_bind (h x) fun _ _ => spec_bind ih fun _ _ => (spec_ok _).2 trivial
theorem wipe_bytes {N : Usize} (a : Array U8 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
end Reader

theorem long_keys_spec (W : Words64) (seeds : Slice (Array U8 32#usize)) (sets : Slice U32) (u : program.Use) (setup rid : Array U8 64#usize)
    (h : seeds.val.length ≤ sets.val.length) (hn : seeds.val.length < 2 ^ 60) : long.keys seeds sets u setup rid ⦃ r =>
      r.val.map (fun a => bytes a.val) =
        List.zipWith (fun a U => kappa (bytes a.val) u (bytes setup.val) U (bytes rid.val)) seeds.val (nats sets.val) ⦄ := by
  unfold long.keys
  step with use_prefix u as ⟨start, hs⟩
  step as ⟨s, _⟩
  step with alloc.vec.from_elem_spec as ⟨out, ho, ho'⟩
  · exact array_clone _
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
  have e1 : bytes (b1 s5).val = bytes setup.val ++ List.replicate 4 0 ++ List.replicate 64 0 ++ List.replicate 4 0 := by
    rw [hb1, put_mid [] (List.replicate 64 0) (List.replicate 72 0) _ s5.val 0 (by decide +kernel) rfl (by simp [hs5, hs4]), hs5, hs4, to_slice_val]
    simp
  have e2 : bytes (b2 s8).val = bytes setup.val ++ List.replicate 4 0 ++ bytes rid.val ++ List.replicate 4 0 ++ [] := by
    rw [hb2, put_mid _ _ _ _ s8.val 68 e1 (by simp) (by simp [hs8, hs7]), hs8, hs7, to_slice_val, List.append_nil]
  have e3 : bytes (b3 s11).val = inputBlock (bytes setup.val) (List.replicate 4 0) (bytes rid.val) := by
    rw [hb3, put_mid _ _ _ _ s11.val 132 e2 (by simp) (by simp [hs11, hs10]), hs11, hs10, to_slice_val, inputBlock, List.append_nil,
      List.append_assoc _ (bytes rid.val), show bytes lanes.INPUT_TAIL.val = [0, 1, 0x04, 0x80] by unfold lanes.INPUT_TAIL; rfl]
  have e4 : bytes (kb s2).val = keyBlock (List.replicate 32 0) := by
    rw [hkb, put_mid [] (List.replicate 5 0) (List.replicate 131 0) _ s2.val 0 (by decide +kernel) rfl (by simp [hs2, hs1]), hs2, hs1, to_slice_val,
      show bytes lanes.KEY_HEAD.val = [1, 136, 2, 1, 0] by unfold lanes.KEY_HEAD; rfl]
    decide +kernel
  step with keys_loop W seeds sets start s out (kb s2) (b3 s11) _ _ _ h hn (by simp [ho]) hs (by simp) (by simp) ⟨_, by simp, e4⟩
    ⟨_, by simp, e3⟩ as ⟨o, k2, h1, h2⟩
  refine spec_bind (wipe_bytes k2) fun _ _ => (spec_ok _).2 ?_
  refine List.ext_getElem (by simp; omega) fun i i1 i2 => ?_
  have hi : i < seeds.val.length := by simp at i1; omega
  have := h2 i hi
  rw [getElem!_pos o.val i (by omega), getElem!_pos seeds.val i hi, getElem!_pos sets.val i (by omega)] at this
  simp only [List.getElem_map, List.getElem_zipWith, nats, this]
  rfl

end Refine.SeedEngine.Proof
