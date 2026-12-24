import Refine.SeedEngine.Proof.Long.Base
/-! # The reader of long streams -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)
open Reader

@[step] theorem reader_new_spec (form : keys.Long) : long.Reader.new form ⦃ r => Reads r form ⦄ := by
  unfold long.Reader.new
  step with prefix_spec (Rust.toStr "") (Rust.toStr "seed-engine/long") (toStr_short (by decide)) (toStr_short (by decide)) as ⟨a, ha⟩
  simp only [long.PAGE, lanes.LANES]
  step*
  · exact array_clone _
  · exact array_clone _
  refine ⟨rfl, ?_, by simp only [v_post, List.length_replicate]; omega, by simp [numbers_post], by simp [blocks_post]⟩
  rw [text_toStr (by decide), text_toStr (by decide), show text "" = [] from rfl] at ha
  show st start2 = _
  have e1 : st start1 = xorByte (st a) 80 4 := by
    rw [start1_post, Refine.Mldsa.Sponge.st_set, show i1.bv = i.bv ^^^ U64.bv 4#u64 from i1_post1, Refine.Mldsa.Sponge.lane_of i_post]
    rfl
  rw [← ha, ← e1, start2_post, Refine.Mldsa.Sponge.st_set, show i4.bv = i3.bv ^^^ i2.bv from i4_post1,
    Refine.Mldsa.Sponge.lane_of i3_post, show i2.bv = _ from i2_post1]
  rfl
theorem chunk_spec {r form} (h : Reads r form) (strings : Bool) :
    long.Reader.chunk r strings ⦃ n => n.val = chunkOf form * if strings then 1 else 2 ⦄ := by
  unfold long.Reader.chunk
  rw [h.form]
  cases form <;> cases strings <;>
    simp only [aes_aes, keccak_aes, long.PAGE, chunkOf, bind_tc_ok, if_true, Bool.false_eq_true, if_false] <;> step*

namespace Reader
/-- The words of the key go into state l. -/
theorem turn_key (s : lanes.States) (key : Array U8 64#usize) (l : Usize) (hl : l.val < 4) :
    long.Reader.turn_loop0_loop0 ⟨0#usize, 8#usize⟩ s key l ⦃ r => ∀ x y, wd r.words x y =
      if x < 8 ∧ y = l.val then wd s.words x y ^^^ BitVec.ofNat 64 (number (((bytes key.val).drop (8 * x)).take 8)) else wd s.words x y ⦄ := by
  unfold long.Reader.turn_loop0_loop0
  refine index_loop _ (fun k (r : lanes.States) => ∀ x y, wd r.words x y =
      if x < k ∧ y = l.val then wd s.words x y ^^^ BitVec.ofNat 64 (number (((bytes key.val).drop (8 * x)).take 8)) else wd s.words x y)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro w it it' r hw e hr
    have hw' : w.val < 8 := by simpa using hw
    simp only [long.Reader.turn_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨s1, hs1⟩
    step with word_bv s1 w (by simp [hs1]; omega) as ⟨i, hi⟩
    step*
    refine ⟨_, rfl, fun x y => ?_⟩
    rw [index_mut_back_post, wd_xor w l a_post i1_post i2_post1 a1_post a2_post, hr, hi, hs1, to_slice_val]
    by_cases c : x = w.val ∧ y = l.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), c.1]
    · rw [if_neg c]
      exact if_congr (by omega) rfl rfl
  · intro it it' r e hr
    simp only [long.Reader.turn_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, hr⟩

/-- The input of a page. -/
abbrev pageInput (key : Array U8 64#usize) (low : Array U64 4#usize) (high : U64) (l : ℕ) : Bytes :=
  bytes key.val ++ le 16 (2 ^ 64 * high.val + (low.val[l]!).val)
theorem lane_input (A : State) (key : Array U8 64#usize) (low : Array U64 4#usize) (high : U64) (l x : ℕ) (hx : x < 25) :
    Fips204.Keccak.lane (xorBlock A (pageInput key low high l)) x =
      if x < 8 then Fips204.Keccak.lane A x ^^^ BitVec.ofNat 64 (number (((bytes key.val).drop (8 * x)).take 8))
      else if x = 8 then Fips204.Keccak.lane A x ^^^ (low.val[l]!).bv else if x = 9 then Fips204.Keccak.lane A x ^^^ high.bv
      else Fips204.Keccak.lane A x := by
  have hk : (bytes key.val).length = 64 := by simp
  rw [lane_xorBlock A _ 10 (by simp) x hx, pageInput, le_pair _ _ (by scalar_tac)]
  by_cases c : x < 8
  · rw [if_pos (by omega), if_pos c, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · rw [if_neg c]
    by_cases c8 : x = 8
    · rw [if_pos (by omega), if_pos c8, c8, List.drop_left' (by omega), List.take_left' (by simp), ofNat_le8]
    · rw [if_neg c8]
      by_cases c9 : x = 9
      · rw [if_pos (by omega), if_pos c9, c9, ← List.append_assoc, List.drop_left' (by simp), List.take_of_length_le (by simp), ofNat_le8]
      · rw [if_neg (by omega), if_neg c9]
theorem turn_inputs (s : lanes.States) (A : State) (key : Array U8 64#usize) (low : Array U64 4#usize) (high : U64)
    (h : ∀ l < 4, side s l = A) : long.Reader.turn_loop0 ⟨0#usize, lanes.LANES⟩ s key low high ⦃ r =>
      ∀ l < 4, side r l = xorBlock A (pageInput key low high l) ⦄ := by
  unfold long.Reader.turn_loop0
  have h4 : lanes.LANES.val = 4 := by simp [lanes.LANES]
  refine index_loop _ (fun k (r : lanes.States) => ∀ x < 25, ∀ y < 4, wd r.words x y =
      Fips204.Keccak.lane (if y < k then xorBlock A (pageInput key low high y) else A) x) _ _ _ _ (by simp) ?_ ?_ ?_
  · intro x hx y hy
    rw [if_neg (by simp), ← h y hy, lane_side _ _ _ hx]; rfl
  · intro l it it' r hl e hr
    have hl' : l.val < 4 := by omega
    simp only [long.Reader.turn_loop0.body, e, bind_tc_ok]
    step with turn_key r key l hl' as ⟨s1, h1⟩
    step*
    refine ⟨_, rfl, fun x hx y hy => ?_⟩
    rw [index_mut_back1_post, wd_xor 9#usize l a4_post i3_post i4_post1 a5_post a6_post, index_mut_back_post,
      wd_xor 8#usize l a_post i1_post i2_post1 a1_post a2_post, h1, hr x hx y hy]
    by_cases c : y = l.val
    · subst c
      rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), lane_input _ _ _ _ _ _ hx, i_post, getElem!_pos low.val _ (by simpa using hl')]
      simp only [and_true, show (9#usize).val = 9 from rfl, show (8#usize).val = 8 from rfl]
      split_ifs <;> first | rfl | omega
    · rw [if_neg (fun h => c h.2), if_neg (fun h => c h.2), if_neg (fun h => c h.2)]
      congr 1
      exact if_congr (by omega) rfl rfl
  · intro it it' r e hr
    simp only [long.Reader.turn_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, fun l hl => side_of_words fun w hw => by rw [hr w hw l hl, if_pos (by omega)]⟩

/-- One block of the output of state l. -/
theorem turn_block (s : lanes.States) (l : Usize) (page : Slice U8) (hl : l.val < 4) (hp : page.val.length = 136) :
    long.Reader.turn_loop1_loop0_loop0 ⟨0#usize, lanes.WORDS⟩ s l page ⦃ r p => r = s ∧ bytes p.val = read (readByte (side s l.val)) 0 136 ⦄ := by
  unfold long.Reader.turn_loop1_loop0_loop0
  have h17 : lanes.WORDS.val = 17 := by simp [lanes.WORDS]
  refine index_loop _ (fun k (p : Slice U8) => p.val.length = 136 ∧ (bytes p.val).take (8 * k) = read (readByte (side s l.val)) 0 (8 * k))
    _ _ _ _ (by simp) ⟨hp, by simp [Refine.Mldsa.read]⟩ ?_ ?_
  · rintro w it it' p hw e ⟨h1, h2⟩
    have hw' : w.val < 17 := by omega
    simp only [long.Reader.turn_loop1_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s1, back, hs1, hs1', hb⟩
    step as ⟨a, ha⟩
    step as ⟨i3, hi3⟩
    have hx : bytes (core.num.U64.to_le_bytes i3).val = read (readByte (side s l.val)) (8 * w.val) 8 := by
      rw [← side_bytes s l.val w.val (by omega), hi3, ha, getElem!_pos s.words.val _ (by simp; omega), getElem!_pos _ l.val (by simp; omega)]
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s3, hs3⟩
    have hn : (bytes s3.val).length = 8 := by simp [hs3]
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hb, Slice.setSlice!_val, put_length _ _ _ (by simp at hn; omega), h1]
    · rw [hb, Slice.setSlice!_val, put_bytes, hi, show 8 * (w.val + 1) = 8 * w.val + (bytes s3.val).length by omega,
        put_take _ _ _ (by simp at hn ⊢; omega), h2, hn, read_add, hs3, to_slice_val, hx, Nat.zero_add]
  · rintro it it' p e ⟨h1, h2⟩
    simp only [long.Reader.turn_loop1_loop0_loop0.body, e, bind_tc_ok]
    rw [h17, List.take_of_length_le (by simp; omega)] at h2
    exact (spec_ok _).2 ⟨_, rfl, rfl, h2⟩

/-- Block b of the four pages. -/
theorem turn_blocks (s : lanes.States) (v : alloc.vec.Vec U8) (b : Usize) (T : ℕ → Tape) (hb : b.val < 8) (hv : v.val.length = 4 * 1088)
    (h0 : ∀ l < 4, ∀ j < 136 * b.val, (bytes v.val).getD (1088 * l + j) 0 = T l j)
    (hT : ∀ l < 4, ∀ j < 136, T l (136 * b.val + j) = readByte (side s l) j) :
    long.Reader.turn_loop1_loop0 ⟨0#usize, lanes.LANES⟩ s v b ⦃ r p => r = s ∧ p.val.length = 4 * 1088 ∧
      ∀ l < 4, ∀ j < 136 * (b.val + 1), (bytes p.val).getD (1088 * l + j) 0 = T l j ⦄ := by
  unfold long.Reader.turn_loop1_loop0
  have h4 : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have h17 : lanes.WORDS.val = 17 := by simp [lanes.WORDS]
  have h68 : long.PAGE.val = 68 := by simp [long.PAGE]
  refine index_loop _ (fun k (q : lanes.States × alloc.vec.Vec U8) => q.1 = s ∧ q.2.val.length = 4 * 1088 ∧
    ∀ l < 4, ∀ j < 136 * (b.val + if l < k then 1 else 0), (bytes q.2.val).getD (1088 * l + j) 0 = T l j) _ _ _ _ (by simp)
    ⟨rfl, hv, by simpa using h0⟩ ?_ ?_
  · rintro l it it' ⟨r, p⟩ hl e ⟨rfl, h1, h2⟩
    dsimp only at h1 h2
    have hl' : l.val < 4 := by omega
    simp only [long.Reader.turn_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [h68] at hi
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [h17] at hi2
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e4 : i4.val = 1088 * l.val + 136 * b.val := by rw [hi4, hi1, hi3, hi, hi2]
    step as ⟨s1, back, hs1, hs1', hb1⟩
    step as ⟨i5, hi5⟩
    rw [h17] at hi5
    have l1 : s1.val.length = 4 * 1088 - i4.val := by rw [hs1, List.length_drop, h1]
    have hfit : i5.val ≤ s1.length := by simp only [Slice.length]; omega
    step as ⟨page, back1, hp, hp', hb2⟩
    step with turn_block r l page hl' (by scalar_tac) as ⟨s2, page1, hs2, hq⟩
    have lq : page1.val.length = 136 := by simpa using congrArg List.length hq
    refine ⟨_, rfl, hs2, ?_, fun y hy j hj => ?_⟩
    · rw [hb1, hb2, hs1, put_twice _ _ _ (by omega), put_length _ _ _ (by omega), h1]
    · dsimp only
      rw [hb1, hb2, hs1, put_twice _ _ _ (by omega), put_bytes, put_getD _ _ _ _ (by simp; omega), bytes_length, lq, e4]
      split_ifs with c
      · have : y = l.val := by split_ifs at hj <;> omega
        subst this
        rw [hq, getD_read _ _ _ _ (by omega), ← hT _ hy _ (by omega)]
        congr 1; omega
      · exact h2 y hy j (by split_ifs at hj ⊢ <;> omega)
  · rintro it it' ⟨r, p⟩ e ⟨h0, h1, h2⟩
    simp only [long.Reader.turn_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, fun l hl j hj => h2 l hl j (by rwa [if_pos (by omega)])⟩
theorem turn_pages (s : lanes.States) (v : alloc.vec.Vec U8) (blocks : Usize) (T : ℕ → Tape) (hb : blocks.val ≤ 8)
    (hv : v.val.length = 4 * 1088) (hT : ∀ l < 4, ∀ j, T l j = readByte (keccakF^[j / 136 + 1] (side s l)) (j % 136)) :
    long.Reader.turn_loop1 ⟨0#usize, blocks⟩ s v ⦃ _ p => p.val.length = 4 * 1088 ∧
      ∀ l < 4, ∀ j < 136 * blocks.val, (bytes p.val).getD (1088 * l + j) 0 = T l j ⦄ := by
  unfold long.Reader.turn_loop1
  refine index_loop _ (fun k (q : lanes.States × alloc.vec.Vec U8) => (∀ l < 4, side q.1 l = keccakF^[k] (side s l)) ∧
    q.2.val.length = 4 * 1088 ∧ ∀ l < 4, ∀ j < 136 * k, (bytes q.2.val).getD (1088 * l + j) 0 = T l j) _ _ _ _ (by simp)
    ⟨fun _ _ => rfl, hv, by simp⟩ ?_ ?_
  · rintro b it it' ⟨r, p⟩ hi e ⟨h0, h1, h2⟩
    simp only [long.Reader.turn_loop1.body, e, bind_tc_ok]
    step as ⟨s1, hs1⟩
    have hs : ∀ l < 4, side s1 l = keccakF^[b.val + 1] (side s l) := fun l hl => by
      rw [hs1 l hl, h0 l hl, Function.iterate_succ_apply']
    step with turn_blocks s1 p b T (by omega) h1 h2 (fun l hl j hj => by
      rw [hT l hl, hs l hl, show (136 * b.val + j) / 136 = b.val by omega, show (136 * b.val + j) % 136 = j by omega])
      as ⟨s2, p1, e2, l2, h3⟩
    exact ⟨_, rfl, e2 ▸ hs, l2, h3⟩
  · rintro it it' ⟨r, p⟩ e ⟨-, h1, h2⟩
    simp only [long.Reader.turn_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
/-- turn, byte by byte. -/
theorem turn_bytes {r form} (h : Reads r form) (key : Array U8 64#usize) (low : Array U64 4#usize) (high : U64) (blocks : Usize)
    (hb : blocks.val ≤ 8) : long.Reader.turn r key low high blocks ⦃ r' => Reads r' form ∧ ∀ l < 4, ∀ j < 136 * blocks.val,
      (bytes r'.pages.val).getD (1088 * l + j) 0 = oracle "seed-engine/long" (pageInput key low high l) j ⦄ := by
  unfold long.Reader.turn
  step with states_start_spec r.states r.start as ⟨s, hs⟩
  step with turn_inputs s _ key low high hs as ⟨s1, hs1⟩
  step with turn_pages s1 r.pages blocks (fun l => oracle "seed-engine/long" (pageInput key low high l)) hb h.pages
    (fun l hl j => by rw [page_eq _ (by simp), hs1 l hl, h.start]) as ⟨s2, v, h1, h2⟩
  exact ⟨⟨h.form, h.start, h1, h.numbers, h.blocks⟩, h2⟩

theorem try_usize (W : Words64) (x : ℕ) (h : x < 2 ^ 62) : UScalar.tryMk .Usize x ⦃ r => r.val = x ⦄ := by
  have hb : UScalar.check_bounds .Usize x = true := by
    simp only [UScalar.check_bounds, UScalarTy.numBits, show System.Platform.numBits = 64 from W, decide_eq_true_eq]; omega
  rw [UScalar.tryMk, UScalar.tryMkOpt, dif_pos hb]
  exact (spec_ok _).2 (by simp)

theorem pour_numbers (W : Words64) (first d : Usize) (a : Array U64 4#usize) (h : first.val + d.val < 2 ^ 56) :
    long.Reader.pour_loop0_loop0 ⟨0#usize, lanes.LANES⟩ first d a ⦃ r => ∀ l < 4, (r.val[l]!).val = (first.val + d.val) / 68 + l ⦄ := by
  unfold long.Reader.pour_loop0_loop0
  have h4 : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have h68 : long.PAGE.val = 68 := by simp [long.PAGE]
  have hm := usize_max W
  refine spec_mono (fill_loop _ (fun j (v : U64) => v.val = (first.val + d.val) / 68 + j) _ _ _ (by simp) (by simp [h4]) ?_ ?_) ?_
  · intro l it it' x _ hl e _ _
    simp only [long.Reader.pour_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [h68, hi] at hi1
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨y, hy⟩
    exact ⟨i3, by rw [hi3, usize_cast_u64, hi2, hi1], by rw [hy]⟩
  · intro it it' x e
    simp [long.Reader.pour_loop0_loop0.body, e]
  · exact fun r h x hx => h.1 x (Nat.zero_le _) (by omega)

theorem pour_keccak (W : Words64) {aes} {r} (h : Reads r .Keccak) (key : Array U8 64#usize) (first count : Usize)
    {S : Type} {I : ℕ → S → Prop} (sink : S) (hc : first.val + count.val < 2 ^ 56) (h0 : I 0 sink) (inst : ext.Sink S)
    (hk : Keeps inst (longTape aes .Keccak (bytes key.val)) first.val count.val I) :
    long.Reader.pour_loop0 inst r.long r.start r.states r.pages r.numbers r.blocks key first count sink 0#usize ⦃ l a s v v1 v2 s' =>
      Reads ⟨l, a, s, v, v1, v2⟩ .Keccak ∧ I count.val s' ⦄ := by
  unfold long.Reader.pour_loop0
  have h4 : lanes.LANES.val = 4 := by simp [lanes.LANES]
  have h17 : lanes.WORDS.val = 17 := by simp [lanes.WORDS]
  have h68 : long.PAGE.val = 68 := by simp [long.PAGE]
  have hm := usize_max W
  refine loop.spec_decr_nat (fun q => count.val - q.2.2.2.2.2.2.2.val)
    (fun q => Reads ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1⟩ .Keccak ∧ q.2.2.2.2.2.2.2.val ≤ count.val ∧
      I q.2.2.2.2.2.2.2.val q.2.2.2.2.2.2.1) _ _ _ ?_ ⟨h, by simp, h0⟩
  rintro ⟨l, a, s, v, v1, v2, s1, d⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold long.Reader.pour_loop0.body
  split
  · rename_i hd
    have hd' : d.val < count.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨skip, hskip⟩
    rw [h68, hi] at hskip
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [h68, h4] at hi2
    step as ⟨i3, hi3⟩
    refine spec_bind (Pₘ := fun (x : Usize) => x.val = min (count.val - d.val) (272 - skip.val)) ?_ fun here hh => ?_
    · split
      · step as ⟨x, hx⟩; scalar_tac
      · step as ⟨x, hx⟩
        rw [h68, h4] at hx
        step as ⟨y, hy⟩; scalar_tac
    step as ⟨i4, hi4⟩
    refine spec_bind (Pₘ := fun (x : Usize) => x.val = min (skip.val + here.val) 68) ?_ fun reach hr => ?_
    · split
      · step as ⟨x, hx⟩; scalar_tac
      · rw [spec_ok]; scalar_tac
    step with pour_numbers W first d _ (by omega) as ⟨n, hn⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    rw [h17, hi5] at hi6
    step with turn_bytes h1 key n 0#u64 i6 (by omega) as ⟨r1, hr1, hp⟩
    have lp := hr1.pages
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step as ⟨b, hb, hb'⟩
    have hb2 : bytes b.val = read (longTape aes .Keccak (bytes key.val)) (16 * (first.val + d.val)) (16 * here.val) := by
      rw [hb, List.slice, bytes_take, bytes_drop, show i9.val - i7.val = 16 * here.val by omega]
      refine part_eq_read _ _ _ _ _ (by rw [bytes_length]; omega) fun j hj => ?_
      have := hp ((i7.val + j) / 1088) (by omega) ((i7.val + j) % 1088) (by omega)
      rw [Nat.div_add_mod, pageInput, hn _ (by omega)] at this
      rw [this]
      show _ = oracle _ (_ ++ le 16 ((16 * (first.val + d.val) + j) / 1088)) ((16 * (first.val + d.val) + j) % 1088)
      rw [show (16 * (first.val + d.val) + j) % 1088 = (i7.val + j) % 1088 by omega,
        show (16 * (first.val + d.val) + j) / 1088 = 2 ^ 64 * (0#u64).val + ((first.val + d.val) / 68 + (i7.val + j) / 1088) by
          simp; omega]
    step with hk s1 d b here.val (by omega) (by omega) h3 hb2 as ⟨s2, hs2⟩
    step as ⟨d1, hd1⟩
    exact ⟨hr1, by omega, hd1 ▸ hs2, by omega⟩
  · rename_i hd
    have : d.val = count.val := by scalar_tac
    exact (spec_ok _).2 ⟨h1, this ▸ h3⟩
end Reader

/-- turn writes the first blocks of four pages. -/
theorem turn_spec {r form} (h : Reads r form) (key : Array U8 64#usize) (low : Array U64 4#usize) (high : U64) (blocks : Usize)
    (hb : blocks.val ≤ 8) : long.Reader.turn r key low high blocks ⦃ r' => Reads r' form ∧ ∀ l < 4,
      ((bytes r'.pages.val).drop (1088 * l)).take (136 * blocks.val) =
        read (oracle "seed-engine/long" (bytes key.val ++ le 16 (2 ^ 64 * high.val + (low.val[l]!).val))) 0 (136 * blocks.val) ⦄ :=
  spec_mono (turn_bytes h key low high blocks hb) fun _ ⟨h1, h2⟩ => ⟨h1, fun l hl =>
    part_eq_read _ _ _ _ _ (by rw [bytes_length, h1.pages]; omega) fun j hj => by rw [h2 l hl j hj, Nat.zero_add]⟩
/-- Runs of one width keep the invariant of a sink. -/
theorem handOver_spec (W : Words64) {S : Type} {inst : ext.Sink S} {t : Tape} {first count n : ℕ} {I : ℕ → S → Prop} {sink : S}
    (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ 16) (hc : count < 2 ^ 60) (hk : Keeps inst t first count I) (h0 : I 0 sink) :
    handOver inst n t first count sink ⦃ I count ⦄ := by
  have hm := usize_max W
  have main : ∀ k, n * k < count + n → (List.range k).foldlM (init := sink) (fun s i => do
      let place ← UScalar.tryMk .Usize (n * i)
      let run ← vec (read t (16 * (first + n * i)) (16 * min n (count - n * i)))
      inst.take s place run.deref) ⦃ I (min (n * k) count) ⦄ := by
    intro k
    induction k with
    | zero => intro _; exact (spec_ok _).2 (by simpa using h0)
    | succ k ih =>
      intro hlt
      rw [Nat.mul_succ] at hlt
      rw [List.range_succ, List.foldlM_append]
      refine spec_bind (ih (by omega)) fun s hs => ?_
      rw [min_eq_left (by omega)] at hs
      rw [List.foldlM_cons]
      simp only [List.foldlM_nil, bind_pure]
      refine spec_bind (try_usize W _ (by omega)) fun place hp => ?_
      refine spec_bind (vec_spec _ (by rw [read_length]; omega)) fun run hr => ?_
      have := hk s place run.deref (min n (count - n * k)) (by omega) (by omega) (hp ▸ hs) (by rw [deref_val, hr, hp])
      rwa [hp, show n * k + min n (count - n * k) = min (n * (k + 1)) count by rw [Nat.mul_succ]; omega] at this
  have e1 := Nat.div_add_mod (count + n - 1) n
  have e2 := Nat.mod_lt (count + n - 1) h1
  have := main ((count + n - 1) / n) (by omega)
  rwa [min_eq_right (by omega)] at this
theorem cipher_new [X : Ext] {aes} (A : Aes X aes) (s : Slice U8) (h : s.val.length = 32) :
    ext.Cipher.new s ⦃ c => c.key = s.val ⦄ := by rw [A.new s h]; exact (spec_ok _).2 rfl
theorem cipher_pour (W : Words64) [X : Ext] {aes} (A : Aes X aes) (c : ext.Cipher) (first : U64) (count : Usize) {S : Type}
    {I : ℕ → S → Prop} (sink : S) (hc : first.val + count.val < 2 ^ 56) (h0 : I 0 sink) (inst : ext.Sink S)
    (hk : Keeps inst (counter aes (bytes c.key)) first.val count.val I) : ext.Cipher.pour inst c first count sink ⦃ I count.val ⦄ := by
  obtain ⟨n, h1, h2, e⟩ := A.pour
  rw [e S inst c first count sink (by omega)]
  exact handOver_spec W h1 h2 (by omega) hk h0
theorem pour_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {r form} (h : Reads r form) (key : Array U8 64#usize) (first count : Usize)
    {S : Type} {I : ℕ → S → Prop} (sink : S) (hc : first.val + count.val < 2 ^ 56) (h0 : I 0 sink) (inst : ext.Sink S)
    (hk : Keeps inst (longTape aes form (bytes key.val)) first.val count.val I) :
    long.Reader.pour inst r key first count sink ⦃ r' s => Reads r' form ∧ I count.val s ⦄ := by
  unfold long.Reader.pour
  cases form
  · rw [h.form, aes_aes]
    simp only [bind_tc_ok, if_true]
    step as ⟨s, hs, hs'⟩
    step with cipher_new A s (by scalar_tac) as ⟨c, hc'⟩
    step as ⟨i, hi⟩
    have e : i.val = first.val := by rw [hi, usize_cast_u64]
    step with cipher_pour W A c i count sink (by omega) h0 inst (by
      rw [e, hc', hs, List.slice, List.drop_zero, bytes_take, to_slice_val]; exact hk) as ⟨s1, hs1⟩
    exact ⟨h, hs1⟩
  · conv in keys.Long.Insts.CoreCmpPartialEqLong.eq _ _ => rw [h.form, keccak_aes]
    simp only [bind_tc_ok, Bool.false_eq_true, if_false]
    step with pour_keccak W h key first count sink hc h0 inst hk as ⟨l, a, s, v, v1, v2, s', h1, h2⟩
    exact ⟨h1, h2⟩

end Refine.SeedEngine.Proof
