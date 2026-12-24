import Refine.GlazeJoined.Proof.Steer.Hashes
/-! # The sponges that choices share -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

variable {pos x : ℕ → ℕ} {flips : Slice (Usize × U8)}
abbrev Sponge := mldsa.keccak.Xof × Usize
variable (pos x) in
/-- The sponge has taken the first a bytes under its choice, which names only moves in these bytes. -/
def Fed (inp : ℕ → ℕ) (a : ℕ) (e : Sponge) : Prop := Took e.1 136 24 0x1F (flipped pos x inp e.2.val a) ∧ ∀ n, e.2.val.testBit n → n < 10 ∧ pos n < a
variable (pos x) in
/-- There is a sponge for each such choice. -/
def AllFed (inp : ℕ → ℕ) (a : ℕ) (s : List Sponge) : Prop := (∀ e ∈ s, Fed pos x inp a e) ∧
  (∀ ch : ℕ, (∀ n, ch.testBit n → n < 10 ∧ pos n < a) → ∃ e ∈ s, e.2.val = ch) ∧ s.length = 2 ^ (List.range 10).countP (pos · < a)
theorem feed_spec (inp : ℕ → ℕ) (a w : ℕ) (s next : Vec Sponge) (hs : ∀ e ∈ s.val, Fed pos x inp a e) (block : Vec U8) (bits : Usize)
    (hb : block.val.length = w ∧ ∀ t < w, (block.val[t]!).val = inp (a + t) ^^^ mask pos x bits.val (a + t) 10)
    (hbits : ∀ n, bits.val.testBit n → n < 10 ∧ a ≤ pos n ∧ pos n < a + w) (hl : next.val.length + s.val.length < 2 ^ 31) :
    steer.hashes_loop0_loop1_loop1 ⟨0#usize, s.len⟩ s next block bits ⦃ u => ∃ v, u.val = next.val ++ v ∧ v.length = s.val.length ∧
      (∀ e ∈ v, Fed pos x inp (a + w) e) ∧ ∀ e ∈ s.val, ∃ e' ∈ v, e'.2.val = e.2.val ||| bits.val ⦄ := by
  have big := usize_big
  unfold steer.hashes_loop0_loop1_loop1
  refine index_loop _ (fun j (u : Vec Sponge) => ∃ v, u.val = next.val ++ v ∧ v.length = j ∧ (∀ e ∈ v, Fed pos x inp (a + w) e) ∧
    ∀ e ∈ s.val.take j, ∃ e' ∈ v, e'.2.val = e.2.val ||| bits.val) _ _ _ _ (by simp) ⟨[], by simp, rfl, nofun, by simp⟩ ?_ ?_
  · rintro j it it' u hj e ⟨v, a1, a2, a3, a4⟩
    have hj : j.val < s.val.length := by simpa using hj
    have lu : u.val.length = next.val.length + j.val := by rw [a1, List.length_append, a2]
    simp only [steer.hashes_loop0_loop1_loop1.body, e, bind_tc_ok, lift]
    step as ⟨y, c, ey⟩
    obtain ⟨f1, f2⟩ := hs (y, c) (ey ▸ List.getElem_mem _)
    dsimp only at f1 f2
    step as ⟨y1, e1⟩
    subst e1
    step with Mldsa.with_spec y1 block.deref f1 as ⟨y2, e2⟩
    step as ⟨y', c', ey'⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ey.trans ey'.symm)
    step as ⟨u', eu⟩
    have bit (n) : (c ||| bits).val.testBit n ↔ c.val.testBit n ∨ bits.val.testBit n := by rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
    refine ⟨_, rfl, v ++ [(y2, c ||| bits)], by rw [eu, a1, List.append_assoc], by simp [a2], fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · exact a3 z hz
      obtain rfl := List.mem_singleton.1 hz
      refine ⟨?_, fun n hn => ((bit n).1 hn).elim (fun h => by have := f2 n h; omega) fun h => by have := hbits n h; omega⟩
      convert e2 using 1
      rw [flipped, flipped, List.range_add, List.map_append, List.map_map, deref_val]
      congr 1
      · refine List.map_congr_left fun j hj => ?_
        rw [mask_congr (ch' := c.val) fun n hn => (bit n).trans (or_iff_left fun h => by have := hbits n h; have := List.mem_range.1 hj; omega)]
      · refine List.ext_getElem (by simp [bytes, hb.1]) fun t t1 t2 => Fin.ext ?_
        have ht : t < w := by simpa using t1
        simp only [List.getElem_map, List.getElem_range, Function.comp, bytes, byte_val]
        rw [mask_congr (ch' := bits.val) fun n hn => (bit n).trans (or_iff_right fun h => by have := f2 n h; omega), ← hb.2 t ht, ← getElem!_pos block.val t]
        exact Nat.mod_eq_of_lt (block.val[t]!).hBounds
    · rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton, ← ey] at hz
      rcases hz with hz | rfl
      · obtain ⟨z', h1, h2⟩ := a4 z hz
        exact ⟨z', List.mem_append_left _ h1, h2⟩
      · exact ⟨_, List.mem_append_right _ List.mem_cons_self, UScalar.val_or _ _⟩
  · rintro it it' u e ⟨v, a1, a2, a3, a4⟩
    simp only [steer.hashes_loop0_loop1_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, v, a1, by simpa using a2, a3, by simpa using a4⟩

variable (hf : flips.val.length = 10 ∧ ∀ n < 10, (flips.val[n]!).1.val = pos n ∧ (flips.val[n]!).2.val = x n)
include hf
theorem sponges_spec (input : Slice U8) (li : input.val.length < 2 ^ 20) (s : Vec Sponge) (hs : AllFed pos x (fun j => (input.val[j]!).val) 0 s.val) :
    steer.hashes_loop0 input flips s 0#usize ⦃ u => AllFed pos x (fun j => (input.val[j]!).val) input.val.length u.val ⦄ := by
  have hR : steer.RATE = 136#usize := by unfold steer.RATE; rfl
  have big := usize_big
  set inp : ℕ → ℕ := fun j => (input.val[j]!).val with hinp
  unfold steer.hashes_loop0
  refine loop.spec_decr_nat (fun s => input.val.length - s.2.val) (fun s => s.2.val ≤ input.val.length ∧ AllFed pos x inp s.2.val s.1.val) _ _ _ ?_
    ⟨Nat.zero_le _, hs⟩
  rintro ⟨s, a⟩ ⟨ha, s1, s2, s3⟩
  dsimp only at ha s1 s2 s3 ⊢
  simp only [steer.hashes_loop0.body, hR]
  split
  swap
  · rename_i c
    have c : a.val = input.val.length := by scalar_tac
    exact (spec_ok _).2 (c ▸ ⟨s1, s2, s3⟩)
  rename_i c
  have c : a.val < input.val.length := by scalar_tac
  step as ⟨i2, e2⟩
  step as ⟨b, eb⟩
  have eb' : a.val < b.val ∧ b.val ≤ input.val.length := by rw [eb, core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  step with here_spec hf a b as ⟨here, eh⟩
  have lh : here.val.length = (List.range 10).countP fun n => a.val ≤ pos n ∧ pos n < b.val := by
    rw [List.countP_eq_length_filter, ← eh]; simp [nats]
  have count : (List.range 10).countP (pos · < b.val) = (List.range 10).countP (pos · < a.val) + here.val.length := by
    rw [lh]
    generalize List.range 10 = l
    induction l with
    | nil => rfl
    | cons n l ih => simp only [List.countP_cons, ih, decide_eq_true_eq]; split_ifs <;> omega
  have c10 : (List.range 10).countP (pos · < b.val) ≤ 10 := List.countP_le_length
  have mem (n) : n ∈ nats here.val ↔ n < 10 ∧ a.val ≤ pos n ∧ pos n < b.val := by rw [eh]; simp
  have : here.len.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> simp <;> omega
  step as ⟨i6, _⟩
  step with one_shl here.len (by simp; omega) as ⟨i8, e8⟩
  have e8 : i8.val = 2 ^ here.val.length := by simpa using e8
  have tot : 2 ^ here.val.length * s.val.length ≤ 2 ^ 10 := by rw [s3, ← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold steer.hashes_loop0_loop1
  refine spec_bind (index_loop _ (fun p (u : Vec Sponge) => u.val.length = p * s.val.length ∧ (∀ e ∈ u.val, Fed pos x inp b.val e) ∧ ∀ p' < p, ∀ e ∈ s.val,
      ∃ e' ∈ u.val, ∀ n, e'.2.val.testBit n ↔ e.2.val.testBit n ∨ ∃ i < here.val.length, (nats here.val)[i]! = n ∧ p'.testBit i)
    (fun u => AllFed pos x inp b.val u.val) _ _ _ (by simp) ⟨by simp, nofun, nofun⟩ ?_ ?_) fun u hu => (spec_ok _).2 ⟨eb'.2, hu, by dsimp only; omega⟩
  · rintro p it it' u hp e ⟨a1, a2, a3⟩
    simp only [steer.hashes_loop0_loop1.body, e, bind_tc_ok]
    step as ⟨t, et, lt⟩
    have lt : t.val.length = b.val - a.val := by simpa using lt
    step as ⟨block, ebl⟩
    step with block_spec hf a (b.val - a.val) here ⟨eh ▸ List.nodup_range.filter _, fun n hn => by have := (mem n).1 hn; omega⟩ p block (ebl ▸ lt)
      as ⟨y, bits, y1, y2, y3⟩
    have room : (p.val + 1) * s.val.length ≤ 2 ^ 10 := (Nat.mul_le_mul_right _ (by omega)).trans tot
    rw [Nat.succ_mul] at room
    step with feed_spec inp a.val (b.val - a.val) s u s1 y bits ⟨y1, fun j hj => by
      rw [y2 j hj, ebl, getElem!_pos t.val j (by omega)]
      simp only [inp, et, List.slice, List.getElem_take, List.getElem_drop]
      rw [getElem!_pos input.val _ (by omega)]⟩ (fun n hn => by
        obtain ⟨i, h1, h2, -⟩ := (y3 n).1 hn
        have := (mem n).1 (by rw [← h2, getElem!_pos _ i (by simpa [nats] using h1)]; exact List.getElem_mem _)
        omega) (by omega) as ⟨v, u', v1, v2, v3, v4⟩
    rw [show a.val + (b.val - a.val) = b.val by omega] at v3
    refine ⟨_, rfl, by rw [v1, List.length_append, a1, v2, Nat.succ_mul], fun z hz => ?_, fun p' hp' z hz => ?_⟩
    · rw [v1] at hz; exact (List.mem_append.1 hz).elim (a2 z) (v3 z)
    · rw [v1]
      by_cases d : p' = p.val
      · obtain ⟨z', h1, h2⟩ := v4 z hz
        exact ⟨z', List.mem_append_right _ h1, fun n => by rw [h2, Nat.testBit_or, Bool.or_eq_true, y3, d]⟩
      · obtain ⟨z', h1, h2⟩ := a3 p' (by omega) z hz
        exact ⟨z', List.mem_append_left _ h1, h2⟩
  · rintro it it' u e ⟨a1, a2, a3⟩
    simp only [steer.hashes_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a2, fun ch hc => ?_, by rw [a1, e8, s3, count, pow_add, Nat.mul_comm]⟩
    obtain ⟨z, z1, z2⟩ := s2 (Nat.ofBits fun n : Fin 10 => ch.testBit n ∧ pos n < a.val) fun n hn => by
      rw [Nat.testBit_ofBits] at hn
      split at hn
      · exact ⟨‹_›, (of_decide_eq_true hn).2⟩
      · cases hn
    obtain ⟨z', h1, h2⟩ := a3 (Nat.ofBits fun i : Fin here.val.length => ch.testBit (nats here.val)[i.val]!) (e8 ▸ Nat.ofBits_lt_two_pow _) z z1
    refine ⟨z', h1, Nat.eq_of_testBit_eq fun n => Bool.eq_iff_iff.2 ((h2 n).trans ⟨fun h => ?_, fun h => ?_⟩)⟩
    · rcases h with h | ⟨i, i1, i2, i3⟩
      · rw [z2, Nat.testBit_ofBits] at h
        split at h
        · exact (of_decide_eq_true h).1
        · cases h
      · rwa [Nat.testBit_ofBits_lt _ _ i1, i2] at i3
    · obtain ⟨n1, n2⟩ := hc n h
      by_cases d : pos n < a.val
      · exact .inl (by rw [z2, Nat.testBit_ofBits_lt _ _ n1]; exact decide_eq_true ⟨h, d⟩)
      · obtain ⟨i, i1, i2⟩ := List.getElem_of_mem ((mem n).2 ⟨n1, by omega, n2⟩)
        have i1' : i < here.val.length := by simpa [nats] using i1
        rw [← getElem!_pos _ i i1] at i2
        exact .inr ⟨i, i1', i2, by rwa [Nat.testBit_ofBits_lt _ _ i1', i2]⟩

theorem hashes_spec (input : Slice U8) (li : input.val.length < 2 ^ 20) (hp : ∀ n < 10, pos n < input.val.length) (n : Usize) (hn : n.val ≤ 64) :
    steer.hashes input flips n ⦃ v => v.val.length = 1024 ∧ ∀ ch < 1024, bytes (v.val[ch]!).val =
      real.h (flipped pos x (fun j => (input.val[j]!).val) ch input.val.length) n.val ++ .replicate (64 - n.val) 0 ⦄ := by
  set inp : ℕ → ℕ := fun j => (input.val[j]!).val with hinp
  unfold steer.hashes
  step as ⟨y, hy⟩
  simp only [lift, bind_tc_ok]
  generalize ev : alloc.slice.Slice.into_vec _ = v
  have ev : v.val = [(y, 0#usize)] := ev ▸ rfl
  refine spec_bind (sponges_spec hf input li v (ev ▸ ⟨fun e he => by obtain rfl := List.mem_singleton.1 he; exact ⟨hy, by simp⟩,
    fun ch hc => ⟨_, List.mem_cons_self, Nat.eq_of_testBit_eq fun n => by have := mt (hc n) (by omega); simpa using this⟩, by simp⟩)) fun s ⟨s1, s2, s3⟩ => ?_
  rw [List.countP_eq_length.2 fun n hn => decide_eq_true (hp n (List.mem_range.1 hn))] at s3
  replace s3 : s.val.length = 1024 := s3
  step with fresh_rows core.clone.CloneU8 (fun _ => rfl) 0#u8 s.len as ⟨out, lo, zo⟩
  let due (ch : ℕ) := real.h (flipped pos x inp ch input.val.length) n.val ++ List.replicate (64 - n.val) 0
  unfold steer.hashes_loop1
  refine index_loop _ (fun j (o : Vec (Std.Array U8 64#usize)) => o.val.length = 1024 ∧ (∀ e ∈ s.val.take j, bytes (o.val[e.2.val]!).val = due e.2.val) ∧
    ∀ ch < 1024, bytes ((o.val[ch]!).val.drop n.val) = .replicate (64 - n.val) 0) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simpa [s3] using lo, by simp, fun ch hc => ?_⟩
    refine List.ext_getElem (by simp [bytes]) fun i i1 i2 => ?_
    have i2 : i < 64 - n.val := by simpa using i2
    have := zo ch (by simpa [s3] using hc) (n.val + i) (by show _ < 64; omega)
    simp only [bytes, List.getElem_map, List.getElem_drop, List.getElem_replicate]
    rw [← getElem!_pos, this]; rfl
  · rintro j it it' o hj e ⟨a1, a2, a3⟩
    have hj : j.val < s.val.length := by simpa using hj
    simp only [steer.hashes_loop1.body, e, bind_tc_ok]
    step as ⟨z, c, ez⟩
    obtain ⟨f1, f2⟩ := s1 (z, c) (ez ▸ List.getElem_mem _)
    dsimp only at f1 f2
    have c1 : c.val < 1024 := Nat.lt_pow_two_of_testBit (n := 10) _ fun i hi => by have := mt (f2 i) (by omega); simpa using this
    step as ⟨z1, e1⟩
    subst e1
    step with Mldsa.finish_spec z1 f1 as ⟨t, ht⟩
    step as ⟨z', c', ez'⟩
    obtain ⟨-, rfl⟩ := Prod.mk.inj (ez.trans ez'.symm)
    step as ⟨a, back, ea, eb⟩
    have la : a.val.length = 64 := a.property
    step as ⟨s2, back1, e2, l2, eb1⟩
    have l2 : s2.val.length = n.val := by simpa using l2
    step with Mldsa.squeeze_spec t s2 ht as ⟨t', s3', l3, e3, _⟩
    rw [l2] at l3 e3
    have new : (back1 s3').val = s3'.val ++ a.val.drop n.val := by
      rw [eb1, ← l3]; simp [List.setSlice!, Nat.min_eq_left (show s3'.val.length ≤ 64 by omega), la]
    have old := a3 _ c1
    rw [getElem!_pos o.val _ (by omega), ← ea] at old
    have get (k : ℕ) : (back (back1 s3')).val[k]! = if k = c.val then back1 s3' else o.val[k]! := by
      rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    have hit : bytes (back1 s3').val = due c.val := by rw [new, bytes_append, e3, old, Mldsa.read_h]
    refine ⟨_, rfl, by rw [eb]; simpa using a1, fun y hy => ?_, fun ch hc => ?_⟩
    · rw [get]
      split
      · rename_i d; rw [hit, d]
      · rename_i d
        rw [List.take_succ_eq_append_getElem hj, List.mem_append, List.mem_singleton, ← ez] at hy
        exact a2 y (hy.resolve_right fun g => d (g ▸ rfl))
    · rw [get]
      split
      · rw [new, List.drop_left' l3, old]
      · exact a3 ch hc
  · rintro it it' o e ⟨a1, a2, -⟩
    simp only [steer.hashes_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun ch hc => ?_⟩
    obtain ⟨y, y1, rfl⟩ := s2 ch fun i hi => by
      have : i < 10 := not_le.1 fun d => by rw [Nat.testBit_lt_two_pow (hc.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) d))] at hi; cases hi
      exact ⟨this, hp i this⟩
    exact a2 y (by simpa using y1)

end Refine.GlazeJoined.Steers
