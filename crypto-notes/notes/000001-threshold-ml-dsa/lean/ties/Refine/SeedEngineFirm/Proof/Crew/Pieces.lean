import Refine.SeedEngineFirm.Statement.Crew
import Refine.SeedEngineFirm.Proof.Pads.Raw
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngineFirm.Proof.Fit.Through
/-! # The pieces of keys, four at a time -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Crew
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock readByte)
open Refine.Mldsa (st read cshakeHead)
open Start Reader
open seed_engine.firm.crew (Pieces)

theorem number_join (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by simp [Rust.number, Nat.ofDigits_append]
theorem number_words (l : List U64) : number (l.flatMap fun x => le 8 x.val) = wide l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have : x.val < 256 ^ 8 := x.hBounds
    rw [List.flatMap_cons, wide_cons, ← ih, number_join, number_le, Nat.mod_eq_of_lt this, le_length]; norm_num
theorem key_spec (x : k.K) : firm.crew.key x ⦃ r => bytes r.val = kBytes (elK x) ⦄ := by
  unfold firm.crew.key firm.crew.key_loop
  refine index_loop _ (fun j (s : k.K × Array U8 32#usize) => s.1 = x ∧ (bytes s.2.val).take (8 * j) = (x.val.take j).flatMap fun w => le 8 w.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro w it it' ⟨y, o⟩ hw e ⟨rfl, h⟩
    have hw : w.val < 4 := hw
    simp only [firm.crew.key_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s1, back, hs1, hs1', hb⟩
    step as ⟨z, hz⟩
    simp only [Std.lift, bind_tc_ok]
    step as ⟨s3, hs3⟩
    have hn : (bytes s3.val).length = 8 := by simp [hs3]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hb, put_bytes, hi, show 8 * (w.val + 1) = 8 * w.val + (bytes s3.val).length by omega, put_take _ _ _ (by simp at hn ⊢; omega), h, hs3,
      to_slice_val, u64_to_le, List.take_succ_eq_append_getElem (by simpa using hw), List.flatMap_append, hz]; simp
  · rintro it it' ⟨y, o⟩ e ⟨-, h⟩
    simp only [firm.crew.key_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, by rw [kBytes_elK, ← number_words, ← h, le_number _ (by simp)]⟩

/-- The piece of a seed with its set U for the set B. -/
def piece (nm seed : Bytes) (U B : ℕ) : K := kOf (read (prf seed "seed-engine/firm-key" (nm ++ le 4 U ++ le 4 B)) 0 32)
/-- The sponges start after the label, and the block holds the name. -/
def Ready (p : Pieces) (nm : Bytes) : Prop := nm.length = 64 ∧ st p.start = absorb 136 (cshakeHead kmacName (text "seed-engine/firm-key")) ∧
  Between nm (le 4 0 ++ closing 72) 4 p.block
/-- The first n lanes have taken these seeds and sets. -/
def Took (p : Pieces) (nm : Bytes) (n : ℕ) (seed : ℕ → Bytes) (U : ℕ → ℕ) : Prop := ∀ l < n, (seed l).length = 32 ∧ U l < 2 ^ 32 ∧
  side p.keyed l = xorBlock (keyed (text "seed-engine/firm-key") (seed l)) (nm ++ le 4 (U l) ++ (le 4 0 ++ closing 72))
theorem new_spec (k : keys.Keys) (kid : Array U8 64#usize) :
    Pieces.new k kid ⦃ p => Ready p (digest "seed-engine/firm-key-name" (bytes k.«name».val ++ bytes kid.val)) ⦄ := by
  unfold Pieces.new
  step as ⟨s, b1, hs, hs', hb1⟩
  simp only [Std.lift, bind_tc_ok]
  step with digest_spec "seed-engine/firm-key-name" _ (by unfold Label; decide) as ⟨a, ha⟩
  step as ⟨s5, hs5⟩
  step as ⟨s6, b2, hs6, hs6', hb2⟩
  step as ⟨s8, hs8⟩
  step as ⟨b3, hb3⟩
  step with prefix_spec _ _ (toStr_short (s := "KMAC") (by decide)) (toStr_short (s := "seed-engine/firm-key") (by decide)) as ⟨start, hst⟩
  step as ⟨s9, _⟩
  step as ⟨s10, _⟩
  rw [text_kmac, text_toStr (by decide)] at hst
  have ea : bytes a.val = digest "seed-engine/firm-key-name" (bytes k.«name».val ++ bytes kid.val) := by simpa [joined, parts, Array.make] using ha
  have e1 : bytes (b1 s5).val = bytes a.val ++ List.replicate 8 0 ++ List.replicate 3 0 ++ List.replicate 61 0 := by
    rw [hb1, put_mid [] (List.replicate 64 0) (List.replicate 72 0) _ s5.val 0 (by decide +kernel) rfl (by simp [hs5]), hs5, to_slice_val]
    simp
  have e2 : bytes (b2 s8).val = bytes a.val ++ List.replicate 8 0 ++ [0, 1, 4] ++ List.replicate 61 0 := by
    rw [hb2, put_mid _ _ _ _ s8.val 72 e1 (by simp) (by simp [hs8]), hs8]; rfl
  refine ⟨by rw [← ea]; simp, hst, List.replicate 4 0, rfl, ?_⟩
  have la : (bytes a.val).length = 64 := by simp
  rw [hb3, Array.set_val_eq, bytes, List.map_set, ← bytes, e2, ← ea, List.append_assoc, List.append_assoc, List.set_append_right _ _ (by rw [la]; decide), la,
    List.append_assoc]
  exact congrArg _ (by decide +kernel)
theorem take_spec (p : Pieces) (k : keys.Keys) (these : Slice Usize) {nm} (hp : Ready p nm) (h4 : these.val.length ≤ 4)
    (hl : ∀ l ∈ these.val, l.val < k.sets.val.length) (hs : k.seeds.val.length = k.sets.val.length) : Pieces.key p k these ⦃ r => Ready r nm ∧
      Took r nm these.val.length (fun l => (keyList k.seeds)[(nats these.val)[l]!]!) fun l => (nats k.sets.val)[(nats these.val)[l]!]! ⦄ := by
  have first (s : lanes.States) (b : Array U8 136#usize) (hb : Pads.KeyBlock b) : Pieces.key_loop0 ⟨0#usize, these.len⟩ s k these b ⦃ s' k' _ => k' = k ∧
      Fed s s' (fun l => keyBlock (keyList k.seeds)[(nats these.val)[l]!]!) these.val.length ⦄ := by
    unfold Pieces.key_loop0
    refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize) => Pads.KeyBlock q.2 ∧
      Fed s q.1 (fun l => keyBlock (keyList k.seeds)[(nats these.val)[l]!]!) i) _ _ _ _ (by simp) ⟨hb, Fed.zero _ _⟩ ?_ ?_
    · rintro i it it' ⟨s1, b1⟩ hi e ⟨h1, h2⟩
      have hi' : i.val < these.val.length := by simpa using hi
      have hp := hl _ (List.getElem_mem hi')
      simp only [Pieces.key_loop0.body, e, bind_tc_ok]
      step as ⟨u, back, _, hu, hback⟩
      step as ⟨j, hj⟩
      subst hj
      step as ⟨a, ha⟩
      step as ⟨v, hv⟩
      step as ⟨w, hw⟩
      step as ⟨s2, hs⟩
      have e' := h1.set (b' := back w) (w := a.val) (i := 5) rfl (by simp) (by rw [hback, hw, hv, to_slice_val])
      refine ⟨_, rfl, ⟨_, by simp, e'⟩, h2.next hs ?_⟩
      rw [e', Start.nats_get _ _ hi', keyList_get _ _ (by omega), ha, keyBlock]
    · rintro it it' ⟨s1, b1⟩ e ⟨-, h2⟩
      simp only [Pieces.key_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using h2⟩
  have second (s : lanes.States) : Pieces.key_loop1 ⟨0#usize, these.len⟩ s p.block k these ⦃ s' b => Between nm (le 4 0 ++ closing 72) 4 b ∧
      Fed s s' (fun l => nm ++ le 4 (nats k.sets.val)[(nats these.val)[l]!]! ++ (le 4 0 ++ closing 72)) these.val.length ⦄ := by
    unfold Pieces.key_loop1
    refine index_loop _ (fun i (q : lanes.States × Array U8 136#usize) => Between nm (le 4 0 ++ closing 72) 4 q.2 ∧
      Fed s q.1 (fun l => nm ++ le 4 (nats k.sets.val)[(nats these.val)[l]!]! ++ (le 4 0 ++ closing 72)) i) _ _ _ _ (by simp) ⟨hp.2.2, Fed.zero _ _⟩ ?_ ?_
    · rintro i it it' ⟨s1, b1⟩ hi e ⟨h1, h2⟩
      have hi' : i.val < these.val.length := by simpa using hi
      have hq := hl _ (List.getElem_mem hi')
      simp only [Pieces.key_loop1.body, e, bind_tc_ok]
      step as ⟨u, back, _, hu, hback⟩
      step as ⟨j, hj⟩
      subst hj
      step as ⟨a, ha⟩
      simp only [Std.lift, bind_tc_ok]
      step as ⟨w, hw⟩
      step as ⟨s2, hs⟩
      have e' := h1.set (b' := back w) (w := (core.num.U32.to_le_bytes a).val) (i := 64) hp.1 (by simp) (by rw [hback, hw, to_slice_val])
      refine ⟨_, rfl, ⟨_, by simp, e'⟩, h2.next hs ?_⟩
      rw [e', Start.nats_get _ _ hi', Start.nats_get _ _ hq, u32_to_le, ha]
    · rintro it it' ⟨s1, b1⟩ e h
      simp only [Pieces.key_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold Pieces.key
  step as ⟨s, back, _, hs, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step with first s3 (back s2) ⟨List.replicate 32 0, by simp, by rw [hback, hs2, hs1, key_block, keyBlock]⟩ as ⟨s4, k', b, e, h1⟩
  subst e
  step as ⟨s5, hs5⟩
  step with second s5 as ⟨s6, a, h2, h3⟩
  refine spec_bind (wipe_bytes b) fun _ _ => (spec_ok _).2 ⟨⟨hp.1, hp.2.1, h2⟩, fun l lt => ⟨?_, ?_, ?_⟩⟩
  · have := hl _ (List.getElem_mem lt)
    simp only [Start.nats_get _ _ lt, keyList_get _ _ (show these.val[l].val < k'.seeds.val.length by omega)]; simp
  · simp only [← nats_bang]; exact UScalar.hBounds _
  · rw [h3 l (by omega), if_pos lt, hs5 l (by omega), h1 l (by omega), if_pos lt, hs3 l (by omega), hp.2.1, keyed]
/-- The set B enters the block in the upper half of word 8. -/
theorem with_set (A : State) (nm : Bytes) (hn : nm.length = 64) {U : ℕ} (hU : U < 2 ^ 32) (B : U32) (w : ℕ) (hw : w < 25) :
    Fips204.Keccak.lane (xorBlock A (nm ++ le 4 U ++ le 4 B.val ++ closing 72)) w = if w = 8 then
      Fips204.Keccak.lane (xorBlock A (nm ++ le 4 U ++ (le 4 0 ++ closing 72))) w ^^^ BitVec.ofNat 64 (B.val * 2 ^ 32) else
      Fips204.Keccak.lane (xorBlock A (nm ++ le 4 U ++ (le 4 0 ++ closing 72))) w := by
  have hB : B.val < 2 ^ 32 := B.hBounds
  have num (b : ℕ) (hb : b < 2 ^ 32) : number (((nm ++ le 4 U ++ (le 4 b ++ closing 72)).drop (8 * 8)).take 8) = U + b * 2 ^ 32 := by
    rw [List.append_assoc, List.drop_left' hn, ← List.append_assoc, List.take_left' (by simp), number_join, number_le, number_le, le_length]
    omega
  rw [List.append_assoc _ (le 4 B.val), lane_xorBlock _ _ 17 (by simp [hn, closing]) w hw, lane_xorBlock _ _ 17 (by simp [hn, closing]) w hw]
  by_cases c : w = 8
  · subst c
    rw [if_pos rfl, if_pos (by decide), if_pos (by decide), num _ hB, num 0 (by decide), BitVec.xor_assoc]
    congr 1
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      zero_mul, add_zero, Nat.add_comm, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hU, Nat.or_comm]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_mul]
    by_cases k : 32 ≤ i
    · rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by decide) k))]; simp
    · simp [k]
  · rw [if_neg c]
    split
    · congr 3
      by_cases k : w < 8
      · simp only [List.append_assoc, List.drop_append_of_le_length (show 8 * w ≤ nm.length by omega),
          List.take_append_of_le_length (show 8 ≤ (nm.drop (8 * w)).length by simp; omega)]
      · simp only [← List.append_assoc, List.drop_append, List.drop_of_length_le (show (nm ++ le 4 U ++ le 4 _).length ≤ 8 * w by simp; omega),
          List.length_append, le_length]
    · rfl
theorem make_spec (p : Pieces) (src : Option Usize) (sets : Slice U32) (which : Slice Usize) {nm n seed U} (hp : Ready p nm) (ht : Took p nm n seed U)
    (h4 : which.val.length ≤ 4) (hw : ∀ i ∈ which.val, i.val < sets.val.length) (hs : ∀ l ∈ src, l.val < 4) : Pieces.make p src sets which ⦃ r =>
      Ready r nm ∧ Took r nm n seed U ∧ ∀ l < which.val.length, ∀ a, a = (src.map (·.val)).getD l → a < n →
        kOf (read (readByte (side r.states l)) 0 32) = piece nm (seed a) (U a) (nats sets.val)[(nats which.val)[l]!]! ⦄ := by
  have first : Pieces.make_loop0 ⟨0#usize, 25#usize⟩ p src ⦃ r => r = { p with states := r.states } ∧
      ∀ w < 25, ∀ l < 4, wd r.states.words w l = wd p.keyed.words w ((src.map (·.val)).getD l) ⦄ := by
    unfold Pieces.make_loop0
    refine spec_mono (set_loop (·.states.words.val) _ (fun w (v : Array U64 4#usize) => ∀ l < 4, (v.val[l]!).bv = wd p.keyed.words w ((src.map (·.val)).getD l))
      (fun r => r = { p with states := r.states }) _ _ p (by simp) (by simp) rfl ?_ ?_) fun r h => ⟨h.2.1, fun w hw => h.2.2.1 w (by simp) hw⟩
    · intro w it it' x _ hw e _ hx _
      have hw : w.val < 25 := hw
      have ek : x.keyed = p.keyed := by rw [hx]
      simp only [Pieces.make_loop0.body, e, bind_tc_ok, uncurry_apply_pair, ek, Gr.aget p.keyed.words w hw]
      cases src with
      | none =>
        simp only [bind_tc_ok]
        step as ⟨a, ha⟩
        exact ⟨_, _, rfl, by simp [ha], fun _ _ => rfl, by rw [hx]⟩
      | some l =>
        simp only [bind_tc_ok, Gr.aget (n := 4#usize) _ l (hs l rfl)]
        step as ⟨a, ha⟩
        exact ⟨_, _, rfl, by rw [ha, Array.set_val_eq], fun j hj => by rw [Gr.repeat_at 4#usize _ hj]; rfl, by rw [hx]⟩
    · intro it it' x e
      simp [Pieces.make_loop0.body, e]
  have second (q : Pieces) : Pieces.make_loop1 ⟨0#usize, which.len⟩ q sets which ⦃ r => r = { q with states := r.states } ∧ ∀ w l, wd r.states.words w l =
      if w = 8 ∧ l < which.val.length then wd q.states.words w l ^^^ BitVec.ofNat 64 ((nats sets.val)[(nats which.val)[l]!]! * 2 ^ 32) else wd q.states.words w l ⦄ := by
    unfold Pieces.make_loop1
    refine index_loop _ (fun i (r : Pieces) => r = { q with states := r.states } ∧ ∀ w l, wd r.states.words w l =
      if w = 8 ∧ l < i then wd q.states.words w l ^^^ BitVec.ofNat 64 ((nats sets.val)[(nats which.val)[l]!]! * 2 ^ 32) else wd q.states.words w l)
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro l it it' x hl e ⟨h1, h2⟩
      have hl : l.val < which.val.length := by simpa using hl
      have := hw _ (List.getElem_mem hl)
      simp only [Pieces.make_loop1.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      subst hi
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      step as ⟨v, hv, _⟩
      step as ⟨a, ha⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, _, hi5⟩
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨a2, ha2⟩
      have ev : v.bv = BitVec.ofNat 64 ((nats sets.val)[(nats which.val)[l.val]!]! * 2 ^ 32) := BitVec.eq_of_toNat_eq (by
        rw [Start.nats_get _ _ hl, Start.nats_get _ _ this, ← hb, BitVec.toNat_ofNat]
        exact hv.trans (by rw [hc, U32.cast_U64_val_eq, Nat.shiftLeft_eq, U64.size, U64.numBits]; rfl))
      refine ⟨_, rfl, by rw [h1], fun w y => ?_⟩
      rw [hback, wd_xor 8#usize l ha hi4 hi5 ha1 ha2, h2, ev, show (8#usize : Usize).val = 8 from rfl]
      by_cases c : w = 8 ∧ y = l.val
      · rw [if_pos c, if_neg (by omega), if_pos (by omega), c.2]
      · rw [if_neg c]; exact if_congr (by omega) rfl rfl
    · rintro it it' x e h
      simp only [Pieces.make_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  unfold Pieces.make
  step with first as ⟨q, q1, q2⟩
  step with second q as ⟨r, r1, r2⟩
  step as ⟨s, hs'⟩
  refine ⟨by rw [r1, q1]; exact hp, by rw [r1, q1]; exact ht, fun l hl a ea ha => ?_⟩
  obtain ⟨t1, t2, t3⟩ := ht a ha
  have a4 : a < 4 := by cases src with | none => exact ea ▸ (show l < 4 by omega) | some j => exact ea ▸ hs j rfl
  have key : side r.states l = xorBlock (keyed (text "seed-engine/firm-key") (seed a)) (nm ++ le 4 (U a) ++ le 4 (sets.val[(nats which.val)[l]!]!).val ++ closing 72) :=
    side_of_words fun w hw => by
      rw [with_set _ _ hp.1 t2 _ w hw, ← t3, lane_side _ _ _ hw, r2,
        q2 w hw l (by omega), ← nats_bang, ← ea]
      simp only [hl, and_true, wd]
  rw [piece, prf]
  refine congrArg kOf (read_congr fun j hj => ?_)
  rw [kmac_short _ _ _ t1 (by simp [hp.1]), hs' l (by omega), Nat.zero_add, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← nats_bang,
    show (nm ++ le 4 (U a) ++ le 4 _).length = 72 by simp [hp.1], key, Nat.zero_add, Function.iterate_one]
theorem add_spec (p : Pieces) (l : Usize) (x : k.K) (hl : l.val < 4) :
    Pieces.add p l x ⦃ r => elK r = elK x + kOf (read (readByte (side p.states l.val)) 0 32) ⦄ := by
  unfold Pieces.add Pieces.add_loop
  refine spec_mono (fill_loop _ (fun w v => v = x.val[w]! ^^^ (p.states.words.val[w]!).val[l.val]!) _ _ x (by simp) (by simp) ?_ ?_) fun r h => ?_
  · intro w it it' y _ hw e _ hy
    have hw : w.val < 4 := hw
    simp only [Pieces.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, Gr.aget p.states.words w (by show _ < 25; omega), Gr.aget (n := 4#usize) _ l hl, Gr.aget y w hw, Std.lift,
      hy _ (.inr le_rfl)]
    step as ⟨a, ha⟩
    rw [ha]
  · intro it it' y e
    simp [Pieces.add_loop.body, e]
  · let z := (List.range 4).map fun w => (p.states.words.val[w]!).val[l.val]!
    have e : r.val = List.zipWith (· ^^^ ·) x.val z := List.ext_getElem (by simp [z]) fun i a b => by
      have := h.1 i (by simp) (by simpa using a)
      rw [getElem!_pos r.val i a, getElem!_pos x.val i (by simpa using a)] at this
      simpa [z] using this
    rw [elK, e, wide_xor (by simp [z]), digits_xor, kOf, ← number_words z, show 32 = 8 + (8 + (8 + 8)) from rfl, read_add, read_add, read_add,
      ← side_bytes _ _ 0 (by decide), ← side_bytes _ _ 1 (by decide), ← side_bytes _ _ 2 (by decide), ← side_bytes _ _ 3 (by decide)]
    simp [z, List.range_succ, u64_to_le, elK]

end Refine.SeedEngineFirm.Proof.Crew
