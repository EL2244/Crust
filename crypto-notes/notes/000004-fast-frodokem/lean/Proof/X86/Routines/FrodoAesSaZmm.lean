import Proof.X86.WideLanes
import Proof.X86.Routines.FrodoAes
import Proof.X86.Routines.FrodoAesSaVnniLaid
import Proof.X86.Routines.FrodoAesShape

/-!
# `frodo_aes_sa_vnni`, and lemmas that other variants of `aes_sa` use

A pass makes 32 columns of `S A`, eight in each lane, and a step takes two rows of `A`. Before step
`t` the registers 16 and 17 hold the rows `2 t` and `2 t + 1` in pairs, 18 and 19 the next two rows
after the first stage of AES, and the low halves of the 32-bit fields of 0 to 15 the sums.
`sa_stage` is what the lists of the routine compute, and `sa_form` the `aes_form` from it.
-/

namespace FrodoAsm.X86

open Frodo

/-- A round key in each lane. -/
def sa_key (c : aes_call) (m0 : Memory) (r : Nat) : BitVec 512 :=
  wjoin V512 fun _ => c.key m0 r

theorem zlane_sa_key {l : Nat} (h : l < 4) (c : aes_call) (m0 : Memory) (r : Nat) :
    zlane (sa_key c m0 r) l = c.key m0 r := zlane_wjoin (sz := V512) h _

/-- The broadcast of a round key from memory that a call has not written. -/
theorem sa_key_load {c : aes_call} (hc : c.ok) {m0 m : Memory} (h : agrees_outside c.ws m0 m)
    {i : Nat} (hi : i % 16 = 0 ∧ i ≤ 160) :
    wdup V512 id (zero_ext (load128 (c.rk + BitVec.ofNat 64 i) m)) =
      sa_key c m0 (i / 16) := by
  rw [load128_of_agrees_outside_offset h (fun q hq => (hc.kept q hq).2) i (by omega), wdup,
    zlane_zx128, sa_key, aes_call.key, rkey_read _ _ (by omega),
    show 16 * (i / 16) = i by omega]
  rfl

/-- Sixteen bytes of the scratch. -/
abbrev sa_block (c : aes_call) (m : Memory) (i : Nat) : BitVec 128 :=
  load128 (c.scratch + BitVec.ofNat 64 i) m

/-- Lane `l` of the registers 16 and 17 holds the words of `a` and `b` in pairs, and that of 18
and 19 holds `a'` and `b'`. -/
def sa_staged (z : BitVec 5 → BitVec 512) (l : Nat) (a b a' b' : BitVec 128) : Prop :=
  zlane (z 16#5) l = punpckwd 0 a b ∧ zlane (z 17#5) l = punpckwd 64 a b ∧
    zlane (z 18#5) l = a' ∧ zlane (z 19#5) l = b'

/-- Two words of the copy of `s` in each 32-bit field. -/
def sa_secret (c : aes_call) (m : Memory) (i : Nat) : BitVec 128 :=
  pdup 32 (zlane (replicate_to (load32 (c.scratch + BitVec.ofNat 64 i) m)) 0)

/-- What the lists of a variant compute. `Keys` is where the round keys are, and `pre` and `post`
are the two stages of AES. -/
structure sa_stage (c : aes_call) (m0 : Memory) (keys head step : List instruction)
    (Keys : (BitVec 5 → BitVec 512) → Memory → Prop) (pre post : BitVec 128 → BitVec 128) :
    Prop where
  /-- The two stages are the last eight rounds. -/
  tail : ∀ s, post (pre s) = aes_tail (c.key m0) s
  /-- `Keys` depends only on the registers from 24 and on 128 bytes of the scratch. -/
  kept : ∀ {z z' m m'}, (∀ r : BitVec 5, 24 ≤ r.toNat → z' r = z r) →
    (∀ i, 5632 ≤ i → i + 64 ≤ 5760 → load512 (c.scratch + BitVec.ofNat 64 i) m' =
      load512 (c.scratch + BitVec.ofNat 64 i) m) → Keys z m → Keys z' m'
  /-- The keys are loaded. -/
  keys : ∀ v : wide_state, agrees_outside c.ws m0 v.mem → v.regs 2#4 = c.rk →
    v.regs 14#4 = c.scratch → reaches c.site c.rr [(c.scratch + 5632#64, 128)] (.run keys) v
      fun w => Keys w.zmm w.mem ∧ w.regs = v.regs
  head : ∀ (v : wide_state) (p : Nat), p + 64 ≤ 2 * c.n → Keys v.zmm v.mem →
    v.regs 8#4 = BitVec.ofNat 64 p → v.regs 14#4 = c.scratch →
    reaches c.site c.rr c.own (.run head) v fun w =>
      w.regs = v.regs ∧ w.mem = v.mem ∧ Keys w.zmm v.mem ∧
      (∀ k, k < 8 → w.zmm (BitVec.ofNat 5 k) = 0#512 ∧ w.zmm (BitVec.ofNat 5 (8 + k)) = 0#512) ∧
      ∀ l, l < 4 → zlane (w.zmm 22#5) l = sa_block c v.mem (p + 27904 + 16 * l) ∧
        sa_staged w.zmm l (post (pre (sa_block c v.mem 30720 ^^^ zlane (w.zmm 22#5) l)))
          (post (pre (sa_block c v.mem 30736 ^^^ zlane (w.zmm 22#5) l)))
          (pre (sa_block c v.mem 30752 ^^^ zlane (w.zmm 22#5) l))
          (pre (sa_block c v.mem 30768 ^^^ zlane (w.zmm 22#5) l))
  step : ∀ (v : wide_state) (x : Nat), x + 4 ≤ 2 * c.n → Keys v.zmm v.mem →
    v.regs 7#4 = BitVec.ofNat 64 x → v.regs 14#4 = c.scratch →
    reaches c.site c.rr c.own (.run step) v fun w =>
      w.regs = v.regs ∧ w.mem = v.mem ∧ Keys w.zmm v.mem ∧ w.zmm 22#5 = v.zmm 22#5 ∧
      ∀ l, l < 4 →
        sa_staged w.zmm l (post (zlane (v.zmm 18#5) l)) (post (zlane (v.zmm 19#5) l))
          (pre (sa_block c v.mem (8 * x + 30784) ^^^ zlane (v.zmm 22#5) l))
          (pre (sa_block c v.mem (8 * x + 30800) ^^^ zlane (v.zmm 22#5) l)) ∧
        ∀ k, k < 8 →
          zlane (w.zmm (BitVec.ofNat 5 k)) l = pdpwssd (zlane (v.zmm (BitVec.ofNat 5 k)) l)
            (zlane (v.zmm 16#5) l) (sa_secret c v.mem (x + (6400 + 2688 * k))) ∧
          zlane (w.zmm (BitVec.ofNat 5 (8 + k))) l =
            pdpwssd (zlane (v.zmm (BitVec.ofNat 5 (8 + k))) l)
              (zlane (v.zmm 17#5) l) (sa_secret c v.mem (x + (6400 + 2688 * k)))

/-- A statement about the numbers below 8. -/
theorem sa_eight {P : Nat → Prop} :
    (∀ k, k < 8 → P k) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 := by
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and,
    and_assoc]

/-- A load inside the scratch. -/
theorem sa_inside (c : aes_call) {i k : Nat} (h : i + k ≤ 30976 + 16 * c.n) :
    inside (c.scratch + BitVec.ofNat 64 i) k c.rr :=
  inside_offset (.tail _ (.tail _ (.tail _ (.head _)))) h

/-- The first block of eight columns of pass `u`. -/
def sa_first (c : aes_call) (u : Nat) : Nat := c.n / 8 + 4 * u - 4 * ((c.n + 31) / 32)

/-- The block of `A` at row `i` and the columns from `8 b`. -/
abbrev sa_row (c : aes_call) (m0 : Memory) (i b : Nat) : BitVec 128 :=
  Frodo.aes_block (load_list c.rk 176 m0) i (8 * b)

/-- The first `r` terms of entry `[k,j]` of `S A`. -/
def sa_sum (c : aes_call) (m0 : Memory) (r k j : Nat) : BitVec 16 :=
  bsum r fun i => w16 (load_list c.s (16 * c.n) m0) (k * c.n + i) *
    aes_entry16 (load_list c.rk 176 m0) i j

/-- What holds before pass `u`. -/
structure sa_outer (c : aes_call) (m0 : Memory) (Keys : (BitVec 5 → BitVec 512) → Memory → Prop)
    (u : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop where
  keys : Keys z m
  copied : c.copied m0 m
  /-- The columns that are done. -/
  done : ∀ k j, k < 8 → j < 8 * sa_first c u →
    load16 (c.out + BitVec.ofNat 64 (2 * (k * c.n + j))) m = sa_sum c m0 c.n k j

/-- What the registers hold before step `t` of the pass at the block `b`, in lane `l`. -/
structure sa_lane (c : aes_call) (m0 : Memory) (pre : BitVec 128 → BitVec 128) (b t : Nat)
    (z : BitVec 5 → BitVec 512) (l : Nat) : Prop where
  /-- The entry of `G`. -/
  G : zlane (z 22#5) l = aes_G (c.key m0) (8 * (b + l))
  /-- The rows of the step. -/
  now : 2 * t < c.n →
    zlane (z 16#5) l = punpckwd 0 (sa_row c m0 (2 * t) (b + l)) (sa_row c m0 (2 * t + 1) (b + l)) ∧
    zlane (z 17#5) l = punpckwd 64 (sa_row c m0 (2 * t) (b + l)) (sa_row c m0 (2 * t + 1) (b + l))
  /-- The rows of the next step. -/
  held : 2 * t + 2 < c.n →
    zlane (z 18#5) l = pre (aes_F (c.key m0) (2 * t + 2) ^^^ zlane (z 22#5) l) ∧
    zlane (z 19#5) l = pre (aes_F (c.key m0) (2 * t + 3) ^^^ zlane (z 22#5) l)
  sums : ∀ k d, k < 8 → d < 4 →
    field 16 (zlane (z (BitVec.ofNat 5 k)) l) (2 * d) = sa_sum c m0 (2 * t) k (8 * (b + l) + d) ∧
    field 16 (zlane (z (BitVec.ofNat 5 (8 + k))) l) (2 * d) =
      sa_sum c m0 (2 * t) k (8 * (b + l) + (4 + d))

/-- A load inside a region that is kept. -/
theorem sa_load_kept {rs : List (BitVec 64 × Nat)} {m m' : Memory} (h : agrees_outside rs m m')
    {a : BitVec 64} {off n : Nat} (hno : ∀ q ∈ rs, no_overlap (a + BitVec.ofNat 64 off, n) q)
    (w : Nat) {i k : Nat} (hi : off ≤ i ∧ i + k ≤ off + n) :
    load w k (a + BitVec.ofNat 64 i) m' = load w k (a + BitVec.ofNat 64 i) m := by
  have e := load_nat_of_agrees_outside_offset h hno (i - off) k (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hi.1] at e
  exact congrArg (BitVec.ofNat w) e

/-- Stores outside the copy of `s` keep it. -/
theorem sa_copied_kept {c : aes_call} (hc : c.ok) {m0 m m' : Memory} {rs : List (BitVec 64 × Nat)}
    (h : agrees_outside rs m m') {off n : Nat} (hn : off ≤ 6400 ∧ 27904 ≤ off + n)
    (hno : ∀ q ∈ rs, no_overlap (c.scratch + BitVec.ofNat 64 off, n) q) (hm : c.copied m0 m) :
    c.copied m0 m' := fun k j hk hj =>
  (sa_load_kept h hno 16 (k := 2) (by have := hc.size; omega)).trans (hm k j hk hj)

/-- A block of `A` from the tables. -/
theorem sa_row_eq {c : aes_call} {m0 : Memory} {i b : Nat} (hi : i < 65536) (hb : b < 8192) :
    aes_tail (c.key m0) (aes_F (c.key m0) i ^^^ aes_G (c.key m0) (8 * b)) = sa_row c m0 i b :=
  aes_tail_F_G _ (fun _ _ => rfl) hi (by omega)

/-- A word of a block of `A`. -/
theorem field_sa_row (c : aes_call) (m0 : Memory) (i b : Nat) {e : Nat} (he : e < 8) :
    field 16 (sa_row c m0 i b) e = aes_entry16 (load_list c.rk 176 m0) i (8 * b + e) :=
  (BitVec.setWidth_eq _).trans (aes_entry16_block _ i b he).symm

/-- A step adds two terms to a sum. -/
theorem sa_sum_step {c : aes_call} {m0 m : Memory} (hm : c.copied m0 m) {t k d j : Nat}
    (ht : 2 * t + 1 < c.n) (hk : k < 8) (hd : d < 4) {s a : BitVec 128}
    (hs : field 16 s (2 * d) = sa_sum c m0 (2 * t) k j)
    (h0 : field 16 a (2 * d) = aes_entry16 (load_list c.rk 176 m0) (2 * t) j)
    (h1 : field 16 a (2 * d + 1) = aes_entry16 (load_list c.rk 176 m0) (2 * t + 1) j) :
    field 16 (pdpwssd s a (sa_secret c m (t * 2 ^ 2 + (6400 + 2688 * k)))) (2 * d) =
      sa_sum c m0 (2 * (t + 1)) k j := by
  have half : ∀ (x : BitVec 128) {e}, e < 2 → field 16 (field 32 x d) e = field 16 x (2 * d + e) :=
    fun x _ he => field_field (k := 2) rfl x d he
  have secret : ∀ e, e < 2 →
      field 16 (field 32 (sa_secret c m (t * 2 ^ 2 + (6400 + 2688 * k))) d) e =
        w16 (load_list c.s (16 * c.n) m0) (k * c.n + (2 * t + e)) := fun e he => by
    rw [sa_secret, field_pdup (by omega), zlane_duplicate _ rfl (by decide),
      field_duplicate_self _ (by decide), ← hm k _ hk (by omega)]
    refine (field_load_nat_for (k := 2) (n := 32) _ m (by omega)).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show t * 2 ^ 2 + (6400 + 2688 * k) + 2 * e =
      6400 + 2688 * k + 2 * (2 * t + e) by omega]
    rfl
  refine (half _ (e := 0) (by decide)).symm.trans ?_
  rw [field_pdpwssd hd, field_add32, field_madd32, secret 0 (by decide), secret 1 (by decide),
    half s (by decide), half a (by decide), half a (by decide), Nat.add_zero, hs, h0, h1,
    Nat.mul_succ, sa_sum, sa_sum, bsum_succ, bsum_succ, BitVec.add_assoc, BitVec.mul_comm,
    BitVec.mul_comm (aes_entry16 _ _ _)]
  rfl

/-- The even words of two lanes. -/
theorem field_sa_pack (a b : BitVec 128) {e : Nat} (he : e < 8) :
    field 16 (punpckwd 0 (punpckwd 0 (punpckwd 0 a b) (punpckwd 64 a b))
      (punpckwd 64 (punpckwd 0 a b) (punpckwd 64 a b))) e =
      if e < 4 then field 16 a (2 * e) else field 16 b (2 * (e - 4)) := by
  have h : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := decide) only [field_punpcklwd, field_punpckhwd, Nat.reduceMul, Nat.reduceSub,
      Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte]

/-- A word inside a store of 64 bytes. -/
theorem sa_read_inside (e : Nat) (a : BitVec 64) {i j : Nat} (h : e < 32 ∧ i = j + 2 * e)
    (x : BitVec 512) (m : Memory) :
    load16 (a + BitVec.ofNat 64 i) (store512 (a + BitVec.ofNat 64 j) x m) =
      field 16 x e := by
  rw [h.2, BitVec.ofNat_add, ← BitVec.add_assoc, read16_write512 h.1]

/-- A word outside a store of 64 bytes. -/
theorem sa_read_outside (a : BitVec 64) {i j : Nat}
    (h : (i + 2 ≤ j ∨ j + 64 ≤ i) ∧ i + 2 ≤ 2 ^ 64 ∧ j + 64 ≤ 2 ^ 64) (x : BitVec 512)
    (m : Memory) :
    load16 (a + BitVec.ofNat 64 i) (store512 (a + BitVec.ofNat 64 j) x m) =
      load16 (a + BitVec.ofNat 64 i) m :=
  load_word_of_no_overlap _ _ 2 64 x m (h.1.elim (no_overlap_of_offsets_le · h.2.2)
    fun h' => no_overlap_symm (no_overlap_of_offsets_le h' h.2.1))

set_option maxRecDepth 8000 in
/-- The end of a pass: the sums go to 32 columns of the output, and the columns before stay. -/
theorem sa_end_run {c : aes_call} (hc : c.ok) (v : wide_state) {b : Nat} (hb : 8 * b + 32 ≤ c.n)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (16 * b)) (h7 : v.regs 7#4 = c.out)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 (2 * c.n)) :
    reaches c.site c.rr [(c.out, 16 * c.n)] (.run frodo_sa_zmm_end) v fun w => ∀ k, k < 8 →
      (∀ j, j < 8 * b → load16 (c.out + BitVec.ofNat 64 (2 * (k * c.n + j))) w.mem =
        load16 (c.out + BitVec.ofNat 64 (2 * (k * c.n + j))) v.mem) ∧
      ∀ l e, l < 4 → e < 8 →
        load16 (c.out + BitVec.ofNat 64 (2 * (k * c.n + (8 * (b + l) + e)))) w.mem =
          if e < 4 then field 16 (zlane (v.zmm (BitVec.ofNat 5 k)) l) (2 * e)
          else field 16 (zlane (v.zmm (BitVec.ofNat 5 (8 + k))) l) (2 * (e - 4)) := by
  have hn : c.n ≤ 1344 := by have := hc.size; omega
  refine frodo_reaches (fun r hr => aes_own_apart hc r (List.mem_singleton.1 hr ▸ .head _)) ?_
  rw [frodo_state_eta v]
  wide_eval frodo_sa_zmm_end [h8, h7, h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, fun k hk => ?_⟩
  · repeat refine frodo_added_store (inside_offset (.head _) (by omega)) ?_
    exact frodo_added_nil
  · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun j hj => by simp (disch := omega) only [sa_read_outside], fun l e hl he => ?_⟩ <;>
      simp (disch := omega) only [sa_read_outside, sa_read_inside (8 * l + e),
        ← field_zlane (v := 16) (k := 8) rfl _ l he, zlane_wmap2 (sz := V512) hl, field_sa_pack,
        file32_read, Nat.reduceAdd]

abbrev sa_parts (keys head step : List instruction) (o1 o2 : Nat) : aes_parts :=
  ⟨2, 64, aes_shape_sa, head, step, frodo_leave_evex,
    .seq (.seq (.run frodo_zmm_copy_start) (.loop o1 o2 (.run frodo_zmm_copy))) (.run keys),
    .run frodo_sa_zmm_end, 23⟩

section
variable {c : aes_call} (hc : c.ok) {m0 : Memory} {keys head step : List instruction}
  {Keys : (BitVec 5 → BitVec 512) → Memory → Prop} {pre post : BitVec 128 → BitVec 128}
  (h : sa_stage c m0 keys head step Keys pre post)
include hc h

/-- Stores outside a part of the scratch keep the keys and the copy of `s`. -/
theorem sa_scratch_kept {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (hm : agrees_outside rs m m')
    (hno : ∀ q ∈ rs, no_overlap (c.scratch + 5248#64, 22656) q) {z z' : BitVec 5 → BitVec 512}
    (hz : ∀ r : BitVec 5, 24 ≤ r.toNat → z' r = z r) {u : Nat} (ho : sa_outer c m0 Keys u z m) :
    Keys z' m' ∧ c.copied m0 m' :=
  ⟨h.kept hz (fun _ h1 h2 => sa_load_kept hm hno 512 (k := 64) (by omega)) ho.keys,
    sa_copied_kept hc hm (by omega) hno ho.copied⟩

theorem sa_head {u : Nat} (hu : u < (c.n + 31) / 32) (v : wide_state) (ht : c.tables m0 v.mem)
    (ho : sa_outer c m0 Keys u v.zmm v.mem)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (16 * sa_first c u)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run head) v fun w => (sa_outer c m0 Keys u w.zmm w.mem ∧
      ∀ l, l < 4 → sa_lane c m0 pre (sa_first c u) 0 w.zmm l) ∧ w.regs = v.regs := by
  have hb : 8 * sa_first c u + 32 ≤ c.n ∧ c.n ≤ 1344 := by
    have := hc.size
    unfold sa_first
    omega
  refine reaches_imp (h.head v _ (by omega) ho.keys h8 h14) fun w _ ⟨hr, hm, hk, h0, hl⟩ =>
    ⟨⟨hm ▸ ⟨hk, ho.copied, ho.done⟩, fun l hl4 => ?_⟩, hr⟩
  obtain ⟨hG, h16, h17, h18, h19⟩ := hl l hl4
  have eG : zlane (w.zmm 22#5) l = aes_G (c.key m0) (8 * (sa_first c u + l)) := by
    rw [hG, ← ht.G _ (by omega), show 16 * sa_first c u + 27904 + 16 * l =
      27904 + 16 * (sa_first c u + l) by omega]
  have row : ∀ i, i < 2 → post (pre (sa_block c v.mem (30720 + 16 * i) ^^^ zlane (w.zmm 22#5) l)) =
      sa_row c m0 i (sa_first c u + l) := fun i hi => by
    rw [h.tail, eG, sa_block, ht.F i (by omega), sa_row_eq (by omega) (by omega)]
  refine ⟨eG, fun _ => ?_, fun _ => ?_, fun k d hk hd => ?_⟩
  · rw [h16, h17, row 0 (by decide), row 1 (by decide)]
    exact ⟨rfl, rfl⟩
  · rw [h18, h19, ← ht.F 2 (by omega), ← ht.F 3 (by omega)]
    exact ⟨rfl, rfl⟩
  · simp only [h0 k hk, field, zlane, bits_at, BitVec.extractLsb'_zero, BitVec.setWidth_zero]
    exact ⟨rfl, rfl⟩

theorem sa_step {u t : Nat} (hu : u < (c.n + 31) / 32) (hlt : t < c.n / 2) (v : wide_state)
    (ht : c.tables m0 v.mem) (ho : sa_outer c m0 Keys u v.zmm v.mem)
    (hi : ∀ l, l < 4 → sa_lane c m0 pre (sa_first c u) t v.zmm l)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 2 ^ 2)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run step) v fun w => (sa_outer c m0 Keys u w.zmm w.mem ∧
      ∀ l, l < 4 → sa_lane c m0 pre (sa_first c u) (t + 1) w.zmm l) ∧ w.regs = v.regs := by
  have hb : 8 * sa_first c u + 32 ≤ c.n ∧ c.n ≤ 1344 ∧ c.n % 2 = 0 := by
    have := hc.size
    unfold sa_first
    omega
  refine reaches_imp (h.step v _ (by omega) ho.keys h7 h14) fun w _ ⟨hr, hm, hk, h22, hl⟩ =>
    ⟨⟨hm ▸ ⟨hk, ho.copied, ho.done⟩, fun l hl4 => ?_⟩, hr⟩
  obtain ⟨⟨h16, h17, h18, h19⟩, hs⟩ := hl l hl4
  obtain ⟨eG, now, held, sums⟩ := hi l hl4
  refine ⟨h22 ▸ eG, fun hn => ?_, fun hn => ?_, fun k d hk hd => ?_⟩
  · rw [h16, h17, (held hn).1, (held hn).2, h.tail, h.tail, eG, sa_row_eq (by omega) (by omega),
      sa_row_eq (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  · rw [h18, h19, h22, ← ht.F _ (by omega), ← ht.F _ (by omega),
      show 8 * (t * 2 ^ 2) + 30784 = 30720 + 16 * (2 * (t + 1) + 2) by omega,
      show 8 * (t * 2 ^ 2) + 30800 = 30720 + 16 * (2 * (t + 1) + 3) by omega]
    exact ⟨rfl, rfl⟩
  · have e0 : 2 * d % 2 = 0 ∧ 2 * d / 2 = d := by omega
    have e1 : ¬(2 * d + 1) % 2 = 0 ∧ (2 * d + 1) / 2 = d := by omega
    rw [(hs k hk).1, (hs k hk).2, (now (by omega)).1, (now (by omega)).2]
    have hs := sums k d hk hd
    rw [(now (by omega)).1, (now (by omega)).2] at *
    refine ⟨sa_sum_step ho.copied (by omega) hk hd hs.1 ?_ ?_,
      sa_sum_step ho.copied (by omega) hk hd hs.2 ?_ ?_⟩ <;>
      simp (disch := omega) only [field_punpcklwd, field_punpckhwd, e0, e1, ↓reduceIte,
        field_sa_row]

set_option maxRecDepth 8000 in
theorem sa_end {u : Nat} (hu : u < (c.n + 31) / 32) (v : wide_state)
    (ho : sa_outer c m0 Keys u v.zmm v.mem)
    (hi : ∀ l, l < 4 → sa_lane c m0 pre (sa_first c u) (c.n / 2) v.zmm l)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (16 * sa_first c u)) (h7 : v.regs 7#4 = c.out)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 (2 * c.n)) :
    reaches c.site c.rr c.own (.run frodo_sa_zmm_end) v fun w =>
      sa_outer c m0 Keys (u + 1) w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧
        w.regs 14#4 = v.regs 14#4 := by
  have hb : 8 * sa_first c u + 32 ≤ c.n ∧ sa_first c (u + 1) ≤ sa_first c u + 4 ∧
      2 * (c.n / 2) = c.n := by
    have := hc.size
    unfold sa_first
    omega
  refine reaches_imp (reaches_within (fun evs he => Arm.trace_within_within he
    (Arm.regions_within_of_mem fun _ h => h)
    (Arm.regions_within_of_mem fun r hr => List.mem_singleton.1 hr ▸ .head _))
    (sa_end_run hc v hb.1 h8 h7 h1)) fun w hw ⟨hs, hm⟩ =>
    ⟨?_, runs_keeps_gpr hw (by decide), runs_keeps_gpr hw (by decide)⟩
  have hk := sa_scratch_kept hc h hm (fun q hq => List.mem_singleton.1 hq ▸
    no_overlap_offset (aes_scratch_apart hc _ (by simp)) 5248 22656 (by omega))
    (fun r hr => runs_keeps_vec hw (by revert r; decide +kernel)) ho
  refine ⟨hk.1, hk.2, fun k j hk hj => ?_⟩
  by_cases hlt : j < 8 * sa_first c u
  · exact ((hs k hk).1 j hlt).trans (ho.done k j hk hlt)
  · have hl : j / 8 - sa_first c u < 4 := by omega
    have e := (hs k hk).2 _ (j % 8) hl (by omega)
    have sums := (hi _ hl).sums k
    rw [hb.2.2] at sums
    have ej : j = 8 * (sa_first c u + (j / 8 - sa_first c u)) + j % 8 := by omega
    rw [ej, e]
    split
    · exact (sums _ hk ‹_›).1
    · rw [(sums _ hk (by omega)).2, Nat.add_sub_cancel' (show 4 ≤ j % 8 by omega)]

/-- The parts of a variant do what `aes_run` takes. -/
theorem sa_form {o1 o2 : Nat} : Nonempty (aes_form (sa_parts keys head step o1 o2) c m0
    (fun m => aes_sa_product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
      (load_list c.out (16 * c.n) m)) high_zero) := by
  have hn := hc.size
  have row : ∀ {k j}, k < 8 → j < c.n → 2 * (k * c.n + j) + 2 ≤ 16 * c.n := fun {k j} hk hj => by
    have := Nat.mul_le_mul_right c.n (show k ≤ 7 by omega)
    omega
  have last : 8 * sa_first c ((c.n + 31) / 32) = c.n := by
    unfold sa_first
    omega
  have stable : ∀ {rs m m'}, agrees_outside rs m m' → (∀ r ∈ c.own, ∀ q ∈ rs, no_overlap r q) →
      ∀ {u z}, u ≤ (c.n + 31) / 32 → sa_outer c m0 Keys u z m → sa_outer c m0 Keys u z m' :=
    fun hm hno u z hu ho =>
      have hk := sa_scratch_kept hc h hm (hno _ (.tail _ (.head _))) (fun _ _ => rfl) ho
      ⟨hk.1, hk.2, fun k j hk hj => (congrArg (BitVec.ofNat 16)
        (load_nat_of_agrees_outside_offset hm (hno _ (.head _)) _ 2
          (row hk (by unfold sa_first at hj; omega)))).trans (ho.done k j hk hj)⟩
  exact ⟨{
    passes := (c.n + 31) / 32
    steps := c.n / 2
    pos := fun u => 16 * sa_first c u
    Outer := fun u z m => u ≤ (c.n + 31) / 32 ∧ sa_outer c m0 Keys u z m
    Inner := fun u t z m => u ≤ (c.n + 31) / 32 ∧ sa_outer c m0 Keys u z m ∧
      ∀ l, l < 4 → sa_lane c m0 pre (sa_first c u) t z l
    numbers := by
      simp only [sa_first]
      rcases hn with ⟨e, hb⟩ | ⟨e, hb⟩ | ⟨e, hb⟩ <;> rw [e] <;> and_intros <;> intros <;> omega
    stable := fun rs m m' hm hno => ⟨fun u z ho => ⟨ho.1, stable hm hno ho.1 ho.2⟩,
      fun u t z hi => ⟨hi.1, stable hm hno hi.1 hi.2.1, hi.2.2⟩,
      fun hd => (load_list_of_agrees_outside hm _ _ (hno _ (.head _))).symm ▸ hd⟩
    spare := fun z m a => by
      have ne : ∀ k, k < 8 → BitVec.ofNat 5 k ≠ 23 ∧ BitVec.ofNat 5 (8 + k) ≠ 23 := by decide
      have ho : ∀ u, sa_outer c m0 Keys u z m → sa_outer c m0 Keys u (upd z 23 a) m := fun u ho =>
        ⟨h.kept (fun r hr => upd_ne _ _ _ _ (by revert r; decide)) (fun _ _ _ => rfl) ho.keys,
          ho.copied, ho.done⟩
      refine ⟨fun u hu => ⟨hu.1, ho u hu.2⟩, fun u t hi => ⟨hi.1, ho u hi.2.1, fun l hl => ?_⟩⟩
      obtain ⟨a1, a2, a3, a4⟩ := hi.2.2 l hl
      refine ⟨a1, a2, a3, fun k d hk hd => ?_⟩
      dsimp only
      rw [upd_ne _ _ _ _ (ne k hk).1, upd_ne _ _ _ _ (ne k hk).2]
      exact a4 k d hk hd
    shape := by
      have e := sa_shaped hc (steps := c.n / 2) (by omega)
      rwa [show 2 * c.n = 16 * sa_first c ((c.n + 31) / 32) by omega,
        show (16 * sa_first c ((c.n + 31) / 32) - 1) % 64 + 1 = 16 * sa_first c 1 by
          unfold sa_first; omega] at e
    init := fun v ht _ h6 h2 h9 h14 => by
      refine reaches_seq (aes_copy_run hc v ht.outside h6 h9 h14) fun x hx hcp => ?_
      have e14 : x.regs 14#4 = c.scratch := (runs_keeps_gpr hx (by rfl)).trans h14
      refine reaches_imp (reaches_within (fun evs he => Arm.trace_within_within
        (frodo_inbounds_part (off' := 5248) (k' := 22656) (by omega) (by omega) _ _ he)
        (Arm.regions_within_of_mem fun _ h => h)
        (Arm.regions_within_of_mem fun r hr => List.mem_singleton.1 hr ▸ .tail _ (.head _)))
        (h.keys x (aes_tables_own hc ht (runs_agrees hx)).outside
          ((runs_keeps_gpr hx (by rfl)).trans h2) e14)) fun w _ ⟨⟨hk, hr⟩, hm⟩ =>
        ⟨⟨Nat.zero_le _, hk, sa_copied_kept hc hm (off := 6400) (n := 21504) (by omega)
          (io_part_outside _ (by omega) (by omega) (by omega)) hcp, fun k j _ hj => ?_⟩,
          hr ▸ runs_keeps_gpr hx (by rfl), hr ▸ e14⟩
      unfold sa_first at hj
      omega
    head := fun u v hu ht ho h8 _ h14 =>
      reaches_imp (sa_head hc h hu v ht ho.2 h8 h14) fun _ _ hw => ⟨⟨ho.1, hw.1⟩, hw.2⟩
    step := fun u t v hu hlt ht hi h7 h14 =>
      reaches_imp (sa_step hc h hu hlt v ht hi.2.1 hi.2.2 h7 h14) fun _ _ hw => ⟨⟨hi.1, hw.1⟩, hw.2⟩
    fin := fun u v hu _ hi h8 h7 _ h1 h14 =>
      reaches_imp (sa_end hc h hu v hi.2.1 hi.2.2 h8 h7 h1) fun _ _ hw =>
        ⟨⟨hu, hw.1⟩, hw.2.1, hw.2.2.trans h14⟩
    done := fun z m ho => is_sa_of (ofInt_aes_entry _) fun k j hk hj =>
      (w16_load_list _ _ (row hk hj)).trans (ho.2.done k j hk (by omega))
    leave := fun v => reaches_imp (leave_evex_run _ _ _ v) fun _ _ hw => ⟨hw.1, hw.2.1⟩ }⟩

end

end FrodoAsm.X86
