import Proof.X86.Routines.FrodoAesSaVlLaid
import Proof.X86.Routines.FrodoAesSaZmm

/-!
# The routine `frodo_aes_sa_vl`

A pass makes sixteen columns of `S A`, eight in each of two lanes, and a step takes four rows of
`A`, two at a time. Before step `t` the registers 16 and 17 hold the rows `4 t` and `4 t + 1` in
pairs, 20 and 21 the next two rows before the last two rounds of AES, 18 and 19 the two after them
before the last five rounds, and the low halves of the 32-bit fields of 0 to 15 the sums.
-/

namespace FrodoAsm.X86

open Frodo

variable {c : aes_call} {m0 : Memory}

/-! ## The values -/

/-- The rounds 6 to 8. -/
abbrev svl_mid (c : aes_call) (m0 : Memory) (s : BitVec 128) : BitVec 128 :=
  aesenc (aesenc (aesenc s (c.key m0 6)) (c.key m0 7)) (c.key m0 8)

/-- The rounds 9 and 10. -/
abbrev svl_post (c : aes_call) (m0 : Memory) (s : BitVec 128) : BitVec 128 :=
  aesenclast (aesenc s (c.key m0 9)) (c.key m0 10)

/-- A block of `A` from an entry of `F` in the scratch and one of `G`. -/
theorem svl_row (hc : c.ok) {m : Memory} (ht : c.tables m0 m) (i : Nat) {b off : Nat}
    (h : i < c.n ∧ 8 * b < c.n ∧ off = 30720 + 16 * i) :
    svl_post c m0 (svl_mid c m0 (aesenc (aesenc (aesenc
      (sa_block c m off ^^^ aes_G (c.key m0) (8 * b)) (c.key m0 3)) (c.key m0 4)) (c.key m0 5))) =
      sa_row c m0 i b := by
  have := hc.size
  rw [h.2.2, sa_block, ht.F i h.1, ← sa_row_eq (by omega) (by omega), aes_tail_aesenc]

/-- Two lanes hold the sums of the first `r` terms of row `k` at the columns from `8 b`. -/
def svl_sums (c : aes_call) (m0 : Memory) (r k b : Nat) (x y : BitVec 128) : Prop :=
  ∀ d, d < 4 → field 16 x (2 * d) = sa_sum c m0 r k (8 * b + d) ∧
    field 16 y (2 * d) = sa_sum c m0 r k (8 * b + (4 + d))

/-- Two rows go to the sums. -/
theorem svl_sums_step {m : Memory} (hm : c.copied m0 m) {i k b off r : Nat} (hk : k < 8)
    (h : r + 1 < c.n ∧ r = 2 * i ∧ off = i * 2 ^ 2 + (6400 + 2688 * k)) {x y : BitVec 128}
    (hs : svl_sums c m0 r k b x y) :
    svl_sums c m0 (r + 2) k b
      (pdpwssd x (punpckwd 0 (sa_row c m0 r b) (sa_row c m0 (r + 1) b)) (sa_secret c m off))
      (pdpwssd y (punpckwd 64 (sa_row c m0 r b) (sa_row c m0 (r + 1) b)) (sa_secret c m off)) := by
  obtain ⟨hi, rfl, rfl⟩ := h
  intro d hd
  have e0 : 2 * d % 2 = 0 ∧ 2 * d / 2 = d := by omega
  have e1 : ¬(2 * d + 1) % 2 = 0 ∧ (2 * d + 1) / 2 = d := by omega
  refine ⟨sa_sum_step hm hi hk hd (hs d hd).1 ?_ ?_, sa_sum_step hm hi hk hd (hs d hd).2 ?_ ?_⟩ <;>
    simp (disch := omega) only [field_punpcklwd, field_punpckhwd, e0, e1, ↓reduceIte, field_sa_row]

/-- A word of what the end of a pass stores. -/
theorem svl_out {e r k p : Nat} (he : e < 16) {x y : BitVec 512}
    (h : ∀ l, l < 2 → svl_sums c m0 r k (2 * p + l) (zlane x l) (zlane y l)) :
    field 16 (zero_ext (wmap2 V256 (punpckwd 0)
      (wmap2 V256 (punpckwd 0) (wmap2 V256 (punpckwd 0) x y)
        (wmap2 V256 (punpckwd 64) x y))
      (wmap2 V256 (punpckwd 64) (wmap2 V256 (punpckwd 0) x y)
        (wmap2 V256 (punpckwd 64) x y))) : BitVec 256) e = sa_sum c m0 r k (16 * p + e) := by
  have hl : e / 8 < 2 := by omega
  rw [field_zx _ (by omega), field_eq_zlane (k := 8) rfl]
  simp (disch := omega) only [zlane_wmap2 (sz := V256) hl, field_sa_pack]
  split
  · rw [(h _ hl _ ‹_›).1, show 8 * (2 * p + e / 8) + e % 8 = 16 * p + e by omega]
  · rw [(h _ hl _ (by omega)).2, show 8 * (2 * p + e / 8) + (4 + (e % 8 - 4)) = 16 * p + e by omega]

/-! ## The conditions -/

/-- The round keys 3 to 8 are in the registers 31 down to 26. -/
def svl_keys (c : aes_call) (m0 : Memory) (x : BitVec 5 → BitVec 128) : Prop :=
  x 31#5 = c.key m0 3 ∧ x 30#5 = c.key m0 4 ∧ x 29#5 = c.key m0 5 ∧ x 28#5 = c.key m0 6 ∧
    x 27#5 = c.key m0 7 ∧ x 26#5 = c.key m0 8

/-- The copy of `s` and the last two round keys are in the scratch. -/
def svl_scratch (c : aes_call) (m0 m : Memory) : Prop :=
  c.copied m0 m ∧ ∀ l, l < 2 →
    sa_block c m (5632 + 16 * l) = c.key m0 9 ∧ sa_block c m (5696 + 16 * l) = c.key m0 10

/-- Stores outside the scratch of the variant keep what it holds. -/
theorem svl_scratch_kept (hc : c.ok) {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (hno : ∀ q ∈ rs, no_overlap (c.scratch + 5248#64, 22656) q)
    (hm : svl_scratch c m0 m) : svl_scratch c m0 m' :=
  ⟨sa_copied_kept hc h (by omega) hno hm.1, fun l hl =>
    ⟨(sa_load_kept h hno 128 (k := 16) (by omega)).trans (hm.2 l hl).1,
      (sa_load_kept h hno 128 (k := 16) (by omega)).trans (hm.2 l hl).2⟩⟩

/-- The columns of the passes below `u` are written. -/
def svl_columns (c : aes_call) (m0 : Memory) (u : Nat) (m : Memory) : Prop :=
  ∀ p, p < u → p < c.n / 16 → ∀ k, k < 8 → ∀ e, e < 16 →
    field 16 (load256 (c.out + BitVec.ofNat 64 (32 * p + k * (2 * c.n))) m) e =
      sa_sum c m0 c.n k (16 * p + e)

/-- Before pass `u`. -/
def svl_outer (c : aes_call) (m0 : Memory) (u : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  svl_columns c m0 u m ∧ svl_scratch c m0 m ∧ ∀ l, l < 2 → svl_keys c m0 fun r => zlane (z r) l

/-- A lane, with the columns from `8 b`, before the step that starts at row `i`. -/
def svl_lane (c : aes_call) (m0 : Memory) (b i : Nat) (x : BitVec 5 → BitVec 128) : Prop :=
  x 24#5 = aes_G (c.key m0) (8 * b) ∧
    (i < c.n → x 16#5 = punpckwd 0 (sa_row c m0 i b) (sa_row c m0 (i + 1) b) ∧
      x 17#5 = punpckwd 64 (sa_row c m0 i b) (sa_row c m0 (i + 1) b) ∧
      svl_post c m0 (x 20#5) = sa_row c m0 (i + 2) b ∧
      svl_post c m0 (x 21#5) = sa_row c m0 (i + 2 + 1) b) ∧
    (i + 4 < c.n → svl_post c m0 (svl_mid c m0 (x 18#5)) = sa_row c m0 (i + 4) b ∧
      svl_post c m0 (svl_mid c m0 (x 19#5)) = sa_row c m0 (i + 4 + 1) b) ∧
    ∀ k, k < 8 → svl_sums c m0 i k b (x (BitVec.ofNat 5 k)) (x (BitVec.ofNat 5 (8 + k)))

/-- Before step `t` of pass `u`. -/
def svl_inner (c : aes_call) (m0 : Memory) (u t : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  svl_outer c m0 u z m ∧ ∀ l, l < 2 → svl_lane c m0 (2 * u + l) (4 * t) fun r => zlane (z r) l

/-! ## The lists -/

set_option maxRecDepth 8000 in
theorem svl_head (hc : c.ok) (u : Nat) (v : wide_state) (hu : u < c.n / 16)
    (ht : c.tables m0 v.mem) (ho : svl_outer c m0 u v.zmm v.mem)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (32 * u)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_sa_vl_head) v fun w =>
      svl_inner c m0 u 0 w.zmm w.mem ∧ w.regs = v.regs := by
  have hs := hc.size
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [frodo_state_eta v]
  wide_eval frodo_sa_vl_head [h8, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨ho.1, ho.2.1, ho.2.2⟩, fun l hl => ?_⟩
  · repeat refine frodo_added_load (sa_inside c (by omega)) ?_
    exact frodo_added_nil
  have hk := ho.2.2 l hl
  have hm := ho.2.1.2 l hl
  have g : load128 (c.scratch + BitVec.ofNat 64 (32 * u + 27904 + 16 * l)) v.mem = _ :=
    (show 27904 + 16 * (2 * u + l) = 32 * u + 27904 + 16 * l by omega) ▸ ht.G (2 * u + l) (by omega)
  simp only [svl_keys, sa_block] at hk hm
  simp only [svl_lane, sa_eight, file32_read, Nat.reduceAdd, zlane_wmap2 (sz := V256) hl,
    zlane_wdup (sz := V256) hl, zlane_wlow (sz := V256) hl, zlane_read256 hl,
    zlane_zx128, id, pxor, BitVec.add_assoc, ← BitVec.ofNat_add, hk, hm, g, true_and]
  have z : ∀ k, svl_sums c m0 (4 * 0) k (2 * u + l) (zlane 0#512 l) (zlane 0#512 l) := by
    simp only [svl_sums, field, zlane, bits_at, BitVec.extractLsb'_zero, BitVec.setWidth_zero]
    exact fun _ _ _ => ⟨rfl, rfl⟩
  have r := fun i (hi : i < 6) => svl_row hc ht i (b := 2 * u + l) ⟨by omega, by omega, rfl⟩
  refine ⟨fun _ => ⟨?_, ?_, r 2 (by decide), r 3 (by decide)⟩,
    fun _ => ⟨r 4 (by decide), r 5 (by decide)⟩, z _, z _, z _, z _, z _, z _, z _, z _⟩ <;>
    exact congr (congrArg _ (r 0 (by decide))) (r 1 (by decide))

set_option maxRecDepth 8000 in
theorem svl_step (hc : c.ok) (u t : Nat) (v : wide_state) (hu : u < c.n / 16)
    (hlt : t < c.n / 4) (ht : c.tables m0 v.mem) (hi : svl_inner c m0 u t v.zmm v.mem)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 2 ^ 3)) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_sa_vl_step) v fun w =>
      svl_inner c m0 u (t + 1) w.zmm w.mem ∧ w.regs = v.regs := by
  have hs : c.n % 16 = 0 := by have := hc.size; omega
  obtain ⟨ho, hz⟩ := hi
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [frodo_state_eta v]
  wide_eval frodo_sa_vl_step [h7, h14, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, and_true]
  refine ⟨?_, ⟨ho.1, ho.2.1, ho.2.2⟩, fun l hl => ?_⟩
  · repeat refine frodo_added_load (sa_inside c (by omega)) ?_
    exact frodo_added_nil
  have hk := ho.2.2 l hl
  have hm := ho.2.1.2 l hl
  obtain ⟨g, now, held, sums⟩ := hz l hl
  replace now := now (by omega)
  simp only [svl_keys, sa_block, svl_post, svl_mid] at hk hm g now held sums
  simp only [svl_lane, sa_eight, file32_read, Nat.reduceAdd, zlane_wmap2 (sz := V256) hl,
    zlane_wmap3 (sz := V256) hl, zlane_wdup (sz := V256) hl, zlane_read256 hl,
    zlane_zx128, id, pxor, BitVec.add_assoc, ← BitVec.ofNat_add, hk, hm, g, now, true_and,
    Nat.mul_succ 4]
  refine ⟨fun h => ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
  · rw [(held h).1, (held h).2]
    exact ⟨rfl, rfl, svl_row hc ht _ (by omega), svl_row hc ht _ (by omega)⟩
  · exact svl_row hc ht _ (by omega)
  · exact svl_row hc ht _ (by omega)
  · and_intros <;> exact svl_sums_step ho.2.1.1 (i := 2 * t + 1) (by decide) (by omega)
      (svl_sums_step ho.2.1.1 (i := 2 * t) (by decide) (by omega) (sums _ (by decide)))

set_option maxRecDepth 8000 in
theorem svl_fin (hc : c.ok) (u : Nat) (v : wide_state) (hu : u < c.n / 16)
    (hi : svl_inner c m0 u (c.n / 4) v.zmm v.mem) (h8 : v.regs 8#4 = BitVec.ofNat 64 (32 * u))
    (h7 : v.regs 7#4 = c.out) (h1 : v.regs 1#4 = BitVec.ofNat 64 (2 * c.n))
    (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_sa_vl_end) v fun w =>
      svl_outer c m0 (u + 1) w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch := by
  have hs : c.n ≤ 1344 ∧ c.n % 16 = 0 := by have := hc.size; omega
  obtain ⟨⟨hcol, hscr, hkeys⟩, hz⟩ := hi
  refine reaches_imp (reaches_within (ws' := [(c.out, 16 * c.n)])
    (M := fun w => svl_columns c m0 (u + 1) w.mem ∧
      ∀ l, l < 2 → svl_keys c m0 fun r => zlane (w.zmm r) l)
    (fun evs h => Arm.trace_within_within h (Arm.regions_within_of_mem fun _ h => h)
      (Arm.regions_within_of_mem fun _ h => List.mem_singleton.1 h ▸ .head _))
    (frodo_reaches (List.forall_mem_singleton.2 (aes_own_apart hc _ (.head _))) ?_))
    fun w hw h => ⟨⟨h.1.1, svl_scratch_kept hc h.2 (List.forall_mem_singleton.2
      (no_overlap_offset (aes_scratch_apart hc _ (by simp)) 5248 22656 (by omega))) hscr,
      h.1.2⟩, runs_keeps_gpr hw (by decide), (runs_keeps_gpr hw (by decide)).trans h14⟩
  rw [frodo_state_eta v]
  wide_eval frodo_sa_vl_end [h7, h8, h1, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨?_, fun p hp hn k hk e he => ?_, hkeys⟩
  · repeat refine frodo_added_store (inside_offset (.head _) (by omega)) ?_
    exact frodo_added_nil
  have h := svl_out (p := u) he fun l hl => (hz l hl).2.2.2 k hk
  rw [show 4 * (c.n / 4) = c.n by omega] at h
  have hk8 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
  · rw [← hcol p hp hn k hk e he]
    rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [frodo_read256_other]
  · rcases hk8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := omega) only [frodo_read256_other, frodo_read256_same, h]

/-- The round keys go to six registers and to the scratch. -/
theorem svl_keys_run (hc : c.ok) (v : wide_state) (hm : agrees_outside c.ws m0 v.mem)
    (hcopy : c.copied m0 v.mem) (h2 : v.regs 2#4 = c.rk) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_sa_vl_keys) v fun w => svl_outer c m0 0 w.zmm w.mem := by
  have hk : ∀ i, i % 16 = 0 ∧ i ≤ 160 →
      load128 (c.rk + BitVec.ofNat 64 i) v.mem = c.key m0 (i / 16) := fun i hi => by
    rw [← zlane_sa_key (l := 0) (by decide), ← sa_key_load hc hm hi, zlane_wdup (by decide),
      zlane_zx128, id]
  refine reaches_imp (reaches_within (ws' := [(c.scratch + 5632#64, 128)])
    (M := fun w => (∀ l, l < 2 → sa_block c w.mem (5632 + 16 * l) = c.key m0 9 ∧
      sa_block c w.mem (5696 + 16 * l) = c.key m0 10) ∧
      ∀ l, l < 2 → svl_keys c m0 fun r => zlane (w.zmm r) l)
    (fun evs he => Arm.trace_within_within
      (frodo_inbounds_part (off' := 5248) (k' := 22656) (by omega) (by omega) _ _ he)
      (Arm.regions_within_of_mem fun _ h => h)
      (Arm.regions_within_of_mem fun r hr => List.mem_singleton.1 hr ▸ .tail _ (.head _)))
    (frodo_reaches (List.forall_mem_singleton.2 (aes_part_apart hc (by omega))) ?_))
    fun w _ h => ⟨nofun, ⟨sa_copied_kept hc h.2 (off := 6400) (n := 21504) (by omega)
      (io_part_outside _ (by omega) (by omega) (by omega)) hcopy, h.1.1⟩, h.1.2⟩
  have pass : ∀ (y : BitVec 256) m,
      load128 (c.rk + 160#64) (store256 (c.scratch + 5632#64) y m) =
        load128 (c.rk + 160#64) m := fun y m =>
    load_word_of_no_overlap _ _ 16 32 y m (no_overlap_of_regions
      (hc.kept _ (.tail _ (.tail _ (.head _)))).2 rfl rfl (by omega) (by omega))
  rw [frodo_state_eta v]
  wide_eval frodo_sa_vl_keys [h2, h14, pass]
  refine ⟨?_, fun l hl => ?_, fun l hl => ?_⟩
  · repeat first
      | exact frodo_added_nil
      | refine frodo_added_store (frodo_inside_part (.head _) (by decide) (by decide)) ?_
      | refine frodo_added_load (inside_offset (.tail _ (.head _)) (by decide)) ?_
  · unfold sa_block
    refine ⟨(load_write_outside (n := 128) _ _ (by omega) (by omega) (by omega)).trans ?_, ?_⟩ <;>
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] <;>
      exact (read128_write256 hl _ _ _).trans
        ((zlane_wdup (sz := V256) hl _ _).trans ((zlane_zx128 _).trans (hk _ (by decide))))
  · simp (disch := decide) only [svl_keys, file32_read, zlane_wdup (sz := V256) hl,
      zlane_zx128, id, hk, Nat.reduceDiv, and_self]

/-! ## The variant -/

abbrev svl_parts (o1 o2 : Nat) : aes_parts :=
  ⟨3, 32, aes_shape_sa_wino, frodo_sa_vl_head, frodo_sa_vl_step, frodo_leave_evex,
    .seq (.seq (.run frodo_zmm_copy_start) (.loop o1 o2 (.run frodo_zmm_copy)))
      (.run frodo_sa_vl_keys),
    .run frodo_sa_vl_end, 25⟩

def svl_form (hc : c.ok) {o1 o2 : Nat} :
    aes_form (svl_parts o1 o2) c m0
      (fun m => aes_sa_product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
        (load_list c.out (16 * c.n) m)) high_zero where
  passes := c.n / 16
  steps := c.n / 4
  pos u := 32 * u
  Outer := svl_outer c m0
  Inner := svl_inner c m0
  numbers := by
    dsimp only
    rcases hc.size with ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩ <;> rw [h] <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by omega,
        rfl, by decide, by decide, fun _ => rfl⟩
  stable rs m m' h hno := by
    have ho : ∀ u z, svl_outer c m0 u z m → svl_outer c m0 u z m' := fun u z ⟨h1, h2, h3⟩ =>
      ⟨fun p hp hn k hk e he => by
        have := Nat.mul_le_mul_right (2 * c.n) (show k ≤ 7 by omega)
        exact (congrArg (fun x => field 16 (BitVec.ofNat 256 x) e)
          (load_nat_of_agrees_outside_offset h (hno _ (.head _)) _ 32 (by omega))).trans
          (h1 p hp hn k hk e he),
        svl_scratch_kept hc h (hno _ (.tail _ (.head _))) h2, h3⟩
    refine ⟨ho, fun u t z hi => ⟨ho u z hi.1, hi.2⟩, fun hd => ?_⟩
    rwa [load_list_of_agrees_outside h _ _ (hno _ (.head _))]
  spare z m a := by
    have ne : ∀ k, k < 8 → BitVec.ofNat 5 k ≠ 25 ∧ BitVec.ofNat 5 (8 + k) ≠ 25 := by decide
    refine ⟨fun _ => id, fun u t h => ⟨h.1, fun l hl => ?_⟩⟩
    obtain ⟨a1, a2, a3, a4⟩ := h.2 l hl
    refine ⟨a1, a2, a3, fun k hk => ?_⟩
    dsimp only
    rw [upd_ne _ _ _ _ (ne k hk).1, upd_ne _ _ _ _ (ne k hk).2]
    exact a4 k hk
  shape := by
    have := hc.size
    rw [show 32 * (c.n / 16) = 2 * c.n by omega]
    exact sa_wino_shaped hc (by omega)
  init v ht _ h6 h2 h9 h14 := reaches_imp
    (reaches_seq (aes_copy_run hc v ht.outside h6 h9 h14) fun x hx hcopy =>
      svl_keys_run hc x (aes_tables_own hc ht (runs_agrees hx)).outside hcopy
        ((runs_keeps_gpr hx rfl).trans h2) ((runs_keeps_gpr hx rfl).trans h14))
    fun _ hw h => ⟨h, runs_keeps_gpr hw rfl, (runs_keeps_gpr hw rfl).trans h14⟩
  head u v hu ht ho h8 _ h14 := svl_head hc u v hu ht ho h8 h14
  step u t v hu ht hm hi h7 h14 := svl_step hc u t v hu ht hm hi h7 h14
  fin u v hu _ hi h8 h7 _ h1 h14 := svl_fin hc u v hu hi h8 h7 h1 h14
  done z m h := is_sa_of (ofInt_aes_entry _) fun k j hk hj => by
    have hs : c.n % 16 = 0 := by have := hc.size; omega
    have hkn := Nat.mul_le_mul_right c.n (show k ≤ 7 by omega)
    have e := h.1 (j / 16) (by omega) (by omega) k hk (j % 16) (by omega)
    rw [field16_read256 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod,
      Nat.mul_left_comm k] at e
    rw [show place false c.n k j = k * c.n + j from rfl, w16_load_list _ _ (by omega),
      show 2 * (k * c.n + j) = 32 * (j / 16) + 2 * (k * c.n) + 2 * (j % 16) by omega, e, sa_sum]
  leave v := reaches_imp (leave_evex_run _ _ _ v) fun _ _ h => ⟨h.1, h.2.1⟩

theorem svl_statements :
    aes_correct frodo_aes_sa_vl_mc aes_sa_product high_zero ∧ aes_safe frodo_aes_sa_vl_mc :=
  aes_statements (f := svl_parts _ _) frodo_aes_sa_vl_mc_bridge frodo_aes_sa_vl_ok
    fun _ _ hc => ⟨svl_form hc⟩

theorem FRODO_AES_SA_VL_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_sa_vl_mc aes_sa_product high_zero := svl_statements.1

theorem FRODO_AES_SA_VL_SUBROUTINE_SAFE : aes_safe frodo_aes_sa_vl_mc := svl_statements.2

end FrodoAsm.X86
