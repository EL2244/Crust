import Proof.X86.Routines.FrodoAesAsVlLaid
import Proof.X86.Routines.FrodoAesAsZmm

/-!
# The routine `frodo_aes_as_vl`

A pass makes four rows of the product, row `i` and row `i + 2` in one of the two lanes of the
registers. The blocks of a step are in the registers 16 and 17, those of the next step after six
of the last eight rounds in 20 and 21, those of the step after it after three in 18 and 19, and
the sums in 0 to 15. Five round keys are in registers and three in the scratch.
-/

namespace FrodoAsm.X86

open Frodo trace_event

variable {c : aes_call} {m0 : Memory}

/-! ## The conditions -/

/-- The copy of `s`, and the last three round keys in each lane. -/
def asv_scratch (c : aes_call) (m0 m : Memory) : Prop :=
  c.copied m0 m ∧ ∀ l, l < 2 → ∀ r, r < 3 → zlane (zero_ext
    (load256 (c.scratch + BitVec.ofNat 64 (5696 - 64 * r)) m)) l = c.key m0 (10 - r)

/-- Stores outside the scratch of the variant keep what it holds. -/
theorem asv_scratch_kept (hc : c.ok) {rs : List (BitVec 64 × Nat)} {m m' : Memory}
    (h : agrees_outside rs m m') (hno : ∀ q ∈ rs, no_overlap (c.scratch + 5248#64, 22656) q)
    (hm : asv_scratch c m0 m) : asv_scratch c m0 m' :=
  ⟨asz_copied_kept hc h hno (by decide) hm.1, fun l hl r hr =>
    (congrArg (fun x : BitVec 256 => zlane (zero_ext x) l)
      (asz_kept h hno (by omega) (by omega))).trans (hm.2 l hl r hr)⟩

/-- The lane `x` of the rows `i` and `i + 2` before step `t`. -/
def asv_lane (c : aes_call) (m0 : Memory) (i t : Nat) (x : BitVec 5 → BitVec 128) : Prop :=
  x 24#5 = aes_F (c.key m0) i ∧ x 25#5 = aes_F (c.key m0) (i + 2) ∧
  (t < c.n / 8 → x 16#5 = asz_block c m0 i t ∧ x 17#5 = asz_block c m0 (i + 2) t) ∧
  (t + 1 < c.n / 8 → x 20#5 = asz_rounds (c.key m0) (asz_start c m0 i (t + 1)) 6 ∧
    x 21#5 = asz_rounds (c.key m0) (asz_start c m0 (i + 2) (t + 1)) 6) ∧
  (t + 2 < c.n / 8 → x 18#5 = asz_rounds (c.key m0) (asz_start c m0 i (t + 2)) 3 ∧
    x 19#5 = asz_rounds (c.key m0) (asz_start c m0 (i + 2) (t + 2)) 3) ∧
  ∀ k, k < 8 → asz_sum (x (BitVec.ofNat 5 k)) = asz_dot c m0 i k (8 * t) ∧
    asz_sum (x (BitVec.ofNat 5 (8 + k))) = asz_dot c m0 (i + 2) k (8 * t)

/-- Before pass `u`. -/
def asv_outer (c : aes_call) (m0 : Memory) (u : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  asz_rows c m0 (4 * u) m ∧ asv_scratch c m0 m ∧
    ∀ l, l < 2 → asz_keys c m0 5 fun r => zlane (z r) l

/-- Before step `t` of pass `u`. -/
def asv_inner (c : aes_call) (m0 : Memory) (u t : Nat) (z : BitVec 5 → BitVec 512) (m : Memory) :
    Prop :=
  asv_outer c m0 u z m ∧ ∀ l, l < 2 → asv_lane c m0 (4 * u + l) t fun r => zlane (z r) l

/-! ## The lists -/

/-- The round keys go to five registers and to the scratch. -/
theorem asv_keys (hc : c.ok) (v : wide_state) (hm : agrees_outside c.ws m0 v.mem)
    (hcopy : c.copied m0 v.mem) (h2 : v.regs 2#4 = c.rk) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_as_vl_keys v).ev ∧
      asv_outer c m0 0 (wide_run frodo_as_vl_keys v).zmm (wide_run frodo_as_vl_keys v).mem ∧
      (wide_run frodo_as_vl_keys v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  have hk := asz_key hc hm
  rw [file16_eta r, file32_eta z]
  dsimp only at h2 h14 hcopy hk
  wide_eval frodo_as_vl_keys [h2, h14, and_true]
  refine ⟨?_, fun _ _ h => absurd h (Nat.not_lt_zero _), ⟨?_, fun l hl => ?_⟩, fun l hl => ?_⟩
  · repeat first
      | exact frodo_added_nil | refine asz_load_key (by omega) ?_
      | refine asz_store_scratch (by omega) ?_
  · refine asz_copied_kept hc (rs := [(c.scratch + BitVec.ofNat 64 5568, 192)]) ?_
      (io_part_outside _ (j := 6400) (l := 21504) (by omega) (by omega) (by omega)) (by omega) hcopy
    refine agrees_outside_store256 ?_ 128 _ (.head _) (by rw [BitVec.add_assoc]; rfl) (by decide)
    refine agrees_outside_store256 ?_ 64 _ (.head _) (by rw [BitVec.add_assoc]; rfl) (by decide)
    exact agrees_outside_store256 (agrees_outside_refl _ _) 0 _ (.head _) (BitVec.add_zero _).symm
      (by decide)
  · have hn1 : no_overlap (c.scratch, 6400) (c.rk, 176) :=
      no_overlap_prefix (aes_scratch_apart hc _ (.tail _ (.head _))) _ (by omega)
    simp (disch := decide) only [Nat.reduceSub, Nat.forall_lt_succ_right, Nat.not_lt_zero,
      false_imp_iff, implies_true, and_self, Nat.reduceMul, load_store, zlane_zx_zx256 hl,
      zlane_wdup (sz := V256) hl, zlane_zx128, id, ← hk]
  · simp (disch := decide) only [asz_keys, Nat.reduceSub, Nat.forall_lt_succ_right,
      Nat.not_lt_zero, false_imp_iff, implies_true, and_self, Nat.reduceMul, Nat.reduceAdd,
      file32_read, zlane_wdup (sz := V256) hl, zlane_zx128, id, ← hk]

/-- A lane of a load from the table `F`. -/
theorem asv_F {m : Memory} (h : c.tables m0 m) {i l off : Nat} (hi : i < c.n) (hl : l < 2)
    (ho : off + 16 * l = 30720 + 16 * i) :
    zlane (zero_ext (load256 (c.scratch + BitVec.ofNat 64 off) m)) l =
      aes_F (c.key m0) i := by
  rw [zlane_read256 hl, BitVec.add_assoc, ← BitVec.ofNat_add, ho, h.F i hi]

theorem asv_head (hc : c.ok) (u : Nat) (v : wide_state) (hu : u < c.n / 4)
    (ht : c.tables m0 v.mem) (ho : asv_outer c m0 u v.zmm v.mem)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 (64 * u)) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_as_vl_head v).ev ∧
      asv_inner c m0 u 0 (wide_run frodo_as_vl_head v).zmm (wide_run frodo_as_vl_head v).mem ∧
      (wide_run frodo_as_vl_head v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  have hs := hc.size
  rw [file16_eta r, file32_eta z]
  dsimp only at h8 h14 ht ho
  wide_eval frodo_as_vl_head [h8, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨ho.1, ho.2.1, ?_⟩, fun l hl => ?_⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simpa only [asz_keys, Nat.reduceSub, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
      file32_read] using ho.2.2
  have hk := ho.2.2 l hl
  have hm := ho.2.1.2 l hl
  have f0 := asv_F ht (i := 4 * u + l) (off := 64 * u + 30720) (by omega) hl (by omega)
  have f1 := asv_F ht (i := 4 * u + l + 2) (off := 64 * u + 30752) (by omega) hl (by omega)
  have g0 := ht.G 0 (by omega)
  have g1 := ht.G 1 (by omega)
  have g2 := ht.G 2 (by omega)
  have e0 := asz_last (m0 := m0) hc (i := 4 * u + l) (t := 0) (by omega) (by omega)
  have e1 := asz_last (m0 := m0) hc (i := 4 * u + l + 2) (t := 0) (by omega) (by omega)
  simp only [asz_keys, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.forall_lt_succ_right,
    Nat.not_lt_zero, false_imp_iff, implies_true, true_and, asz_rounds, asz_start]
    at hk hm g0 g1 g2 e0 e1
  simp only [asv_lane, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
    Nat.reduceAdd, file32_read, zlane_wmap2 (sz := V256) hl, zlane_wdup (sz := V256) hl,
    zlane_wlow (sz := V256) hl, zlane_zx128, id, hk, hm, f0, f1, g0, g1, g2, e0, e1,
    Nat.reduceMul, asz_zero, asz_dot, bsum_zero, asz_rounds, asz_start, and_self]

theorem asv_step (hc : c.ok) (u t : Nat) (v : wide_state) (hu : u < c.n / 4)
    (hlt : t < c.n / 8) (ht : c.tables m0 v.mem) (hi : asv_inner c m0 u t v.zmm v.mem)
    (h7 : v.regs 7#4 = BitVec.ofNat 64 (t * 16)) (h14 : v.regs 14#4 = c.scratch) :
    asz_events c v.ev (wide_run frodo_as_vl_step v).ev ∧
      asv_inner c m0 u (t + 1) (wide_run frodo_as_vl_step v).zmm
        (wide_run frodo_as_vl_step v).mem ∧ (wide_run frodo_as_vl_step v).regs = v.regs := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  obtain ⟨ho, hz⟩ := hi
  have hs := hc.size
  rw [file16_eta r, file32_eta z]
  dsimp only at h7 h14 ht ho hz
  wide_eval frodo_as_vl_step [h7, h14, ← BitVec.ofNat_add, and_true]
  refine ⟨?_, ⟨ho.1, ho.2.1, ?_⟩, fun l hl => ?_⟩
  · repeat first | exact frodo_added_nil | refine asz_load_scratch (by omega) ?_
  · simpa only [asz_keys, Nat.reduceSub, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
      file32_read] using ho.2.2
  have hk := ho.2.2 l hl
  have hm := ho.2.1.2 l hl
  obtain ⟨f0, f1, hnow, hnext, hlast, hacc⟩ := hz l hl
  simp only [asz_keys, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.forall_lt_succ_right,
    Nat.not_lt_zero, false_imp_iff, implies_true, true_and, and_assoc] at hk hm hacc hnext hlast
  simp only [asv_lane, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
    Nat.reduceAdd, file32_read, zlane_wmap2 (sz := V256) hl, zlane_wmap3 (sz := V256) hl,
    zlane_wdup (sz := V256) hl, zlane_zx128, id, hk, hm, f0, f1, hnow hlt, pdpwssd, true_and,
    and_assoc]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · rw [(hnext h).1, (hnext h).2]
    exact ⟨asz_last hc (by omega) h, asz_last hc (by omega) h⟩
  · rw [(hlast h).1, (hlast h).2]
    exact ⟨rfl, rfl⟩
  · rw [show t * 16 + 27952 = 27904 + 16 * (t + 1 + 2) by omega, ht.G _ (by omega)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hacc
    repeat' apply And.intro
    all_goals
      exact asz_step ho.2.1.1 (by with_reducible assumption) rfl (by decide) hlt (by omega)

/-! ## The end of a pass -/

/-- The order of the terms of a sum. -/
theorem asv_paddw_comm (x y : BitVec 128) : paddw x y = paddw y x :=
  eq_of_field (w := 16) (k := 8) rfl fun j hj => by
    rw [field_paddw hj, field_paddw hj, BitVec.add_comm]

/-- The eight sums of the lanes `a`, in one lane. -/
def asv_fold (a : Nat → BitVec 128) : BitVec 128 :=
  punpckqdq 0 (asz_fold4 (asz_fold2 (a 0) (a 1)) (asz_fold2 (a 2) (a 3)))
    (asz_fold4 (asz_fold2 (a 4) (a 5)) (asz_fold2 (a 6) (a 7)))

/-- What the end of a pass stores. -/
theorem asv_end_run (v : wide_state) : ∃ x y : BitVec 512,
    (wide_run frodo_as_vl_end v).mem = store256 (v.regs 7#4 + v.regs 8#4 + 32#64)
      (zero_ext y) (store256 (v.regs 7#4 + v.regs 8#4) (zero_ext x) v.mem) ∧
    (wide_run frodo_as_vl_end v).ev = Stores (v.regs 7#4 + v.regs 8#4 + 32#64) 32 ::
      Stores (v.regs 7#4 + v.regs 8#4) 32 :: v.ev ∧
    ∀ l, l < 2 → zlane x l = asv_fold (fun k => zlane (v.zmm (BitVec.ofNat 5 k)) l) ∧
      zlane y l = asv_fold fun k => zlane (v.zmm (BitVec.ofNat 5 (8 + k))) l := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  wide_eval frodo_as_vl_end [asv_fold, Nat.reduceAdd, true_and]
  refine ⟨_, _, rfl, fun l hl => ?_⟩
  simp only [zlane_wmap2 (sz := V256) hl, asz_fold2, asz_fold4,
    asv_paddw_comm (punpckwd 0 _ _), asv_paddw_comm (punpckdq 0 _ _), and_self]

/-- The four rows of a pass. -/
theorem asv_rows_next (hc : c.ok) {u : Nat} (hu : u < c.n / 4) {m : Memory}
    (hm : asz_rows c m0 (4 * u) m) {x y : BitVec 512}
    (h : ∀ l k, l < 2 → k < 8 → field 16 (zlane x l) k = asz_dot c m0 (4 * u + l) k c.n ∧
      field 16 (zlane y l) k = asz_dot c m0 (4 * u + l + 2) k c.n) :
    asz_rows c m0 (4 * (u + 1)) (store256 (c.out + BitVec.ofNat 64 (64 * u + 32))
      (zero_ext y) (store256 (c.out + BitVec.ofNat 64 (64 * u)) (zero_ext x) m)) := by
  intro r k hr hn hk
  have := hc.size
  by_cases h2 : 4 * u + 2 ≤ r
  · have e := read16_write256 (j := 8 * (r - 4 * u - 2) + k) (by omega)
      (c.out + BitVec.ofNat 64 (64 * u + 32)) (zero_ext y)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, field_zx _ (by omega),
      ← field_zlane (v := 16) rfl _ _ hk, (h _ k (by omega) hk).2,
      show 64 * u + 32 + 2 * (8 * (r - 4 * u - 2) + k) = 2 * (8 * r + k) by omega,
      show 4 * u + (r - 4 * u - 2) + 2 = r by omega] at e
    exact e _
  refine (load_write_outside _ _ (by omega) (by omega) (by omega)).trans ?_
  by_cases h0 : 4 * u ≤ r
  · have e := read16_write256 (j := 8 * (r - 4 * u) + k) (by omega)
      (c.out + BitVec.ofNat 64 (64 * u)) (zero_ext x)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, field_zx _ (by omega),
      ← field_zlane (v := 16) rfl _ _ hk, (h _ k (by omega) hk).1,
      show 64 * u + 2 * (8 * (r - 4 * u) + k) = 2 * (8 * r + k) by omega,
      show 4 * u + (r - 4 * u) = r by omega] at e
    exact e _
  exact (load_write_outside _ _ (by omega) (by omega) (by omega)).trans (hm r k (by omega) hn hk)

theorem asv_fin (hc : c.ok) {u : Nat} (v : wide_state) (hu : u < c.n / 4)
    (h : asv_inner c m0 u (c.n / 8) v.zmm v.mem) (h8 : v.regs 8#4 = BitVec.ofNat 64 (64 * u))
    (h7 : v.regs 7#4 = c.out) (h14 : v.regs 14#4 = c.scratch) :
    reaches c.site c.rr c.own (.run frodo_as_vl_end) v fun w =>
      asv_outer c m0 (u + 1) w.zmm w.mem ∧ w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = c.scratch := by
  have hs := hc.size
  obtain ⟨⟨hrows, hscr, hkeys⟩, hl⟩ := h
  obtain ⟨x, y, em, ee, hxy⟩ := asv_end_run v
  have hz : ∀ r, r < 5 → (frodo_as_vl_end.all fun i =>
      (wide_op i).keeps_vec (BitVec.ofNat 5 (31 - r))) = true := by decide +kernel
  refine frodo_reaches (aes_own_apart hc) ?_
  rw [asv_outer, em, ee, wide_run_keeps_gpr (by decide +kernel),
    wide_run_keeps_gpr (by decide +kernel), h7, h8, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨asz_store_out (by omega) (asz_store_out (by omega) frodo_added_nil),
    ⟨asv_rows_next hc hu hrows fun l k h2 hk => ?_, ?_, fun l h2 r hr => ?_⟩, rfl, h14⟩
  · have := (hl l h2).2.2.2.2.2 k hk
    rw [show 8 * (c.n / 8) = c.n by omega] at this
    have e : ∀ a, field 16 (asv_fold a) k = asz_sum (a k) := fun a => asz_fold a k hk
    rwa [(hxy l h2).1, (hxy l h2).2, e, e]
  · refine asv_scratch_kept hc (rs := [(c.out, 16 * c.n)])
      (agrees_outside_store256 (agrees_outside_store256 (agrees_outside_refl _ _) _ _
        (.head _) rfl (by omega)) _ _ (.head _) rfl (by omega)) ?_ hscr
    exact List.forall_mem_singleton.2 (no_overlap_offset (no_overlap_symm
      (List.rel_of_pairwise_cons hc.written (.tail _ (.head _)))) 5248 _ (by omega))
  · exact (congrArg (zlane · l) (wide_run_keeps_vec (hz r hr) v)).trans (hkeys l h2 r hr)

/-! ## The variant -/

abbrev asv_parts (o1 o2 : Nat) : aes_parts :=
  ⟨4, 64, frodo_as_vl_shape, frodo_as_vl_head, frodo_as_vl_step, frodo_leave_evex,
    .seq (.seq (.run frodo_zmm_copy_start) (.loop o1 o2 (.run frodo_zmm_copy)))
      (.run frodo_as_vl_keys), .run frodo_as_vl_end, 26⟩

def asv_form (hc : c.ok) {o1 o2 : Nat} :
    aes_form (asv_parts o1 o2) c m0
      (fun m => aes_as_product c.n (load_list c.rk 176 m0) (load_list c.s (16 * c.n) m0)
        (load_list c.out (16 * c.n) m)) high_zero where
  passes := c.n / 4
  steps := c.n / 8
  pos u := 64 * u
  Outer := asv_outer c m0
  Inner := asv_inner c m0
  numbers := by
    dsimp only
    rcases hc.size with ⟨h, hb⟩ | ⟨h, hb⟩ | ⟨h, hb⟩ <;> rw [h] <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by omega,
        rfl, by decide, by decide, fun _ => rfl⟩
  stable rs m m' h hno := by
    have ho : ∀ u z, asv_outer c m0 u z m → asv_outer c m0 u z m' := fun u z ⟨h1, h2, h3⟩ =>
      ⟨fun r k hr hi hk => (congrArg (BitVec.ofNat 16) (load_nat_of_agrees_outside_offset h
          (hno _ (.head _)) _ 2 (by omega))).trans (h1 r k hr hi hk),
        asv_scratch_kept hc h (hno _ (.tail _ (.head _))) h2, h3⟩
    refine ⟨ho, fun u t z hi => ⟨ho u z hi.1, hi.2⟩, fun hd => ?_⟩
    rwa [load_list_of_agrees_outside h _ _ (hno _ (.head _))]
  spare z m a := by
    have ne : ∀ k, k < 8 → BitVec.ofNat 5 k ≠ 26 ∧ BitVec.ofNat 5 (8 + k) ≠ 26 := by decide
    have nk : ∀ r, r < 5 → BitVec.ofNat 5 (31 - r) ≠ 26 := by decide
    have ho : ∀ u, asv_outer c m0 u z m → asv_outer c m0 u (upd z 26 a) m := fun u h =>
      ⟨h.1, h.2.1, fun l hl r hr => by
        dsimp only
        rw [upd_ne _ _ _ _ (nk r hr)]
        exact h.2.2 l hl r hr⟩
    refine ⟨ho, fun u t h => ⟨ho u h.1, fun l hl => ?_⟩⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.2 l hl
    refine ⟨a1, a2, a3, a4, a5, fun k hk => ?_⟩
    dsimp only
    rw [upd_ne _ _ _ _ (ne k hk).1, upd_ne _ _ _ _ (ne k hk).2]
    exact a6 k hk
  shape := by
    have := hc.size
    rw [show 64 * (c.n / 4) = 16 * c.n by omega]
    exact aesni_shaped hc (by omega)
  init v ht _ h6 h2 h9 h14 :=
    reaches_seq (aes_copy_run hc v ht.outside h6 h9 h14) fun x hx hcopy => by
      have e14 := (runs_keeps_gpr hx (r := 14#4) rfl).trans h14
      obtain ⟨he, ho, hr⟩ := asv_keys hc x (agrees_outside_trans ht.outside
        (runs_agrees (runs_mono (aes_own_within hc) hx))) hcopy
        ((runs_keeps_gpr hx rfl).trans h2) e14
      exact frodo_reaches (aes_own_apart hc) ⟨he, ho, hr ▸ runs_keeps_gpr hx rfl, hr ▸ e14⟩
  head u v hu ht ho h8 _ h14 := frodo_reaches (aes_own_apart hc) (asv_head hc u v hu ht ho h8 h14)
  step u t v hu ht hm hi h7 h14 :=
    frodo_reaches (aes_own_apart hc) (asv_step hc u t v hu ht hm hi h7 h14)
  fin u v hu _ hi h8 h7 _ _ h14 := asv_fin hc v hu hi h8 h7 h14
  done z m h := is_as_of (ofInt_aes_entry _) fun r k hr hk => by
    have := hc.size
    rw [w16_load_list _ _ (by omega), h.1 r k (by omega) hr hk, Nat.zero_add, asz_dot]
  leave v := reaches_imp (leave_evex_run _ _ _ v) fun _ _ h => ⟨h.1, h.2.1⟩

theorem as_vl_statements :
    aes_correct frodo_aes_as_vl_mc aes_as_product high_zero ∧ aes_safe frodo_aes_as_vl_mc :=
  aes_statements (f := asv_parts _ _) frodo_aes_as_vl_mc_bridge frodo_aes_as_vl_ok
    fun _ _ hc => ⟨asv_form hc⟩

theorem FRODO_AES_AS_VL_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_as_vl_mc aes_as_product high_zero := as_vl_statements.1

theorem FRODO_AES_AS_VL_SUBROUTINE_SAFE : aes_safe frodo_aes_as_vl_mc := as_vl_statements.2

end FrodoAsm.X86
