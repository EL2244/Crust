import Proof.X86.Routines.FrodoAes
import Proof.X86.Routines.FrodoAesShape
import Proof.X86.WideLanes

/-!
# The variants of `frodo_aes_*` that store four rows of the matrix in each pass

`vex_form` is the `aes_form` of such a routine, from what its programs before the passes and at the
end of a pass do. A step has `L` blocks of each row: two with VAES and one with AES-NI.
-/

namespace FrodoAsm.X86

open Frodo

/-- What the lists of a width of `L` lanes do. -/
structure vex_lists (L : Nat) (head step : List instruction) : Prop where
  /-- The head loads eight round keys and four entries of `F`. -/
  head : ∀ (v : wide_state) (p : Nat) (rr : List (BitVec 64 × Nat)),
    v.regs 8#4 = BitVec.ofNat 64 p →
    (∀ d, d ≤ 160 → inside (v.regs 0#4 + BitVec.ofNat 64 d) 16 rr) →
    (∀ d, d ≤ 30768 → inside (v.regs 14#4 + BitVec.ofNat 64 (p + d)) 16 rr) →
    frodo_added rr [] v.ev (wide_run head v).ev ∧ (wide_run head v).regs = v.regs ∧
      (wide_run head v).mem = v.mem ∧ ∀ l, l < L →
      (∀ q, q < 8 → zlane ((wide_run head v).zmm (BitVec.ofNat 5 (8 + q))) l =
        load128 (v.regs 0#4 + BitVec.ofNat 64 (16 * (3 + q))) v.mem) ∧
      ∀ i, i < 4 → zlane ((wide_run head v).zmm (BitVec.ofNat 5 (4 + i))) l =
        load128 (v.regs 14#4 + BitVec.ofNat 64 (p + (30720 + 16 * i))) v.mem
  /-- A step keeps those registers. -/
  keeps : ∀ (v : wide_state) (j : Nat), j < 12 →
    (wide_run step v).zmm (BitVec.ofNat 5 (4 + j)) = v.zmm (BitVec.ofNat 5 (4 + j))
  /-- A step stores the blocks of four rows. -/
  step : ∀ (v : wide_state) (p : Nat) (rr ws : List (BitVec 64 × Nat)) (k F : Nat → BitVec 128),
    v.regs 7#4 = BitVec.ofNat 64 p →
    inside (v.regs 14#4 + BitVec.ofNat 64 (p + 27904)) (16 * L) rr →
    (∀ d, 6400 ≤ d → d ≤ 14464 → inside (v.regs 14#4 + BitVec.ofNat 64 (p + d)) (16 * L) ws) →
    (∀ l, l < L → (∀ q, q < 8 → zlane (v.zmm (BitVec.ofNat 5 (8 + q))) l = k (3 + q)) ∧
      ∀ i, i < 4 → zlane (v.zmm (BitVec.ofNat 5 (4 + i))) l = F i) →
    frodo_added rr ws v.ev (wide_run step v).ev ∧ (wide_run step v).regs = v.regs ∧
      ∃ N0 N1 N2 N3 : Nat, (wide_run step v).mem =
        store_nat (v.regs 14#4 + BitVec.ofNat 64 (p + 14464)) (16 * L) N3
          (store_nat (v.regs 14#4 + BitVec.ofNat 64 (p + 11776)) (16 * L) N2
            (store_nat (v.regs 14#4 + BitVec.ofNat 64 (p + 9088)) (16 * L) N1
              (store_nat (v.regs 14#4 + BitVec.ofNat 64 (p + 6400)) (16 * L) N0 v.mem))) ∧
        ∀ l a m, l < L → ∀ e ∈ [(0, N0), (1, N1), (2, N2), (3, N3)],
          load128 (a + BitVec.ofNat 64 (16 * l)) (store_nat a (16 * L) e.2 m) =
            aes_tail k (load128 (v.regs 14#4 + BitVec.ofNat 64 (p + 27904 + 16 * l)) v.mem
              ^^^ F e.1)

set_option maxRecDepth 8000 in
theorem vex_lists_vaes : vex_lists 2 frodo_vaes_head frodo_vaes_step := by
  refine ⟨fun v p rr h8 hk hF => ?_,
    fun v j hj => wide_run_keeps_vec (by revert j; decide +kernel) v,
    fun v p rr ws k F h7 hG hw hz => ?_⟩
  · simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceAdd, Nat.reduceMul, true_and]
    rw [frodo_state_eta v, h8]
    wide_eval frodo_vaes_head [← BitVec.ofNat_add, zlane_wdup (sz := V256) Nat.zero_lt_two,
      zlane_wdup (sz := V256) Nat.one_lt_two, zlane_zx128, and_self, and_true]
    iterate 4 refine frodo_added_load (hF _ (by omega)) ?_
    iterate 8 refine frodo_added_load (hk _ (by omega)) ?_
    exact frodo_added_nil
  · rw [frodo_state_eta v, h7]
    wide_eval frodo_vaes_step [← BitVec.ofNat_add, true_and]
    refine ⟨?_, BitVec.toNat (w := 256) _, BitVec.toNat (w := 256) _, BitVec.toNat (w := 256) _,
      BitVec.toNat (w := 256) _, rfl, fun l a m hl => ?_⟩
    · iterate 4 refine frodo_added_store (hw _ (by omega) (by omega)) ?_
      exact frodo_added_load hG frodo_added_nil
    · have hz := hz l hl
      have hl' : l < wlanes V256 := hl
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
        Nat.reduceAdd, true_and] at hz
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      have hrd : ∀ x : BitVec 512, load128 (a + BitVec.ofNat 64 (16 * l))
          (store_nat a (16 * 2) (zero_ext x : BitVec 256).toNat m) = zlane x l :=
        fun x => read128_write256 hl a x m
      simp only [hrd, and_self, zlane_wmap2 hl', zlane_wlow hl', zlane_read256 hl, hz, pxor,
        aes_tail_aesenc, Arm.add_ofNat_add_ofNat]

set_option maxRecDepth 8000 in
theorem vex_lists_aesni : vex_lists 1 frodo_aesni_head frodo_aesni_step := by
  refine ⟨fun v p rr h8 hk hF => ?_,
    fun v j hj => wide_run_keeps_vec (by revert j; decide +kernel) v,
    fun v p rr ws k F h7 hG hw hz => ?_⟩
  · simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceAdd, Nat.reduceMul, true_and]
    rw [frodo_state_eta v, h8]
    wide_eval frodo_aesni_head [← BitVec.ofNat_add, zlane_wlow (sz := V128) Nat.zero_lt_one,
      zlane_zx128, and_self, and_true]
    iterate 4 refine frodo_added_load (hF _ (by omega)) ?_
    iterate 8 refine frodo_added_load (hk _ (by omega)) ?_
    exact frodo_added_nil
  · rw [frodo_state_eta v, h7]
    wide_eval frodo_aesni_step [← BitVec.ofNat_add, true_and]
    refine ⟨?_, BitVec.toNat (w := 128) _, BitVec.toNat (w := 128) _, BitVec.toNat (w := 128) _,
      BitVec.toNat (w := 128) _, rfl, fun l a m hl => ?_⟩
    · iterate 4 refine frodo_added_store (hw _ (by omega) (by omega)) ?_
      exact frodo_added_load hG frodo_added_nil
    · obtain rfl : l = 0 := by omega
      have hz := hz 0 hl
      have hl' : 0 < wlanes V128 := hl
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
        Nat.reduceAdd, true_and] at hz
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
        Nat.mul_zero, BitVec.add_zero, Nat.add_zero]
      have hrd : ∀ x : BitVec 128, load128 a (store_nat a (16 * 1) x.toNat m) = x :=
        fun x => load_store128 a x m
      simp only [hrd, and_self, zlane_wmap2 hl', zlane_wlow hl', zlane_zx128, hz, pxor,
        aes_tail_aesenc]

/-- The first `b` blocks of rows `4 u` to `4 u + 3` are in the scratch. -/
def vex_rows (c : aes_call) (m0 : Memory) (u b : Nat) (m : Memory) : Prop :=
  ∀ i j, i < 4 → j < b →
    load128 (c.scratch + BitVec.ofNat 64 (6400 + 2688 * i + 16 * j)) m =
      Frodo.aes_block (load_list c.rk 176 m0) (4 * u + i) (8 * j)

/-- The entries of those rows. -/
theorem vex_rows_entry {c : aes_call} {m0 m : Memory} {u b : Nat} (h : vex_rows c m0 u b m)
    {i j : Nat} (hi : i < 4) (hj : j < 8 * b) :
    load16 (c.scratch + BitVec.ofNat 64 (6400 + (i * 2688 + 2 * j))) m =
      aes_entry16 (load_list c.rk 176 m0) (4 * u + i) j := by
  have e := field16_read128 (j := j % 8) (by omega)
    (c.scratch + BitVec.ofNat 64 (6400 + 2688 * i + 16 * (j / 8))) m
  rw [h i (j / 8) hi (by omega), Arm.add_ofNat_add_ofNat,
    show 6400 + 2688 * i + 16 * (j / 8) + 2 * (j % 8) = 6400 + (i * 2688 + 2 * j) by omega,
    show 8 * (j / 8) = j - j % 8 by omega] at e
  exact e.symm.trans (BitVec.setWidth_eq _)

/-- `Out u` holds of the output before pass `u`. -/
theorem vex_form {L log : Nat} (hL : L = 2 ∧ log = 5 ∨ L = 1 ∧ log = 4)
    {shape head step : List instruction} (hl : vex_lists L head step) {init fin : prog}
    {c : aes_call} (hc : c.ok) {m0 : Memory} (Out : Nat → List (BitVec 8) → Prop)
    {Done : List (BitVec 8) → Prop} (hdone : ∀ x, Out (c.n / 4) x → Done x)
    (hshape : ∀ {steps}, steps * 2 ^ log = 2 * c.n → shaped c shape steps (16 * c.n) 64)
    (hinit : ∀ v : wide_state, v.regs 7#4 = c.out → v.regs 9#4 = BitVec.ofNat 64 (2 * c.n) →
      reaches c.site c.rr c.own init v fun w => Out 0 (load_list c.out (16 * c.n) w.mem) ∧
        w.regs 4#4 = v.regs 4#4 ∧ w.regs 14#4 = v.regs 14#4)
    (hfin : ∀ (u : Nat) (v : wide_state), u < c.n / 4 → c.tables m0 v.mem →
      Out u (load_list c.out (16 * c.n) v.mem) → vex_rows c m0 u (c.n / 8) v.mem →
      v.regs 8#4 = BitVec.ofNat 64 (64 * u) → v.regs 7#4 = c.out → v.regs 6#4 = c.s →
      v.regs 1#4 = BitVec.ofNat 64 (2 * c.n) → v.regs 14#4 = c.scratch →
      reaches c.site c.rr c.own fin v fun w =>
        Out (u + 1) (load_list c.out (16 * c.n) w.mem) ∧ w.regs 4#4 = v.regs 4#4 ∧
          w.regs 14#4 = c.scratch) :
    Nonempty (aes_form ⟨log, 64, shape, head, step, frodo_leave_vex, init, fin, 0⟩ c m0
      (fun m => Done (load_list c.out (16 * c.n) m)) fun _ => True) := by
  have hs := hc.size
  have hsteps : c.n / (8 * L) * 2 ^ log = 2 * c.n ∧ L * (c.n / (8 * L)) = c.n / 8 ∧
      24 * c.blocks ≤ c.n / 4 * ((c.n / (8 * L) - 1) / 5) ∧ 2 ^ log = 16 * L := by
    rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      rw [h] <;> omega
  have hout : no_overlap (c.out, 16 * c.n) (c.scratch + BitVec.ofNat 64 5248, 22656) :=
    no_overlap_symm (no_overlap_offset (aes_scratch_apart hc _ (by simp)) _ _ (by omega))
  refine ⟨⟨c.n / 4, c.n / (8 * L), (64 * ·),
    fun u _ m => Out u (load_list c.out (16 * c.n) m),
    fun u t z m => Out u (load_list c.out (16 * c.n) m) ∧ L * t ≤ 168 ∧
      vex_rows c m0 u (L * t) m ∧ ∀ l, l < L →
      (∀ q, q < 8 → zlane (z (BitVec.ofNat 5 (8 + q))) l = c.key m0 (3 + q)) ∧
      ∀ i, i < 4 → zlane (z (BitVec.ofNat 5 (4 + i))) l = aes_F (c.key m0) (4 * u + i),
    ⟨by dsimp only; omega, by dsimp only; omega, hsteps.1, by omega, by omega,
      by dsimp only; omega, by dsimp only; omega, hsteps.2.2.1, rfl, by decide, by decide,
      fun _ => rfl⟩,
    fun rs m m' hm hno => ?_, fun z m a => ⟨fun _ => id, fun u t h => ?_⟩, fun v h9 => ?_,
    fun v _ h7 _ _ h9 h14 => h14 ▸ hinit v h7 h9,
    fun u v hu hT hO h8 h0 h14 => ?_, fun u t v hu ht hT hI h7 h14 => ?_,
    fun u v hu hT hI => hfin u v hu hT hI.1 (hsteps.2.1 ▸ hI.2.2.1), fun _ _ => hdone _,
    fun v => reaches_imp (leave_vex_run _ _ _ v) fun _ _ h => ⟨trivial, h.1⟩⟩⟩
  · rw [load_list_of_agrees_outside hm _ _ (hno _ (.head _))]
    refine ⟨fun _ _ => id, fun u t z h => ⟨h.1, h.2.1, fun i j hi hj => ?_, h.2.2.2⟩, id⟩
    have := load128_of_agrees_outside_offset hm (hno _ (.tail _ (.head _)))
      (1152 + 2688 * i + 16 * j) (by have := h.2.1; omega)
    rw [Arm.add_ofNat_add_ofNat, ← Nat.add_assoc, ← Nat.add_assoc] at this
    exact this.trans (h.2.2.1 i j hi hj)
  · have ne : ∀ j, j < 12 → BitVec.ofNat 5 (4 + j) ≠ 0 := by decide
    refine ⟨h.1, h.2.1, h.2.2.1, fun l hl => ⟨fun q hq => ?_, fun i hi => ?_⟩⟩
    · rw [upd_ne _ _ _ _ (show 8 + q = 4 + (4 + q) by omega ▸ ne _ (by omega))]
      exact (h.2.2.2 l hl).1 q hq
    · rw [upd_ne _ _ _ _ (ne _ (by omega))]
      exact (h.2.2.2 l hl).2 i hi
  · have := hshape hsteps.1 v h9
    rwa [show 16 * c.n = 64 * (c.n / 4) by omega] at this
  · obtain ⟨⟨_, he, hin⟩, hr, hm, hz⟩ := hl.head v (64 * u) c.rr h8
      (fun d hd => h0 ▸ inside_offset (n := 176) (by simp [aes_call.rr]) (by omega))
      (fun d hd => inside_offset (n := 30976 + 16 * c.n) (by simp [aes_call.rr, h14]) (by omega))
    refine reaches_run [] he hin nofun fun _ => ⟨⟨hm ▸ hO, Nat.zero_le _,
      fun _ j _ hj => absurd hj (Nat.not_lt_zero j), fun l hl' => ⟨fun q hq => ?_, fun i hi => ?_⟩⟩,
      hr⟩
    · rw [(hz l hl').1 q hq, h0, load128_of_agrees_outside_offset hT.outside
        (fun r hr => (hc.kept r hr).2) _ (by omega)]
      exact (rkey_read _ _ (by omega)).symm
    · rw [(hz l hl').2 i hi, h14, ← hT.F _ (by omega),
        show 64 * u + (30720 + 16 * i) = 30720 + 16 * (4 * u + i) by omega]
  · have hp : t * 2 ^ log = 16 * (L * t) := by rw [hsteps.2.2.2, Nat.mul_comm t, Nat.mul_assoc]
    have hb : L * t + L ≤ c.n / 8 := hsteps.2.1 ▸ Nat.mul_le_mul_left L ht
    obtain ⟨⟨_, he, hin⟩, hr, N0, N1, N2, N3, hm, hN⟩ := hl.step v (16 * (L * t)) c.rr
      [(c.scratch + BitVec.ofNat 64 5248, 22656)] (c.key m0) (fun i => aes_F (c.key m0) (4 * u + i))
      (hp ▸ h7) (inside_offset (n := 30976 + 16 * c.n) (by simp [aes_call.rr, h14]) (by omega))
      (fun d _ _ => h14 ▸ frodo_inside_part (.head _) (by omega) (by omega)) hI.2.2.2
    refine reaches_run _ he hin (List.forall_mem_singleton.2
      ⟨.tail _ (.head _), aes_part_apart hc (by omega)⟩) fun hag =>
      ⟨⟨?_, by rw [Nat.mul_succ]; omega, fun i j hi hj => ?_,
        fun l hl' => ⟨fun q hq => ?_, fun i hi => ?_⟩⟩, hr⟩
    · rw [load_list_of_agrees_outside hag _ _ (List.forall_mem_singleton.2 hout)]
      exact hI.1
    · rw [Nat.mul_succ] at hj
      have out := fun (x d N : Nat) (m : Memory) h h1 h2 => load_write_outside (n := 128) (k := 16)
        (K := 16 * L) (v := N) c.scratch m (i := x) (j := d) h h1 h2
      show load 128 16 _ _ = _
      rw [hm, h14]
      by_cases hlt : j < L * t
      · iterate 4 rw [out _ _ _ _ (by omega) (by omega) (by omega)]
        exact hI.2.2.1 i j hi hlt
      · have key : ∀ N m, (i, N) ∈ [(0, N0), (1, N1), (2, N2), (3, N3)] →
            load 128 16 (c.scratch + BitVec.ofNat 64 (6400 + 2688 * i + 16 * j)) (store_nat               (c.scratch + BitVec.ofNat 64 (16 * (L * t) + (6400 + 2688 * i))) (16 * L) N m) =
              Frodo.aes_block (load_list c.rk 176 m0) (4 * u + i) (8 * j) := by
          intro N m hmem
          have e := hN (j - L * t)
            (c.scratch + BitVec.ofNat 64 (16 * (L * t) + (6400 + 2688 * i))) m (by omega) _ hmem
          rw [Arm.add_ofNat_add_ofNat, h14,
            show 16 * (L * t) + 27904 + 16 * (j - L * t) = 27904 + 16 * j by omega,
            show 16 * (L * t) + (6400 + 2688 * i) + 16 * (j - L * t) = 6400 + 2688 * i + 16 * j by
              omega, hT.G j (by omega), BitVec.xor_comm] at e
          exact e.trans (aes_tail_F_G _ (fun _ _ => rfl) (by omega) (by omega))
        obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        all_goals
          repeat rw [out _ _ _ _ (.inl (by omega)) (by omega) (by omega)]
          exact key _ _ (by simp)
    · rw [show 8 + q = 4 + (4 + q) by omega, hl.keeps v _ (by omega), ← Nat.add_assoc]
      exact (hI.2.2.2 l hl').1 q hq
    · rw [hl.keeps v _ (by omega)]
      exact (hI.2.2.2 l hl').2 i hi

end FrodoAsm.X86
