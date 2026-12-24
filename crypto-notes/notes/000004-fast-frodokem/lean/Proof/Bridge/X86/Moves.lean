import Proof.Bridge.X86.Vec

/-! # Moves and permutations of vector elements in the two models -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Vec FrodoAsm.X86 trace_event

theorem meaning_v (m ops) : Instr.effect (Dec.vI m ops) = semV m (Dec.vI m ops) := rfl

/-- The meaning of the instruction in the shared model. -/
local macro "means" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (rw [meaning_v]; unfold semV; simp only [vec_eq, load_skip, load_imm, imm8_eq, $ts,*]; rfl))

theorem each {P : Nat → Prop} {n : Nat} : (∀ q, q < n + 1 → P q) ↔ (∀ q, q < n → P q) ∧ P n :=
  Nat.forall_lt_succ_right

/-- Each element, at its number. -/
local macro "elements" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp only [vbits, mem_bits, Nat.reduceDiv, each, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
             simp -dsimp (disch := first | decide | omega) only [wmap1, wmap2, wdup, wjoin, zlane, each4, each16, field_lanes, glue,
               bits_at, zero_ext, field_field, field_low, field_high, field_zx, zx_zx, zx_field,
               Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
               Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul,
               Nat.sub_self, Nat.zero_div, Nat.zero_mod, and_self, $ts,*]))

theorem sim_VPUNPCKHDQ {a b c i} (h : tr (VPUNPCKHDQ a b c) = some i)
    (cl : wide_class (VPUNPCKHDQ a b c) = true) : Sim (VPUNPCKHDQ a b c) i := by
  obtain ⟨d, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  refine sim_vec (w := 32) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [unpack, src.bin d x n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [punpckdq, (R _ _).el, H.el]

theorem sim_VPUNPCKHQDQ {a b c i} (h : tr (VPUNPCKHQDQ a b c) = some i)
    (cl : wide_class (VPUNPCKHQDQ a b c) = true) : Sim (VPUNPCKHQDQ a b c) i := by
  obtain ⟨d, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  refine sim_vec (w := 64) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [unpack, src.bin d x n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [punpckqdq, (R _ _).el, H.el]

theorem sim_VPUNPCKHWD {a b c i} (h : tr (VPUNPCKHWD a b c) = some i)
    (cl : wide_class (VPUNPCKHWD a b c) = true) : Sim (VPUNPCKHWD a b c) i := by
  obtain ⟨d, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  refine sim_vec (w := 16) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [unpack, src.bin d x n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [punpckwd, (R _ _).el, H.el]

theorem sim_VPUNPCKLDQ {a b c i} (h : tr (VPUNPCKLDQ a b c) = some i)
    (cl : wide_class (VPUNPCKLDQ a b c) = true) : Sim (VPUNPCKLDQ a b c) i := by
  obtain ⟨d, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  refine sim_vec (w := 32) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [unpack, src.bin d x n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [punpckdq, (R _ _).el, H.el]

theorem sim_VPUNPCKLQDQ {a b c i} (h : tr (VPUNPCKLQDQ a b c) = some i)
    (cl : wide_class (VPUNPCKLQDQ a b c) = true) : Sim (VPUNPCKLQDQ a b c) i := by
  obtain ⟨d, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  refine sim_vec (w := 64) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [unpack, src.bin d x n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [punpckqdq, (R _ _).el, H.el]

theorem sim_VPUNPCKLWD {a b c i} (h : tr (VPUNPCKLWD a b c) = some i)
    (cl : wide_class (VPUNPCKLWD a b c) = true) : Sim (VPUNPCKLWD a b c) i := by
  obtain ⟨d, x, z, O, hz, rfl, rfl, src, n, rfl⟩ := v3_inv h
  refine sim_vec (w := 16) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [unpack, src.bin d x n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [punpckwd, (R _ _).el, H.el]

theorem sim_VPBLENDD {a b c e i} (h : tr (VPBLENDD a b c e) = some i)
    (cl : wide_class (VPBLENDD a b c e) = true) : Sim (VPBLENDD a b c e) i := by
  obtain ⟨d, x, z, O, k, hz, rfl, rfl, rfl, src, n, rfl⟩ := v3i_inv h
  cases z <;> first | contradiction | skip
  all_goals
    refine sim_vec (w := 32) cl (fun _ => rfl) (.vec src) (vbits_ok _) (by decide)
      (by means [blendI, src.binI d x n, n]) (fun _ => above_wjoin _ _) ?_
    intro v nx reg ld R H _
    replace H := H src (n ▸ by decide)
    elements [wblendd, pblendd, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and,
      BitVec.testBit_toNat, apply_ite (ev nx reg ld), apply_ite (BitVec.setWidth 32),
      apply_ite (BitVec.extractLsb' _ _), (R _ _).el, H.el]

theorem sim_VSHUFI64X2 {a b c e i} (h : tr (VSHUFI64X2 a b c e) = some i)
    (cl : wide_class (VSHUFI64X2 a b c e) = true) : Sim (VSHUFI64X2 a b c e) i := by
  obtain ⟨d, x, z, O, k, hz, rfl, rfl, rfl, src, n, rfl⟩ := v3i_inv h
  cases z <;> first | contradiction | skip
  all_goals
    refine sim_vec (w := 64) cl (fun _ => rfl) (.vec src) (vbits_ok _) (by decide)
      (by means [shufBlocks, src.binI d x n, n])
      (fun _ => by first | exact above_wjoin V256 _ | exact above_512 _) ?_
    intro v nx reg ld R H _
    replace H := H src (n ▸ by decide)
    elements [shufi64x2, wshuf256, (R _ _).el, H.el, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    and_intros <;> congr 1 <;> omega

theorem sim_VPERM2I128 {a b c e i} (h : tr (VPERM2I128 a b c e) = some i)
    (cl : wide_class (VPERM2I128 a b c e) = true) : Sim (VPERM2I128 a b c e) i := by
  obtain ⟨d, x, z, O, k, hz, rfl, rfl, rfl, src, n, rfl⟩ := v3i_inv h
  cases z <;> first | contradiction | skip
  all_goals
    refine sim_vec (w := 64) cl (fun _ => rfl) (.vec src) (vbits_ok _) (by decide)
      (by means [perm2x128, src.binI d x n, n]) (fun _ => above_wjoin _ _) ?_
    intro v nx reg ld R H _
    replace H := H src (n ▸ by decide)
    elements [wperm2, perm2_lane, BitVec.extractLsb'_toNat, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow,
      decide_eq_true_eq]
    and_intros <;> repeat' split
    all_goals first
      | omega
      | rfl
      | (simp -dsimp (disch := omega) only [(R _ _).lane, H.lane, field_field, zx_field]
         congr 1; omega)

theorem sim_VPSHUFD {a b c i} (h : tr (VPSHUFD a b c) = some i)
    (cl : wide_class (VPSHUFD a b c) = true) : Sim (VPSHUFD a b c) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨O, _, h1, h2, rfl⟩ := all2 g
  obtain ⟨src, n⟩ := vm_src h1
  obtain ⟨k, rfl, rfl⟩ := byte_src h2
  refine sim_vec (w := 32) cl (fun _ => rfl) (.vec src) (vbits_ok z) (by decide)
      (by means [shuf4, src.unI d n, n]) (fun _ => above_wjoin _ _) ?_
  intro v nx reg ld R H _
  cases z <;> first | contradiction | skip
  all_goals
    replace H := H src (n ▸ by decide)
    elements [pshufd, H.el, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    and_intros <;> first | exact True.intro | (congr 1; omega)

theorem vfrom_inv {m zs s f l i} (h : vfrom m zs s f l = some i) : ∃ r z D t, z ∈ zs ∧
    s = VecReg r z ∧ f z = some D ∧ l.mapM id = some t ∧
    i = Dec.vI m (D :: .v r.toNat (vbits z) :: t) := by
  unfold vfrom at h
  split at h <;> simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    reduceCtorEq] at h
  obtain ⟨a, D, b, t, c, rfl⟩ := h
  exact ⟨_, _, _, _, a, rfl, b, c, rfl⟩

/-- A whole register, from a register or from memory. -/
theorem sim_vmove {j m d z o O} (c : wide_class j = true) (src : VSrc o O) (n : obits o = vbits z)
    (hm : semV m (Dec.vI m [.v d.toNat (vbits z), O]) = move (Dec.vI m [.v d.toNat (vbits z), O]) 64 false ∨
      semV m (Dec.vI m [.v d.toNat (vbits z), O]) = move (Dec.vI m [.v d.toNat (vbits z), O]) 64 true ∧
        in_memory o = false)
    (h : ∀ v, wide_step j v = (wide_operation.vec1 d (wlow z) o).step v) :
    Sim j (Dec.vI m [.v d.toNat (vbits z), O]) := by
  have := vbits_ok z
  refine sim_vec (w := 64) (bw := 64) (f := el O 64) c h (.vec src) this (by decide) ?_
    (fun _ => above_wjoin _ _) fun v nx reg ld R H _ q hq => ?_
  · have b : bitW (Dec.vI m [.v d.toNat (vbits z), O]) 64 = 64 := ite_self _
    rw [meaning_v]
    rcases hm with hm | ⟨hm, q⟩ <;> rw [hm, move, b]
    · exact (src.un d n _).trans (by rw [src.whole, n]; rfl)
    · rcases src with _ | _
      · exact ((VSrc.reg ..).un d n _).trans rfl
      · cases q
  · rw [wlow, el_wjoin (k := 2) rfl _ (by omega), zlane_eq, ← el_of_lane _ (k := 2) rfl,
      (H src (by omega)).el (by decide) (by omega), BitVec.setWidth_eq, BitVec.setWidth_eq]

theorem sim_VMOVDQA {a b i} (h : tr (VMOVDQA a b) = some i)
    (cl : wide_class (VMOVDQA a b) = true) : Sim (VMOVDQA a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨x, rfl, rfl⟩ := vr_src e
  exact sim_vmove cl (.reg ..) rfl (.inr ⟨rfl, rfl⟩) fun _ => rfl

theorem sim_VMOVDQA64 {a b i} (h : tr (VMOVDQA64 a b) = some i)
    (cl : wide_class (VMOVDQA64 a b) = true) : Sim (VMOVDQA64 a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨x, rfl, rfl⟩ := vr_src e
  exact sim_vmove cl (.reg ..) rfl (.inr ⟨rfl, rfl⟩) fun _ => rfl

/-- A move of a whole register to a register or to memory, or from memory. -/
theorem sim_unaligned {mk : operand → operand → instruction} {m zs a b i} (h : vmove m zs a b = some i)
    (cl : wide_class (mk a b) = true) (hm : ∀ l, semV m (Dec.vI m l) = move (Dec.vI m l) 64 false)
    (hl : ∀ d z o v, wide_step (mk (VecReg d z) o) v = (wide_operation.vec1 d (wlow z) o).step v)
    (hs : ∀ w e x z v, wide_step (mk (InMem w e) (VecReg x z)) v = (wide_operation.vstore w e id x).step v) :
    Sim (mk a b) i := by
  unfold vmove at h
  split at h
  · obtain ⟨x, z, _, _, hz, rfl, g, t, rfl⟩ := vfrom_inv h
    cases t
    obtain ⟨src, n⟩ := vm_src g
    rcases src with _ | @⟨w, a, p, hp⟩
    · contradiction
    have b := (ea_facts hp).1
    cases z <;> cases w <;> first | cases n | skip
    all_goals
      refine sim_store cl (hs _ _ _ _) hp (by decide) (by
        rw [meaning_v, hm]
        simp only [move, store, bitW, Dec.vI, ite_self, b, same, List.all, x.isLt, decide_true]
        rfl) ?_
      intro v nx reg ld R
      elements [id, pack, (R _ _).el]
  · obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
    obtain ⟨O, e, rfl⟩ := all1 g
    obtain ⟨src, n⟩ := vm_src e
    exact sim_vmove cl src n (.inl (hm _)) (hl _ _ _)

theorem sim_VMOVDQU {a b i} (h : tr (VMOVDQU a b) = some i)
    (cl : wide_class (VMOVDQU a b) = true) : Sim (VMOVDQU a b) i :=
  sim_unaligned h cl (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

theorem sim_VMOVDQU64 {a b i} (h : tr (VMOVDQU64 a b) = some i)
    (cl : wide_class (VMOVDQU64 a b) = true) : Sim (VMOVDQU64 a b) i :=
  sim_unaligned h cl (fun _ => rfl) (fun _ _ _ _ => rfl) fun _ _ _ _ _ => rfl

/-- One number of `w` bits in every element. -/
theorem sim_broadcast {j m d z o O w e} (c : wide_class j = true) (src : Src o O) (hw : Elem w)
    (he : scalar O w = some e) (n : in_memory o = true → obits o = w)
    (hm : semV m (Dec.vI m [.v d.toNat (vbits z), O]) = broadcast (Dec.vI m [.v d.toNat (vbits z), O]) w)
    (h : ∀ v, wide_step j v = (wide_operation.vec1 d (wdup z (pdup w)) o).step v) :
    Sim j (Dec.vI m [.v d.toNat (vbits z), O]) := by
  refine sim_vec (bw := w) (f := fun _ => e) c h src (vbits_ok z) hw ?_ (fun _ => above_wjoin _ _)
    fun v nx reg ld _ _ L q hq => ?_
  · rw [meaning_v, hm]
    refine (congrArg (Option.bind · _) he).trans ?_
    rcases src with (_ | _) | _ <;> first | rfl | (cases n rfl; rfl)
  · have := vbits_ok z
    have b : 128 = w * (128 / w) ∧ w * q < vbits z ∧ w * (q % (128 / w)) + w ≤ 128 ∧ w ≤ 64 := by
      rcases hw with rfl | rfl | rfl | rfl <;> omega
    rw [L w e b.2.2.2 n he, back b.2.2.2, wdup, el_wjoin b.1 _ b.2.1, pdup,
      field_replicate _ (by rw [Nat.mul_mod_right]; omega) b.2.2.1, Nat.mul_mod_right, zlane_eq,
      field_zx _ (by omega), field_field _ (by omega)]

theorem sim_VPBROADCASTW {a b i} (h : tr (VPBROADCASTW a b) = some i)
    (cl : wide_class (VPBROADCASTW a b) = true) : Sim (VPBROADCASTW a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨a, m, rfl, hm, rfl⟩ := at_size_src e
  exact sim_broadcast (w := 16) cl (.vec (.mem _ hm)) (by decide)
    (by simp only [scalar, (ea_facts hm).1]; rfl) (fun _ => rfl) rfl fun _ => rfl

theorem sim_VPBROADCASTD {a b i} (h : tr (VPBROADCASTD a b) = some i)
    (cl : wide_class (VPBROADCASTD a b) = true) : Sim (VPBROADCASTD a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨a, m, rfl, hm, rfl⟩ := at_size_src e
  exact sim_broadcast (w := 32) cl (.vec (.mem _ hm)) (by decide)
    (by simp only [scalar, (ea_facts hm).1]; rfl) (fun _ => rfl) rfl fun _ => rfl

theorem sim_VPBROADCASTQ {a b i} (h : tr (VPBROADCASTQ a b) = some i)
    (cl : wide_class (VPBROADCASTQ a b) = true) : Sim (VPBROADCASTQ a b) i := by
  simp only [tr] at h
  split at h <;> obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h <;> obtain ⟨_, e, rfl⟩ := all1 g
  · obtain ⟨x, q, rfl⟩ := vr_src e
    cases q
    exact sim_broadcast (w := 64) cl (.vec (.reg _ V128)) (by decide) rfl (fun q => by cases q) rfl fun _ => rfl
  · obtain ⟨src, n, ⟨_, he⟩, -⟩ := gm_src e
    exact sim_broadcast (w := 64) cl src (by decide) he nofun rfl fun _ => rfl
  · obtain ⟨a, m, rfl, hm, rfl⟩ := at_size_src e
    exact sim_broadcast (w := 64) cl (.vec (.mem _ hm)) (by decide)
      (by simp only [scalar, (ea_facts hm).1]; rfl) (fun _ => rfl) rfl fun _ => rfl

theorem sim_VBROADCASTI128 {a b i} (h : tr (VBROADCASTI128 a b) = some i)
    (cl : wide_class (VBROADCASTI128 a b) = true) : Sim (VBROADCASTI128 a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨a, m, rfl, hm, rfl⟩ := at_size_src e
  have src := VSrc.mem M128 hm
  cases z <;> first | contradiction | skip
  all_goals
    refine sim_vec (w := 64) cl (fun _ => rfl) (.vec src) (vbits_ok _) (by decide)
      (by means [broadcastBlock, bitW, isBcast, memOf, Option.any, Dec.vI, (ea_facts hm).1, Bool.not_false,
        ↓reduceIte]) (fun _ => above_wjoin _ _) ?_
    intro v nx reg ld R H _
    elements [id, (H src (Nat.le_refl _)).el]

theorem sim_VBROADCASTI32X4 {a b i} (h : tr (VBROADCASTI32X4 a b) = some i)
    (cl : wide_class (VBROADCASTI32X4 a b) = true) : Sim (VBROADCASTI32X4 a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨a, m, rfl, hm, rfl⟩ := at_size_src e
  have src := VSrc.mem M128 hm
  cases z <;> first | contradiction | skip
  all_goals
    refine sim_vec (w := 64) cl (fun _ => rfl) (.vec src) (vbits_ok _) (by decide)
      (by means [broadcastBlock, bitW, isBcast, memOf, Option.any, Dec.vI, (ea_facts hm).1, Bool.not_false,
        ↓reduceIte]) (fun _ => above_wjoin _ _) ?_
    intro v nx reg ld R H _
    elements [id, (H src (Nat.le_refl _)).el]

theorem sim_VEXTRACTI128 {a b c i} (h : tr (VEXTRACTI128 a b c) = some i)
    (cl : wide_class (VEXTRACTI128 a b c) = true) : Sim (VEXTRACTI128 a b c) i := by
  obtain ⟨x, z, _, _, hz, rfl, g, t, rfl⟩ := vfrom_inv h
  obtain ⟨_, u, rfl⟩ := all1 t
  obtain ⟨k, rfl, rfl⟩ := byte_src u
  obtain ⟨src, n⟩ := vm_src g
  have := k.isLt
  let f j := el (.v x.toNat (vbits z)) 64 ((k.setWidth 64).toNat % (vbits z / 128) * 2 + j)
  rcases src with ⟨d, y⟩ | @⟨w, a, m, hm⟩
  · cases y <;> cases n
    refine sim_vec (n := 128) (w := 64) (bw := 64) (d := d) (f := f) cl (fun _ => rfl) (.vec (.reg x z))
      (by decide) (by decide) (by
      cases z <;> first | contradiction | means [f, extractBlock, bitW, Dec.vI, same, List.all, d.isLt, decide_true, isBcast,
        memOf, Option.any, Bool.not_false, and_self, ↓reduceIte]) (fun _ => above_wjoin V128 _) ?_
    intro v nx reg ld R _ _
    cases z <;> first | contradiction | skip
    all_goals
      elements [f, wextract, wlanes, wide_source, vbits, (R _ _).el, BitVec.toNat_setWidth, Nat.reducePow]
      and_intros <;> congr 1 <;> omega
  · have b := (ea_facts hm).1
    cases w <;> cases n
    refine sim_store (f := f) cl (fun _ => rfl) hm (by decide) (by
      cases z <;> first | contradiction | means [f, extractBlock, store, bitW, isBcast, memOf, Option.any, Dec.vI, b,
        Bool.not_false, and_self, ↓reduceIte]) ?_
    intro v nx reg ld R
    cases z <;> first | contradiction | skip
    all_goals
      elements [f, wextract, wlanes, vbits, (R _ _).el, BitVec.toNat_setWidth, Nat.reducePow]
      and_intros <;> congr 1 <;> omega

theorem sim_VEXTRACTI32X4 {a b c i} (h : tr (VEXTRACTI32X4 a b c) = some i)
    (cl : wide_class (VEXTRACTI32X4 a b c) = true) : Sim (VEXTRACTI32X4 a b c) i := by
  obtain ⟨x, z, _, _, hz, rfl, g, t, rfl⟩ := vfrom_inv h
  obtain ⟨_, u, rfl⟩ := all1 t
  obtain ⟨k, rfl, rfl⟩ := byte_src u
  obtain ⟨src, n⟩ := vm_src g
  have := k.isLt
  let f j := el (.v x.toNat (vbits z)) 64 ((k.setWidth 64).toNat % (vbits z / 128) * 2 + j)
  rcases src with ⟨d, y⟩ | @⟨w, a, m, hm⟩
  · cases y <;> cases n
    refine sim_vec (n := 128) (w := 64) (bw := 64) (d := d) (f := f) cl (fun _ => rfl) (.vec (.reg x z))
      (by decide) (by decide) (by
      cases z <;> first | contradiction | means [f, extractBlock, bitW, Dec.vI, same, List.all, d.isLt, decide_true, isBcast,
        memOf, Option.any, Bool.not_false, and_self, ↓reduceIte]) (fun _ => above_wjoin V128 _) ?_
    intro v nx reg ld R _ _
    cases z <;> first | contradiction | skip
    all_goals
      elements [f, wextract, wlanes, wide_source, vbits, (R _ _).el, BitVec.toNat_setWidth, Nat.reducePow]
      and_intros <;> congr 1 <;> omega
  · have b := (ea_facts hm).1
    cases w <;> cases n
    refine sim_store (f := f) cl (fun _ => rfl) hm (by decide) (by
      cases z <;> first | contradiction | means [f, extractBlock, store, bitW, isBcast, memOf, Option.any, Dec.vI, b,
        Bool.not_false, and_self, ↓reduceIte]) ?_
    intro v nx reg ld R
    cases z <;> first | contradiction | skip
    all_goals
      elements [f, wextract, wlanes, vbits, (R _ _).el, BitVec.toNat_setWidth, Nat.reducePow]
      and_intros <;> congr 1 <;> omega

theorem sim_VINSERTI128 {a b c e i} (h : tr (VINSERTI128 a b c e) = some i)
    (cl : wide_class (VINSERTI128 a b c e) = true) : Sim (VINSERTI128 a b c e) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, O, _, h1, h2, h3, rfl⟩ := all3 g
  obtain ⟨x, rfl, rfl⟩ := vr_src h1
  obtain ⟨src, n⟩ := vm_src h2
  obtain ⟨k, rfl, rfl⟩ := byte_src h3
  have := k.isLt
  have q : same 128 [O] = true := src.same n
  have b : isBcast [.v d.toNat 256, .v x.toNat 256, O, .imm (k.setWidth 64)] = false := by
    have := src.whole
    cases src <;> exact this
  cases z <;> first | contradiction | skip
  refine sim_vec (n := 256) (w := 64) (bw := 64) cl (fun _ => rfl) (.vec src) (by decide) (by decide) (by
    rw [meaning_v, n]
    refine (ite_eq_left (by simp [q, src.whole]; simp [same, vbits, d.isLt, x.isLt])).trans ?_
    simp only [bitW, Dec.vI, vbits, b, Bool.not_false, and_self, Bool.false_eq_true, ↓reduceIte, vec, load_skip,
      load_imm]
    rfl) (fun _ => above_wjoin V256 _) ?_
  intro v nx reg ld R H _
  replace H := H src (Nat.le_of_eq n.symm)
  obtain e | e : k.toNat % 2 = 0 ∨ k.toNat % 2 = 1 := by omega
  all_goals
    have : (k.setWidth 64).toNat % 2 = k.toNat % 2 := by rw [BitVec.toNat_setWidth]; omega
    elements [this, e, winsert, (R _ _).el, H.el]

theorem sim_VPINSRQ {a b c e i} (h : tr (VPINSRQ a b c e) = some i)
    (cl : wide_class (VPINSRQ a b c e) = true) : Sim (VPINSRQ a b c e) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, O, _, h1, h2, h3, rfl⟩ := all3 g
  obtain ⟨x, rfl, rfl⟩ := vr_src h1
  obtain ⟨src, n, ⟨p, hp⟩, q⟩ := gm_src h2
  obtain ⟨k, rfl, rfl⟩ := byte_src h3
  have := k.isLt
  cases z <;> first | contradiction | skip
  refine sim_vec (n := 128) (w := 64) (bw := 64) cl (fun _ => rfl) src (by decide) (by decide)
    (f := fun j => if j = (k.setWidth 64).toNat % 2 then p else el (.v x.toNat 128) 64 j) (by
      rw [meaning_v, n]
      obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := q <;> exact congrArg (Option.bind · _) hp) (fun _ => above_wjoin V128 _) ?_
  intro v nx reg ld R _ L
  obtain e | e : k.toNat % 2 = 0 ∨ k.toNat % 2 = 1 := by omega
  all_goals
    have : (k.setWidth 64).toNat % 2 = k.toNat % 2 := by rw [BitVec.toNat_setWidth]; omega
    elements [this, e, pinsrq, field_insert, Nat.reduceLeDiff, Nat.le_refl, Nat.zero_le, and_true, true_and,
      false_and, and_false, (R _ _).el, L 64 p (by decide) (fun _ => n) hp]

theorem sim_VPMOVDW {a b i} (h : tr (VPMOVDW a b) = some i)
    (cl : wide_class (VPMOVDW a b) = true) : Sim (VPMOVDW a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨_, e, rfl⟩ := all1 g
  obtain ⟨x, rfl, rfl⟩ := vr_src e
  cases z <;> first | contradiction | skip
  refine sim_vec (n := 256) (w := 16) (bw := 16) (f := el (.v x.toNat 512) 32) cl (fun _ => rfl)
    (.vec (.reg x V512)) (by decide) (by decide)
    (by means [narrow, Dec.vI, same, List.all, d.isLt, x.isLt, decide_true]) (fun _ => above_zx _) ?_
  intro v nx reg ld R _ _
  elements [wmovdw, wide_source, (R _ _).el]

/-- A number under zeros. -/
theorem sim_low {j m d z o O} (c : wide_class j = true) (h : gm z o = some O)
    (hm : semV m (Dec.vI m [.v d.toNat 128, O]) = movScalar (Dec.vI m [.v d.toNat 128, O]) (gbits z) false)
    (hx : ∀ v, wide_step j v = (wide_operation.vec1 d (wmap1 V128 (plow (gbits z))) o).step v) :
    Sim j (Dec.vI m [.v d.toNat 128, O]) := by
  obtain ⟨src, n, ⟨p, hp⟩, q⟩ := gm_src h
  have b : gbits z ≤ 64 := by cases z <;> decide
  refine sim_vec (n := 128) (w := 64) (bw := gbits z) c hx src (by decide) (by decide)
    (f := fun l => if l = 0 then p else zero) ?_ (fun _ => above_wjoin V128 _) fun v nx reg ld _ _ L => ?_
  · rw [meaning_v, hm, n]
    obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := q <;> simp only [movScalar, Dec.vI, ↓reduceIte, hp] <;> rfl
  · simp only [Nat.reduceDiv, each, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, ↓reduceIte,
      BitVec.setWidth_eq, Nat.one_ne_zero, L _ p b (fun _ => n) hp, wmap1, wjoin, plow, zlane_eq, zero_ext]
    exact ⟨by rw [field_zx _ (by decide), field_zx _ (by decide), ← zx_eq_field, zx_field _ (by omega)],
      (field_zx _ (by decide)).trans ((field_zx _ (by decide)).trans (field_above _ b))⟩

theorem sim_VMOVD {a b i} (h : tr (VMOVD a b) = some i)
    (cl : wide_class (VMOVD a b) = true) : Sim (VMOVD a b) i := by
  obtain ⟨d, z, _, hz, rfl, g, rfl⟩ := vto_inv h
  obtain ⟨O, e, rfl⟩ := all1 g
  cases z <;> first | contradiction | skip
  exact sim_low cl e rfl fun _ => rfl

theorem sim_VMOVQ {a b i} (h : tr (VMOVQ a b) = some i)
    (cl : wide_class (VMOVQ a b) = true) : Sim (VMOVQ a b) i := by
  simp only [tr] at h
  split at h
  · obtain ⟨d, z, _, hz, q, g, rfl⟩ := vto_inv h
    obtain ⟨O, e, rfl⟩ := all1 g
    cases z <;> first | contradiction | skip
    cases q
    exact sim_low cl e rfl fun _ => rfl
  · obtain ⟨x, z, _, _, hz, rfl, g, t, rfl⟩ := vfrom_inv h
    cases t
    cases z <;> first | contradiction | skip
    obtain ⟨src, n, -⟩ := gm_src g
    rcases src with (⟨_, y⟩ | @⟨w, a, m, hm⟩) | ⟨d, y⟩
    · cases y <;> cases n
    · have b := (ea_facts hm).1
      cases w <;> cases n
      refine sim_store cl (fun _ => rfl) hm (by decide) (by means [movScalar, store, Dec.vI, b]) ?_
      intro v nx reg ld R l hl
      obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
      exact ((R x 128).lane 64 0 (by decide)).symm
    · cases y <;> cases n
      have := d.isLt
      refine ⟨_, rfl, fun s t u R => ⟨_, _, rfl, _, wide_effect cl rfl (zf_some _), ?_, rfl, rfl⟩⟩
      refine R.scalar (fun p hp => ?_) rfl rfl (fun r => ?_) (R.zf.trans ?_) R.mem
      · cases List.mem_singleton.1 hp
        exact Nat.lt_trans this (by decide)
      · show (if r = d then ((zlane (s.vregs x) 0).setWidth 64) else s.registers r) =
          if r.toNat = d.toNat then t.reg (Loc.v x.toNat 0) else t.reg r.toNat
        simp only [BitVec.toNat_inj, R.gpr, ← R.vec x 0 (by decide), zlane_eq,
          zx_field _ (show 64 ≤ 128 by decide)]
      · exact congrArg (· != 0) (ite_eq_right fun q : 17 = d.toNat => by omega).symm

theorem setAll_const (reg : Loc → W) (l : List Nat) (c : W) (x : Nat) :
    setAll reg (l.map (·, c)) x = if x ∈ l then c else reg x := by
  induction l generalizing reg with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, setAll, ih]
    by_cases h : x ∈ l <;> simp [h]

theorem sim_VZEROUPPER {i} (h : tr VZEROUPPER = some i)
    (cl : wide_class VZEROUPPER = true) : Sim VZEROUPPER i := by
  cases h
  have e : Instr.effect (Dec.vI .vzeroupper []) =
      some { sets := ((List.range 160).filter fun x => 32 ≤ x ∧ 2 ≤ x % 8).map (·, zero) } := by decide +kernel
  refine ⟨_, e, fun s t u R => ⟨_, _, rfl, _, wide_effect cl rfl (zf_some _), ?_, rfl, rfl⟩⟩
  simp only [List.map_map, List.map_nil, List.append_nil, Function.comp_def, zero, E.c, E.eval, Src.eval]
  have all (x : Nat) : setAll t.reg (((List.range 160).filter fun x => 32 ≤ x ∧ 2 ≤ x % 8).map (·, 0)) x =
      if 32 ≤ x ∧ x < 160 ∧ 2 ≤ x % 8 then 0 else t.reg x := by
    simp only [setAll_const, List.mem_filter, List.mem_range, decide_eq_true_eq, and_left_comm]
  generalize setAll t.reg _ = g at all ⊢
  have out (x : Nat) (h : x < 32) := (all x).trans (ite_eq_right (by omega))
  refine ⟨fun r => (R.gpr r).trans (out _ (by have := r.isLt; omega)).symm, fun r l hl => Eq.trans ?_ (all _).symm,
    fun r => (R.k r).trans (out _ (by have := r.isLt; simp only [Loc.k]; omega)).symm,
    R.zf.trans (congrArg (· != 0) (out _ (by decide)).symm), R.mem⟩
  show BitVec.extractLsb' _ _ (if r.toNat < 16 then (zlane (s.vregs r) 0).setWidth 512
    else s.vregs r) = _
  rw [← R.vec r l hl, Loc.v, zlane_eq]
  split <;> split <;> first
    | omega
    | rw [field_zx _ (by omega), field_field _ (by omega), Nat.mul_zero, Nat.zero_add]
    | (rw [field_zx _ (by omega)]; exact field_above _ (by omega))
    | rfl

end FrodoAsm.Bridge.X86
