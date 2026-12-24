import Refine.MoulinUnaided.Proof.Program.KeyGram
/-! # src/keygen/program.rs: the steps on the key -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)
open _root_.MoulinUnaided.Box (nth)
variable {V : View} {R : Run} {p : program.Program} {ls : List Lab} {h c : ℕ} {y : keygen.program.KeygenProgram}

/-- The mask of the quotient, the squares of the key test, and the values of K in their order. -/
def quotient (V : View) (i : ℕ) : Lin := ∑ j ∈ range 20, (2 : Fp) ^ j • V.bit (.qm (.ofNat _ i) (.ofNat _ j))
abbrev gramTies : List Lab := ties 127 fun i => .blind (.gram (.ofNat _ i))
abbrev shiftLabs : List Lab := (List.finRange 5895).map fun i => .Δ (spotAt i)
theorem rest_eq {i : ℕ} (hi : i < 1536) : nth V.rest i = (1 : Fp) • MoulinUnaided.Layout.whole V.s (1280 + i) + ((8380417 : ℤ) : Fp) • quotient V i := by
  rw [nth, dif_pos hi, one_smul, MoulinUnaided.Layout.whole, if_neg (by omega), Nat.add_sub_cancel_left, nth, dif_pos hi, quotient, sum_range, View.rest,
    ofNat_lt hi]
  simp only [Ord.ofNat_val]
  rw [show ((8380417 : ℤ) : Fp) = ((8380417 : ℕ) : Fp) by norm_cast]
theorem vector_eq (hk : V.k = .keygen) {i : ℕ} (hi : i < 2946) : V.v.at i =
    if i < 2816 then MoulinUnaided.Layout.whole V.s i else if i < 2816 + 128 then V.gm (.ofNat _ (i - 2816)) else (0 : Fp) • 1 := by
  rw [View.v, if_pos hk, MoulinUnaided.Box.KeyVec.at, nth, dif_pos (by omega), MoulinUnaided.Box.KeyVec.of]
  simp only [Fin.val_ofNat, Nat.div_add_mod, MoulinUnaided.Layout.whole]
  split_ifs <;> first | with_reducible rfl | omega | skip
  · rw [nth, dif_pos (by omega), ofNat_lt]
  · rw [nth, dif_neg (by omega), zero_smul]
theorem own_ties {n m : ℕ} {ρ : ℕ → RowId} {a b : ℕ → ℕ} (ha : ∀ i < m, a i < n) :
    ∀ l ∈ ties m (fun i => maskAt (ρ (a i)) (b i)), ∃ r < n, ∃ i, l = .tie (maskAt (ρ r) i) := fun l hl =>
  let ⟨i, hi, e⟩ := mem_ties.1 hl; ⟨_, ha i hi, _, e.symm⟩
theorem noRows_of {ms : List Lab} (e : ∀ l ∈ ms, (∀ r i, l ≠ .tie (.mask r i)) ∧ ∀ r u j, l ≠ .tie (.key r u j)) : NoRows ms :=
  ⟨fun r i z => (e _ z).1 r i rfl, fun r u j z => (e _ z).2 r u j rfl⟩
theorem noRows_blinds {n : ℕ} {β : ℕ → Blind} : NoRows (ties n fun i => .blind (β i)) :=
  noRows_of fun l hl => by obtain ⟨i, -, rfl⟩ := mem_ties.1 hl; simp
theorem noRows_twins {n τ} : NoRows (twinTies n τ) := noRows_of fun l hl => by
  obtain ⟨i, -, rfl | rfl⟩ := Ord.mem_twins.1 hl <;> simp
theorem cell_at {α : Type} [Inhabited α] (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    v.index_mut_usize i ⦃ r => r.1 = v.val[i.val]! ∧ ∀ x, (r.2 x).val = v.val.set i.val x ⦄ :=
  alloc.vec.Vec.index_mut_slice_index v i ▸ vec_cell v hi
theorem zero_ties (n : ℕ) (r : RowId) : (ties n fun i => maskAt r ((0#usize : Usize).val + i)) = ties n (maskAt r) :=
  congrArg _ (funext fun i => congrArg _ (Nat.zero_add i))

variable [Ext] (T : Told V R) (hk : V.k = .keygen) (s : St V R p ls h c)
include s
theorem tested_spec (hu : Means V R p y.unscaled 128 fun i => V.gm (.ofNat _ i)) (ru : Rdys p y.unscaled)
    (hq : Means V R p y.squares 127 fun i => V.square (.gram (.ofNat _ i))) (rq : Rdys p y.squares) (hc : c + 2 ^ 12 < 2 ^ 31) :
    y.tested p ⦃ z => Go V R p z.2 ls [] h c (2 ^ 12) ∧ Means V R z.2 z.1 2 (fun i => V.tested (.ofNat _ i)) ∧ Rdys z.2 z.1 ⦄ := by
  unfold keygen.program.KeygenProgram.tested keygen.program.KeygenProgram.tested_loop
  have := gram_is
  step as ⟨n0, _⟩
  step as ⟨n, hn⟩
  replace hn : n.val = 127 := by omega
  let I (k : ℕ) (l : alloc.vec.Vec program.Term) : Prop := l.val.length = k ∧ ∀ j < k,
    (Word l.val[j]!.factor (1 : Fp) ∧ IsL V R p l.val[j]!.wire (V.square (.gram (.ofNat _ j)))) ∧ Rdy p l.val[j]!.wire.val
  refine spec_bind (index_loop _ I (fun z => z.1 = y ∧ I 127 z.2) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' l hi e ⟨len, hl⟩
    simp only [keygen.program.KeygenProgram.tested_loop.body, e, bind_tc_ok, program.Wire.times]
    refine spec_bind (m_at s.good.toFormed hq (hn ▸ hi)) fun w hw => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨_, rfl, by simp [el, len], fun j hj => ?_⟩
    rw [el]
    exact snoc_get (P := fun j (a : program.Term) => (Word a.factor (1 : Fp) ∧ IsL V R p a.wire (V.square (.gram (.ofNat _ j)))) ∧
      Rdy p a.wire.val) len hj (hl j) ⟨⟨fp_one, hw.1⟩, hw.2 rq⟩
  · rintro it it' l e hl
    simp only [keygen.program.KeygenProgram.tested_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, rfl, hn ▸ hl⟩
  rintro ⟨_, l⟩ ⟨rfl, len, hl⟩
  refine spec_bind (m_at s.good.toFormed hu (i := 0#usize) (by decide)) fun w hw => ?_
  refine spec_bind (m_sum s (terms := l.deref) (n := 127) (x := fun _ => 1) (X := fun j => V.square (.gram (.ofNat _ j)))
    (deref_is l ▸ len) (fun j hj => deref_is l ▸ (hl j hj).1) (by omega)) ?_
  rintro ⟨t, p1⟩ ⟨g1, ht, rt⟩
  step as ⟨sl, hsl⟩
  refine spec_mono (m_list g1.st0 (n := 2) (rdy := True) (X := fun i => V.tested (.ofNat _ i)) ⟨by simp [hsl], fun i hi => ?_⟩ (by omega))
    fun z ⟨g2, a, b⟩ => ⟨.of0 (g1.later.trans g2.later) g2.st0 (by omega), a, b trivial⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp only [hsl]
  · exact ⟨hw.1.mono g1.later, fun _ => g1.later.rdy _ hw.1.1 (hw.2 ru)⟩
  · refine ⟨⟨ht.1, ht.2.trans (congrArg _ ?_)⟩, fun _ => rt fun j hj => deref_is l ▸ (hl j hj).2⟩
    rw [View.tested, if_neg (by decide), sum_range]
    simp only [one_smul, Ord.ofNat_val]
include T hk
theorem carry_key_spec (a : AllCarried V y.sets.val ls) (hs : Means V R p y.s 2816 (MoulinUnaided.Layout.whole V.s)) (rs : Rdys p y.s)
    (hq : Means V R p y.quotient_masks 1536 (quotient V)) (rq : Rdys p y.quotient_masks)
    (m0 : Names V p y.gram_masks.val[0]! 1408 fun t => .mask (.left (gmTwin t)))
    (m1 : Names V p y.gram_masks.val[1]! 1408 fun t => .mask (.right (gmTwin t)))
    (hp : ls ++ (convTies ++ tzTies ++ twinTies 1408 gmTwin) <+: plan V) (hc : c + 2 ^ 18 < 2 ^ 31) :
    y.carry_key p ⦃ z => Go V R p z.2 ls (convTies ++ tzTies ++ twinTies 1408 gmTwin) h c (2 ^ 18) ∧
      ∃ v w, z.1 = { y with sets := v, gram_products := w } ∧
        AllCarried V v.val (ls ++ (convTies ++ tzTies ++ twinTies 1408 gmTwin)) ∧ Means V R z.2 w 1408 (gmProd V) ⦄ := by
  simp only [← List.append_assoc] at hp ⊢
  have e0 : placement.CONVERSION.val = 0 := by unfold placement.CONVERSION; rfl
  have e3 : placement.T.val = 3 := by unfold placement.T; rfl
  have s0 : (setsOf V.k)[0]? = some (7, 1283, fun r => .tie (.ofNat _ r)) := by rw [hk]; rfl
  have s3 : (setsOf V.k)[3]? = some (512, 8, tzRow) := by rw [hk]; rfl
  unfold keygen.program.KeygenProgram.carry_key
  simp only [Second.len_l, Second.len_k, bind_tc_ok]
  refine spec_bind (vec_cell _ (e0 ▸ (a.get s0).1)) ?_
  rintro ⟨S, back⟩ ⟨rfl, hb⟩
  have pre := (List.prefix_append _ _).trans hp
  refine spec_bind (convert_carry T s (e0 ▸ (a.get s0).2) hs (by decide) rs (fun g i hi => ?_) ((List.prefix_append _ _).trans pre)
    (by omega)) ?_
  · rw [View.masked, if_pos hk, MoulinUnaided.Layout.whole, if_pos hi]
  rintro ⟨p1, S1⟩ ⟨g1, c1⟩
  have a1 := a.set T.valid s0 c1 (own_ties (ρ := fun r => .tie (.ofNat _ r)) fun i hi => by omega)
  refine spec_bind (m_ntt g1.st (m := 11) (hs.mono g1.later) (by omega)) ?_
  rintro ⟨sl, p2⟩ ⟨g2, hsl, rsl⟩
  have l2 := g1.later.trans g2.later
  replace hsl : Means V R p2 sl 2816 (MoulinUnaided.Layout.whole (MoulinUnaided.Layout.slots V.s)) := Means.ext hsl fun i hi => (whole_slots _ hi).symm
  replace rsl := rsl (rs.mono hs.valid g1.later)
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun n hn => ?_
  refine spec_bind (m_slice g2.st0.good.toFormed (hs.mono l2) (s := 1280#usize) (e := n) (by scalar_tac) (by scalar_tac)) fun s2 ⟨h2, r2⟩ => ?_
  rw [show n.val - (1280#usize : Usize).val = 1536 by scalar_tac] at h2
  step as ⟨q, hq'⟩
  refine spec_bind (fp_from_i64 q) fun f hf => ?_
  rw [show q.val = 8380417 by rw [hq']; unfold moulin_core.field.Q; rfl] at hf
  refine spec_bind (m_combine g2.st0 h2 (hq.mono l2) fp_one hf (by omega)) ?_
  rintro ⟨mk, p3⟩ ⟨g3, h3, r3⟩
  replace h3 : Means V R p3 mk (256 * 6) (nth V.rest) := Means.ext h3 fun i hi => (rest_eq hi).symm
  refine spec_bind (m_ntt g3.st0 h3 (by omega)) ?_
  rintro ⟨ms, p4⟩ ⟨g4, h4, r4⟩
  have l4 := g3.later.trans g4.later
  rw [← e0, ← hb] at a1
  refine spec_bind (cell_at _ (e3 ▸ (a1.get s3).1)) ?_
  rintro ⟨S, back1⟩ ⟨rfl, hb1⟩
  refine spec_bind (carry_t_spec g4.st0 T hk (e3 ▸ (a1.get s3).2) (hsl.mono l4) (rsl.mono hsl.valid l4) h4
    (r4 (r3 (r2 (rs.mono hs.valid l2)) (rq.mono hq.valid l2))) pre (by omega)) ?_
  rintro ⟨p5, S3⟩ ⟨g5, c5⟩
  have a5 := a1.set T.valid s3 c5 (own_ties fun i hi => by omega)
  have l5 := l4.trans g5.later
  refine spec_bind (gram_products_spec g5.st T (hsl.mono l5) (rsl.mono hsl.valid l5) (m0.mono (l2.trans l5)) (m1.mono (l2.trans l5))
    hp (by omega)) ?_
  rintro ⟨w, p6⟩ ⟨g6, h6⟩
  rw [← e3, ← hb1] at a5
  exact spec.ret ⟨.of ((l2.trans l5).trans g6.later) (by simpa only [List.append_assoc] using g6.st) (by omega), _, _, rfl,
    a5.frame noRows_twins, h6⟩
theorem carry_vector_spec {size} (hy : ParamsAre y.params size) (a : AllCarried V y.sets.val ls) (hs : Means V R p y.s 2816 (MoulinUnaided.Layout.whole V.s))
    (rs : Rdys p y.s) (hg : Means V R p y.gram_products 1408 (gmProd V)) (rg : Rdys p y.gram_products)
    (hm : MasksAt V p y.masks 649 30984 318) (hp : ls ++ (tagTies ++ gramTies) <+: plan V) (hc : c + 2 ^ 18 < 2 ^ 31) :
    y.carry_key_vector p ⦃ z => Go V R p z.2 ls (tagTies ++ gramTies) h c (2 ^ 18) ∧ ∃ v m k u q,
      z.1 = { y with sets := v, masks := m, key_vector := k, unscaled := u, squares := q } ∧
      AllCarried V v.val (ls ++ (tagTies ++ gramTies)) ∧ MasksAt V z.2 m 649 30984 445 ∧
      Means V R z.2 k 2946 V.v.at ∧ Rdys z.2 k ∧ Means V R z.2 u 128 (fun i => V.gm (.ofNat _ i)) ∧ Rdys z.2 u ∧
      Means V R z.2 q 127 fun i => V.square (.gram (.ofNat _ i)) ⦄ := by
  simp only [← List.append_assoc] at hp ⊢
  have e4 : placement.KEYGEN_PRODUCT.val = 4 := by unfold placement.KEYGEN_PRODUCT; rfl
  have s4 : (setsOf V.k)[4]? = some (1, 2946, fun _ => .tag) := by rw [hk]; rfl
  unfold keygen.program.KeygenProgram.carry_key_vector
  refine spec_bind (gram_weights_spec hy) ?_
  rintro ⟨w, un⟩ ⟨w0, w1, hun⟩
  refine spec_bind (gram_values_spec s hg rg w0 w1 (by omega)) ?_
  rintro ⟨gr, p1⟩ ⟨g1, hgr, rgr⟩
  refine spec_bind (factor_number R p1 0 128 hun) fun f hf => ?_
  step as ⟨sl, hsl⟩
  refine spec_bind (m_scale g1.st0 hgr hf (by simp [hsl]) (by omega)) ?_
  rintro ⟨u, p2⟩ ⟨g2, hu, ru⟩
  replace hu : Means V R p2 u 128 fun i => V.gm (.ofNat _ i) := hu.ext fun _ _ => one_smul _ _
  replace ru := ru rgr
  refine spec_bind (ones_spec (R := R) g2.st0.good.toFormed (by decide)) fun on ⟨hon, ron⟩ => ?_
  replace hon : Means V R p2 on 2 fun _ => 1 := hon.congr fun _ _ => g2.st0.unit
  refine spec_bind (factor_number R p2 0 2 fp_zero) fun f1 hf1 => ?_
  step as ⟨sl1, hsl1⟩
  refine spec_bind (m_scale g2.st0 (X := fun _ => 1) hon hf1 (by simp [hsl1]) (by omega)) ?_
  rintro ⟨ze, p3⟩ ⟨g3, hz, rz⟩
  have l23 := g2.later.trans g3.later
  have l3 := g1.later.trans l23
  step as ⟨sl2, hsl2⟩
  refine spec_bind (m_concat g3.st0 (hs.mono l3) (hgr.mono l23) hz (.inl (by simp [hsl2])) (by omega)) ?_
  rintro ⟨k, p4⟩ ⟨g4, hk4, rk⟩
  replace hk4 : Means V R p4 k 2946 V.v.at := Means.ext hk4 fun i hi => (vector_eq hk hi).symm
  replace rk := rk (rs.mono hs.valid l3) (rgr.mono hgr.valid l23) (rz ron)
  refine spec_bind (cell_at _ (e4 ▸ (a.get s4).1)) ?_
  rintro ⟨S, back⟩ ⟨rfl, hb⟩
  refine spec_bind (carry_in_row_spec T g4.st0 (ρ := fun _ => .tag) (e4 ▸ (a.get s4).2) one_pos (first := 0#usize) (by decide) hk4 rk
    (fun i _ => congrArg V.v.at (Nat.zero_add i)) (by rw [zero_ties]; exact (List.prefix_append _ _).trans hp) (by omega)) ?_
  rintro ⟨S1, p5⟩ h5
  simp only [zero_ties] at h5
  obtain ⟨g5, c5⟩ := h5
  have a5 := a.set T.valid s4 c5 (own_ties (ρ := fun _ => .tag) (a := fun _ => 0) (b := id) fun _ _ => one_pos)
  have l5 := (l3.trans g4.later).trans g5.later
  have l25 := (g3.later.trans g4.later).trans g5.later
  have := gram_is
  step as ⟨n, hn⟩
  refine spec_bind (take_spec g5.st.good.toFormed (hm.mono l5) (by omega)) ?_
  rintro ⟨tk, m⟩ ⟨free, hm5⟩
  rw [show n.val = 127 by omega] at free hm5
  refine spec_bind (m_slice g5.st.good.toFormed (hu.mono l25) (by scalar_tac) (by omega)) fun w2 ⟨h2, r2⟩ => ?_
  rw [show placement.GRAM.val - (1#usize : Usize).val = 127 by scalar_tac] at h2
  refine spec_bind (square_ties T g5.st (β := fun i => .gram (.ofNat _ i)) h2 (r2 (ru.mono hu.valid l25)) (FreeAt.blinds free fun j hj => ⟨hk, ?_⟩) hp
    (fun i hi => ?_) (by omega)) ?_
  · simp only [Kind.blindNo, Fin.val_ofNat]; rw [Nat.mod_eq_of_lt hj]
  · refine congrArg V.gm (Fin.ext ?_)
    simp only [Fin.val_succ, Fin.val_ofNat, show (1#usize : Usize).val = 1 from rfl]; omega
  rintro ⟨q, p6⟩ ⟨g6, hq⟩
  rw [← e4, ← hb] at a5
  have l46 := g5.later.trans g6.later
  exact spec.ret ⟨.of (l5.trans g6.later) (by rw [← List.append_assoc]; exact g6.st) (by omega), _, _, _, _, _, rfl,
    a5.frame noRows_blinds, hm5.mono g6.later, hk4.mono l46, rk.mono hk4.valid l46,
    hu.mono (l25.trans g6.later), ru.mono hu.valid (l25.trans g6.later), hq⟩
theorem open_shift_spec (a : AllCarried V y.sets.val ls) (hm : MasksAt V p y.masks 649 30984 649)
    (hcaps : ∀ i : Fin 2, y.params.caps.val[i.val]!.val = V.cap i) (back : Back V R p y.test.masked.first.val 2 fun i => .o (.ofNat _ i))
    (ht : CmpsAre V R p y.test.tests keyCaps 5 True) (done : Settled V 1 (fun _ => .tag) (ls.take h))
    (hv : Means V R p y.key_vector 2946 V.v.at) (rv : Rdys p y.key_vector)
    (hd : Names V p y.dealt 5895 fun i => V.k.base (.inl (spotAt (.ofNat _ i))))
    (hp : ls ++ (shiftLabs ++ ties 2 (maskAt .bits)) <+: plan V) (hc : c + 2 ^ 18 < 2 ^ 31) :
    y.open_shift p ⦃ z => Go V R p z.2 ls (shiftLabs ++ ties 2 (maskAt .bits)) h c (2 ^ 18) ∧ ∃ v o,
      z.1 = { y with sets := v, shift := o } ∧ AllCarried V v.val (ls ++ (shiftLabs ++ ties 2 (maskAt .bits))) ∧
      o.first.val = next V ls ⦄ := by
  simp only [← List.append_assoc] at hp ⊢
  have e2 : placement.TEST_BITS.val = 2 := by unfold placement.TEST_BITS; rfl
  have e4 : placement.KEYGEN_PRODUCT.val = 4 := by unfold placement.KEYGEN_PRODUCT; rfl
  have s2 : (setsOf V.k)[2]? = some (1, 2, fun _ => .bits) := by rw [hk]; rfl
  have s4 : (setsOf V.k)[4]? = some (1, 2946, fun _ => .tag) := by rw [hk]; rfl
  have p1 := (List.prefix_append _ _).trans hp
  unfold keygen.program.KeygenProgram.open_shift gadgets.Masks.spent
  simp only [bind_assoc_eq, bind_tc_ok]
  refine spec_bind (len_spec _) fun n hn => ?_
  have spent : y.masks.used = n := UScalar.eq_of_val_eq (by rw [hn, hm.1.len, hm.2])
  simp only [spent, decide_true, massert, if_true, bind_tc_ok]
  refine spec_bind (test_bits s hcaps back ht (by omega)) ?_
  rintro ⟨ps, q1⟩ ⟨g1, hps, rps⟩
  refine spec_bind (vec_read _ (e4 ▸ (a.get s4).1)) ?_
  rintro _ rfl
  refine spec_bind (key_macs_spec T g1.st0 (e4 ▸ (a.get s4).2) ((List.prefix_append _ _).trans p1) done (by omega)) ?_
  rintro ⟨mc, q2⟩ ⟨g2, hmc⟩
  unfold keygen.program.KeygenProgram.open_shift_loop
  refine spec_bind (wire_loop (V := V) (R := R) (p := q2) (rdy := True) (n := 2946) (X := fun i => V.tags (.ofNat _ (i / 3)) (.ofNat _ i)) _
    (by unfold placement.KEY_VECTOR; rfl) rfl id (fun i it it' l hi e len => ?_) fun it it' l e => ?_) ?_
  · simp only [keygen.program.KeygenProgram.open_shift_loop.body, e, bind_tc_ok]
    have := keys_val
    step as ⟨i1, h1⟩
    rw [keys_val] at h1
    step as ⟨w, hw⟩
    step as ⟨i2, h2⟩
    rw [keys_val] at h2
    obtain ⟨x, rx⟩ := hmc (.ofNat _ i)
    have ew : mc.val[Fin.ofNat 3 i.val]! = w := by
      rw [hw, ← getElem!_pos mc.val _ (by simp; omega), h1]; rfl
    rw [ew] at x rx
    exact spec_bind (m_at g2.st0.good.toFormed x (by omega)) fun b hb =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun l' el => spec.ret ⟨l', b, rfl, el, h2 ▸ hb.1, hb.2 rx⟩
  · simp only [keygen.program.KeygenProgram.open_shift_loop.body, e, bind_tc_ok]; rfl
  rintro l ⟨_, rfl, hl⟩
  refine spec_bind (m_list g2.st0 (l := l.deref) (deref_is l ▸ hl) (by omega)) ?_
  rintro ⟨ma, q3⟩ ⟨g3, hma, rma⟩
  refine spec_bind (vec_read _ (e4 ▸ (a.get s4).1)) ?_
  rintro _ rfl
  refine spec_bind (first_key_spec T.valid (e4 ▸ (a.get s4).2.toSited) one_pos g3.st0.good g3.st0.oneAt (g3.st0.room (by omega))) ?_
  rintro ⟨chi, q4⟩ ⟨t4, hchi⟩
  have g4 := g3.st0.quiet t4.quiet
  have l14 := (g2.later.trans g3.later).trans g4.later
  have l4 := g1.later.trans l14
  obtain ⟨mchi, rchi⟩ := hchi.means T g4.st0
  step as ⟨sl, hsl⟩
  refine spec_bind (m_concat g4.st0 (hv.mono l4) mchi (hma.mono g4.later) (.inl (by simp [hsl])) (by omega)) ?_
  rintro ⟨k, q5⟩ ⟨g5, hk5, rk⟩
  refine spec_bind (masked_spec T g5.st0 hk5 (rk (rv.mono hv.valid l4) rchi ((rma trivial).mono hma.valid g4.later))
    (hd.mono (l4.trans g5.later)) (by simp) p1 (fun i b e => ?_) (by omega)) ?_
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 e
    replace hi : i < 5895 := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, ofNat_lt hi]
    refine ⟨congrArg (· - _) ?_, rfl⟩
    unfold spotAt
    dsimp only
    split_ifs <;> first | omega | skip
    · rw [MoulinUnaided.Box.KeyVec.at, nth, dif_pos (by omega)]; rfl
    · exact congrArg (alpha .tag) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
    · exact congrArg₂ V.tags (Fin.ext (by simp only [Fin.val_ofNat]; omega)) (Fin.ext (by simp only [Fin.val_ofNat]; omega))
  rintro ⟨o, q6⟩ ⟨g6, o1, -⟩
  have a6 := a.frame (ms := shiftLabs) (noRows_of fun b hb => by obtain ⟨x, rfl⟩ := Ord.mem_spots.1 hb; simp)
  have l16 := (l14.trans g5.later).trans g6.later
  refine spec_bind (cell_at _ (e2 ▸ (a6.get s2).1)) ?_
  rintro ⟨S, bk⟩ ⟨rfl, hb⟩
  refine spec_bind (carry_in_row_spec T g6.st (ρ := fun _ => .bits) (w := 2) (by rw [e2]; exact (a6.get s2).2) one_pos (first := 0#usize) (by decide) (hps.mono l16)
    (rps.mono hps.valid l16) (fun i _ => congrArg (nth V.passes) (Nat.zero_add i)) (by rw [zero_ties]; exact hp) (by omega)) ?_
  rintro ⟨S1, q7⟩ h7
  simp only [zero_ties] at h7
  obtain ⟨g7, c7⟩ := h7
  have a7 := a6.set T.valid s2 c7 (own_ties (ρ := fun _ => .bits) (a := fun _ => 0) (b := id) fun _ _ => one_pos)
  rw [show List.set y.sets.val 2 S1 = (bk S1).val from (e2 ▸ hb S1).symm] at a7
  exact spec.ret ⟨.of ((g1.later.trans l16).trans g7.later) (by simpa only [List.append_assoc] using g7.st) (by omega), _, _, rfl, a7, o1⟩
end Refine.MoulinUnaided.Prog
