import Aggregate.Built.Proof.Digest
import Aggregate.Circuit.Proof.MessageRows.Slot
import Aggregate.Flat.Statement
open Aggregate.Circuit.Ball Aggregate.Circuit.Ring Aggregate.Iop.MessageClaim

/-! # A slot of flat Moraine unpacks to a valid signature -/

noncomputable section
namespace Aggregate.Flat
open Classical Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Ring Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot
open Aggregate.Circuit.Rounds.Circ.Slot.Each Aggregate.Iop.Decode Aggregate.Built Aggregate.Built.Table

/-! ## The circuit -/

theorem each_shape : ∃ U, eachCirc = ⟨tl, U :: u1 [] :: (u2 ++ u3), (slotCirc []).genRows⟩ := by
  obtain ⟨a, b, c, rest, hr⟩ := rows_shape
  have hl : (u2 ++ u3).length = 8 := by rw [List.length_append, u2_length, u3_length]
  have e : slotCirc [] = ⟨tl, U0 [] :: u1 [] :: (u2 ++ u3), ⟨(x0 []).1, (x0 []).2.1, (x0 []).2.2.1, a, b, c⟩ :: rest⟩ := by
    rw [← hr [], ← slotCirc_tl [], show U0 [] :: u1 [] :: (u2 ++ u3) = (slotCirc []).units by
      rw [slotCirc_units, u0_eq]; simp only [List.cons_append, List.nil_append]]
  rw [eachCirc, hr [], e]
  generalize u2 ++ u3 = us at hl
  simp only [remap, List.mapIdx_cons, List.length_cons, hl, CCirc.mk.injEq, List.cons.injEq, true_and,
    Nat.reduceAdd, Nat.add_zero, Nat.zero_add, List.map_id]
  refine ⟨_, ⟨rfl, ?_, mapIdx_self _ _ fun i hi u => ?_⟩, ?_, mapIdx_self _ _ fun i _ r => ?_⟩
  · simp only [u1, Call.mk.injEq, true_and]
    funext l
    by_cases h17 : l.val < 17
    · simp [(pub1 l).1, h17, xor_mk, kc, wd, sw_hi [] (by simp) (9 + l.val) (by omega) (by omega)]
    · simp [(pub1 l).1, h17]
  · simp only [pub_units i (hl ▸ hi), if_false]
  · have h : (10, 0) ∉ Each.pub ∧ (10, 1) ∉ Each.pub ∧ (10, 2) ∈ Each.pub ∧ (10, 3) ∉ Each.pub ∧ (10, 4) ∉ Each.pub ∧
      (10, 5) ∉ Each.pub := by decide
    simp only [h, if_true, if_false, x0, pushW, GenRow.mk.injEq, and_true, true_and]
    show _ = (⟨_, ((0 : Compact.W) ^^^ Slot.sw [] 26) &&& Circ.ones⟩ : WordExpr)
    rw [sw26]; rfl
  · simp only [pub_rows, if_false]

theorem pad_at (A : ℕ → WordExpr) (B : List WordExpr) (hB : B.length = 96) (k : ℕ) :
    (padL ((List.range 8).map A ++ B) 832).getD k (kc 0) =
      if k < 8 then A k else (padL (List.replicate 8 (kc 0) ++ B) 832).getD k (kc 0) := by
  simp only [padL, List.getD_eq_getElem?_getD, List.getElem?_set, List.getElem?_append, List.length_append, List.length_map,
    List.length_range, List.length_replicate, hB, List.length_set]
  split_ifs <;> first | omega | rfl | simp [*]

/-- The units that hash the message representative and the high bits. -/
theorem hash_units {z : ℕ → Compact.W} (h : ∀ u ∈ u2.modify 0 fun u =>
    { u with input := fun l => if l.val < 8 then wd (8176 + l.val) else u.input l }, u.Ok tl z) :
    ∀ u ∈ spongeUnits tl 2 (padL ((List.range 8).map (fun l => wd (trW l)) ++ (List.range 96).map w1x) 832), u.Ok tl z := by
  have len (A : ℕ → WordExpr) : (padL ((List.range 8).map A ++ (List.range 96).map w1x) 832).length / 17 = 6 + 1 := by
    simp [padL]
  have hB : ((List.range 96).map w1x).length = 96 := by simp
  rw [u2, spongeUnits, len, List.range_succ_eq_map (n := 6), List.map_cons (a := 0), List.modify_zero_cons] at h
  rw [spongeUnits, len, List.range_succ_eq_map (n := 6), List.map_cons (a := 0)]
  intro u hu
  rcases List.mem_cons.1 hu with rfl | hu
  · intro r hr
    refine (h _ List.mem_cons_self r hr).trans (congrArg (Zerocheck.rnd · _) ?_)
    refine if_congr Iff.rfl ?_ rfl
    · funext x y s
      simp only [Call.inp, pad_at _ _ hB, Nat.lt_irrefl, if_false, Nat.mul_zero, Nat.zero_add]
      by_cases h8 : (Circ.lane x y).val < 8
      · simp [h8, show (Circ.lane x y).val < 17 by omega, eval_xor, eval_kc, trW, lb, tl, ← Nat.add_assoc]
      · simp only [h8, if_false]
  · refine h u (List.mem_cons_of_mem _ ?_)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
    refine List.mem_map.2 ⟨b, hb, ?_⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
    simp only [pad_at _ _ hB, show ∀ l : Fin 25, ¬ 17 * b.succ + l.val < 8 from fun l => by omega, if_false]

theorem parts {z : ℕ → Compact.W} (hu : ∀ u ∈ circuit.units, u.Ok circuit.tl z) : (u1 []).Ok tl z ∧ (∀ u ∈ u3, u.Ok tl z) ∧
    ∀ u ∈ spongeUnits tl 2 (padL ((List.range 8).map (fun l => wd (trW l)) ++ (List.range 96).map w1x) 832), u.Ok tl z := by
  obtain ⟨U, e⟩ := each_shape
  simp only [circuit, e, List.modify_succ_cons] at hu
  obtain ⟨a, as, e2⟩ : ∃ a as, u2 = a :: as := List.exists_cons_of_length_pos (by rw [u2_length]; omega)
  rw [e2, List.cons_append, List.modify_zero_cons] at hu
  refine ⟨hu _ (by simp), fun u h => hu u (by simp [h]), hash_units fun u h => hu u ?_⟩
  rw [e2, List.modify_zero_cons, List.mem_cons] at h
  rcases h with rfl | h <;> simp [*]
theorem rows_of {z : ℕ → Compact.W} : (∀ g ∈ circuit.genRows, g.Ok z) ↔ ∀ x ∈ ands [], x.Ok z := by
  obtain ⟨U, e⟩ := each_shape
  rw [show circuit.genRows = (slotCirc []).genRows by rw [circuit, e], slotCirc_rows, pairUp_ok]

theorem commitment {z : ℕ → Compact.W} (h : ∀ u ∈ circuit.units, u.Ok circuit.tl z) :
    Shake.shake256 (Circuit.bytesToBits (trB z ++ w1B z)) 48 = ctB z := by
  have lmu : (trB z).length = 8 * 8 := wbytes_length _ _ _
  have lw1 : (w1B z).length = 8 * 96 := by rw [w1B, lanesBytes_length]
  have hlen : (trB z ++ w1B z).length = 832 := by rw [List.length_append, lmu, lw1]
  have := sponge_shake tl 2 ((List.range 8).map (fun l => wd (trW l)) ++ (List.range 96).map w1x) (trB z ++ w1B z) z
    (by rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range, hlen])
    (fun k hk i hi _ => by
      refine congrArg (fun v => BitVec.getLsbD v i) ?_
      by_cases hk8 : k < 8
      · rw [getD_words z _ 8 _ k hk8, Shake.laneOf_append _ _ lmu k, if_pos hk8]; rfl
      · rw [getD_rest z _ 8 _ k (by omega), Shake.laneOf_append _ _ lmu k, if_neg hk8]
        have hk' : k - 8 < 96 := by
          rw [List.length_append, List.length_map, List.length_range, List.length_map, List.length_range] at hk
          omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', Option.map_some,
          Option.getD_some, eval_w1x, w1B, Shake.laneOf_lanesBytes _ hk'])
    (by rw [hlen]; exact (parts h).2.2) (show 48 ≤ 136 by norm_num)
  rw [this, show (48 : ℕ) = 8 * 6 from rfl, Shake.lanesBytes_take _ (by norm_num), ctB, wbytes]
  refine Shake.lanesBytes_congr fun l _ => ?_
  rw [Shake.nBlocks, hlen]
  rfl

theorem stream_eq {z : ℕ → Compact.W} {m : List Circuit.Octet} (hu1 : (u1 m).Ok tl z) (hu3 : ∀ u ∈ u3, u.Ok tl z) (hm : m.length ≤ 71)
    (h0 : ∀ x ∈ row0 m, x.Ok z)
    (hsel : ∀ l < 25, z (tselW l) = z (st l tXof) ^^^ (z selW &&& (z (st l tXof) ^^^ z (st l tMu)))) :
    sibCap Shake.shake256 264 (ctB z) = sampleInBall (lanesBytes (xofLanes8 sL z) 33) := by
  have hs := row0_sel m z h0
  rw [sw26, if_neg (by omega)] at hs
  have hA := slot_absorb z hu3
  have h47 := unit_out (u1 m) tl z (u1_rc m) hu1
  rw [u1_t0] at h47
  have hinp : (u1 m).inp z = state tl z tXof := by
    rw [u1_inp]
    funext x y s
    have hl25 : (Circ.lane x y).val < 25 := (Circ.lane x y).isLt
    rw [hsel _ hl25, hs, pick0, state_apply]
    split_ifs with h17
    · rw [sw_hi m hm _ (by omega) (by omega)]; simp
    · simp
  rw [hinp] at h47
  rw [sibCap, shake256_264, ← hA, ← h47]
  refine congrArg sampleInBall (Eq.symm ?_)
  rw [show (33 : ℕ) = 17 + 16 from rfl, lanesBytes_add]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine Eq.symm (Shake.lanesBytes_congr fun l hl => ?_)
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z l (by omega), if_pos hl]
    rfl
  · refine Eq.symm (Shake.lanesBytes_congr fun l hl => ?_)
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z (17 + l) (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    rfl

theorem challenge {z : ℕ → Compact.W} (h : circuit.check z) :
    ∃ c, sibCap Shake.shake256 264 (ctB z) = some c ∧ outPairs sL.proj z = pairsOf c := by
  obtain ⟨h0, hcol, hspc, hsign, -⟩ := ands_split [] z (rows_of.1 h.2)
  obtain ⟨c, hc, hp⟩ := sib_sound8 sL sL_nodup z (fun x hx => h0 x (List.mem_append_right _ hx)) hcol hspc hsign
  exact ⟨c, (stream_eq (parts h.1).1 (parts h.1).2.1 (by simp) (fun x hx => h0 x (by simp [hx]))
    (sel_rows z fun x hx => h0 x (by simp [hx])).1).trans hc, hp⟩

/-! ## The ring rows -/

theorem transform_eq (f : ℕ → ℤ) (i : Fin 256) : transform f i = ntt (red fun u => f u) i := by
  have b : ∀ i < 256, ∑ b ∈ range 8, (if i.testBit b then 2 ^ (7 - b) else 0) = bitRev8 i := by decide +kernel
  rw [ntt_eq_eval, transform_form, sum_range, zeta_form, b i i.2]
  rfl

theorem agrees_of {A : Fin 6 → Fin 5 → Ring.V} {t1 : Fin 6 → Circuit.Poly} {z : ℕ → Compact.W}
    (h : ∀ (k : Fin 6) (i : Fin 256), 32 * (∑ m : Fin 5, A k m i * transform (fun u => Z (blk z) m u - 524091) i -
      ntt (red fun n => t1 k n * 2 ^ d) i * transform (fun u => plane (blk z) 250 u - plane (blk z) 251 u) i) =
      transform (fun u => yv (blk z) k u + 1) i) :
    Agrees z (line9 A (fun m n => Z (blk z) m n - 524091) (fun n => bit (posBit z n) - bit (negBit z n)) t1) := by
  intro k n
  have h1 := bits_range (blk z) (100 + 24 * k) 16 n
  have h2 := plane_range (blk z) (123 + 24 * k) n
  have h3 := plane_range (blk z) (244 + k) n
  refine ⟨Iop.Decode.bits (blk z) (100 + 24 * k) 16 n + 2 ^ 16 * plane (blk z) (123 + 24 * k) n + 130816 * plane (blk z) (244 + k) n,
    by omega, by unfold γ2; omega, ?_⟩
  set S : Ring.V := fun s => (∑ m, A k m s * ntt (red fun n => Z (blk z) m n - 524091) s) -
    ntt (red fun n => bit (posBit z n) - bit (negBit z n)) s * ntt (red fun n => t1 k n * 2 ^ d) s with hS
  have e : ntt (fun u => 32 * intt S u) = ntt (red fun u => yv (blk z) k u + 1) := by
    funext i
    have : ntt (fun u => 32 * intt S u) i = 32 * ntt (intt S) i := by
      simp only [ntt_eq_eval, evalNtt, mul_sum, mul_assoc]
    rw [this, ntt_intt, ← transform_eq (fun u => yv (blk z) k u + 1), ← h k i, hS]
    simp only [transform_eq, plane_pos, plane_neg, mul_comm]
  have e' := congrFun (ntt_injective e) n
  rw [kP_eq z n.2, ← plane_x z n.2]
  refine (ZMod.intCast_eq_intCast_iff _ _ 8380417).1 ?_
  rw [line9, rep, ← hS, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  refine Eq.trans e' ?_
  simp only [red, yv]

/-! ## The claim -/

theorem chunks_eq : ∀ m : List Circuit.Octet, Iop.MessageClaim.chunks8 m = Slot.chunks8 m
  | [] => by rw [Iop.MessageClaim.chunks8, Slot.chunks8]
  | b :: rest => by rw [Iop.MessageClaim.chunks8, Slot.chunks8, chunks_eq]; rfl
termination_by m => m.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

theorem held' {z : ℕ → Compact.W} {μ : List Circuit.Octet} (hl : μ.length = 64) (h : ∀ i < 8, z (8176 + i) = Shake.laneOf μ i) :
    trB z = μ := by
  have e (i : ℕ) (hi : i < 8) : z (trW i) = Shake.laneOf μ i := by
    rw [show trW i = 8176 + i by simp only [trW, lb, tl]; omega, h i hi]
  rw [trB, wbytes, Shake.lanesBytes_congr e]
  refine ext_getD _ _ (by rw [lanesBytes_length, hl]) fun p hp => ?_
  rw [lanesBytes_length] at hp
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 8
  · rw [lanesBytes_getD _ _ _ hp, Shake.wordBytes_testBit _ _ _ (by omega) hi, Shake.laneOf_getLsbD _ _ _ (by omega),
      show 8 * (p / 8) + (8 * (p % 8) + i) / 8 = p by omega, show (8 * (p % 8) + i) % 8 = i by omega]
  · have big (b : Circuit.Octet) : b.val.testBit i = false := Nat.testBit_lt_two_pow
      (b.2.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hi)))
    rw [big, big]

theorem held {z : ℕ → Compact.W} {μ : List Circuit.Octet} (hl : μ.length = 64)
    (h : ∀ i : Fin 8, (z (8176 + i)).toNat = (Reader.wordsOf μ).getD i 0) : trB z = μ := held' hl fun i hi => by
  have hc : i < (Slot.chunks8 μ).length := by rw [chunks8_length]; omega
  rw [← chunks8_getD μ i hc]
  refine BitVec.eq_of_toNat_eq ((h ⟨i, hi⟩).trans ?_)
  rw [Reader.wordsOf, chunks_eq, List.getD_eq_getElem _ _ (by simpa using hc), List.getD_eq_getElem _ _ hc, List.getElem_map]
  rfl

theorem Proof.meaning : Meaning := by
  intro y s key mu j M z hj hk hA hmu hchk hM hR
  have hA' := (Option.some_get hA.choose_spec).symm
  generalize hE : (Fips204.expandA Fips204.ml65 Fips204.real hA.choose _).get hA.choose_spec = A at hA'
  obtain ⟨h0, -, -, -, hb3⟩ := ands_split [] z (rows_of.1 hchk.2)
  obtain ⟨hdec, hcnt⟩ := b3_split z hb3
  have hglue := glueAnds_ok z fun x hx => h0 x (by simp [hx])
  obtain ⟨c, hsib, hc2⟩ := challenge hchk
  have hmask := decodeOk z c hdec hc2
  have hag := agrees_of (A := fun k m i => A[k][m][i]) (t1 := (pkDecode (key j)).2) (z := z) fun k i => by
    have := hR k i
    simp only [Flat.pub, if_pos hj, expand, dif_pos hA, hE] at this
    rw [← this, transform_eq fun u => if h : u < 256 then _ else 0]
    congr 5
    funext n
    simp only [dif_pos n.2]
    rw [mul_comm, ← Std.pkDecode_snd]
    rfl
  have hc' : (fun n : Fin 256 => bit (posBit z n) - bit (negBit z n)) = c := by
    funext n
    have := sibFips_ternary Shake.shake256 (ctB z) n
    rw [sibFips_of_cap Shake.isXof hsib] at this
    rw [(hmask n).1, (hmask n).2]
    rcases this with h | h | h <;> rw [h] <;> decide
  have ten (u : Fin 256) : Digest.digit (digits (digit (blk z))) 10 u = hc (blk z) u := digit_digits _ (by omega) u
  rw [signatureOf, reach, dif_pos hA]
  refine Std.accepts hA' hk (digits (digit (blk z))) (fun m n => Z (blk z) m n - 524091) (hB z) c (ctB z) 264
    (fun m u => ?_) (fun k u => by rw [ten, (hc_bits z u).1]) (fun u => ?_) (fun m u => ?_)
    (by rw [← hintCount_eq]; exact countOk z hcnt) hsib ?_
  · have := m.2
    rw [digit_digits _ (by omega), digit_digits _ (by omega), ← lo_add_hi]
    unfold digit
    rw [if_pos this, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · have h := hc_range (blk z) u
    rw [ten, ← hc']
    dsimp only
    rw [← (hc_bits z u).2.1, ← (hc_bits z u).2.2, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    generalize hc (blk z) u = y at *
    unfold bit
    simp only [decide_eq_true_eq]
    split_ifs <;> omega
  · have := Z_range (blk z) m u
    rw [abs_le]; constructor <;> omega
  · rw [← hc', ← w1B_eq z hglue _ hag, ← commitment hchk.1, held (z := z) (μ := Shake.shake256 (Circuit.bytesToBits
      (Shake.shake256 (Circuit.bytesToBits (key j)) 64 ++ M)) 64) (Shake.isXof.len _ _) fun i => by
        rw [hM i, Flat.pub]
        simp only [if_pos hj, hmu i, Hash.shake_eq]]

end Aggregate.Flat
