import Refine.SeedEngine.Proof.Link.SumsTotals
import Refine.SeedEngine.Proof.Link.SumsComplete
import Refine.SeedEngine.Proof.Link.Start
/-! # Notes and quotients -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Link
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf)
open Common (Bytes)
variable {P : Plan} {y : Linked} {s : store.Store} {x : Mem} {st : link.State} {d : Dealer}

theorem high_spec : link.HIGH ⦃ r => r.val = 2 ^ 40 % 8380417 ⦄ := by
  unfold link.HIGH
  have hq : mldsa.ring.Q.val = 8380417 := Refine.Mldsa.Q_val
  have e : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by rw [U32.cast_U64_val_eq, hq]
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, hi, e, Nat.shiftLeft_eq, U64.size_eq]; norm_num
/-- The product by the inverse of q modulo 2^64 divides exactly. -/
theorem divide {z0 z1 e nu K w a b c r : ℕ} (hK : K < 2 ^ 43) (he : e < 8380417) (hn : nu < 8380417)
    (h : z0 + 2 ^ 40 * z1 + 8380417 = e + nu + 8380417 * K) (hw : w = z0 + z1 % 2 ^ 24 * 2 ^ 40)
    (ha : a = (w + (18446744073709551616 - e)) % 18446744073709551616) (hb : b = (a + (18446744073709551616 - nu)) % 18446744073709551616)
    (hc : c = (b + 8380417) % 18446744073709551616) (hr : r = c * 1732267787797143553 % 18446744073709551616) : r = K := by
  have : c = 8380417 * K % 18446744073709551616 := by omega
  rw [hr, this, Nat.mod_mul_mod]; omega

/-- The same for p. -/
theorem divide' {z e nu K a b c r : ℕ} (hK : K < 2 ^ 31) (he : e < 1021) (hn : nu < 1021) (h : z + 1021 = e + nu + 1021 * K)
    (ha : a = (z + (18446744073709551616 - e)) % 18446744073709551616) (hb : b = (a + (18446744073709551616 - nu)) % 18446744073709551616)
    (hc : c = (b + 1021) % 18446744073709551616) (hr : r = c * 7497942008412795221 % 18446744073709551616) : r = K := by
  have : c = 1021 * K % 18446744073709551616 := by omega
  rw [hr, this, Nat.mod_mul_mod]; omega
theorem note_of {M Z ν e : ℕ} (he : e < M) (h : (e : ZMod M) = ((Z % M : ℕ) : ZMod M) - ν) : e = (((Z : ℤ) - ν) % M).toNat := by
  have : ((e : ℤ) : ZMod M) = (((Z : ℤ) - ν : ℤ) : ZMod M) := by push_cast; rw [h, ZMod.natCast_mod]
  rw [ZMod.intCast_eq_intCast_iff'] at this
  rw [← this, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

theorem mod_facts : modValue 0 = 8380417 ∧ modValue 1 = 1021 ∧ termMax 0 = 8380416 * 8388607 ∧ termMax 1 = 1020 * 1023 ∧
    widthK 0 = 43 ∧ widthK 1 = 31 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem whole_small {w lo hi : ℕ} (ew : w = lo + hi % 2 ^ 24 * 2 ^ 40) (zl : lo + 2 ^ 40 * hi ≤ 2 ^ 20 * (1020 * 1023)) :
    w = lo + 2 ^ 40 * hi := by omega
/-- The note from the two words lo and hi of a sum. -/
theorem note_spec (i j : Usize) (z : Array (Array U64 2#usize) 20#usize) (whole lo hi : U64) (nu : U32) (m1 : i.val ≤ 1) (hj : j.val < 20)
    (e0 : lo = (z.val[j.val]!).val[0]!) (e1 : hi = (z.val[j.val]!).val[1]!) (z0 : lo.val < 2 ^ 40)
    (ew : whole.val = lo.val + hi.val % 2 ^ 24 * 2 ^ 40) (zl : lo.val + 2 ^ 40 * hi.val ≤ 2 ^ 20 * termMax i.val) (nq : nu.val < modValue i.val) :
    (if i = 0#usize then do
        let a2 ← Array.index_usize z j
        let i6 ← Array.index_usize a2 1#usize
        let i7 ← link.HIGH
        let a3 ← Array.index_usize z j
        let i9 ← Array.index_usize a3 0#usize
        let i11 ← mldsa.ring.reduce (core.num.U64.wrapping_add (core.num.U64.wrapping_mul i6 i7) i9)
        mldsa.ring.sub i11 nu
      else do
        let i6 ← fp.reduce_word whole
        fp.sub i6 nu) ⦃ r => r.val = ((((lo.val + 2 ^ 40 * hi.val : ℕ) : ℤ) - nu.val) % modValue i.val).toNat ⦄ := by
  split <;> rename_i c
  · have c : i.val = 0 := by rw [c]; rfl
    rw [c, mod_facts.1] at nq ⊢
    rw [c, mod_facts.2.2.1] at zl
    step with Residue.at_spec z j hj as ⟨a2, ha2⟩
    step with Residue.at_spec a2 1#usize (by simp) as ⟨i6, h6⟩
    step with high_spec as ⟨i7, h7⟩
    step with Residue.at_spec z j hj as ⟨a3, ha3⟩
    step with Residue.at_spec a3 0#usize (by simp) as ⟨i9, h9'⟩
    obtain rfl : i6 = hi := by rw [h6, ha2, e1]
    obtain rfl : i9 = lo := by rw [h9', ha3, e0]
    have e10 : (core.num.U64.wrapping_add (core.num.U64.wrapping_mul i6 i7) i9).val = i6.val * (2 ^ 40 % 8380417) + i9.val := by
      rw [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq, size64, h7]
      omega
    step with Refine.Mldsa.reduce_spec _ (by rw [e10]; omega) as ⟨i11, h11⟩
    have e11 : i11.val = (i9.val + 2 ^ 40 * i6.val) % 8380417 := by rw [h11, e10, Refine.Mldsa.q_val]; omega
    refine spec_mono (Refine.Mldsa.sub_spec i11 nu (by rw [e11]; exact Nat.mod_lt _ (by norm_num)) nq) fun i5 h5 => ?_
    exact note_of (M := 8380417) h5.1 (by rw [← e11]; exact h5.2)
  · have c : i.val = 1 := by have : i.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z); omega
    rw [c, mod_facts.2.1] at nq ⊢
    rw [c, mod_facts.2.2.2.1] at zl
    have e5 := whole_small ew zl
    refine spec_bind (fp.reduce_word_spec whole) fun i6 e6 => ?_
    rw [e5] at e6
    refine spec_mono (fp.sub_spec i6 nu (isS_self (e6 ▸ Nat.mod_lt _ (by norm_num))) (isS_self nq)) fun i5 h5 => ?_
    exact note_of (M := 1021) h5.1 (by rw [← e6]; exact h5.2)
/-- The quotient from these words. -/
theorem quotient_word {i K lo hi : ℕ} (whole c : U64) (e nu m : U32) (m1 : i ≤ 1) (hc : c = [link.Q_INVERSE, link.P_INVERSE][i]!)
    (hm : m.val = modValue i) (ew : whole.val = lo + hi % 2 ^ 24 * 2 ^ 40) (zl : lo + 2 ^ 40 * hi ≤ 2 ^ 20 * termMax i)
    (q1 : K < 2 ^ widthK i) (q0 : e.val < modValue i) (nq : nu.val < modValue i)
    (q2 : lo + 2 ^ 40 * hi + modValue i = e.val + nu.val + modValue i * K) :
    (core.num.U64.wrapping_mul (core.num.U64.wrapping_add (core.num.U64.wrapping_sub (core.num.U64.wrapping_sub whole
      (UScalar.cast .U64 e)) (UScalar.cast .U64 nu)) (UScalar.cast .U64 m)) c).val = K := by
  simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, core.num.U64.wrapping_sub, UScalar.wrapping_add_val_eq,
    UScalar.wrapping_mul_val_eq, UScalar.wrapping_sub_val_eq, size64, U32.cast_U64_val_eq, hm]
  rcases two_cases m1 with rfl | rfl
  · have e12 : c.val = 1732267787797143553 := by rw [hc]; simp [link.Q_INVERSE]
    rw [mod_facts.1] at *
    rw [mod_facts.2.2.2.2.1] at q1
    exact divide q1 q0 nq q2 ew rfl rfl rfl (by rw [e12])
  · have e12 : c.val = 7497942008412795221 := by rw [hc]; simp [link.P_INVERSE]
    rw [mod_facts.2.1] at *
    rw [mod_facts.2.2.2.2.2] at q1
    rw [mod_facts.2.2.2.1] at zl
    exact divide' (z := whole.val) q1 q0 nq (by omega) rfl rfl rfl (by rw [e12])

theorem quotients_spec (h : Linking P s x) (hs : Shaped P y) (hd : DealerOk P d) (u : Sums) (hu : u ∈ d.sums.val) (nine : Usize) (m : U32)
    (z : Array (Array U64 2#usize) 20#usize) (e : alloc.vec.Vec U32) (k : Array U64 20#usize) (h9 : nine.val = sumCount u.modulus.val)
    (hm : m.val = modValue u.modulus.val) (hz : Cut (sumCount u.modulus.val) z (sumZ P y x d u.modulus.val))
    (he : e.val.length = sumCount u.modulus.val) (t : (x.values u.nu.val).There) :
    link.State.sums_loop0_loop0_loop0 ⟨0#usize, nine⟩ s u.modulus u.nu m z e k ⦃ e' k' => e'.val.length = sumCount u.modulus.val ∧
      ∀ t < sumCount u.modulus.val, (e'.val[t]!).val = noteE P y x d u t ∧ (k'.val[t]!).val = quotientK P y x d u t ⦄ := by
  unfold link.State.sums_loop0_loop0_loop0
  have m1 := (sums_modulus hd hu).1
  have sz := (sizes m1).2.1
  refine index_loop _ (fun n (r : alloc.vec.Vec U32 × Array U64 20#usize) => r.1.val.length = sumCount u.modulus.val ∧
      ∀ t < n, (r.1.val[t]!).val = noteE P y x d u t ∧ (r.2.val[t]!).val = quotientK P y x d u t) _ _ _ _ (by simp) ⟨he, by simp⟩ ?_ ?_
  · rintro j it it' ⟨e, k⟩ hj en ⟨g1, g2⟩
    dsimp only at g1 g2
    rw [h9] at hj
    have lt20 : j.val < (20#usize : Usize).val := by show j.val < 20; omega
    obtain ⟨z0, z1⟩ := hz _ hj
    obtain ⟨q1, q0, q2⟩ := quotient_facts (x := x) h.link hs hd u j.val
    have zl := sumZ_le (x := x) h.link hs hd u.modulus.val j.val
    simp only [link.State.sums_loop0_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, lift]
    refine nu_word h.stands u (hd.sums _ hu) t j hj fun nu nv => ?_
    have nq : nu.val < modValue u.modulus.val := nv ▸ residue_lt ..
    step with Residue.at_spec z j lt20 as ⟨a, ha⟩
    step with Residue.at_spec a 1#usize (by simp) as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step with Residue.at_spec z j lt20 as ⟨a1, ha1⟩
    step with Residue.at_spec a1 0#usize (by simp) as ⟨i4, h4⟩
    rw [ha] at h2
    rw [ha1] at h4
    have h2' : i2 = (z.val[j.val]!).val[1]! := h2
    have h4' : i4 = (z.val[j.val]!).val[0]! := h4
    rw [← h2', ← h4'] at z1
    rw [← h4'] at z0
    have ew : (i3 ||| i4).val = i4.val + i2.val % 2 ^ 24 * 2 ^ 40 := by
      rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or]
      exact Scalar.or_high z0 (by rw [h3, Nat.shiftLeft_eq, U64.size_eq]; omega)
    rw [← z1] at zl
    refine spec_bind (note_spec u.modulus j z (i3 ||| i4) i4 i2 nu m1 lt20 h4' h2' z0 ew zl nq) fun i5 e5 => ?_
    rw [z1, nv] at e5
    replace e5 : i5.val = noteE P y x d u j.val := e5
    step as ⟨old, back, _, hb⟩
    have lj : j.val < e.val.length := by omega
    have eb : (back i5).val = e.val.set j.val i5 := by rw [hb]; simp
    step with cell_spec (back i5) j (by rw [eb, List.length_set]; exact lj) as ⟨i6', h6'⟩
    rw [eb, Groups.get_set lj, if_pos rfl] at h6'
    subst h6'
    step with Residue.at_spec (Array.make 2#usize [link.Q_INVERSE, link.P_INVERSE]) u.modulus (by show _ < 2; omega) as ⟨i12, h12⟩
    step as ⟨k', hk⟩
    have lk : j.val < k.val.length := k.property ▸ lt20
    refine ⟨_, rfl, by rw [eb, List.length_set]; exact g1, fun v hv => ?_⟩
    dsimp only
    rw [eb, hk, Array.set_val_eq, Groups.get_set lj, Groups.get_set lk]
    split_ifs with c
    · subst c
      refine ⟨e5, ?_⟩
      rw [← e5] at q0
      rw [← e5, ← nv, ← z1] at q2
      exact quotient_word _ _ _ _ _ m1 h12 hm ew zl q1 q0 nq q2
    · exact g2 v (by omega)
  · rintro it it' ⟨e, k⟩ en g
    simp only [link.State.sums_loop0_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.1, h9 ▸ g.2⟩

theorem wipe_pairs (a : Array (Array U64 2#usize) 20#usize) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 2#usize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (wipe_each _ wipe_words _) fun _ _ => (spec_ok _).2 trivial

/-- Step 3 for one vector of sums. -/
def stepK (P : Plan) (y : Linked) (d : Dealer) (x : Mem) (u : Sums) : Mem :=
  {x with values := Function.update x.values u.quotients.val (bitsOfK P y x d u)
          handed := Function.update x.handed u.gaps.val (noteOf P y x d u)}
theorem there_stepK (x : Mem) (u : Sums) (w : ℕ) (t : (x.values w).There) : ((stepK P y d x u).values w).There :=
  there_update (there_lanes (widthK u.modulus.val) (sumCount u.modulus.val) (quotientK P y x d u)) t
theorem enterK_spec (h : Linking P s x) (hk : Known P st y) (hd : DealerOk P d) (n : Usize) (h1 : n.val = d.sums.val.length)
    (t : ∀ w ∈ nuWires d ++ numberWires P d, (x.values w).There) :
    link.State.sums_loop0_loop0 ⟨0#usize, n⟩ st P s d.owner d.numbers d.sums d.depth d.list d.left d.right d.claims d.last
      ⦃ r => Stands P r (enterK P y x d) ⦄ := by
  unfold link.State.sums_loop0_loop0
  refine index_loop _ (fun n (r : store.Store) => Stands P r ((d.sums.val.take n).foldl (stepK P y d) x)) _ _ _ _ (by simp) h.stands ?_ ?_
  · intro j it it' o hj e g
    have lj : j.val < d.sums.val.length := by omega
    have mem := sumsAt_mem lj
    obtain ⟨nu, note, -, quo, -⟩ := hd.sums _ mem
    have m0 := (sums_modulus hd mem).1
    have sz := sizes m0
    simp only [link.State.sums_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with cell_spec d.sums j lj as ⟨u, hu⟩
    step with cell_spec d.sums j lj as ⟨u', hu'⟩
    obtain rfl : u = sumsAt d j.val := hu
    obtain rfl : u' = sumsAt d j.val := hu'
    rw [fold_succ lj]
    have t' : ∀ w ∈ nuWires d ++ numberWires P d, (((d.sums.val.take j.val).foldl (stepK P y d) x).values w).There :=
      fun w hw => there_fold there_stepK _ (t w hw)
    generalize (d.sums.val.take j.val).foldl (stepK P y d) x = v at *
    generalize sumsAt d j.val = u at *
    have h' : Linking P o v := ⟨h.words, h.framed, h.link, g⟩
    step with moduli_spec _ m0 as ⟨m, _, mq, m9, _, m43⟩
    step with totals_spec h' hk hd _ m0 (fun w hw => t' w (List.mem_append_right _ hw)) as ⟨z, hz⟩
    step with fromElem_spec core.clone.CloneU32 0#u32 rfl m.sums as ⟨e0, he⟩
    step with quotients_spec h' hk.2.2.1 hd u mem _ m.value z e0 _ m9 mq hz (by rw [he, List.length_replicate, m9])
      (t' _ (List.mem_append_left _ (List.mem_map_of_mem mem))) as ⟨e1, k, n1, n2⟩
    have l20 : k.val.length = 20 := k.property
    step as ⟨ks, k1, k2⟩
    have kl : ks.val.length = sumCount u.modulus.val := by rw [← m9]; exact k2
    step with lanes_spec h.words ks m.quotient (deg P) _ (quotientK P y v d u) kl (by omega) (by omega) (by omega) (fun i hi => by
      rw [← (n2 i hi).2, k1, m9]; simp_lists) as ⟨b, hb'⟩
    have lq : u.quotients.val < o.values.val.length := g.values.1 ▸ quo.1
    have lg : u.gaps.val < o.handed.val.length := g.handed.1 ▸ note.1
    step as ⟨_, back, _, hb⟩
    step as ⟨_, back1, _, hb1⟩
    step with wipe_pairs
    step with wipe_words
    refine ⟨_, rfl, ?_⟩
    have a1 := g.set_value (w := u.quotients.val) (d := b) (v := bitsOfK P y v d u) (a := back b)
      (by rw [quo.2.1, quo.2.2, bitsOfK, ← m43]; exact hb') (by rw [hb]; simp)
    have en : nats e1.val = (List.range (sumCount u.modulus.val)).map (noteE P y v d u) :=
      List.ext_getElem (by simp [n1]) fun i i1 _ => by
        have hi : i < e1.val.length := by simpa using i1
        rw [List.getElem_map, List.getElem_range, ← (n2 i (by omega)).1, getElem!_pos e1.val i hi]; simp [nats]
    exact a1.set_handed (p := u.gaps.val) (d := .Residues e1) (v := noteOf P y v d u) (a := back1 (.Residues e1))
      (by
        rw [note.2.2.1, note.2.2.2, noteOf, ← en]
        refine isVec_ofResidues e1 n1 fun a ha => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        rw [← getElem!_pos e1.val i hi, (n2 i (by omega)).1]
        exact (quotient_facts h.link hk.2.2.1 hd u i).2.1)
      (by rw [hb1]; simp)
  · intro it it' o e g
    simp only [link.State.sums_loop0_loop0.body, e, bind_tc_ok]
    rw [h1, List.take_length] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem skip_spec (zero : Usize) (h0 : zero.val = 0) :
    link.State.sums_loop0_loop0 ⟨0#usize, zero⟩ st P s d.owner d.numbers d.sums d.depth d.list d.left d.right d.claims d.last
      ⦃ r => r = s ⦄ := by
  unfold link.State.sums_loop0_loop0
  refine index_loop _ (fun _ (r : store.Store) => r = s) _ _ _ _ (by simp) rfl (fun j _ _ _ hj => by omega) ?_
  intro it it' o e g
  simp only [link.State.sums_loop0_loop0.body, e, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem there_enterK {w : ℕ} (t : (x.values w).There) : ((enterK P y x d).values w).There := there_fold there_stepK _ t

theorem sums : LinkSums := fun P s x st y me h hl t => by
  obtain ⟨hw, hf, hs, -⟩ := hl
  unfold link.State.sums
  step with complete_spec (P := P) hw hf as ⟨b, hb⟩
  split
  · rename_i c
    have hc := hb.1 c
    have hk : Known P st y := ⟨hw, hf, hs, hc⟩
    step with link_spec h.link as ⟨l, l1, _⟩
    have loop : link.State.sums_loop0 ⟨0#usize, alloc.vec.Vec.len l.dealers⟩ st P me s l.dealers
        ⦃ r => Stands P r (asDealer P me.val (enterK P y) x) ⦄ := by
      unfold link.State.sums_loop0
      refine index_loop _ (fun k (r : store.Store) => Stands P r (upTo P me.val (enterK P y) x k) ∧
        ∀ w, (x.values w).There → ((upTo P me.val (enterK P y) x k).values w).There) _ _ _ _ (by simp) ⟨h.stands, fun _ a => a⟩ ?_ ?_
      · intro p it it' o hp e ⟨g1, g2⟩
        have hp : p.val < (dealers P).length := by rw [← l1]; simpa using hp
        have hd := dealerOk h.link hp
        simp only [link.State.sums_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        step with dealer_at l1 p hp as ⟨d, ed⟩
        subst ed
        rw [upTo_succ hp]
        split
        · rename_i own
          have own := congrArg UScalar.val own
          simp only [bind_tc_ok]
          step with enterK_spec ⟨h.words, h.framed, h.link, g1⟩ hk hd _ (vec_len_val _)
            (fun w hw => g2 w (t _ (dealerAt_mem hp) own w hw)) as ⟨r, hr⟩
          rw [if_pos own]
          exact ⟨_, rfl, hr, fun w a => there_enterK (g2 w a)⟩
        · rename_i own
          simp only [bind_tc_ok]
          step with skip_spec 0#usize rfl as ⟨r, hr⟩
          rw [if_neg fun a => own (UScalar.eq_of_val_eq a), hr]
          exact ⟨_, rfl, g1, g2⟩
      · intro it it' o e g
        simp only [link.State.sums_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [vec_len_val, l1, upTo_all] at g
        exact g.1
    step with loop as ⟨r, hr⟩
    rw [linkSums, if_pos hc]
    exact ⟨hr, fun a => absurd hc a⟩
  · rename_i c
    have hc : ¬ Complete P y := fun a => c (hb.2 a)
    rw [linkSums, if_neg hc]
    exact (spec_ok _).2 ⟨rfl, rfl, fun _ => rfl⟩

end Refine.SeedEngine.Batch.Proof.Link
