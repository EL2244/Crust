import Refine.MoulinBlock.Proof.Engine.Pairs
import Refine.MoulinUnaided.Proof.CoreBytes
/-! # src/engine/multiply.rs, in the long build -/
noncomputable section
namespace Refine.MoulinBlock.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.long.multiply
theorem over_p : big OVER_P = invQ Moulin.P := by
  have e : big OVER_P = 23056790668053943729933695166203446034579430409139 := by
    unfold OVER_P; rw [big_three]; simp
  have h : (((Moulin.P : ℤ) : ZMod Q)) * ((23056790668053943729933695166203446034579430409139 : ℕ) : ZMod Q) = 1 := by
    rw [← Int.cast_natCast (R := ZMod Q) 23056790668053943729933695166203446034579430409139, ← Int.cast_mul, ← Int.cast_one]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).2 (by decide)
  rw [e, invQ, ZMod.inv_eq_of_mul_eq_one _ _ _ h, ZMod.val_cast_of_lt (by decide)]; rfl
theorem bmod_min (x : ℤ) : Int.bmod x Moulin.P = (x : Fp).valMinAbs := by
  have h1 := Int.le_bmod (x := x) (m := Moulin.P) (by norm_num)
  have h2 := Int.bmod_lt (x := x) (m := Moulin.P) (by norm_num)
  refine ((ZMod.valMinAbs_spec _ _).2 ⟨((ZMod.intCast_eq_intCast_iff _ _ _).2 Int.bmod_emod).symm, ?_, ?_⟩).symm <;>
    simp only [Moulin.P] at * <;> omega
theorem least_iff {D : Scene G} {j : Party G} {i : ℕ} (h : (signers D)[i]? = some j) : (∀ a ∈ D.t.old, j ≤ a) ↔ i = 0 := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 h
  have up := List.pairwise_iff_getElem.1 (Finset.pairwise_sort D.t.old (· ≤ ·))
  have z : 0 < (signers D).length := by omega
  constructor
  · intro l
    by_contra ne
    have := le_antisymm (up 0 i z lt (by omega)) (e ▸ l _ ((Finset.mem_sort _).1 (List.getElem_mem z)))
    exact ne ((List.Nodup.getElem_inj_iff (Finset.sort_nodup D.t.old (· ≤ ·))).1 this).symm
  · rintro rfl a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).2 ha)
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact e.ge
    · exact e ▸ up 0 k z hk k0
theorem clear_span (hw : alloc.vec.Vec U64) (hl : hw.val.length = 16384) (a z b : Usize) (h : b.val ≤ a.val ∧ z.val ≤ b.val + 16384) :
    hiding_loop0_loop0 ⟨a, z⟩ hw b ⦃ (r : alloc.vec.Vec U64) => r.val.length = 16384 ∧ ∀ c < 16384,
      r.val[c]! = if a.val ≤ b.val + c ∧ b.val + c < z.val then moulin_core.field.Fp.ZERO else hw.val[c]! ⦄ := by
  unfold hiding_loop0_loop0
  refine span_loop stepsSize _ (fun i (r : alloc.vec.Vec U64) => r.val.length = 16384 ∧ ∀ c < 16384,
      r.val[c]! = if a.val ≤ b.val + c ∧ b.val + c < i then moulin_core.field.Fp.ZERO else hw.val[c]!) _ a z hw
    ⟨hl, fun c _ => (if_neg (by omega)).symm⟩ (fun i it it' s h1 h2 hn ⟨l, hs⟩ => ?_) fun it it' s hn ⟨l, hs⟩ => ?_
  · unfold hiding_loop0_loop0.body
    simp only [hn, bind_tc_ok, aux_deref_mut_eq]
    step as ⟨j, hj⟩
    step as ⟨_, back, _, t2⟩
    have st := Patch.set (l := s.val) (a := j.val) (P := fun _ v => v = moulin_core.field.Fp.ZERO) (by omega) rfl
    refine .inl ⟨_, rfl, by simp [t2, l], fun c hc => ?_⟩
    rw [t2, alloc.vec.Vec.set_val_eq]
    by_cases e : c = j.val
    · rw [st.2.1 c (by omega) (by omega), if_pos (by omega)]
    · rw [st.2.2 c (by omega), hs c hc]; exact if_congr (by omega) rfl rfl
  · unfold hiding_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun c hc => (hs c hc).trans (if_congr (by omega) rfl rfl)⟩
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} {c : crs.Crs} {ph : Fin 656 → O}
theorem hiding_spec (hH : Serves H) (hP : InPlace P D) (d : engine.sample.Draws) (i : Usize) {p : Fin 728} (hp : p ∈ D.pairs)
    (hi : i.val = p) : engine.long.multiply.hiding P.s d i ⦃ r => Below Moulin.P (alloc.vec.Vec.val r) fun c : Cell =>
      if D.L.Shown D.t p c then 0 else (kept 44 Moulin.P (stream H (bytes d.val) "hm" (4 * p)) c : Fp) ⦄ := by
  have nv := n_val; have := p.2; have caps := hP.laid.caps.1
  unfold engine.long.multiply.hiding
  refine spec_bind (uniform_spec hH (s := "hm") (by rw [toStr_bytes _ (by decide)]; decide) i _ (by omega) (by omega)) fun u hu => ?_
  refine spec_bind hP.laid.products fun r hr => ?_
  have f : ring.N.val * i.val = 16384 * p.val := by rw [nv, hi]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have eb : b.val = 16384 * (D.L.cts + p) := by omega
  refine spec_bind (hP.laid.shown p hp i hi) fun o ⟨o1, o2⟩ => ?_
  rw [← eb] at o1 o2
  rw [nv, hi] at hu
  unfold hiding_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = 16384 ∧ ∀ c < 16384, r.val[c]! =
      if ∃ x ∈ o.val.take k, x.start.val ≤ b.val + c ∧ b.val + c < x.end.val then moulin_core.field.Fp.ZERO else u.val[c]!)
    _ _ _ _ (by simp) ⟨hu.1, by simp⟩ (fun k it it' s hk hn ⟨l, hs⟩ => ?_) fun it it' s hn ⟨l, hs⟩ => ?_
  · unfold hiding_loop0.body
    simp only [hn, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain rfl : y = x := hy.trans hx.symm
    refine spec_bind (clear_span s l _ _ b (o1 y (hx ▸ List.getElem_mem _))) fun t ht => (spec_ok _).2 ⟨t, rfl, ht.1, fun c hc => ?_⟩
    rw [ht.2 c hc, hs c hc, List.take_succ_eq_append_getElem (by scalar_tac), ← hx]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
    by_cases e : y.start.val ≤ b.val + c ∧ b.val + c < y.end.val <;> simp only [e, or_true, or_false, if_true, if_false, and_self]
  · unfold hiding_loop0.body
    simp only [hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Upto.below ⟨l, fun c _ => ?_⟩⟩
    rw [hs c c.2, List.take_of_length_le (by simp), if_congr (o2 c) rfl rfl]
    beta_reduce
    split
    · exact fp_zero
    · exact hu.2 c c.2
theorem mask_spec (hH : Serves H) (d : engine.sample.Draws) (p : Usize) (hp : p.val < 728) {r x ow hm} (hr : Residues r .Q1 16384 (co x))
    {own : Slice I128} (ho : Ints own.val 16384 (co ow)) (so : size ow ≤ 2 ^ 118) {l : Slice I64} (hl : Ints l.val 16384 (co hm))
    (sl : ∀ i < 16384, |co hm i| < Moulin.P) : mask r own l d p ⦃ r => Residues r .Q1 16384
      (co (x - ow + Moulin.Engine.near (elem 1 (chain H (bytes d.val) 45 10561089071334944582554298238593092402 "pm" p) 0) (ow + hm))) ⦄ := by
  have nv := n_val
  unfold mask
  refine spec_bind chains.2.1 fun ch hch => ?_
  refine spec_bind (residues_of_spec hH (s := "pm") (by rw [toStr_bytes _ (by decide)]; decide) p _ (by omega) (by omega) hch le_rfl)
    fun ⟨pm, pq⟩ ⟨h1, h2⟩ => ?_
  dsimp only at h1 h2
  rw [nv] at h1 h2
  generalize chain H (bytes d.val) 45 10561089071334944582554298238593092402 "pm" p = z at *
  step as ⟨v, _, hv⟩
  simp only [secret_new, secret_deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun t : alloc.vec.Vec I128 => Ints t.val 16384 fun i =>
    ((co ow i + co hm i - z i : ℤ) : Fp).valMinAbs - co ow i) ?_ fun t ht => ?_
  · unfold mask_loop
    refine cells (fun o : alloc.vec.Vec I128 => o.val) (fun _ => True)
      (fun i v => v.val = ((co ow i + co hm i - z i : ℤ) : Fp).valMinAbs - co ow i) _ _ _ v trivial
      (fun i it it' o hi hn _ hl' _ => ?_) (by scalar_tac) fun it it' o hn _ h => ?_
    · unfold mask_loop.body
      simp only [hn, bind_tc_ok, aux_deref_mut_eq, secret_deref]
      have := ho.1; have := hl.1; have := h2.1
      have m0 : (0 : ℤ) < Moulin.P := by norm_num
      step as ⟨a, ha⟩
      have ea := get_of ha ▸ ho.2 i (by omega)
      have sa := ea ▸ abs_co so i
      refine spec_bind field_spec fun F hF => spec_bind (of_wide_spec hF a (sa.trans_lt (by norm_num))) fun a' ha' => ?_
      step as ⟨b, hb⟩
      have eb := get_of hb ▸ hl.2 i (by omega)
      have sb := abs_lt.1 (eb ▸ sl i (by omega))
      refine spec_bind field_spec fun F hF => spec_bind (raise_spec hF b ⟨sb.1.le, sb.2⟩) fun b' hb' => ?_
      have lt {w : U64} {y : ℤ} (h : (w.val : ℤ) = y % Moulin.P) : w.val < Moulin.P := by
        have := Int.emod_lt_of_pos y m0; rw [← h] at this; exact_mod_cast this
      refine spec_bind field_spec fun F hF => spec_bind (prime_add hF a' b' (lt ha') (lt hb')) fun s hs => ?_
      step as ⟨q, hq⟩
      have eq := get_of hq ▸ h2.2 i (by omega)
      refine spec_bind field_spec fun F hF => spec_bind (prime_sub hF s q (lt hs) (lt eq)) fun u hu => ?_
      refine spec_bind field_spec fun F hF => spec_bind (prime_centre hF u (lt hu)) fun w hw => ?_
      step as ⟨w', hw'⟩
      step as ⟨a2, ha2⟩
      obtain rfl : a2 = a := ha2.trans ha.symm
      step as ⟨y, hy⟩
      have : i.val < o.val.length := by rw [hl', show v.val.length = _ from hv]; exact hi
      step as ⟨_, back, _, t2⟩
      refine ⟨back y, y, rfl, by rw [t2, alloc.vec.Vec.set_val_eq], ?_⟩
      have ew : w'.val = w.val := by clear * - hw'; scalar_tac
      have e : w.val = ((co ow i + co hm i - z i : ℤ) : Fp).valMinAbs := by
        rw [hw]; refine (bmod_min _).trans (congrArg _ ?_)
        rw [hu, hs, ha', hb', eq, ea, eb]
        exact (ZMod.intCast_eq_intCast_iff _ _ _).2 ((Int.mod_modEq _ _).trans
          (((Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).add (Int.mod_modEq _ _))).sub (Int.mod_modEq _ _)))
      have : -2 ^ 63 ≤ w.val ∧ w.val < 2 ^ 63 := by clear * -; scalar_tac
      rw [hy, core.num.I128.wrapping_sub_val_eq, ew, ← e, ← ea]
      rw [abs_le] at sa
      push_cast at sa
      clear * - this sa
      exact Int.bmod_eq_of_le (by omega) (by omega)
    · unfold mask_loop.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.1.trans (by scalar_tac), fun i hi => h.2.1 i (by omega) (by omega)⟩
  refine spec_bind (residues_add hr h1 ⟨le_rfl, le_rfl⟩) fun r1 hr1 => ?_
  refine spec_bind (residues_of_wide .Q1 _ (deref_val t ▸ ht) (by norm_num) fun i hi => ?_) fun r2 hr2 => ?_
  · have h1 := abs_le.1 (abs_co so i)
    have h2 := ZMod.natAbs_valMinAbs_le ((co ow i + co hm i - z i : ℤ) : Fp)
    rw [abs_lt]; simp only [Moulin.P] at h2; constructor <;> push_cast at h1 <;> omega
  refine spec_mono (residues_add hr1 hr2 ⟨le_rfl, le_rfl⟩) fun _ h => h.congr fun i hi => ?_
  have : co (elem 1 z 0) i = z i := by rw [elem, co_poly_one _ hi]; simp
  simp only [Pi.add_apply, Moulin.Engine.near, cen, co_add, co_sub, co_onCo, if_pos hi, this]
  refine Eq.subst (motive := fun t => _ ≡ t [ZMOD _]) ?_ (Int.ModEq.refl _)
  ring
theorem share_loop {hw : alloc.vec.Vec U64} {v : Cell → Fp} (h : Below Moulin.P hw.val v) {m : U64} {x : Fp} (hm : Word m x)
    (s : alloc.vec.Vec U64) (room : s.val.length + 16384 ≤ 2 ^ 31) :
    send_loop0_loop0 ⟨0#usize, ring.N⟩ s m hw ⦃ (r : alloc.vec.Vec U64) => ∃ l, r.val = s.val ++ l ∧ Below Moulin.P l fun c => v c * x ⦄ := by
  have nv := n_val; have := usize_big
  unfold send_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => ∃ l, r.val = s.val ++ l ∧ Upto Word k l fun c => v c * x) _ _ _ _ (by simp)
    ⟨[], by simp, .nil⟩ (fun i it it' r hi hn ⟨l, e, hl⟩ => ?_) fun it it' r hn ⟨l, e, hl⟩ => ?_
  · unfold send_loop0_loop0.body
    simp only [hn, bind_tc_ok, secret_deref]
    refine spec_bind (h.upto.vec_index (nv ▸ hi)) fun a ha => spec_bind (fp_mul ha hm) fun b hb => ?_
    refine spec_bind (secret_push _ r b (by rw [e, List.length_append, hl.1]; omega)) fun r' hr => ?_
    exact (spec_ok _).2 ⟨r', rfl, l ++ [b], by rw [hr, e, List.append_assoc], hl.push _ hb⟩
  · unfold send_loop0_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, e, (nv ▸ hl).below⟩
theorem top_loop {r x} (h : Residues r .Q1 16384 x) (F : moulin_core.pack.Vector) (hb : 44 ≤ F.bits.val ∧ F.bits.val ≤ 51)
    (s : alloc.vec.Vec U64) (hs : s.val.length = 16384) : send_loop0_loop1 ⟨0#usize, ring.N⟩ F s r ⦃ t => t.1 = F ∧
      Ring.Words t.2.val 16384 fun i => rnd (2 ^ F.bits.val * (x i % Q)) Q % 2 ^ F.bits.val ⦄ := by
  have nv := n_val
  unfold send_loop0_loop1
  refine cells (fun o : alloc.vec.Vec U64 => o.val) (fun _ => True)
    (fun i v => (v.val : ℤ) = rnd (2 ^ F.bits.val * (x i % Q)) Q % 2 ^ F.bits.val) _ _ _ s trivial
    (fun i it it' o hi hn _ hl _ => ?_) (by omega) fun it it' o hn _ h => ?_
  · unfold send_loop0_loop1.body
    simp only [hn, bind_tc_ok]
    refine spec_bind (lift_spec h i (by omega)) fun a ha => ?_
    rw [value_eq.1] at ha
    refine spec_bind (top_bits_spec a (ha ▸ ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩) _ (by omega)) fun b hb' => ?_
    rw [ha] at hb'
    have : i.val < o.val.length := by omega
    clear ha
    replace hb' := fun (_ : Unit) => hb'
    step as ⟨_, back, _, t2⟩
    exact ⟨back b, b, rfl, by rw [t2, alloc.vec.Vec.set_val_eq], hb' ()⟩
  · unfold send_loop0_loop1.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h.1.trans hs, fun i hi => h.2.1 i (by omega) (by omega)⟩
/-- The field of products and the shares, as in Held.multiply. -/
theorem send_spec (hH : Serves H) (hP : InPlace P D) (hc : CrsIs P D c) (d : engine.sample.Draws) {ct : Slice _} (hct : CtsAre ct.val D)
    {l : Slice I64} (hp : PhasesAre l.val D ph) {p sk lk}
    (h : PairsAre p D ph (P.s.place.val = 0) sk ((if P.s.place.val = 0 then D.Ω 0 else 0) - lk) 0) :
    send P.s c d ct l p ⦃ r => let dk := bytes d.val
      let u (p : Fin 728) (c : Cell) : Fp := 16384 * kept 44 Moulin.P (stream H dk "hm" (4 * p)) c
      let hm (p : Fin 728) := uncell fun c => if D.L.Shown D.t p c then 0 else u p c
      let pm (p : Fin 728) := elem 1 (chain H dk 45 10561089071334944582554298238593092402 "pm" p) 0
      let y (p : Fin 728) := D.J sk (fun _ => lk) p - D.dot p ph ph + Moulin.Engine.near (pm p) (D.dot p ph ph + hm p)
      bytes r.1.val = ((List.range D.L.pairs.length).flatMap fun p => packed (bt D.T) 16384 (co (nth (D.third P.j y) p))) ∧
        Holding r.2.val (slotted D.L.pairs.length fun p c => -cell (hm p) c) ⦄ := by
  have nv := n_val; have caps := hP.laid.caps; have big' := usize_big
  have T : P.s.parties.val.length = D.T := by
    have := congrArg List.length hP.parties.1; simpa [nats, signers, Scene.T] using this
  have T0 : 0 < D.T := by
    have := (List.getElem?_eq_some_iff.1 hP.place).1
    simp only [signers, Finset.length_sort] at this; exact Nat.zero_lt_of_lt this
  have T1 := hP.parties.2
  unfold send
  refine spec_bind hP.laid.sizes.2 fun n hn' => spec_bind (form_multiply _ (by simp only [alloc.vec.Vec.len_val]; exact ⟨T0.trans_eq T.symm, T.trans_le T1⟩)) fun F hF => ?_
  rw [show (alloc.vec.Vec.len P.s.parties).val = D.T by simpa using T] at hF
  have bT : 44 ≤ bt D.T ∧ bt D.T ≤ 51 := by
    have := Nat.size_le.2 (show 15 * D.T < 2 ^ 11 by omega); have := Nat.lt_size.2 (show 2 ^ 3 ≤ 15 * D.T by omega)
    unfold bt; omega
  have c1 : F.count.val = 16384 := congrArg (·.count) hF
  have c2 : F.bits.val = bt D.T := congrArg (·.bits) hF
  have fl : (formOf F).len ≤ 104448 := by rw [hF, Wire.Form.len]; dsimp only; omega
  refine spec_bind (Wire.vector_len (by rw [c1, c2]; omega)) fun i1 a1 => ?_
  have : i1.val * n.val ≤ 104448 * 728 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, _⟩
  have : ring.N.val * n.val ≤ 16384 * 728 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i3, _⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i4, a4⟩
  have e4 : i4.val = 16384 := by rw [a4, usize_cast_u64, nv]
  refine spec_bind Ring.p_spec fun q hq => ?_
  step as ⟨i6, a6⟩
  refine spec_bind (fp_reduce i6) fun mn hmn => ?_
  have emn : Word mn (-16384 : Fp) := hmn.congr (by rw [a6, hq, e4]; decide)
  step as ⟨z, _, hz⟩
  generalize hy : (fun p : Fin 728 => D.J sk (fun _ => lk) p - D.dot p ph ph + _) = y
  generalize hh : (fun (p : Fin 728) (c : Cell) => -cell _ c) = sh
  unfold send_loop0
  refine index_loop _ (fun k (s : Pairs × _ × alloc.vec.Vec U8 × alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
      PairsAre s.1 D ph (P.s.place.val = 0) sk ((if P.s.place.val = 0 then D.Ω 0 else 0) - lk) (2 * k) ∧ s.2.1 = F ∧
      s.2.2.1.val.length ≤ 104448 * k ∧ s.2.2.2.1.val.length = 16384 * k ∧ s.2.2.2.2.val.length = 16384 ∧
      bytes s.2.2.1.val = ((List.range k).flatMap fun p => packed (bt D.T) 16384 (co (nth (D.third P.j y) p))) ∧
      Holding s.2.2.2.1.val (slotted k sh)) _ _ _ _ (by simp) ⟨h, rfl, le_rfl, rfl, by scalar_tac, rfl, rfl⟩
    (fun i it it' ⟨pr, F', fd, ss, st⟩ hi hn ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_) fun it it' ⟨pr, _, fd, ss, st⟩ hn h => ?_
  · obtain rfl : F = F' := h2.symm
    unfold send_loop0.body
    simp only [hn, bind_tc_ok, secret_deref]
    dsimp only at *
    obtain ⟨g, hg⟩ : ∃ g : Fin 728, i.val = g := ⟨⟨i, by omega⟩, rfl⟩
    have gp : g ∈ D.pairs := by simp only [Scene.pairs, mem_filter, mem_univ, true_and]; omega
    refine spec_bind (hiding_spec hH hP d i gp hg) fun hw hhw => ?_
    generalize hv : (fun c : Cell => if D.L.Shown D.t g c then 0 else (kept 44 Moulin.P (stream H (bytes d.val) "hm" (4 * g)) c : Fp)) = v at hhw
    have scaled : (fun c : Cell => if D.L.Shown D.t g c then 0 else 16384 * (kept 44 Moulin.P (stream H (bytes d.val) "hm" (4 * g)) c : Fp)) =
        fun c => 16384 * v c := by rw [← hv]; funext c; beta_reduce; split <;> simp only [mul_zero]
    refine spec_bind (share_loop hhw emn ss (by omega)) fun ss' ⟨t, t1, t2⟩ => spec_bind (hP.laid.pair g gp i hg) fun a ha => ?_
    have mem : (D.pair g).1 ∈ D.cts ∧ (D.pair g).2 ∈ D.cts := caps.2.2 _ (by
      rw [Scene.pair, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    refine spec_bind (product_pair h1 (by omega) hc hct hp a mem ha) fun ⟨⟨x, own⟩, pr'⟩ ⟨p1, p2, p3, p4⟩ => ?_
    dsimp only at *
    refine spec_bind (from_slots_spec hw.deref (deref_val hw ▸ hhw)) fun hm hhm => ?_
    have cm : ∀ j < 16384, co (uncell fun c => 16384 * v c) j =
        (∑ c : Fin 16384, v c * 15719429494184⁻¹ ^ ((2 * c.val + 1) * j)).valMinAbs := fun j hj => by
      rw [uncell, co_poly_one _ hj]
      simp only [mul_assoc, ← mul_sum]
      rw [inv_mul_cancel_left₀ (by decide)]
    refine spec_bind (mask_spec hH d i (by omega) (holds_one.1 p4) (deref_val own ▸ p2) p3 (hm := uncell fun c => 16384 * v c)
      (deref_val hm ▸ ⟨hhm.1, fun j hj => (hhm.2 j hj).trans (cm j hj).symm⟩) fun j hj => ?_) fun x1 hx1 => ?_
    · have := ZMod.natAbs_valMinAbs_le (∑ c : Fin 16384, v c * 15719429494184⁻¹ ^ ((2 * c.val + 1) * j))
      rw [cm j hj, abs_lt]; simp only [Moulin.P] at this ⊢; clear * - this; constructor <;> omega
    refine spec_bind (residues_scale hx1 OVER_P) fun x2 hx2 => spec_bind (top_loop hx2 F (c2 ▸ bT) st h5) ?_
    rintro ⟨F', st'⟩ ⟨h2, w⟩
    obtain rfl : F = F' := h2.symm
    dsimp only at w
    step
    have pw : (0 : ℤ) < 2 ^ F.bits.val := by positivity
    refine spec_bind (Wire.write_words ⟨by rw [hF]; dsimp only; omega, by rw [hF]; dsimp only; omega, fun _ => by rw [hF]; dsimp only; omega⟩
      (by omega) fd (by rw [deref_val, c1]; exact w.1) ?_ (by omega)) fun fd' hfd => (spec_ok _).2
        ⟨(pr', F, fd', ss', st'), rfl, p1, rfl, ?_, by rw [t1, List.length_append, t2.upto.1]; omega, w.1, ?_, ?_⟩
    · rw [deref_val, nats_words w]
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ha
      exact (Int.toNat_lt' (by positivity)).2 (by exact_mod_cast Int.emod_lt_of_pos _ pw)
    · have := congrArg List.length hfd
      simp only [bytes_length, List.length_append, Wire.pack, List.length_ofFn, nats, List.length_map, deref_val, w.1] at this
      dsimp only; omega
    · have w' : Ring.Words st'.val 16384 (co (nth (D.third P.j y) i)) := ⟨w.1, fun j hj => (w.2 j hj).trans (by
        rw [hg, nth, dif_pos g.2, Scene.third, if_pos gp, co_onCo, if_pos hj, over_p, ← hy, if_congr (least_iff hP.place) rfl rfl, c2]
        simp only [scaled, Fin.eta]
        refine congrArg (fun t => rnd (2 ^ bt D.T * (co t j * invQ Moulin.P % Q)) Q % 2 ^ bt D.T) ?_
        unfold Scene.J Scene.J0 Scene.dot Scene.quad
        split <;> ring)⟩
      rw [hfd, h6, List.range_succ, List.flatMap_append, List.flatMap_singleton, deref_val, nats_words w', packed, c2]
    · rw [t1, slotted_succ]
      refine holding_more h7 (t2.congr (funext fun c => ?_))
      rw [hg, nth, dif_pos g.2, ← hh]
      simp only [scaled, Fin.eta, cell_uncell]; ring
  · unfold send_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn' ▸ h.2.2.2.2.2⟩
end Refine.MoulinBlock.Engine
