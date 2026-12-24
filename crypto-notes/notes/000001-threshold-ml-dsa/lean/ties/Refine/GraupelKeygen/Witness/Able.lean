import Refine.GraupelKeygen.Witness.AbleRun
import Refine.GraupelKeygen.Proof.Weights
import Refine.Graupel.Proof.Start
/-! # A false upload, and an upload that passes on all coins -/
noncomputable section
namespace Refine.GraupelKeygen.Witness.Able
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes roundedQuotient)
open _root_.Graupel.Keygen.Checks (prime primeQ count digit)
open Refine.GraupelFhe (Limbs coefficient ofFirst)

theorem has_bytes {y : Bytes} (h : y.length < 2 ^ 32) : ∃ v : alloc.vec.Vec U8, bytes v.val = y :=
  let ⟨v, _, hv⟩ := spec_imp_exists (vec_spec y (small_fits h)); ⟨v, hv⟩
theorem has_zeros (ty) {n : ℕ} (h : n < 2 ^ 32) : ∃ v : alloc.vec.Vec (UScalar ty), nats v.val = List.replicate n 0 :=
  let ⟨v, _, hv⟩ := spec_imp_exists (zeros_spec ty h); ⟨v, hv⟩
theorem has_elts {n : ℕ} (h : n < 2 ^ 32) : ∃ v : alloc.vec.Vec moulin_core.field.F3, Elts v.val (0 : Fin n → F) := by
  refine ⟨.from (List.replicate n (Array.repeat 3#usize 0#u64)) (small_fits (by rwa [List.length_replicate])), ?_⟩
  rw [Elts, alloc.vec.Vec.from_val, show List.ofFn (0 : Fin n → F) = List.replicate n 0 from List.ofFn_const ..]
  refine List.forall₂_of_length_eq_of_get (by simp) fun _ _ _ => ?_
  simp only [List.get_eq_getElem, List.getElem_replicate, Elt, map_zero]
  exact below_zero (by simp [nats])
theorem has_rows (n w : ℕ) (h : n * w < 2 ^ 32) (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) : ∃ R, Stores R false (⟨0, 0, 0, 0⟩ : RowsOf n w) := by
  obtain ⟨a, ha⟩ := has_zeros .U64 h
  obtain ⟨b, hb⟩ := has_elts hn
  obtain ⟨c, hc⟩ := has_elts h
  exact ⟨⟨.ofNatCore w (by have := small_fits hw; scalar_tac), 0#u64, a, b, a, c⟩, by simp, rfl, below_zero ha, hb, below_zero ha, hc⟩
def card (i : Fin 256) : Bytes := i :: noughts 1567
theorem card_length (i) : (card i).length = 1568 := by rw [card, List.length_cons, List.length_replicate]
def three' : Committee := ⟨2, 0, [card 0, card 1, card 2]⟩
theorem three_valid (π κ) : three'.Valid (adding π κ) := by
  have ne {i j} (h : i ≠ j) : card i ≠ card j := fun e => h (List.cons.inj e).1
  refine ⟨le_rfl, by decide, by decide, ?_, fun k hk => ?_⟩
  · simp only [three', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne (by decide), ne (by decide)⟩, ne (by decide)⟩
  · simp only [three', List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> exact card_length _

theorem table_short (v : Public) {x} (h : v.limbs = blank x) : v.table.length < 2 ^ 32 := by
  have := limbForms_size.2.1
  rw [Public.table, List.length_append, h, write_length ((blank_fine _).imp fun _ _ h => h.1), Public.seed, length_le]; omega
/-- The third party awaits the reply to round 25, with the table of zeros. -/
theorem has_state : ∃ s st, (∀ π κ, LateIs (adding π κ) s st) ∧ Still 25 st ∧ st.forms.length = 2 ∧ st.pub.limbs = blank st.pub.seed := by
  letI := adder 0 0
  let ch : Chan := ⟨first 3, 2, fun _ => noughts 32, noughts 64, noughts 64, true, none, 1, none⟩
  let v₀ : Public := ⟨noughts 64, List.replicate 12 0, [], [], 0, 0⟩
  let v : Public := { v₀ with limbs := blank v₀.seed }
  obtain ⟨S, -, hS⟩ := spec_imp_exists (words_spec .U8 [1, 2, 3] (small_fits (by decide)) (by decide))
  obtain ⟨K, hK⟩ := has_bytes (y := noughts 96) (by simp)
  obtain ⟨Z, hZ⟩ := has_bytes (y := noughts 64) (by simp)
  obtain ⟨long, hl⟩ := has_rows 1 256974 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨small, hs⟩ := has_rows 16 3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ := has_bytes (y := card 0) (by rw [card_length]; norm_num)
  obtain ⟨b, hb⟩ := has_bytes (y := card 1) (by rw [card_length]; norm_num)
  obtain ⟨c, hc⟩ := has_bytes (y := card 2) (by rw [card_length]; norm_num)
  obtain ⟨fs, -, hfs⟩ := spec_imp_exists (of_all_spec 25#usize (first 3))
  obtain ⟨om, hom⟩ := has_zeros .U64 (n := 12) (by norm_num)
  obtain ⟨fo, hfo⟩ := has_zeros .U64 (n := 2) (by norm_num)
  obtain ⟨sh, hsh⟩ := has_zeros .U64 (n := 34188) (by norm_num)
  obtain ⟨t, ht⟩ := has_zeros .U32 (n := 6 * 256) (by norm_num)
  obtain ⟨pt, hpt⟩ := has_zeros .U32 (n := 6 * 15420) (by norm_num)
  obtain ⟨tb, htb⟩ := has_bytes (table_short v rfl)
  have hch : ChannelIs ⟨⟨.KeyGen, S, 0#usize⟩, 2#usize, true, empty _, empty _, none, K, 1#u16, none, some fs,
      .from [.new _] (small_fits (by simp))⟩ ch :=
    ⟨by simp [partiesOf, hS, ch, first, List.range'], ⟨by decide, by decide, fun _ => rfl⟩, rfl, bytes_empty _, bytes_empty _, rfl, rfl, rfl, nofun,
      rfl, fun _ => nofun, fun _ => ⟨by decide, by have := congrArg List.length hK; rwa [bytes_length, List.length_replicate] at this, fun j hj => by
        have : j = 0 ∨ j = 1 := by simpa [ch, Parties.others, Parties.places, first, List.range_succ] using hj
        show noughts 32 = ((bytes (alloc.vec.Vec.val K)).drop _).take 32
        rw [hK, piece_zero (by omega)]⟩⟩
  refine ⟨⟨_, ⟨Z, Z, Z, Z, Z⟩, ⟨2#u8, 0#u64, .from [a, b, c] (small_fits (by simp))⟩, ⟨empty _⟩, some upload.TRIAL_BOUND, 25#usize, some (long, small), none,
      .from (List.replicate 222784 0#i64) (small_fits (by rw [List.length_replicate]; norm_num)), sh, fo, ⟨empty _, om, arr 32#usize v.rho, tb, t, .new _⟩,
      empty _, ⟨pt⟩, none, .new _, ⟨.FinalCheck, Z, none⟩⟩,
    ⟨ch, ⟨[], none, fun _ => some (noughts 64)⟩, three', noughts 64, (⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩), 25, ⟨ofAll 25, [[]]⟩, none, 0, v, [0, 0], noughts 64, 0,
      ⟨"", none⟩, none⟩, fun π κ => ⟨⟨hch, rfl, rfl, rfl⟩,
      ⟨⟨nofun, hZ, hZ, hZ, fun _ _ hy => by rw [← Option.some.inj hy, List.length_replicate]⟩, ⟨rfl, rfl, by simp [owned, ha, hb, hc, three']⟩,
        three_valid π κ, bytes_empty _, rfl⟩, ⟨rfl, by norm_num, by norm_num⟩, fun _ _ => ⟨⟨fs, rfl, hfs, by simp [owned, ofAll], rfl⟩, rfl⟩,
      fun _ => ⟨_, rfl, hl, hs⟩, .none, by simp [ch, three'], ⟨bytes_empty _, rfl, hom.trans (by simp [v, v₀]),
        by show (List.replicate 12 (0 : Fp)).length = 12 * ((25 - 22) / 2); simp⟩, ⟨hfo.trans (by simp), rfl⟩, limbs_zero hpt, ?_,
      ⟨nofun, fun _ => ⟨htb, blank_fine _, below_zero ht, bytes_empty _⟩⟩, fun a => absurd a (by norm_num), (if_pos (by norm_num)).mpr rfl, ⟨fun _ => rfl, nofun⟩,
      ⟨nofun, fun a => absurd a (by norm_num), nofun⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ _ hf hl => (not_listed hf hl).elim⟩⟩, rfl, rfl⟩
  refine (if_neg (by norm_num)).mpr ⟨?_, ?_, fixed_arr 32#usize _⟩
  · rw [opened_nil (v := v) rfl, alloc.vec.Vec.from_val, ints, List.map_replicate, Pi.zero_def, upTo_const]; rfl
  · have : ∀ k, v.shift (At.m + k) = 0 := fun k => by simp [Public.shift, gamma_nil (v := v) rfl, show v.came = [] from rfl]
    simp only [this, upTo_const]
    exact hsh.trans (by rw [List.map_replicate, ZMod.val_zero, show At.long - At.m = 34188 by norm_num])

theorem slice_of {y : Bytes} (h : y.length < 2 ^ 32) : ∃ Y : Slice U8, bytes Y.val = y :=
  let ⟨v, hv⟩ := has_bytes h; ⟨v.deref, by simpa using hv⟩
/-- One call of the party follows a step of the specification. -/
theorem follows [X : Ext] (rounds : Rounds) {U} (hU : Lawful U) {E} (I : moulin_mpc.engine.Engine E) (c) {p : party.Party E} {s st m t} {Y : Slice U8}
    (he : p.early = none) (hs : p.late = some s) (h : LateIs U s st) (e : st.step calls U (bytes Y.val) = .ok (m, some t)) :
    ∃ m' p' s', party.Party.round I p c Y = ok (.Ok m', p') ∧ p'.early = none ∧ p'.late = some s' ∧ LateIs U s' t := by
  obtain ⟨r, hr, hg⟩ := spec_imp_exists (rounds U hU s st Y h)
  rw [e] at hg
  rcases r with ⟨o, m'⟩ | a
  · obtain ⟨-, ho⟩ := hg
    cases ho with
    | some ho =>
      unfold party.Party.round party.Party.step
      simp only [Std.lift, bind_tc_ok, Refine.Graupel.held_eq, core.mem.replace, core.option.Option.take, he, hs, core.option.Option.ok_or,
        branch_ok, Std.uncurry_apply_pair, hr]
      exact ⟨_, _, _, rfl, rfl, rfl, ho⟩
  · exact hg.elim
theorem sized (v : Public) (z : ℕ → Fp) (hz : ∀ i, z i = 0 ∨ z i = 1 ∧ i < At.a) : (upload (adding 0 0) v errors z {1, 2} 0).Sized := by
  refine ⟨?_, by show ∀ i ∈ ({1, 2} : Finset ℕ), _; decide⟩
  show ∑ i : Fin At.bits, |(z i).valMinAbs| + ∑ k : Fin 128, |rounded k * (z (At.a + k)).valMinAbs + if k = 0 then 116906 else 0| ≤ 2 ^ 40
  have one : (1 : Fp).valMinAbs = 1 := by simpa using ZMod.valMinAbs_natCast_of_le_half (n := Moulin.P) (a := 1) (by norm_num)
  refine (add_le_add (sum_le_card_nsmul _ _ 1 fun i _ => ?_) (sum_le_card_nsmul _ _ 116906 fun k _ => ?_)).trans (by simp [At.bits])
  · rcases hz i with e | e
    · rw [e, ZMod.valMinAbs_zero, abs_zero]; norm_num
    · rw [e.1, one, abs_one]
  · rw [(hz _).resolve_right fun e => by omega, ZMod.valMinAbs_zero, mul_zero, zero_add]
    split <;> norm_num

theorem able_of (rounds : ∀ X, @Rounds X) : Able := fun w => by
  obtain ⟨s, st, h, q, lf, tb⟩ := has_state
  have small (r) (hr : r ∈ [25, 27, 28, 29]) : (noughts (span (ofAll r))).length < 2 ^ 32 := by
    rw [List.length_replicate]; exact (span_small r hr).1.trans (by norm_num)
  obtain ⟨y0, e0⟩ := slice_of (small 25 (by simp))
  choose y1 e1 using fun b => slice_of (sums_small b)
  obtain ⟨y2, e2⟩ := slice_of (small 27 (by simp))
  obtain ⟨y3, e3⟩ := slice_of (small 28 (by simp))
  obtain ⟨y4, e4⟩ := slice_of (small 29 (by simp))
  let no : moulin_mpc.ring.residues.Residues := ⟨.Q1, 0#usize, alloc.vec.Vec.new _⟩
  let trial (z : ℕ → Fp) : Trial := ⟨fun c => adder (rowsOf c) (weightsOf c), fun c => adding (rowsOf c) (weightsOf c), adding 0 0, _,
    (letI := hollow; moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine), ⟨.new _, no, no, no, no, no, .new _⟩,
    ⟨s.committee, s.lasting, none, none, some s⟩, s, st, errors, z, {1, 2}, 0, fun c => ![y0, y1 c.1, y2, y3, y4]⟩
  have fair (z) (hz : ∀ i, z i = 0 ∨ z i = 1 ∧ i < At.a) : (trial z).Fair :=
    ⟨rfl, rfl, q.round, fun c => ⟨lawful _ _ w, h _ _, rfl, weighs _ _ _⟩, fun c c' e => congrArg y1 e,
      by show ∀ i ∈ ({1, 2} : Finset ℕ), i ∈ Icc 1 st.com.N; rw [q.N]; decide, sized _ z hz⟩
  have full (z) : (trial z).Full := ⟨by show st.com.T ≤ #({1, 2} : Finset ℕ); rw [q.T]; decide, fun c => ⟨explains _ _ tb, answers c⟩⟩
  let z (i : ℕ) : Fp := if i = At.s + 1280 then 1 else 0
  refine ⟨?_, trial 0, fair 0 fun _ => .inl rfl, full 0, fun c => ?_⟩
  · by_cases h0 : (trial 0).upload.t = fun r => ∑ i, (trial 0).upload.A r i * (trial 0).upload.secret i
    · refine ⟨trial z, fair z fun i => ?_, full z, fun h1 => ?_⟩
      · by_cases e : i = At.s + 1280
        · exact .inr ⟨if_pos e, by simp only [At.s, At.a] at *; omega⟩
        · exact .inl (if_neg e)
      · have e := congrFun (h0.symm.trans h1) ⟨0, by norm_num⟩
        let a : Fin At.bits := ⟨At.s + 1280, by norm_num⟩
        have z0 (i : Fin At.bits) : (((trial 0).upload.secret i : ℤ) : Fq) = 0 := by
          show ((((0 : Fp).valMinAbs : ℤ)) : Fq) = 0; simp
        have z1 (i : Fin At.bits) (hi : i ≠ a) : (((trial z).upload.secret i : ℤ) : Fq) = 0 := by
          show (((z i).valMinAbs : ℤ) : Fq) = 0
          rw [show z i = 0 from if_neg fun e => hi (Fin.ext e)]; simp
        have one : (1 : Fp).valMinAbs = 1 := by simpa using ZMod.valMinAbs_natCast_of_le_half (n := Moulin.P) (a := 1) (by norm_num)
        have za : (((trial z).upload.secret a : ℤ) : Fq) = 1 := by
          show (((z a).valMinAbs : ℤ) : Fq) = 1
          rw [show z a = 1 from if_pos rfl, one, Int.cast_one]
        have ea : (trial z).upload.A ⟨0, by norm_num⟩ a = 1 := by
          show (if At.s ≤ At.s + 1280 ∧ At.s + 1280 < At.a then
            tPart (adding 0 0) (Pi.single (At.s + 1280) 1) st.pub.rho ⟨0, by norm_num⟩ else 0) = 1
          rw [if_pos ⟨by omega, by norm_num⟩, Weigh.tPart_single _ _ _ (by omega) (by norm_num), dif_neg (by omega), if_pos (by simp)]
        rw [Fintype.sum_eq_zero _ fun i => by rw [z0 i, mul_zero]] at e
        have f := e.trans ((Fintype.sum_eq_single (α := Fin At.bits) a fun i hi => mul_eq_zero_of_right _ (z1 i hi)).trans
          (congrArg₂ (· * ·) ea za))
        exact absurd f (by decide)
    · exact ⟨trial 0, fair 0 fun _ => .inl rfl, full 0, h0⟩
  · letI := adder (rowsOf c) (weightsOf c)
    obtain ⟨_, t1, s1, q1, f1⟩ := step25 (π := rowsOf c) (κ := weightsOf c) q
    obtain ⟨_, t2, s2, q2, f2, g2⟩ := step26 (π := rowsOf c) (κ := weightsOf c) q1 (f1 ▸ lf) c.1
    obtain ⟨_, t3, s3, q3, f3, g3⟩ := step27 (π := rowsOf c) (κ := weightsOf c) q2
    obtain ⟨_, t4, J, s4, q4, f4, bJ⟩ := step28 (π := rowsOf c) (κ := weightsOf c) q3 (g3.trans g2)
    have l3 : t3.forms.length = 1026 := by rw [f3, f2, f1, List.length_append, lf, near, upTo_length]
    obtain ⟨_, t5, l, s5, f5, ld, zl⟩ := step29 (π := rowsOf c) (κ := weightsOf c) q4 (by rw [f4, List.drop_left' l3]; exact bJ)
    rw [← e0] at s1; rw [← e1] at s2; rw [← e2] at s3; rw [← e3] at s4; rw [← e4] at s5 ld
    have hU := lawful (rowsOf c) (weightsOf c) w
    refine ⟨?_, fun s' hs' => ?_⟩
    · obtain ⟨_, p1, _, a1, b1, c1, d1⟩ := follows (rounds _) hU (trial 0).I (trial 0).crs (p := (trial 0).p) rfl rfl (h _ _) s1
      obtain ⟨_, p2, _, a2, b2, c2, d2⟩ := follows (rounds _) hU (trial 0).I (trial 0).crs b1 c1 d1 s2
      obtain ⟨_, p3, _, a3, b3, c3, d3⟩ := follows (rounds _) hU (trial 0).I (trial 0).crs b2 c2 d2 s3
      obtain ⟨_, p4, _, a4, b4, c4, d4⟩ := follows (rounds _) hU (trial 0).I (trial 0).crs b3 c3 d3 s4
      obtain ⟨_, p5, _, a5, -⟩ := follows (rounds _) hU (trial 0).I (trial 0).crs b4 c4 d4 s5
      exact ⟨_, p1, a1, _, p2, a2, _, p3, a3, _, p4, a4, _, p5, a5, trivial⟩
    · have after : st.after (adding (rowsOf c) (weightsOf c)) dumb [bytes y0.val, bytes (y1 c.1).val, bytes y2.val, bytes y3.val, bytes y4.val] =
          some t5 := by simp only [Late.after, s1, s2, s3, s4, s5, Except.toOption, Option.bind_some]
      obtain rfl : t5 = s' := Option.some.inj (after.symm.trans hs')
      refine ⟨answers c _, fun f h2 h5 => ?_, fun l' hl' i hi => ?_⟩
      · show t5.forms.getD f 0 = t5.pub.form (adding (rowsOf c) (weightsOf c)) 0 1 f
        simp only [Public.form, Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, one_mul, Public.entry, (answers c t5.pub).1]
        rw [f5, f4]
        by_cases hf : f < 1026
        · rw [List.getD_append _ _ _ _ (by omega), f3, f2, f1, show f = 2 + (f - 2) by omega, near_get lf _ (by omega)]
          by_cases h' : 512 ≤ f - 2
          · rw [if_pos h', if_pos ⟨by omega, by omega⟩, show 2 + (f - 2) - 514 = f - 2 - 512 by omega]
          · rw [if_neg h', if_neg (by omega), neg_zero]
        · rw [List.getD_append_right _ _ _ _ (by omega), bJ _ (Nat.zero_le _), if_neg (by omega), neg_zero]
      · have : land (ofAll 29) st.ch.parties st.ch.place (bytes y4.val) = some l' := hl'
        rw [q.parties, q.place, ld] at this
        obtain rfl := Option.some.inj this
        have : i = 1 ∨ i = 2 := by simpa using (show i ∈ ({1, 2} : Finset ℕ) from hi)
        exact (zl.entry 1 _ (i - 1) rfl trivial rfl (by omega)).trans (list_zero _ _).symm
end Refine.GraupelKeygen.Witness.Able
