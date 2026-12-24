import Refine.GlazeLevers.Proof.Session.Rank
/-! # Sums and quotients in the reply to Upload -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64)
open GlazeLasting hiding degree_val Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val others_at others_count partners_at others_spec partners_spec admitted_spec passed_spec admits_inside turn_gate stopped went ended upload uploaded toward_spec
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite modQ onQ Bigs spanned Wide.Laws Packed.Laws Beside.Laws Load.Laws Tags.Laws Tags.Joins Inner.Laws Inner.Columns)
open GlazeSamples.Session (committed context packed holds_map short_of serves_of within_self own_rank error_spec tossed_val)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big)
open GlazeLasting.Draws (chain near)
open moulin_mpc.ring.int192 (I192)
set_option linter.unusedSectionVars false
open _root_.Moulin (Fp)
open MoulinUnaided.Wire (Holding formOf unpack)
open MoulinUnaided.Ring (wrap_eq)
open GlazeLasting.Ring (slotsOf)

variable [X : glaze_lasting_levers.Ext] [Arith.Laws]
theorem ct_loop {keyed : alloc.vec.Vec zq.Zq} {phase : alloc.vec.Vec I64} {sums : alloc.vec.Vec U128} {half K P S H} (cut : U32) (hc : cut.val ≤ 60) (r0 c0 : alloc.vec.Vec zq.Zq)
    (hk : AreZ keyed.val K) (hp : phase.val.map (·.val) = P) (hs : nats sums.val = S) (hh : IsZ half H) (lk : K.length = S.length) (lp : P.length = S.length)
    (few : S.length ≤ 65536) (small : ∀ x ∈ S, x < 2 ^ 80) (h0 : r0.val = [] ∧ c0.val = []) :
    session.Session.take_sums_loop2 ⟨0#usize, sums.len⟩ keyed r0 c0 phase cut sums half ⦃ r =>
      AreZ r.1.val ((List.range S.length).map fun k => (2 ^ cut.val * S[k]! : ℕ) + H - K[k]! - (P[k]! : ℤ)) ∧
      AreZ r.2.val ((List.range S.length).map fun k => (2 ^ cut.val * S[k]! : ℕ) + H) ⦄ := by
  have ls : sums.val.length = S.length := by simp [← hs, nats]
  have l1 := hk.length; have l2 : phase.val.length = P.length := by simp [← hp]
  have := big_size
  have top : (2 : ℤ) ^ cut.val ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) hc
  unfold session.Session.take_sums_loop2
  refine index_loop _ (fun n (r : alloc.vec.Vec zq.Zq × alloc.vec.Vec zq.Zq) =>
      AreZ r.1.val ((List.range n).map fun k => (2 ^ cut.val * S[k]! : ℕ) + H - K[k]! - (P[k]! : ℤ)) ∧
      AreZ r.2.val ((List.range n).map fun k => (2 ^ cut.val * S[k]! : ℕ) + H)) _ _ _ _ (by simp) (by simp [h0, AreZ]) ?_ ?_
  · rintro i it it' ⟨rest, ct⟩ hi e ⟨h1, h2⟩
    have hi : i.val < S.length := by simpa [ls] using hi
    have a1 : rest.val.length = i.val := by simpa using h1.length
    have a2 : ct.val.length = i.val := by simpa using h2.length
    dsimp only at h1 h2
    simp only [session.Session.take_sums_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, lift]
    step as ⟨x, hx⟩
    have ex : x.val = S[i.val]! := by rw [hx]; exact get_of_map (f := UScalar.val) hs _
    have sx : x.val < 2 ^ 80 := small _ (by rw [ex, getElem!_pos S _ hi]; exact List.getElem_mem _)
    have cast : (UScalar.hcast .I128 x).val = x.val := hcast_up _ (by omega)
    refine spec_bind (MoulinUnaided.Ring.from_i128_spec _) fun y hy => spec_bind (MoulinUnaided.Ring.shl_spec y _ (by omega)) fun y' hy' => ?_
    have fit : (x.val : ℤ) * 2 ^ cut.val ≤ 2 ^ 80 * 2 ^ 60 := mul_le_mul (by clear * - sx; omega) top (pow_pos two_pos _).le (by norm_num)
    have pos : (0 : ℤ) ≤ x.val * 2 ^ cut.val := mul_nonneg (Int.natCast_nonneg _) (pow_pos two_pos _).le
    rw [hy, cast, wrap_eq (x := (x.val : ℤ) * 2 ^ cut.val) (by rw [abs_lt]; clear * - pos fit; omega)] at hy'
    refine spec_bind (Arith.Laws.from_big y') fun z hz => spec_bind (Arith.Laws.add hz hh) fun c hc => spec_bind (push_val _ _ (by omega)) fun ct' hct => ?_
    have hc : IsZ c ((2 ^ cut.val * S[i.val]! : ℕ) + H) := hc.congr (by rw [hy', ← ex]; push_cast; ring)
    step as ⟨c', hc'⟩
    obtain rfl : c' = c := by simp [hc', hct, ← a2]
    step as ⟨k, hk'⟩
    refine spec_bind (Arith.Laws.sub hc (hk' ▸ hk.get (by omega))) fun d hd => ?_
    step as ⟨p, hp'⟩
    refine spec_bind (Arith.Laws.from_i64 p) fun q hq => spec_bind (Arith.Laws.sub hd hq) fun t ht => spec_bind (secret_push _ _ _ (by omega)) fun rest' hr =>
      (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [hr, List.range_succ, List.map_append]
      exact h1.push (ht.congr (by rw [hp', get_of_map (f := fun x : I64 => x.val) hp]))
    · rw [hct, List.range_succ, List.map_append]; exact h2.push hc
  · rintro it it' ⟨rest, ct⟩ e ⟨h1, h2⟩
    simp only [session.Session.take_sums_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [show sums.len.val = S.length by simpa using ls] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
theorem take_sums_spec (w : Words64) [T : Streams.Laws] [Class.Laws] [R : Ring.Laws] {s : session.Session} {σ : Sess} (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan)
    (f : σ.Fine) (st : σ.stage = 1) (hk : AreZ s.keyed.val σ.keyed) (hh : s.phase.val.map (·.val) = σ.phase) (u v : Slice U8) :
    s.take_sums u v ⦃ r => match takeSums σ (bytes u.val) (bytes v.val) with
      | .error e => r = (.Err e, s)
      | .ok τ => ∃ rest ct ph sl P S C R, r = (.Ok (), { s with rest := rest, ct := ct, phase := ph, slots := sl }) ∧ τ = { σ with phase := P, slots := S, ct := C, rest := R } ∧
          AreZ rest.val R ∧ AreZ ct.val C ∧ ph.val.map (·.val) = P ∧ Holding sl.val S ∧ R.length = σ.plan.n ∧ C.length = σ.plan.n ∧ S.length = σ.plan.n ∧
          P.length = σ.plan.n ∧ ∀ x ∈ P, |x| < 2 ^ 60 ⦄ := by
  have sz := f.size; have fs := fits_small f.plan; have wd := widths sz.1 sz.2; have := big_size; have small := sess_small σ; have ps := Plan.small σ.plan
  have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have q := (PairsIs.at hp).2.1
  have ph := f.phase (by omega); rw [if_pos (by omega)] at ph
  have lph : s.phase.val.length = σ.plan.n := by rw [← ph.1, ← hh, List.length_map]
  obtain ⟨a1, a2, a3⟩ := fine_form w (n := σ.plan.last) (b := σ.plan.sb) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := fine_form w (n := σ.plan.samples - σ.plan.last) (b := σ.plan.sb + qb σ.size) (by omega) (by omega)
  unfold session.Session.take_sums takeSums
  refine spec_bind (T.len hp) fun n hn => spec_bind (constants_spec hq) fun c hc => ?_
  have hn : n.val = σ.size := hn
  refine spec_bind (sum_forms_spec s.plan (hq ▸ f.plan) n (by omega) (by omega)) fun fm hfm => ?_
  rw [hq, hn] at hfm
  obtain ⟨f0, f1, ef⟩ : ∃ x y, fm.val = [x, y] := List.length_eq_two.1 (by simp)
  obtain ⟨e0, e1⟩ : formOf f0 = ⟨256 * σ.plan.last, σ.plan.sb, 0⟩ ∧ formOf f1 = ⟨256 * (σ.plan.samples - σ.plan.last), σ.plan.sb + qb σ.size, 0⟩ := by simpa [ef] using hfm
  have forms : MoulinUnaided.Wire.formsOf fm.to_slice.val = [formOf f0, formOf f1] := by simp [MoulinUnaided.Wire.formsOf, ef]
  simp only [lift, bind_tc_ok]
  refine spec_bind (MoulinUnaided.Wire.len_ok (wide_of w) (by rw [forms, e0, e1]; simp [a1, b1]) (by rw [forms, e0, e1]; simp [MoulinUnaided.Wire.len, a2, b2]; omega)) fun m hm => ?_
  have hm : m.val = σ.plan.summed σ.size := by rw [hm, forms, e0, e1]; simp [MoulinUnaided.Wire.len, a2, b2, Plan.summed]
  rw [check_eq, ← hm]
  by_cases c1 : u.len = m
  swap
  · rw [need_neg fun z => c1 (UScalar.eq_of_val_eq (by simpa using z))]; simp [c1, branch_err, residual_err, Bind.bind, Except.bind]
  have lu : u.val.length = σ.plan.summed σ.size := by rw [← hm, ← c1]; simp
  rw [need_pos (by simp [lu, hm])]
  simp only [c1, decide_true, if_true, bind_tc_ok, branch_ok, MoulinUnaided.Wire.ok_bind]
  step as ⟨s1, hs1, _⟩
  have one : s1 = (Array.make 1#usize [f0]).to_slice := Slice.ext _ _ (by simp [hs1, ef, List.slice])
  refine spec_bind (one ▸ len_one e0 (by omega) (by omega)) fun lw hlw => ?_
  unfold Plan.summed at lu
  step as ⟨lo, hi, l1, l2, l3, l4⟩
  have i0 : fm.index_usize 0#usize = ok f0 := by simp [Array.index_usize, ef]
  have i1 : fm.index_usize 1#usize = ok f1 := by simp [Array.index_usize, ef]
  have wide (x : moulin_core.pack.Vector) {a b} (e : formOf x = ⟨a, b, 0⟩) (hb : 64 < b) : 64 < x.bits.val := by rw [show x.bits.val = b from congrArg (·.bits) e]; exact hb
  simp only [i0, i1, bind_tc_ok]
  refine spec_bind (MoulinUnaided.Wire.read_wide (e0 ▸ a1) (wide _ e0 (by omega)) (by rw [e0, a2]; simp at l1; omega)) fun x hx =>
    spec_bind (MoulinUnaided.Wire.read_wide (e1 ▸ b1) (wide _ e1 (by omega)) (by rw [e1, b2]; simp at l2; omega)) fun y hy => ?_
  rw [e0, l3, bytes_take, hlw] at hx; rw [e1, l4, bytes_drop, hlw] at hy
  generalize hS : unpack σ.plan.sb _ _ ++ unpack _ _ _ = S
  have lS : S.length = σ.plan.n := by rw [← hS, List.length_append, unpack_length, unpack_length]; omega
  have lx := nats_len hx; have ly := nats_len hy
  simp only [MoulinUnaided.Wire.Form.read, unpack_length] at lx ly
  refine spec_bind (MoulinUnaided.Wire.append_val x y (by omega)) fun ⟨all, _⟩ ha => ?_
  have ha : nats all.val = S := by rw [show all.val = _ from ha, nats_append, hx, hy, ← hS]; rfl
  have la := nats_len ha
  simp only [Std.uncurry_apply_pair]
  have cn : (UScalar.cast .U128 n).val = σ.size := by rw [← hn]; scalar_tac
  unfold session.Session.take_sums_loop0
  refine spec_bind (all_loop _ (fun k => S[k]! < σ.size * 2 ^ σ.plan.sb) _ _ _ (by simp) ?_ ?_) fun g hg => ?_
  · intro k it it' y _ hk e
    simp only [session.Session.take_sums_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨a, ea⟩
    refine spec_bind (bits_spec s.plan) fun b eb => ?_
    rw [hq] at eb
    refine spec_bind (shl_size _ b (by omega) (by omega)) fun t et => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← nats_at ha (by simpa using hk), ← ea, ← cn, ← eb, ← et]; simp
  · intro it it' y e
    simp only [session.Session.take_sums_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  have fit : g = true ↔ ∀ z ∈ S, z < σ.size * 2 ^ σ.plan.sb := by
    rw [hg, List.forall_mem_iff_forall_getElem]
    exact ⟨fun a k hk => by have := a.2 k (by simp) (by simp; omega); rwa [getElem!_pos S k hk] at this, fun a => ⟨rfl, fun k _ hk => by
      rw [getElem!_pos S k (by simp at hk; omega)]; exact a k _⟩⟩
  rw [check_eq]
  cases g
  · rw [need_neg (by simpa using fit)]; simp [branch_err, residual_err, Bind.bind, Except.bind]
  have fit := fit.1 rfl
  rw [need_pos fit]
  simp only [if_true, bind_tc_ok, branch_ok, MoulinUnaided.Wire.ok_bind]
  refine spec_bind (quotient_form_spec s.plan (hq ▸ f.plan) n (by omega) (by omega) _ (by omega)) fun qf hqf => ?_
  rw [hq, hn, q] at hqf
  refine spec_bind (own_rank_spec w hqf (by omega) (by omega) v n) fun r hr => ?_
  rw [hn] at hr
  rcases r with mv | z <;> rcases e : σ.ownRank σ.plan.last (qb σ.size) σ.size (bytes v.val) with z' | U <;> rw [e] at hr <;> simp only [Alike] at hr
  swap
  · simp [hr, branch_err, residual_err, Bind.bind, Except.bind]
  obtain ⟨hu, lU, sU⟩ := hr
  simp only [branch_ok, bind_tc_ok, MoulinUnaided.Wire.ok_bind]
  have lm := nats_len hu
  have at' (k) (hk : k < σ.plan.n) : s.phase.val[k]!.val = σ.phase[k]! ∧ |σ.phase[k]!| < 2 ^ 60 - 2 ^ 20 :=
    ⟨by rw [getElem!_pos s.phase.val k (by omega)]; exact get_of_map (f := fun x : I64 => x.val) hh _, ph.2.1 _ (by rw [getElem!_pos σ.phase k (by omega)]; exact List.getElem_mem _)⟩
  have low (x) (hx : x < U.length) : U[x]! < 32 := (sU _ (by rw [getElem!_pos U x hx]; exact List.getElem_mem _)).trans_le (by omega)
  unfold session.Session.take_sums_loop1
  refine spec_bind (rank_loop pl sz.2 (c := σ.plan.last) (by omega) _ n mv.len q hn (by simp; omega) s.phase (by omega)
    (fun p x b => b.val = σ.phase[p]! - 10239 * (U[x]! : ℕ)) _ (fun x p t it => do
      let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice I64) t p
      let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U128) mv x
      let i9 ← UScalar.hcast .I64 glaze_lasting.zq.FOLD * UScalar.hcast .I64 i7
      let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice I64) t p
      ok (.cont (it, back (core.num.I64.wrapping_sub i5 i9)))) (fun x it it' t e => ?_) (fun it it' t e => ?_) fun x p t it hx hp hp' same => ?_) fun r ⟨lr, each⟩ => ?_
  · simp only [session.Session.take_sums_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, secret_mut, lift]
  · simp only [session.Session.take_sums_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  · have hx : x.val < mv.val.length := by simpa using hx
    have old := at' p.val (by omega); have sm := low x.val (by omega)
    have ex : mv.val[x.val]!.val = U[x.val]! := by rw [getElem!_pos mv.val _ hx]; exact nats_at hu hx
    have c1 : (UScalar.hcast .I64 glaze_lasting.zq.FOLD).val = 10239 := by simp [glaze_lasting.zq.FOLD]
    have c2 : (UScalar.hcast .I64 mv.val[x.val]!).val = U[x.val]! := by rw [UScalar.hcast_val_eq, ex]; exact bmod64 (by rw [abs_lt]; omega)
    rw [MoulinUnaided.Wire.vec_at t hp, bind_tc_ok, MoulinUnaided.Wire.vec_at mv hx, bind_tc_ok, same]
    refine spec_bind (I64.mul_spec (by rw [c1, c2]; simp only [I64.min, I64.numBits, IScalarTy.numBits]; omega) (by rw [c1, c2]; simp only [I64.max, I64.numBits, IScalarTy.numBits]; omega)) fun m hm => ?_
    step as ⟨_, back, _, hb⟩
    rw [abs_lt] at old
    rw [c1, c2] at hm
    exact ⟨_, core.num.I64.wrapping_sub s.phase.val[p.val]! m, rfl, by simp [hb], by rw [wrap_sub _ _ (by rw [abs_lt]; omega), hm, old.1]⟩
  generalize hP : σ.phase.mapIdx _ = P
  have eP : r.val.map (·.val) = P ∧ ∀ x ∈ P, |x| < 2 ^ 60 := by
    have one (k) (hk : k < σ.plan.n) : r.val[k]!.val = P[k]! ∧ |P[k]!| < 2 ^ 60 := by
      have := each k; have old := at' k hk
      rw [← hP, getElem!_pos (List.mapIdx _ _) k (by simp; omega), List.getElem_mapIdx, ← getElem!_pos σ.phase k (by omega)]
      split at this <;> rename_i o
      · have := low _ (lU ▸ rank_in pl o.1 o.2)
        rw [if_pos o, abs_lt] at *; unfold Sess.within at *; omega
      · rw [if_neg o, this]; exact ⟨old.1, old.2.trans (by norm_num)⟩
    have lP : P.length = σ.plan.n := by rw [← hP, List.length_mapIdx, ph.1]
    exact ⟨List.ext_getElem (by simp; omega) fun k a b => by have := (one k (by omega)).1; simpa [getElem!_pos r.val k (by simpa using a), b] using this,
      fun x m => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m; have := (one k (by omega)).2; rwa [getElem!_pos P k hk] at this⟩
  have lP : P.length = σ.plan.n := by rw [← eP.1, List.length_map]; omega
  simp only [secret_deref, secret_new, bind_tc_ok]
  refine spec_bind (R.slots _ (by simp; omega)) fun sl hsl => ?_
  have ec := hc.2.1
  step as ⟨k, hk1⟩
  refine spec_bind (shl_size _ k (by omega) (by omega)) fun top htop => spec_bind (Arith.Laws.from_words top 0#u64) fun half hf => ?_
  have hf : IsZ half (σ.size * 2 ^ (σ.kind.cut - 1) : ℕ) := hf.congr (by rw [htop, cn, hk1, ec]; simp)
  refine spec_bind (ct_loop c.cut (by omega) _ _ hk eP.1 ha hf (by rw [lS, f.lasting.2.1]) (by omega) (by omega) (fun z m => (fit z m).trans_le ?_)
    ⟨with_capacity_val _, with_capacity_val _⟩) fun ⟨rest, ct⟩ ⟨g1, g2⟩ => (spec_ok _).2 ?_
  · exact (Nat.mul_le_mul sz.2 (Nat.pow_le_pow_right two_pos (show σ.plan.sb ≤ 73 by omega))).trans (by norm_num)
  rw [ec] at g1 g2
  refine ⟨rest, ct, r, sl, _, _, _, _, rfl, rfl, g1.congr (List.ext_getElem (by simp) fun k p q => by simp at p; simp [p]),
    g2.congr (List.ext_getElem (by simp) fun k p q => by simp at p; simp [p]), eP.1, by rwa [← eP.1, List.map_map, ← deref_val r], by simp [lS], by simp [lS],
    by simp [GlazeLasting.Ring.slotsOf_length, lP], lP, eP.2⟩

end Refine.GlazeLevers.Session
