import Refine.GlazeJoined.Proof.Keys.Sums
import Refine.GlazeJoined.Proof.Keys.Load
/-! # adds_up, pairs_agree and the residues of a share -/
noncomputable section
namespace Refine.GlazeJoined.Held
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Fips204 (R)
open Mldsa (par read read_spec set_get Gives)
open Glaze (Words64 Small Ints Vec cshake digest ip text strs setOf setMask N_val draw_new_spec fill_spec)
open Glaze.Listed (slice_read rises each nats_get step_up signed verdict)
open Glaze.Dealer (polys Matrix KeyIs bind_ok ok_inj)
open Glaze (ip_get ip_get! small_iff)
open Common (Fq q)
open Fips204 (toRq modq)
open Mldsa (Poly AllRed rq vq ri vi)
open glaze.dealer (Member)
variable {r : rows.Row}

theorem floor_spec (hr : IsRow r) : grid.floor r ⦃ a => let P := par (setOf r.core.format)
    (a.val[0]!).val = floor r P.l (ints r.core.widths.val)[0]! ∧ (a.val[1]!).val = floor r P.k (ints r.core.widths.val)[1]! ⦄ := by
  obtain ⟨w0, a0, b0⟩ := widths_le hr 0 (by omega)
  obtain ⟨w1, a1, b1⟩ := widths_le hr 1 (by omega)
  unfold grid.floor
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ r.core.t.val < r.core.n.val ∧ 13 ≤ r.core.t.val) ?_ fun b hb => ?_
  · rw [Glaze.Dealer.recentred_eq]; simp
  simp only [lift, bind_tc_ok]
  generalize ho : IScalar.cast_fromBool .I64 b = on
  have ho : on.val = if b then 1 else 0 := by rw [← ho]; cases b <;> simp
  step as ⟨l, el⟩
  step as ⟨k, ek⟩
  have lk : l.val ≤ 8 ∧ k.val ≤ 8 := by rw [el, ek]; cases r.core.format <;> decide
  have cast (x : Usize) (h : x.val ≤ 8) : (UScalar.hcast .I64 x).val = x.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  have one (c : I64) (j : ℕ) (hj : c.val = j ∧ j ≤ 8) (p : Usize) (w : ℤ) (hp : p.val < 2) (hw : (r.core.widths.val[p.val]!).val = w ∧ 0 ≤ w ∧ w ≤ 7200)
      {β : Type} (K : I64 → Result β) (Q : β → Prop) (h : ∀ x : I64, x.val = floor r j w → K x ⦃ Q ⦄) : (do
        let i5 ← on * c; let i6 ← i5 * 256#i64; let i7 ← Array.index_usize r.core.widths p; let i8 ← i6 * i7
        let i9 ← Array.index_usize r.core.widths p; let i10 ← i8 * i9; let i11 ← i10 / 20000#i64; K i11) ⦃ Q ⦄ := by
    have j8 : (j : ℤ) ≤ 8 := by exact_mod_cast hj.2
    have o1 : 0 ≤ on.val * c.val ∧ on.val * c.val ≤ 8 := by rw [ho, hj.1]; split <;> omega
    step as ⟨a, ea⟩
    step as ⟨b', eb⟩
    step with read_spec r.core.widths p hp as ⟨x, ex⟩
    rw [← ex] at hw
    have o2 : 0 ≤ b'.val * x.val ∧ b'.val * x.val ≤ 2048 * 7200 := by rw [eb, ea, hw.1]; constructor <;> nlinarith
    step as ⟨y, ey⟩
    step with read_spec r.core.widths p hp as ⟨x', ex'⟩
    obtain rfl : x = x' := ex.trans ex'.symm
    have o3 : 0 ≤ y.val * x.val ∧ y.val * x.val ≤ 2048 * 7200 * 7200 := by rw [ey]; constructor <;> nlinarith
    step as ⟨z, ez⟩
    step as ⟨v, ev⟩
    refine h v ?_
    rw [ev, Int.tdiv_eq_ediv_of_nonneg (by omega), ez, ey, eb, ea, ho, hj.1, hw.1, floor]
    simp only [← hb]
    cases b <;> simp
  step with read_spec (Array.make 2#usize [UScalar.hcast .I64 l, UScalar.hcast .I64 k]) 0#usize (by simp) as ⟨c, ec⟩
  refine one c l.val ⟨by rw [ec]; exact cast l lk.1, lk.1⟩ 0#usize _ (by simp) ⟨w0, w0 ▸ a0, w0 ▸ b0⟩ _ _ fun x ex => ?_
  step with read_spec (Array.make 2#usize [UScalar.hcast .I64 l, UScalar.hcast .I64 k]) 1#usize (by simp) as ⟨c, ec⟩
  refine one c k.val ⟨by rw [ec]; exact cast k lk.2, lk.2⟩ 1#usize _ (by simp) ⟨w1, w1 ▸ a1, w1 ▸ b1⟩ _ _ fun y ey => (spec_ok _).2 ?_
  simp only [← el, ← ek, ← ex, ← ey]; exact ⟨rfl, rfl⟩

theorem rows_sum (g : ℕ → ℕ → ℤ) (k : ℕ) : ∑ x ∈ range (256 * k), g (x / 256) (x % 256) = ∑ j ∈ range k, ∑ i ∈ range 256, g j i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ _ k]
    exact congrArg _ (sum_congr rfl fun i hi => by have := mem_range.1 hi; congr 1 <;> omega)
theorem scale_parts (hr : IsRow r) (D : I64) (h : D.val = scaleOf r) : ∃ t odd, (List.range 64).findIdx (IScalar.hcast .U64 D).val.testBit = t ∧
    D.val / 2 ^ t = odd ∧ (D.val = 2 ^ t * odd ∧ 0 < odd ∧ odd ≤ 2520 ∧ t ≤ 3) ∧ (0 < D.val ∧ D.val ≤ 2520) ∧
    odd * (fun x : ℤ => (x * (2 - (odd * x).bmod (2 ^ 64)).bmod (2 ^ 64)).bmod (2 ^ 64))^[5] odd % 2 ^ 64 = 1 := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [IScalar.hcast_val_eq, h]
  rcases (row_sizes hr).scale with c | c | c | c <;> rw [c] <;> decide +kernel
theorem sums_spec (hw : Words64) (hr : IsRow r) (p : glaze.fips.Public) (A : Matrix p.format) (hk : KeyIs p.format p A) (hf : KeyFits r p)
    (u : Option (List Ints)) (us : Slice Ints) (hu : us.val = u.getD [] ∧ CentreFits r u) (M : Slice Member) (h0 : 0 < M.val.length ∧ M.val.length ≤ 25)
    (hM : ∀ m ∈ M.val, m.scale.val = scaleOf r ∧ m.share.val.length = polys r.core ∧ ∀ x ∈ m.share.val, ∀ v ∈ ip x, |v| ≤ 2 ^ 40 - 1)
    (bits : U32) (b0 : bits.val = 0) (fl : Std.Array I64 2#usize) (hfl : let P := par (setOf r.core.format)
      (fl.val[0]!).val = floor r P.l (ints r.core.widths.val)[0]! ∧ (fl.val[1]!).val = floor r P.k (ints r.core.widths.val)[1]!) :
    keys.sums_to p us M bits fl ⦃ b => b = true ↔ AddsUp r p A u M.val ⦄ := by
  have pl := polys_le r.core
  obtain ⟨eD, ln, -⟩ := hM _ (List.getElem_mem h0.1)
  obtain ⟨fm, -, l0, t0⟩ := hf
  have pn : polys r.core = (par (setOf p.format)).l + (par (setOf p.format)).k := by rw [fm]; rfl
  set n := polys r.core
  have cu : us.val = [] ∨ us.val.length = n ∧ ∀ a ∈ us.val, Small 36 (ip a) := by
    obtain _ | v := u
    exacts [.inl hu.1, .inr (hu.1 ▸ hu.2.2 v rfl)]
  have centre (j : ℕ) (c : Fin 256) : (if us.val = [] then 0 else (ip us.val[j]!)[c.val]!) = u.elim 0 fun u => (ip u[j]!)[c] := by
    obtain _ | v := u
    · rw [if_pos (show us.val = [] from hu.1)]; rfl
    · have := (hu.2.2 v rfl).1
      rw [if_neg (by rw [hu.1]; exact List.ne_nil_of_length_pos (by change 0 < v.length; omega)), hu.1, ← Glaze.Nonce.get_fin]; rfl
  unfold keys.sums_to
  step as ⟨m, em⟩
  subst em
  obtain ⟨t, odd, e1, e2, hD, D2, hi⟩ := scale_parts hr _ eD
  simp only [lift, bind_tc_ok]
  step as ⟨tw, et⟩
  rw [e1] at et
  subst et
  step as ⟨m', em'⟩
  subst em'
  step with Steers.fresh_rows core.clone.CloneI64 (fun _ => rfl) 0#i64 as ⟨z, lz, _⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have := hD.2.2.2
  step as ⟨o, eo⟩
  rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat, e2] at eo
  step with inverse_spec o as ⟨inv, ei⟩
  rw [eo] at ei
  rw [← ei] at hi
  have lz : z.val.length = n := lz.trans (by simpa using ln)
  set D := M.val[0].scale.val
  refine spec_bind (Pₘ := fun x => x.1 = p ∧ Upto us M n D (par (setOf p.format)).l n 0 x.2.1 x.2.2.1 x.2.2.2) ?_ ?_
  · unfold keys.sums_to_loop0
    refine index_loop _ (fun j (x : glaze.fips.Public × U64 × Std.Array I64 2#usize × Sum) => x.1 = p ∧ Upto us M n D (par (setOf p.format)).l j 0 x.2.1 x.2.2.1 x.2.2.2)
      _ _ _ _ (by simp) ⟨rfl, lz, by simp, fun _ => ⟨by simp, fun c hc => by rw [Mldsa.repeat_get _ _ _ hc]; simp⟩⟩ ?_ ?_
    · rintro j it it' ⟨_, off, sq, s⟩ hj e ⟨rfl, h⟩
      simp only [keys.sums_to_loop0.body, e, bind_tc_ok]
      refine spec_bind (row_loop _ us M n bits _ inv tw odd j (by simpa [lz] using hj) pl.2 b0 h0.2 hD D2 hi cu (fun m hm => (hM m hm).2) off sq s h) ?_
      rintro ⟨_, off', sq', s'⟩ ⟨rfl, h'⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, h'⟩
    · rintro it it' ⟨_, off, sq, s⟩ e ⟨rfl, h⟩
      simp only [keys.sums_to_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa [lz] using h⟩
  rintro ⟨p', off, sq, s⟩ ⟨ep, ls, h2, h3⟩
  obtain rfl : p = p' := ep.symm
  dsimp only at ls h2 h3
  simp only [uncurry_apply_pair]
  step with read_spec sq 0#usize (by simp) as ⟨s0, es0⟩
  step with read_spec fl 0#usize (by simp) as ⟨f0, ef0⟩
  step with read_spec sq 1#usize (by simp) as ⟨s1, es1⟩
  step with read_spec fl 1#usize (by simp) as ⟨f1, ef1⟩
  obtain ⟨w, ew⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) sq
  rw [ew, bind_tc_ok]
  let x (j : ℕ) : R := .ofFn fun c => less us M D j c / D
  have all : off.val = 0 ↔ ∀ a < n, ∀ b < 256, Quot us M D a b := h2.trans (forall₂_congr fun a ha => forall₂_congr fun b hb => imp_iff_right (by omega))
  have sum (j) (c : Fin 256) : (M.val.map fun m => (ip m.share.val[j]!)[c]).sum = less us M D j c + D * u.elim 0 fun u => (ip u[j]!)[c] := by
    simp only [less, centre, Glaze.Nonce.get_fin, sub_add_cancel]
  have back (y : ℕ → R) (hy : ∀ j < n, ∀ c : Fin 256, -2 ^ 13 ≤ (y j)[c] ∧ (y j)[c] < 2 ^ 13 ∧
      (M.val.map fun m => (ip m.share.val[j]!)[c]).sum = scaleOf r * ((y j)[c] + u.elim 0 fun u => (ip u[j]!)[c])) (j) (hj : j < n) (c : ℕ) (hc : c < 256) :
      Quot us M D j c ∧ less us M D j c / D = (y j)[c] := by
    obtain ⟨a, b, e⟩ := hy j hj ⟨c, hc⟩
    rw [sum, ← eD, mul_add, add_left_inj] at e
    rw [Quot, show less us M D j c = _ from e, Int.mul_emod_right, Int.mul_ediv_cancel_left _ D2.1.ne']
    exact ⟨⟨rfl, a, b⟩, rfl⟩
  refine spec_bind (Pₘ := fun v : Vec Poly => v.val.length = (par (setOf p.format)).k ∧ (off.val = 0 → AllRed v.val (par (setOf p.format)).k ∧ vq v.val _ = image A x)) ?_ ?_
  · by_cases c : off.val = 0
    · refine spec_mono (image_spec hw p A rfl rfl hk.matrix s.val.deref x (by simpa [← pn] using ls) fun j hj => ?_) fun v hv => ⟨hv.1, fun _ => hv.2⟩
      rw [← pn] at hj
      refine ⟨Vector.ext fun i hi => ?_, small_iff.2 fun i hi => ?_⟩
      · rw [deref_val, ip_get, (h3 c).1 j hj i hi (by omega)]; simp only [x, Vector.getElem_ofFn]
      · obtain ⟨-, a, b⟩ := all.1 c j hj i hi
        rw [show (x j)[i] = _ from Vector.getElem_ofFn hi, abs_lt]; dsimp only; omega
    · exact spec_mono (image_any hw p A rfl rfl hk.matrix s.val.deref (by simpa [← pn] using ls)) fun v hv => ⟨hv, fun z => absurd z c⟩
  rintro v ⟨lv, hv⟩
  step with compare_spec p _ hk.t1.1 ⟨by rw [fm]; exact l0.ge, t0⟩ ⟨v⟩ lv as ⟨d, ed⟩
  have bit (b : Bool) : (UScalar.cast_fromBool .U64 b).val = if b then 1 else 0 := by cases b <;> simp
  rw [ct.open, spec_ok, decide_eq_true_iff, UScalar.eq_equiv d, show (0#u64).val = 0 from rfl, ed, UScalar.val_or, UScalar.val_or, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff,
    bit, bit]
  have parts (c : off.val = 0) : s0.val = ∑ j ∈ range (par (setOf r.core.format)).l, Glaze.sq (x j).toList ∧
      s1.val = ∑ j ∈ range (par (setOf r.core.format)).k, Glaze.sq (x ((par (setOf r.core.format)).l + j)).toList := by
    have e (j) : Glaze.sq (x j).toList = ∑ i ∈ range 256, (less us M D j i / D) ^ 2 := by
      rw [Glaze.Nonce.sq_range]; exact sum_congr rfl fun i hi => by rw [Glaze.Nonce.ofFn_get _ _ (mem_range.1 hi)]
    have f (c' : ℕ) : ∑ y ∈ range (256 * n + 0) with (if y / 256 < (par (setOf p.format)).l then 0 else 1) = c', (less us M D (y / 256) (y % 256) / D) ^ 2 =
        ∑ j ∈ range n with (if j < (par (setOf p.format)).l then 0 else 1) = c', Glaze.sq (x j).toList := by
      rw [sum_filter, sum_filter, add_zero, rows_sum fun j i => if (if j < (par (setOf p.format)).l then 0 else 1) = c' then (less us M D j i / D) ^ 2 else 0]
      exact sum_congr rfl fun j _ => by rw [e]; split <;> simp
    rw [es0, es1, ((h3 c).2 0 (by omega)).1, ((h3 c).2 1 (by omega)).1, f, f, ← fm, pn]
    generalize (par (setOf p.format)).l = l, (par (setOf p.format)).k = k
    rw [show {j ∈ range (l + k) | (if j < l then 0 else 1) = 0} = range l by ext; simp; omega,
      show {j ∈ range (l + k) | (if j < l then 0 else 1) = 1} = Ico l (l + k) by ext; simp; omega, sum_Ico_eq_sum_range, add_tsub_cancel_left]
    exact ⟨rfl, rfl⟩
  have last (c : off.val = 0) : (∀ r < (par (setOf p.format)).k, ∀ i < 256, (((v.val[r]!).val[i]!).val : ℤ) =
      (2 ^ 13 * ((p.t1.val[r]!).val[i]!).val + ((p.t0.val[r]!).val[i]!).val) % q) ↔
      image A x = modq (.ofFn fun i => .ofFn fun c => 2 ^ 13 * (Fips204.pkDecode _ (text p.pk)).2[i][c] + (ip p.t0.val[i.val]!)[c]) := by
    rw [← (hv c).2, ← hk.t1.2]
    have one (r : ℕ) (hr : r < (par (setOf p.format)).k) (i : ℕ) (hi : i < 256) (t : ℤ) : (rq v.val[r]!)[i] = (t : Fq) ↔
        (((v.val[r]!).val[i]!).val : ℤ) = t % q := by
      have := (hv c).1.2 r hr i hi
      rw [show (rq v.val[r]!)[i] = (((v.val[r]!).val[i]!).val : Fq) from Vector.getElem_ofFn hi, ← Int.cast_natCast,
        ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt (by omega) (by omega)]
    simp only [Vector.ext_iff, vq, vi, modq, toRq, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin]
    refine forall₂_congr fun r hr => forall₂_congr fun i hi => ?_
    rw [one r hr i hi, ip_get]
    simp only [ri, Vector.getElem_ofFn]
  have fl0 : f0.val = _ := ef0 ▸ hfl.1
  have fl1 : f1.val = _ := ef1 ▸ hfl.2
  simp only [decide_eq_true_eq, ite_eq_right_iff, one_ne_zero, imp_false, IScalar.lt_equiv, not_lt, fl0, fl1]
  refine ⟨fun ⟨⟨c, a, b⟩, e⟩ => ⟨x, fun j hj i => ?_, ⟨a.trans_eq (parts c).1, b.trans_eq (parts c).2⟩, (last c).1 e⟩, fun ⟨y, hy, ⟨a, b⟩, e⟩ => ?_⟩
  · obtain ⟨q1, q2, q3⟩ := all.1 c j hj i i.isLt
    rw [show (x j)[i] = less us M D j i / D from Vector.getElem_ofFn i.isLt, sum, ← eD, mul_add, Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero q1)]
    exact ⟨q2, q3, rfl⟩
  · have c := all.2 fun j hj i hi => (back y hy j hj i hi).1
    have xy (j) (hj : j < n) : x j = y j := Vector.ext fun i hi => (Vector.getElem_ofFn hi).trans (back y hy j hj i hi).2
    have pn' : n = (par (setOf r.core.format)).l + (par (setOf r.core.format)).k := rfl
    refine ⟨⟨c, ?_, ?_⟩, (last c).2 (Eq.trans ?_ e)⟩
    · rw [(parts c).1]; exact a.trans_eq (sum_congr rfl fun j hj => by rw [xy j (by have := mem_range.1 hj; omega)])
    · rw [(parts c).2]; exact b.trans_eq (sum_congr rfl fun j hj => by rw [xy _ (by have := mem_range.1 hj; omega)])
    · unfold image
      exact congrArg₂ (fun a b => Fips204.add (Fips204.matrixVector _ (modq (.ofFn a))) (modq (.ofFn b)))
        (funext fun j => xy _ (by have := j.isLt; omega)) (funext fun j => xy _ (by have := j.isLt; omega))
theorem adds_up_spec (hw : Words64) (hr : IsRow r) (p : glaze.fips.Public) (A : Matrix p.format) (hk : KeyIs p.format p A) (hf : KeyFits r p)
    (u : Option (Slice Ints)) (hu : CentreFits r (u.map (·.val))) (M : Slice Member) (h0 : 0 < M.val.length ∧ M.val.length ≤ 25)
    (hM : ∀ m ∈ M.val, m.scale.val = scaleOf r ∧ m.share.val.length = polys r.core ∧ ∀ x ∈ m.share.val, ∀ v ∈ ip x, |v| ≤ 2 ^ 40 - 1)
    (bits : U32) (b0 : bits.val = 0) (fl : Std.Array I64 2#usize) (hfl : let P := par (setOf r.core.format)
      (fl.val[0]!).val = floor r P.l (ints r.core.widths.val)[0]! ∧ (fl.val[1]!).val = floor r P.k (ints r.core.widths.val)[1]!) :
    keys.adds_up p u M bits fl ⦃ b => b = true ↔ AddsUp r p A (u.map (·.val)) M.val ⦄ := by
  unfold keys.adds_up
  cases u
  · simp only [lift, bind_tc_ok]
    exact sums_spec hw hr p A hk hf none _ ⟨rfl, hu⟩ M h0 hM bits b0 fl hfl
  · exact sums_spec hw hr p A hk hf _ _ ⟨rfl, hu⟩ M h0 hM bits b0 fl hfl

theorem centred_spec (x : Slice Ints) (h : ∀ y ∈ x.val, ∀ v ∈ ip y, |v| ≤ 2 ^ 40 - 1) :
    keys.centred x ⦃ y => y.val.map ip = x.val.map fun a => (ip a).map fun v : ℤ => ZMod.valMinAbs (v : Residue) ⦄ := by
  have hN := N_val
  obtain ⟨m, em, hm⟩ := spec_imp_exists stored
  unfold keys.centred keys.centred_loop0
  step with Steers.fresh_rows core.clone.CloneI64 (fun _ => rfl) 0#i64 as ⟨z, lz, _⟩
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → ℤ, ∀ j i, P j i = ZMod.valMinAbs ((((x.val[j]!).val[i]!).val : ℤ) : Residue) := ⟨_, fun _ _ => rfl⟩
  refine index_loop _ (fun k (v : Vec Ints) => v.val.length = x.val.length ∧ ∀ j < k, ∀ i < 256, ((v.val[j]!).val[i]!).val = P j i) _ _ _ _ (by simp)
    ⟨by simpa using lz, by simp⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < x.val.length := by simpa using hj
    simp only [keys.centred_loop0.body, e, bind_tc_ok]
    unfold keys.centred_loop0_loop0
    refine spec_bind (index_loop _ (fun k (w : Vec Ints) => w.val.length = x.val.length ∧ ∀ a, ∀ i < 256, a < j.val ∨ a = j.val ∧ i < k → ((w.val[a]!).val[i]!).val = P a i)
      (fun w : Vec Ints => w.val.length = x.val.length ∧ ∀ a < j.val + 1, ∀ i < 256, ((w.val[a]!).val[i]!).val = P a i) _ _ _ (by simp)
      ⟨h1, fun a i hi c => h2 a (by simpa using c) i hi⟩ ?_ ?_) fun w hw => (spec_ok _).2 ⟨_, rfl, hw⟩
    · rintro i it it' w hi e ⟨g1, g2⟩
      have hi : i.val < 256 := hN ▸ hi
      simp only [keys.centred_loop0_loop0.body, e, em, bind_tc_ok, lift, alloc.vec.Vec.index_mut_slice_index]
      step with slice_read x j hj as ⟨a, ea⟩
      step with read_spec a i hi as ⟨y, ey⟩
      have b := rows_all.1 h j hj i hi
      rw [← ea, ← ey, abs_le] at b
      step as ⟨s, es⟩
      step with reduce_signed_spec s (by rw [abs_lt]; omega) as ⟨t, et⟩
      have c : (UScalar.hcast .I64 t).val = t.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
      step as ⟨o, eo⟩
      have jw : j.val < w.val.length := by omega
      step as ⟨a1, back, e1, eb⟩
      step as ⟨a2, e2⟩
      subst eb
      refine ⟨_, rfl, by simpa using g1, fun k i' hi' d => ?_⟩
      rw [Fast.vec_set_get _ _ _ jw]
      by_cases d1 : k = j.val
      · rw [if_pos d1, e2, set_get a1 i o i' hi]
        by_cases d2 : i' = i.val
        · rw [if_pos d2, hP, d1, d2, ← ea, ← ey, eq_comm, ZMod.valMinAbs_spec]
          refine ⟨(ZMod.intCast_eq_intCast_iff' _ _ _).2 (by push_cast; omega), ?_⟩
          rw [Set.mem_Ioc]; push_cast; omega
        · rw [if_neg d2, e1, ← getElem!_pos w.val j.val jw, ← d1]; exact g2 k i' hi' (by omega)
      · rw [if_neg d1]; exact g2 k i' hi' (by omega)
    · rintro it it' w e ⟨g1, g2⟩
      simp only [keys.centred_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, fun a ha i hi => g2 a i hi (by omega)⟩
  · rintro it it' v e ⟨h1, h2⟩
    simp only [keys.centred_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [h1]) fun j a b => Vector.ext fun i hi => ?_⟩
    have hj : j < x.val.length := by simpa using b
    rw [List.getElem_map, List.getElem_map, Vector.getElem_map, ip_get, ip_get, ← getElem!_pos v.val j (by omega), ← getElem!_pos x.val j hj, h2 j (by simpa using hj) i hi, hP]

end Refine.GlazeJoined.Held
