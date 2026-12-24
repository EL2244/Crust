import Refine.GlazeLevers.Proof.Session.Small
import Refine.GlazeLasting.Proof.Slots
import Refine.GlazeLasting.Proof.Many.Fill
/-! # Multiply -/
noncomputable section
namespace Refine.GlazeLevers.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open glaze_lasting (error.Abort zq.Zq)
open Glaze (Runs Words64 text)
open GlazeLasting hiding Sess Plan Loaded Step Move Early SessionIs Goes Sends EarlyIs planOf moveOf IsLoaded IsWrite IsVectors Store IsStore
open GlazeLasting.Session hiding Fns Laws Base Claim Small text deref_val
open GlazeLevers.Sums
open GlazeSamples (Loaded Macs IsLoaded IsWrite)
open Refine.MoulinUnaided (secret_new secret_deref secret_push secret_extend Word)
open Refine.MoulinUnaided.Engine (push_loop set_loop push_val)
open MoulinUnaided.Ring (big wrap wrap_eq)
open _root_.Moulin (Fp)
open MoulinUnaided.Wire (Holding formOf)
open GlazeLasting.Ring (each each_length forward backward slotsOf)
open GlazeLasting.Draws (chain)

theorem pair_at {v : alloc.vec.Vec (Std.Array Usize 2#usize)} {ps} (h : twos v.val = ps) {n} (inside : ∀ y ∈ ps, y.1 < n ∧ y.2 < n) (e : Usize) (he : e.val < ps.length) :
    ∃ a x y, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v e = ok a ∧ a.index_usize 0#usize = ok x ∧ a.index_usize 1#usize = ok y ∧
      x.val = ps[e.val]!.1 ∧ y.val = ps[e.val]!.2 ∧ x.val < n ∧ y.val < n := by
  have he' : e.val < v.val.length := by simpa [← h, twos] using he
  obtain ⟨x, y, q⟩ := two_of v.val[e.val]
  have g : ps[e.val]! = (x.val, y.val) := h ▸ twos_get he' q
  have := inside _ (show ps[e.val]! ∈ ps by rw [getElem!_pos ps _ he]; exact List.getElem_mem he)
  rw [g] at this ⊢
  exact ⟨_, x, y, by rw [MoulinUnaided.Wire.vec_at v he', getElem!_pos v.val e.val he'], by simp [Array.index_usize, q], by simp [Array.index_usize, q], rfl, rfl, this⟩
theorem div_at (x : Usize) : ∃ i j : Usize, (x / glaze_lasting_samples.params.DEGREE : Result Usize) = ok i ∧ (x % glaze_lasting_samples.params.DEGREE : Result Usize) = ok j ∧
    i.val = x.val / 256 ∧ j.val = x.val % 256 := by
  have := Sums.degree_val
  obtain ⟨i, e, h⟩ := spec_imp_exists (show (x / glaze_lasting_samples.params.DEGREE : Result Usize) ⦃ i => i.val = x.val / 256 ⦄ by step*)
  obtain ⟨j, e', h'⟩ := spec_imp_exists (show (x % glaze_lasting_samples.params.DEGREE : Result Usize) ⦃ i => i.val = x.val % 256 ⦄ by step*)
  exact ⟨i, j, e, e', h, h'⟩
theorem place_at (a j : Usize) (ha : a.val < 2 ^ 16) (hj : j.val < 256) : ∃ m t : Usize, (glaze_lasting_samples.params.DEGREE * a : Result Usize) = ok m ∧
    (m + j : Result Usize) = ok t ∧ t.val = 256 * a.val + j.val := by
  have := Sums.degree_val; have := big_size
  obtain ⟨m, e, h⟩ := spec_imp_exists (show (glaze_lasting_samples.params.DEGREE * a : Result Usize) ⦃ i => i.val = 256 * a.val ⦄ by step*)
  obtain ⟨t, e', h'⟩ := spec_imp_exists (show (m + j : Result Usize) ⦃ i => i.val = 256 * a.val + j.val ⦄ by step*)
  exact ⟨m, t, e, e', h'⟩
variable [A : Arith.Laws]
theorem cross_loop (n place : Usize) {w c} (hw : IsZ w c) (pairs : alloc.vec.Vec _) {ps m} (hp : twos pairs.val = ps) (inside : ∀ y ∈ ps, y.1 < m ∧ y.2 < m) (few : m ≤ 256)
    (out ct ax ph : alloc.vec.Vec zq.Zq) {O C K H} (ho : AreZ out.val O) (hc : AreZ ct.val C) (ha : AreZ ax.val K) (hh : AreZ ph.val H) (l0 : n.val = 256 * ps.length)
    (l1 : out.val.length = n.val) (l2 : ct.val.length = 256 * m) (l3 : ax.val.length = 256 * m) (l4 : ph.val.length = 256 * m) :
    session.Session.crossed_loop1 ⟨0#usize, n⟩ place w pairs out ct ax ph ⦃ r => AreZ r.val (O.mapIdx fun k x =>
      let a := 256 * ps[k / 256]!.1 + k % 256; let b := 256 * ps[k / 256]!.2 + k % 256
      x * c - C[a]! * K[b]! - C[b]! * K[a]! - H[a]! * H[b]! + if place.val = 0 then C[a]! * C[b]! else 0) ⦄ := by
  unfold session.Session.crossed_loop1
  refine set_loop (fun v : alloc.vec.Vec zq.Zq => v.val) (fun k x => let a := 256 * ps[k / 256]!.1 + k % 256; let b := 256 * ps[k / 256]!.2 + k % 256
    IsZ x (O[k]! * c - C[a]! * K[b]! - C[b]! * K[a]! - H[a]! * H[b]! + if place.val = 0 then C[a]! * C[b]! else 0)) (fun _ => True) _ _ _ l1.symm trivial ?_ ?_
  · intro i it it' t hi e _ len same
    obtain ⟨d, j, e1, e2, hd, hj⟩ := div_at i
    obtain ⟨p, x, y, e3, e4, e5, hx, hy, sx, sy⟩ := pair_at hp inside d (by omega)
    obtain ⟨_, a, e6, e7, ea⟩ := place_at x j (by omega) (by omega)
    obtain ⟨_, b, e8, e9, eb⟩ := place_at y j (by omega) (by omega)
    simp only [session.Session.crossed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, mut_eq, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rw [← hd, ← hj, ← hx, ← hy, ← ea, ← eb]
    refine spec_bind (Pₘ := fun f => IsZ f (if place.val = 0 then C[b.val]! else 0)) ?_ fun f hf => ?_
    · split
      · next q => step as ⟨a, e⟩; rw [if_pos (by simp [q]), e]; exact hc.get _
      · next q => rw [if_neg fun z => q (by scalar_tac)]; exact (spec_ok _).2 isZ_zero
    step as ⟨z, ez⟩
    have hz : IsZ z O[i.val]! := by
      have := ho.get! (i := i.val) (by omega); rwa [← same, getElem!_pos t.val i.val (by omega), ← ez] at this
    refine spec_bind (A.mul hz hw) fun z1 h1 => ?_
    step as ⟨z2, q2⟩; step as ⟨z3, q3⟩
    refine spec_bind (A.sub hf (q3 ▸ ha.get _)) fun z4 h4 => spec_bind (A.mul (q2 ▸ hc.get _) h4) fun z5 h5 => spec_bind (A.add h1 h5) fun z6 h6 => ?_
    step as ⟨z7, q7⟩; step as ⟨z8, q8⟩
    refine spec_bind (A.mul (q7 ▸ hc.get _) (q8 ▸ ha.get _)) fun z9 h9 => spec_bind (A.sub h6 h9) fun z10 h10 => ?_
    step as ⟨z11, q11⟩; step as ⟨z12, q12⟩
    refine spec_bind (A.mul (q11 ▸ hh.get _) (q12 ▸ hh.get _)) fun z13 h13 => spec_bind (A.sub h10 h13) fun z14 h14 => ?_
    step as ⟨u, back, hu, hback⟩
    refine ⟨_, z14, rfl, by simp [hback], h14.congr ?_⟩
    split <;> ring
  · intro it it' t e _ len all
    simp only [session.Session.crossed_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have lo := ho.length
    refine (spec_ok _).2 ⟨_, rfl, AreZ.of_get (by simp; omega) fun i hi => ?_⟩
    have := all i (by omega)
    rwa [getElem!_pos (List.mapIdx _ O) i (by simp; omega), List.getElem_mapIdx, ← getElem!_pos O i (by omega)]
variable [X : glaze_lasting_levers.Ext] {s : session.Session} {σ : Sess}
theorem phase_loop (n : Usize) (ph : alloc.vec.Vec I64) (v : alloc.vec.Vec zq.Zq) (hv : v.val = []) (hn : ph.val.length = n.val) (few : n.val ≤ 65536) :
    session.Session.crossed_loop0 ⟨0#usize, n⟩ ph v ⦃ r => AreZ r.val ((ph.val.map (·.val)).map Int.cast) ⦄ := by
  have := size32
  unfold session.Session.crossed_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec zq.Zq) => AreZ r.val (((ph.val.map (·.val)).map Int.cast).take k)) _ _ _ _ (by simp) (by simp [hv, AreZ]) ?_ ?_
  · intro i it it' r hi e h
    have lr : r.val.length = i.val := by have := h.length; simp at this; omega
    simp only [session.Session.crossed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨a, ha⟩; step as ⟨z, hz⟩
    refine spec_bind (secret_push _ _ _ (by omega)) fun u hu => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hu, List.take_add_one]
    simpa [show i.val < ph.val.length by omega, ← ha] using h.push hz
  · intro it it' r e h
    simp only [session.Session.crossed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp; omega)] at h⟩
omit A X in
theorem forward_length (v) : (forward v).length = v.length := each_length ..
omit A X in
theorem backward_length (v) : (backward v).length = v.length := each_length ..
theorem crossed_spec [R : Ring.Laws] [S : GlazeSamples.Load.Laws] {L l} (hl : IsLoaded L l) (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) (f : σ.plan.Fits)
    (hv : Ring.IsVectors s.vectors 32 σ.a) (la : σ.a.length = σ.plan.samples) (hw : AreZ s.weights.val σ.weights) (lw : σ.weights.length = σ.size)
    (hc : AreZ s.ct.val σ.ct) (lc : σ.ct.length = σ.plan.n) (hk : AreZ s.keyed.val σ.keyed) (lk : σ.keyed.length = σ.plan.n)
    (hh : s.phase.val.map (·.val) = σ.phase) (lh : σ.phase.length = σ.plan.n) :
    s.crossed L ⦃ r => AreZ r.val (crossed σ l) ∧ r.val.length = 256 * σ.plan.products.length ⦄ := by
  have fs := fits_small f; have pl : σ.pairs.place < σ.size := hp.2.2.2.2.1; have q := (PairsIs.at hp).2.1
  have l1 := hw.length; have l2 := hl.hat.1.length; have l3 := hl.hat.2
  have ep : twos s.plan.products.val = σ.plan.products := congrArg Plan.products hq
  have lp : s.plan.products.val.length = σ.plan.products.length := by simp [← ep, twos]
  have lph : s.phase.val.length = σ.plan.n := by rw [← lh, ← hh]; simp
  unfold session.Session.crossed crossed
  simp only [secret_deref, secret_new, secret_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  step as ⟨c, ec⟩
  have hc' : IsZ c σ.weights[σ.pairs.place]! := by rw [ec, ← q]; exact hw.get _
  refine spec_bind (S.form hl) fun fm e => ?_
  subst e
  refine spec_bind keyed_val fun k ek => ?_
  step as ⟨t, et, lt⟩
  have ht : AreZ t.val (l.hat.drop 8192) := by rw [et, ek]; exact hl.hat.1.drop _
  have e0 : Ring.pairs s.plan.products.deref.val = σ.plan.products := by rw [deref_val]; exact ep
  refine spec_bind (R.bilinear _ _ _ t _ _ hv ht (by simp [l3]) (by simp; omega) (by rw [e0, la]; exact fits_pairs f)) fun o ho => spec_bind (zq_vec_clone _) fun c1 e1 =>
    spec_bind (to_vec_val _ (fun _ => rfl) _) fun k1 e2 => spec_bind (phase_loop _ s.phase _ rfl (by simp) (by simp; omega)) fun p1 h1 => ?_
  rw [hh] at h1; rw [e0] at ho
  have lo : o.val.length = 256 * σ.plan.products.length := ho.length.trans (each_length ..)
  refine spec_bind (R.forward c1.slice σ.ct (show AreZ c1.val _ from e1 ▸ hc) (by omega) (by omega)) fun a ha =>
    spec_bind (R.forward k1.slice σ.keyed (show AreZ k1.val _ by simpa [e2] using hk) (by omega) (by omega)) fun b hb =>
    spec_bind (R.forward p1.slice _ h1 (by simp [lh]; omega) (by simp; omega)) fun d hd => ?_
  have := ha.length; have := hb.length; have := hd.length
  simp only [forward_length, List.length_map] at *
  refine spec_mono (cross_loop _ _ hc' _ ep (fits_pairs f) fs.1 o ⟨a⟩ ⟨b⟩ ⟨d⟩ ho ha hb hd (by simpa using lo) (by simp) (by show a.val.length = _; omega)
    (by show b.val.length = _; omega) (by show d.val.length = _; omega)) fun r hr => ?_
  rw [q] at hr; exact ⟨hr, by rw [hr.length, List.length_mapIdx]; exact each_length ..⟩

/-- The top bits and the kept residues of one product. -/
theorem tops_loop [T : Streams.Laws] [R : Ring.Laws] (bits : U32) (hb : bits.val ≤ 52) (x : Slice zq.Zq) {Y} (hx : AreZ x.val Y) (lY : Y.length = 256)
    (sent kept : alloc.vec.Vec U64) {K} (hk : Holding kept.val K) (ls : sent.val.length ≤ 2 ^ 20) (lk : K.length ≤ 2 ^ 20)
    (mask : alloc.vec.Vec moulin_mpc.ring.int192.I192) {M} (hm : mask.val.map big = M) (lm : M.length = 256) (sm : ∀ a ∈ mask.val, |big a| < 2 ^ 140) :
    session.Session.multiply_loop0_loop0 ⟨0#usize, glaze_lasting_samples.params.DEGREE⟩ bits sent kept x mask ⦃ r =>
      nats r.1.val = nats sent.val ++ (List.range 256).map (fun i => Ring.top (Y[i]! + (M[i]! : ℤ)) bits.val) ∧
      Holding r.2.val (K ++ (List.range 256).map fun i => (((Y[i]! + (M[i]! : ℤ) : ZQ).val - M[i]! : ℤ) : Fp)) ⦄ := by
  have := size32; have := Sums.degree_val; have l1 := hx.length
  have l3 : mask.val.length = 256 := by simpa [← hm] using lm
  unfold session.Session.multiply_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64 × alloc.vec.Vec U64) => nats r.1.val = nats sent.val ++ (List.range k).map (fun i => Ring.top (Y[i]! + (M[i]! : ℤ)) bits.val) ∧
      Holding r.2.val (K ++ (List.range k).map fun i => (((Y[i]! + (M[i]! : ℤ) : ZQ).val - M[i]! : ℤ) : Fp))) _ _ _ _ (by simp) (by simpa using hk) ?_ ?_
  · rintro i it it' ⟨r, u⟩ hi e ⟨h, g⟩
    have hi : i.val < 256 := by omega
    have lr : r.val.length ≤ 2 ^ 20 + 256 := by have := congrArg List.length h; simp [nats] at this; omega
    have lu : u.val.length ≤ 2 ^ 20 + 256 := by have := g.size_eq; simp at this; omega
    simp only [session.Session.multiply_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref]
    step as ⟨z, hz⟩; step as ⟨a, ha⟩
    have ea : big a = M[i.val]! := by rw [ha]; exact get_of_map hm _
    have sa := abs_lt.1 (sm _ (ha ▸ List.getElem_mem _))
    refine spec_bind (A.from_big a) fun z1 h1 => spec_bind (A.add (hz ▸ hx.get _) h1) fun pf hpf => spec_bind (R.top pf _ _ hpf hb) fun y hy =>
      spec_bind (push_val _ _ (by omega)) fun r' hr => spec_bind (A.value hpf) fun b hb' => ?_
    step as ⟨a', ha'⟩
    obtain rfl : a' = a := by rw [ha, ha']
    have lt := (val_lt (Y[i.val]! + (big a' : ℤ))).trans (show Q < 2 ^ 132 by norm_num [Q])
    refine spec_bind (MoulinUnaided.Ring.big_sub b a') fun d hd => spec_bind (T.mod_p d) fun f hf => spec_bind (secret_push _ _ _ (by omega)) fun u' hu => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, ← List.append_assoc, ← h, hr]
      simp only [nats, List.map_append, List.map_singleton, hy, ea]
    · rw [hu, List.range_succ, List.map_append, ← List.append_assoc]
      rw [hd, hb', wrap_eq (by clear * - lt sa; generalize ZMod.val _ = z at lt ⊢; rw [abs_lt]; omega), ea] at hf
      exact holding_push g hf
  · rintro it it' ⟨r, u⟩ e h
    simp only [session.Session.multiply_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [Sums.degree_val] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem products_loop [Streams.Laws] [W : Streams.Wide] [Class.Laws] [Ring.Laws] (m : Usize) (hp : PairsIs s.pairs σ.pairs) (hq : planOf s.plan = σ.plan) {d key} (hd : DrawsIs d key)
    (bits : U32) (hb : bits.val ≤ 52) (x : alloc.vec.Vec zq.Zq) {Y} (hx : AreZ x.val Y) (sent kept : alloc.vec.Vec U64) (e1 : sent.val = []) (e2 : kept.val = [])
    (few : m.val ≤ 640) (lY : Y.length = 256 * m.val) :
    Runs (session.Session.multiply_loop0 ⟨0#usize, m⟩ s.pairs s.plan.class s.plan.samples s.plan.products s.plan.last s.plan.groups s.load s.sid s.weighed s.stage s.draws
      s.vectors s.weights s.keyed s.rest s.ct s.phase s.slots s.products s.y s.z s.matrix s.early s.pads s.held s.tags s.keys s.verdict s.spent d bits x sent kept)
      ((List.range m.val).mapM fun e => σ.pairs.padQ "glaze-levers/product" [Glaze.two e, bytes s.weighed.val] ((Y.drop (256 * e)).take 256)) fun r padded =>
      let pm e i := (chain key "pm" e σ.kind.product.1 σ.kind.product.2 256)[i]!
      let whole e i : ZQ := (padded[e]!)[i]! + (pm e i : ℤ)
      nats r.1.val = each (256 * m.val) (fun e i => Ring.top (whole e i) bits.val) ∧ Holding r.2.val (each (256 * m.val) fun e i => (((whole e i).val - pm e i : ℤ) : Fp)) := by
  have := Sums.degree_val; have := size32
  unfold session.Session.multiply_loop0
  rw [List.range_eq_range']
  refine GlazeJoined.Pooled.Sn.runs_each _ _ (fun (r : alloc.vec.Vec zq.Zq × alloc.vec.Vec U64 × alloc.vec.Vec U64) (padded : List (List ZQ)) =>
      let pm e i := (chain key "pm" e σ.kind.product.1 σ.kind.product.2 256)[i]!
      let whole e i : ZQ := (padded[e]!)[i]! + (pm e i : ℤ)
      r.1.val.length = Y.length ∧ AreZ (r.1.val.drop (256 * padded.length)) (Y.drop (256 * padded.length)) ∧
      nats r.2.1.val = each (256 * padded.length) (fun e i => Ring.top (whole e i) bits.val) ∧
      Holding r.2.2.val (each (256 * padded.length) fun e i => (((whole e i).val - pm e i : ℤ) : Fp))) _ 0#usize m m.val (by simp) _
    ⟨hx.length, hx, by simp [e1, each, nats], by simp [e2, each, Holding, nats]⟩ ?_ ?_
  · rintro j it it' ⟨v, a, b⟩ t ej lt e ⟨h0, h1, h2, h3⟩
    have ej : j.val = t.length := by simpa using ej
    dsimp only at h0 h1 h2 h3
    simp only [session.Session.multiply_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_mut, lift]
    refine Runs.step ?_; step as ⟨i5, h5⟩
    refine Runs.step ?_; step as ⟨i6, h6⟩
    refine Runs.step (spec_mono (Usize.mul_spec (by rw [Sums.degree_val]; omega)) fun i7 h7 => ?_)
    rw [Sums.degree_val] at h5 h7
    obtain ⟨⟨u, back⟩, q, u1, u2, u3⟩ := spec_imp_exists (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨i5, i7⟩ v.slice (by show i5.val ≤ i7.val; omega)
      (by show i7.val ≤ v.val.length; omega))
    have q' : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice zq.Zq) v ⟨i5, i7⟩ = ok (u, fun t => ⟨back t⟩) := by
      simp only [alloc.vec.Vec.index_mut, q, bind_tc_ok, pure]
    simp only [q', bind_tc_ok, Std.uncurry_apply_pair]
    dsimp only at u1 u2 u3
    have hu : AreZ u.val ((Y.drop (256 * j.val)).take 256) := by
      rw [u1, List.slice, show i7.val - i5.val = 256 by omega, h5, ej]; exact h1.take _
    have two : parts (Array.make 2#usize [(core.num.U16.to_le_bytes (UScalar.cast .U16 j)).to_slice, s.weighed.to_slice]).to_slice.val = [Glaze.two j.val, bytes s.weighed.val] := by
      simp [parts, Glaze.two_bytes]
    rw [← two, ← bind_pure (Pairs.padQ _ _ _ _)]
    refine Runs.bind (W.add_zero_q _ u hp (words _ (by simp)) ⟨by simp, by simp⟩ hu (by simp)) fun o y _ ⟨ho, ly⟩ => Runs.some ?_
    have ly : y.length = 256 := by rw [ly]; simp; omega
    refine spec_bind (constants_spec (s := s) hq) fun c ⟨_, _, _, _, _, pc, _⟩ => spec_bind (W.chain j _ hd (spells "pm" (by simp)) pc (by omega)) fun mask ⟨hm, sm⟩ => ?_
    rw [Sums.degree_val] at hm
    refine spec_bind (tops_loop bits hb o ho ly a b h3 (by rw [nats_len h2, each_length]; omega) (by rw [each_length]; omega) mask hm (chain_length ..)
      fun z hz => (sm z hz).trans_lt (kind_sizes σ.plan.cls).2.2.1) fun ⟨a', b'⟩ ⟨g1, g2⟩ => ?_
    have old (k) (hk : k < t.length) : (t ++ [y])[k]! = t[k]! := by simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk]
    have new : (t ++ [y])[t.length]! = y := by simp
    have lo : o.val.length = 256 := ho.length.trans ly
    have lv : v.slice.val.length = Y.length := h0
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · show (back o).val.length = _
      rw [u3]; simpa using lv
    · show AreZ ((back o).val.drop _) _
      rw [u3, Slice.setSlice!_val, GlazeLasting.Many.setSlice_eq _ _ _ (by omega), List.length_append, List.length_singleton, ← List.append_assoc,
        List.drop_left' (by simp; omega), show i5.val + o.val.length = 256 * t.length + 256 by omega, Nat.mul_succ, ← List.drop_drop, ← List.drop_drop]
      exact h1.drop _
    · rw [List.length_append, List.length_singleton, each_succ, new, each_congr fun k hk i => by rw [old k hk], g1, h2, ej]
    · rw [List.length_append, List.length_singleton, each_succ, new, each_congr fun k hk i => by rw [old k hk]]
      rw [ej] at g2; exact g2
  · rintro it it' ⟨v, a, b⟩ t e lt h
    simp only [session.Session.multiply_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, lt ▸ h.2.2⟩
omit A X in
theorem slots_loop (n : Usize) (pairs : alloc.vec.Vec _) {ps m} (hp : twos pairs.val = ps) (inside : ∀ y ∈ ps, y.1 < m ∧ y.2 < m) (few : m ≤ 256)
    (slots kept : alloc.vec.Vec U64) {S K : List Fp} (hs : Holding slots.val S) (hk : Holding kept.val K) (lS : S.length = 256 * m) (lK : K.length = n.val)
    (l0 : n.val = 256 * ps.length) : session.Session.multiply_loop1 ⟨0#usize, n⟩ pairs slots kept ⦃ r =>
      Holding r.val (each (256 * ps.length) fun e i => K[256 * e + i]! + S[256 * ps[e]!.1 + i]! * S[256 * ps[e]!.2 + i]!) ⦄ := by
  have l1 := hs.size_eq; have l2 := hk.size_eq
  unfold session.Session.multiply_loop1
  refine set_loop (fun v : alloc.vec.Vec U64 => v.val) (fun k x => Word x (K[k]! + S[256 * ps[k / 256]!.1 + k % 256]! * S[256 * ps[k / 256]!.2 + k % 256]!))
    (fun _ => True) _ _ _ (by omega) trivial ?_ ?_
  · intro i it it' t hi e _ len same
    obtain ⟨d, j, e1, e2, hd, hj⟩ := div_at i
    obtain ⟨p, x, y, e3, e4, e5, hx, hy, sx, sy⟩ := pair_at hp inside d (by omega)
    obtain ⟨_, a, e6, e7, ea⟩ := place_at x j (by omega) (by omega)
    obtain ⟨_, b, e8, e9, eb⟩ := place_at y j (by omega) (by omega)
    simp only [session.Session.multiply_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, mut_eq, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    rw [← hd, ← hj, ← hx, ← hy, ← ea, ← eb]
    step as ⟨f, hf⟩; step as ⟨f1, h1⟩; step as ⟨f2, h2⟩
    have wf : Word f K[i.val]! := by rw [hf, ← getElem!_pos t.val i.val (by omega), same, getElem!_pos kept.val i.val (by omega)]; exact word_at hk _
    refine spec_bind (MoulinUnaided.fp_mul (h1 ▸ word_at hs _) (h2 ▸ word_at hs _)) fun u hu => spec_bind (MoulinUnaided.fp_add wf hu) fun v hv => ?_
    step as ⟨_, back, _, hback⟩
    exact ⟨_, v, rfl, by simp [hback], hv⟩
  · intro it it' t e _ len all
    simp only [session.Session.multiply_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, holding_of (by omega) fun i hi => by dsimp only; rw [Nat.div_add_mod]; exact all i (by omega)⟩

variable (w : Words64)
include w
theorem multiply_law [T : Streams.Laws] [Streams.Wide] [Class.Laws] [R : Ring.Laws] [GlazeSamples.Load.Laws] (B : GlazeSamples.Bits) {L l} (h : SessionIs s σ) (hl : IsLoaded L l) :
    Runs (s.multiply L) (multiply σ l).run fun r => Goes σ 7 (fun v x => bytes v.val = x ∧ x.length = σ.plan.sentBits σ.size) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have fs := fits_small f.plan; have wd := widths sz.1 sz.2
  have ep : twos s.plan.products.val = σ.plan.products := congrArg Plan.products h.plan
  have lp : s.plan.products.len.val = σ.plan.products.length := by simp [← ep, twos]
  unfold session.Session.multiply multiply
  refine turn_gate h.numbers.2.1 6#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => ?_
  have st : σ.stage = 6 := st
  simp only [ended, secret_deref, secret_new, secret_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine Runs.step ?_
  step as ⟨a, ha⟩
  refine gate (spec_mono (passed_spec (s := ended s) h.pairs h.numbers.1 hl a σ.failed (by rw [← h.verdict.2, ha, getElem!_pos s.verdict.val 1 (by scalar_tac)])) fun _ => alike_of)
    (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ pq _ => Runs.step ?_
  step as ⟨b, hb⟩
  refine gate (check_alike _ _ (by rw [← h.verdict.1, getElem!_pos s.verdict.val 0 (by scalar_tac), ← hb]; simp; scalar_tac))
    (fun e _ => by simp [residual_err, stopped h.plan]) fun _ _ oq _ => ?_
  refine gate (due_alike h.draws) (fun e _ => by simp [residual_err, stopped h.plan]) fun d key _ hd => ?_
  have ph := f.phase (by omega)
  refine Runs.step (spec_mono (T.len h.pairs) fun k hk => Runs.step (spec_mono (carry_bits_spec k (hk ▸ sz.1) (hk ▸ sz.2) B) fun bits eb => ?_))
  rw [show k.val = σ.size from hk] at eb
  refine Runs.step (spec_mono (crossed_spec (s := { ended s with draws := none }) hl h.pairs h.plan f.plan h.vectors f.vectors h.residues.1 f.lasting.1
    h.residues.2.2.2.1 (ph.2.2 (by omega)) h.residues.2.1 f.lasting.2.1 h.integers.1 ph.1) fun x ⟨hx, lx⟩ => ?_)
  have lX := hx.length
  refine Runs.step (spec_mono (R.backward x.slice _ hx (by omega) (by omega)) fun u hu => ?_)
  rw [go_opt, ← lp, ← h.names.2]
  refine Runs.bind (products_loop (s := { ended s with draws := none }) _ h.pairs h.plan hd bits (by omega) ⟨u⟩ hu _ _ rfl rfl (by omega) (by rw [backward_length]; omega))
    fun ⟨sent, kept⟩ padded _ ⟨g1, g2⟩ => Runs.some ?_
  dsimp only at g1 g2
  rw [lp] at g1 g2 ⊢; rw [eb] at g1
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (GlazeLasting.Ring.slots_each (s := kept.slice) g2 (by rw [each_length]; simp)) fun k2 g3 => ?_
  have lk : k2.val.length = 256 * σ.plan.products.length := by rw [g3.size_eq, GlazeLasting.Ring.slotsOf_length, each_length]
  refine spec_bind (slots_loop _ _ ep (fits_pairs f.plan) fs.1 _ ⟨k2⟩ h.slots.1 g3 (by have := f.lasting.2.2.1; omega) (by simpa using g3.size_eq.symm) (by simpa using lk)) fun k3 g4 => ?_
  simp only [ct.open_slice, bind_tc_ok]
  refine spec_bind (elements_spec _ _ (by omega)) fun v hv => ?_
  rw [lp, eb] at hv
  obtain ⟨fine, len, top⟩ := fine_form w (n := σ.plan.products.length) (b := cb σ.size) (by omega) (by omega)
  have ⟨c1, c2, _⟩ : v.count.val = 256 * σ.plan.products.length ∧ v.bits.val = cb σ.size ∧ v.modulus.val = 0 := by simpa [formOf] using hv
  have := size32
  refine spec_bind (MoulinUnaided.Wire.write_words (hv ▸ fine) (by omega) _ (by rw [deref_val, nats_len g1, each_length, c1]) ?_ (by rw [hv, len]; simp; omega)) fun out ho => (spec_ok _).2 ?_
  · intro z hz
    rw [deref_val, g1] at hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    rw [c2]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm Q]; exact Nat.mul_lt_mul_of_pos_left (val_lt _) (by positivity))
  exact went ⟨by rw [ho, c2, deref_val, g1]; rfl, by rw [pack_length, each_length]; exact len⟩
    { h with names := ⟨h.names.1, rfl⟩, numbers := ⟨h.numbers.1, rfl, h.numbers.2.2⟩, draws := .none, integers := ⟨rfl, h.integers.2⟩, slots := ⟨h.slots.1, g4⟩
             residues := ⟨h.residues.1, h.residues.2.1, h.residues.2.2.1, .nil, h.residues.2.2.2.2⟩, fine :=
      { f with tags := by simpa [st, Sess.size] using f.tags, keys := by simpa [st, Sess.size] using f.keys, phase := nofun, z := by simpa [st] using f.z
               verdict := nofun, products := fun _ => by dsimp only; exact each_length ..
               cleared := fun _ => ⟨by unfold Sess.passed at pq; split at pq; (· cases pq); next c => simpa [pq] using c, Session.need_ok oq⟩ } }
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

end Refine.GlazeLevers.Session
