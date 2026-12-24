import Refine.Frazil.Proof.Commit.Spread
import Refine.Frazil.Proof.Commit.Chains
import Refine.MoulinCore.Proof.Gauss.DrawWord
import Refine.SeedEngine.Proof.Fq
import Refine.SeedEngine.Proof.Hash
import Refine.MoulinCore.Proof.Sponge.Math
/-! # Noise and the terms of a piece -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.SeedEngine.Proof Finset
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served

namespace Commit
theorem first_spec {m n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (hn : n ≤ 64) (x : Slice U64) (k len i : Usize) (cols : Array (Array U64 8#usize) 8#usize)
    (y : GR m n) (hk : k.val = m) (hc : ∀ d < m, Gr.el m (genG m n) cols.val[d]!.val = y * genG m n ^ d) (hx : x.val.length = m * len.val)
    (hi : i.val < len.val) : commit.first x (k, len) i cols ⦃ r => r.val % 2 ^ n = prG m n (y * laneG m n len.val x.val i.val) ⦄ := by
  have hb := hm.bounds
  have two : (2 : Zn n) ^ 64 = 0 := Gr.two_pow_zero (two_pow_Z n) hn
  have := x.property
  unfold commit.first commit.first_loop
  refine spec_mono (index_loop _ (fun t (r : U64) => (r.val : Zn n) = ∑ d ∈ range t, ((x.val[d * len.val + i.val]!).val : Zn n) *
    (cols.val[d]!.val[0]!).val) (fun r : U64 => (r.val : Zn n) = ∑ d ∈ range m, ((x.val[d * len.val + i.val]!).val : Zn n) *
    (cols.val[d]!.val[0]!).val) _ _ _ (by simp) (by simp) ?_ ?_) fun r this => ?_
  · intro d it it' s hd nx hs
    have := Gr.plane_le (m := m) (count := len.val) (hk ▸ hd)
    simp only [commit.first_loop.body, nx, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    step as ⟨c, hc'⟩
    rw [Gr.aget cols d (by simp; omega), bind_tc_ok, Gr.aget _ 0#usize (by simp), bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [Gr.add64 two, Gr.mul64 two, hs, sum_range_succ, hc', ← ha, ← hb', getElem!_pos x.val b.val]; rfl
  · intro it it' s nx hs
    simp only [commit.first_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨s, rfl, hk ▸ hs⟩
  · rw [Gr.laneG_eq, Gr.pt, ← Gr.by_columns hc, prG, coordsG]
    have key := coordsOn_get (monic_G hm n) (degree_G hm h1)
      (fun c => ∑ d ∈ range m, (x.val[d * len.val + i.val]!).val * (cols.val[d]!.val[c]!).val) (i := 0) (by omega)
    simp only [along, Nat.cast_sum, Nat.cast_mul] at key
    refine ((ZMod.natCast_eq_natCast_iff' _ _ _).1 ?_).trans key.symm
    rw [this]; push_cast; rfl
/-- pr is linear over the integers. -/
theorem prG_mul {m n : ℕ} (hm : Degree m) (h1 : 1 ≤ n) (y : GR m n) (k : ℕ) : prG m n (k * y) = prG m n y * k % 2 ^ n := by
  have hb := hm.bounds
  have e := (galois_holds n h1).2.2.2.2.2.2 m hm |>.2.1 y
  have key := coordsOn_get (monic_G hm n) (degree_G hm h1) (fun c => (coordsG m n y)[c]! * k) (i := 0) (by omega)
  refine Eq.trans ?_ key
  rw [prG, coordsG]
  congr 2
  conv_lhs => rw [← e]
  simp only [along, mul_sum, Nat.cast_mul]
  exact sum_congr rfl fun _ _ => by rw [genG]; ring

theorem rounded_spec (a : U64) (e : I64) (n : Usize) (h1 : 16 ≤ n.val) (h2 : n.val ≤ 19) (he : |e.val| < 2 ^ 45) :
    commit.rounded a e n ⦃ r => r.val < q ∧ (r.val : Fq) = rounding n.val (a.val % 2 ^ n.val) e.val ⦄ := by
  have lt : a.val % 2 ^ n.val < 2 ^ 19 := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by omega) h2)
  have he := abs_lt.1 he
  unfold commit.rounded
  refine spec_bind (inG_holds.1 n (by omega)) fun m hm => ?_
  simp only [lift, bind_tc_ok]
  generalize hc : UScalar.hcast IScalarTy.I64 _ = c
  have ec : c.val = 8380417 * (a.val % 2 ^ n.val : ℕ) := by
    have : (core.num.U64.wrapping_mul (a &&& m) (UScalar.cast .U64 mldsa.ring.Q)).val = a.val % 2 ^ n.val * 8380417 := by
      rw [core.num.U64.wrapping_mul_val_eq, Scalar.and_low hm, U32.cast_U64_val_eq, Refine.Mldsa.Q_val, Refine.Mldsa.size64]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← hc, UScalar.hcast_val_eq, this]
    generalize a.val % 2 ^ n.val = b at lt
    rw [Int.bmod_eq_of_le] <;> simp <;> omega
  step as ⟨k, hk⟩
  step as ⟨h, hh⟩
  have pw : (2 : ℤ) ^ k.val ≤ 2 ^ 18 := pow_le_pow_right₀ (by norm_num) (by omega)
  have pos : (0 : ℤ) < 2 ^ k.val := by positivity
  have eh : h.val = 2 ^ k.val := by
    rw [hh, Int.shiftLeft_eq, one_mul, Int.bmod_eq_of_le] <;> simp [I64.size, I64.numBits] <;> omega
  generalize hs : core.num.I64.wrapping_add (core.num.I64.wrapping_add c e) h = s
  have es : s.val = 8380417 * (a.val % 2 ^ n.val : ℕ) + e.val + 2 ^ k.val := by
    have one : (core.num.I64.wrapping_add c e).val = c.val + e.val := by
      rw [core.num.I64.wrapping_add_val_eq, Int.bmod_eq_of_le] <;> simp [IScalar.size, IScalarTy.numBits] <;> omega
    rw [← hs, core.num.I64.wrapping_add_val_eq, one, Int.bmod_eq_of_le, ec, eh] <;> simp [IScalar.size, IScalarTy.numBits] <;> omega
  step as ⟨z, hz⟩
  have ez : z.val = rounding n.val (a.val % 2 ^ n.val) e.val := by
    rw [hz, Scalar.shr_eq, es, rounding, hk]; rfl
  have zb : z.val.natAbs < 2 ^ 50 := by
    rw [hz, Scalar.shr_eq]
    refine (Int.natAbs_ediv_le_natAbs ..).trans_lt ?_
    omega
  refine spec_mono (Refine.Mldsa.reduce_signed_spec z zb) fun r hr => ⟨?_, ?_⟩
  · have : z.val % (8380417 : ℕ) < 8380417 := Int.emod_lt_of_pos _ (by norm_num)
    have hr : (r.val : ℤ) = z.val % (8380417 : ℕ) := hr
    show _ < 8380417
    omega
  · rw [← ez, ← Int.cast_natCast, hr]; exact ZMod.intCast_mod ..

theorem mul_le (a b : U32) (ha : a.val ≤ q) (hb : b.val < q) : mldsa.ring.mul a b ⦃ r => r.val < q ∧ (r.val : Fq) = a.val * b.val ⦄ := by
  have hx : a.val * b.val ≤ 8380417 * 8380417 := Nat.mul_le_mul ha hb.le
  unfold mldsa.ring.mul
  simp only [lift, bind_tc_ok]
  have e : (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)).val = a.val * b.val := by
    rw [core.num.U64.wrapping_mul_val_eq, U32.cast_U64_val_eq, U32.cast_U64_val_eq, Refine.Mldsa.size64]; omega
  refine spec_mono (Refine.Mldsa.reduce_spec _ (by omega)) fun r hr => ?_
  rw [hr, e]
  exact ⟨Nat.mod_lt _ q_pos, by rw [ZMod.natCast_mod, Nat.cast_mul]⟩

/-- The terms of piece k, after c terms, for the noise N. -/
def pieceTerms (sh : Share) (x : items.Nonce) (a attempt : ℕ) (v : List ℕ) (N : ℕ → ℤ) (k c : ℕ) : List ℕ :=
  (placesOf sh.group.profile a k).mapIdx fun d i => (term sh x a (panel sh.group.profile a attempt k) v i (N (c + d))).val
theorem pieceTerms_length {sh x a attempt v N k c} :
    (pieceTerms sh x a attempt v N k c).length = (placesOf sh.group.profile a k).length := by simp [pieceTerms]
theorem pieceTerms_lt {sh x a attempt v N k c} : ∀ y ∈ pieceTerms sh x a attempt v N k c, y < q := fun y hy => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  simp only [pieceTerms, List.getElem_mapIdx]
  exact ZMod.val_lt _
/-- What the terms of part a of an attempt read: the nonce, the points v and the noise N. -/
structure Inputs (sh : Share) (x : items.Nonce) (a : ℕ) (wire : List U32) (drawn : List I64) (N : ℕ → ℤ) : Prop where
  words : Words64
  row : Served sh.group.profile
  me : sh.me.val < sh.group.profile.n.val
  part : a < 2
  slot : x.slot.val < sh.group.profile.slots.val
  points : (x.x.val[a]!).val.length = deg sh.group.profile * places a
  wire : wire.length = places a ∧ Low wire
  noise : (∀ i < drawn.length, (drawn[i]!).val = N i) ∧ ∀ i, |N i| < 2 ^ 45

theorem piece_spec {N} (sh : Share) (x : items.Nonce) (attempt a k : Usize) (wire : Slice U32) (drawn : Slice I64) (out : alloc.vec.Vec U32)
    (h : Inputs sh x a.val wire.val drawn.val N) (hx : attempt.val < 2 ^ 32) (hk : k.val < sh.group.profile.n.val)
    (ho : out.val.length + (placesOf sh.group.profile a.val k.val).length ≤ drawn.val.length) :
    commit.piece sh (x, attempt, a) k (wire, drawn) out ⦃ r =>
      nats r.val = nats out.val ++ pieceTerms sh x a.val attempt.val (nats wire.val) N k.val out.val.length ⦄ := by
  have hp := h.row
  have big := View.most h.words
  have sz := hp.sizes
  have dg := hp.degree
  have ha := h.part
  have me := h.me
  have rb := ringBits_le sh.group.profile
  have nb : 16 ≤ ringBits sh.group.profile a.val ∧ ringBits sh.group.profile a.val ≤ 19 := by
    obtain e | e : a.val = 0 ∨ a.val = 1 := by omega
    all_goals rw [e]; omega
  have c := cut_succ hp (places a.val) k.val
  have t := cut_top hp (places a.val) (show k.val + 1 ≤ sh.group.profile.n.val by omega)
  have dl := drawn.property
  unfold commit.piece
  step with small_on hp.toTabled as ⟨e, he⟩
  step with ring_spec _ a ha as ⟨n, hn⟩
  step with scale_spec _ a as ⟨s, hs⟩
  step with panel_all h.words a attempt k hp ha (by omega) (by omega) as ⟨U, hU⟩
  step with slot_on x.slot hp.toTabled h.slot as ⟨z, hz, hz'⟩
  refine spec_bind (Gr.lagrange_spec (n := n.val) (by omega) he sh.group.profile.n.val U sh.me z (by omega) (hU ▸ panel_under hp ..) hz'.1 me (by omega))
    fun y ⟨_, hy⟩ => ?_
  refine spec_bind (Gr.columns_spec (Gr.root_gr _ (show n.val ≤ 64 by omega)) he y) fun cols ⟨_, hc, _⟩ => ?_
  rw [hy, hz, hU] at hc
  rw [fixed_eq, bind_tc_ok]
  have am : (if decide (Fixed sh.group.profile) = true then do
      let among ← lift (U &&& sh.group.profile.signers)
      ok (sh.group.profile, among) else ok (sh.group.profile, U) : Result (Profile × U32)) ⦃ r => r.1 = sh.group.profile ∧
      r.2.val = if Fixed sh.group.profile then U.val &&& sh.group.profile.signers.val else U.val ⦄ := by
    by_cases c : Fixed sh.group.profile <;> simp [c, lift]
  refine spec_bind am ?_
  rintro ⟨_, among⟩ ⟨rfl, ea⟩
  dsimp only at ea
  rw [uncurry_apply_pair]
  refine spec_bind (signs_all _ sh.me (by omega)) fun b hb => ?_
  have lg : (if b = true then seed_engine.fq.lagrange among sh.me else ok 0#u32) ⦃ l => IsQ l (muWeight sh.group.profile U.val sh.me.val) ⦄ := by
    unfold muWeight
    split <;> rename_i c
    · refine spec_mono (lagrangeQ_spec among sh.me (by omega)) fun l hl => ?_
      rw [ea] at hl
      by_cases e : Fixed sh.group.profile
      · rwa [if_pos e, if_pos (hb.1 c e), ← if_pos (t := U.val &&& _) (e := U.val) e]
      · rwa [if_neg e] at hl ⊢
    · have e : Fixed sh.group.profile ∧ ¬ sh.group.profile.signers.val.testBit sh.me.val := by simpa using mt hb.2 c
      rw [if_pos e.1, if_neg e.2]
      exact (spec_ok _).2 ⟨by decide, by simp [res]⟩
  refine spec_bind lg fun l hl => ?_
  have wt : (if a = 0#usize then mldsa.ring.sub 0#u32 l else ok l) ⦃ w => w.val ≤ q ∧
      (w.val : Fq) = (if a.val = 0 then -1 else 1) * muWeight sh.group.profile U.val sh.me.val ⦄ := by
    split
    · refine spec_mono (Refine.Mldsa.sub_spec 0#u32 l (by decide) hl.1) fun w hw => ⟨hw.1.le, ?_⟩
      rw [if_pos (by scalar_tac), ← hl.2]
      exact hw.2.trans (by simp [res])
    · refine (spec_ok _).2 ⟨hl.1.le, ?_⟩
      rw [if_neg (by scalar_tac), one_mul]; exact hl.2
  refine spec_bind wt fun w ⟨hw, ew⟩ => ?_
  refine spec_bind (Proof.piece_on a k hp.toTabled ha (by omega)) fun ⟨u, v⟩ ⟨hu, hv⟩ => ?_
  rw [Gr.aget x.x a (by simpa using ha), bind_tc_ok, uncurry_apply_pair]
  unfold commit.piece_loop
  rw [placesOf_length] at ho
  let F (d : ℕ) : ℕ := (term sh x a.val (panel sh.group.profile a.val attempt.val k.val) (nats wire.val) (u.val + d) (N (out.val.length + d))).val
  refine spec_mono (index_loop _ (fun i (r : alloc.vec.Vec U32) => u.val ≤ i ∧ nats r.val = nats out.val ++ (List.range (i - u.val)).map F)
    (fun r : alloc.vec.Vec U32 => nats r.val = nats out.val ++ (List.range (v.val - u.val)).map F) _ _ _ (by omega) ⟨le_rfl, by simp⟩ ?_ ?_) fun r hr => ?_
  · intro i it it' r hi nx ⟨lo, hr⟩
    have lr : r.val.length = out.val.length + (i.val - u.val) := by simpa using congrArg List.length hr
    have lw := h.wire.1
    simp only [commit.piece_loop.body, nx, bind_tc_ok, lift]
    step with Proof.places_spec a ha as ⟨len, hlen⟩
    refine spec_bind (first_spec dg.1 (n := n.val) (by omega) (by omega) _ e.m len i cols _ he.2.1 hc (by rw [deref_val, hlen]; exact h.points)
      (by omega)) fun f hf => ?_
    step as ⟨d, hd⟩
    have ed : d.val = N (out.val.length + (i.val - u.val)) := by
      rw [← lr, ← h.noise.1 _ (by omega), hd, getElem!_pos]; rfl
    refine spec_bind (rounded_spec _ d n (by omega) (by omega) (ed ▸ h.noise.2 _)) fun g ⟨g1, g2⟩ => ?_
    step as ⟨b, hb⟩
    have eb : b = wire.val[i.val]! := by rw [hb, getElem!_pos]
    refine spec_bind (mul_le w b hw (eb ▸ h.wire.2 _)) fun m ⟨m1, m2⟩ => ?_
    refine spec_bind (Refine.Mldsa.add_spec g m g1 m1) fun o ⟨o1, o2⟩ => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [hr', nats_append, hr, show i.val + 1 - u.val = i.val - u.val + 1 by omega, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    show [o.val] = [_]
    congr 1
    have share : (core.num.U64.wrapping_mul f s).val % 2 ^ n.val =
        ringShare sh x a.val (panel sh.group.profile a.val attempt.val k.val) i.val := by
      rw [core.num.U64.wrapping_mul_val_eq, Refine.Mldsa.size64, Nat.mod_mod_of_dvd _ (by
        rw [show 18446744073709551616 = 2 ^ 64 by norm_num]; exact pow_dvd_pow 2 (by omega)), ← Nat.mod_mul_mod, hf, hs,
        ← prG_mul dg.1 (by omega), ringShare, deref_val, hlen, ← hn]
      congr 1; ring
    have : (o.val : Fq) = term sh x a.val (panel sh.group.profile a.val attempt.val k.val) (nats wire.val) i.val
        (N (out.val.length + (i.val - u.val))) := by
      refine o2.trans ?_
      rw [term, ← hn, ← share, ← ed, ← g2, ← hU, ← ew, Gr.nats_at, ← eb, ← m2]
    simp only [F]
    rw [show u.val + (i.val - u.val) = i.val by omega, ← this, ZMod.val_natCast, Nat.mod_eq_of_lt o1]
  · intro it it' r nx hr
    simp only [commit.piece_loop.body, nx, bind_tc_ok, spec_ok]
    exact ⟨r, rfl, hr.2⟩
  · rw [hr]
    congr 1
    refine List.ext_getElem (by rw [pieceTerms_length, placesOf_length]; simp [hu, hv]) fun i _ _ => ?_
    simp [pieceTerms, placesOf, F, hu]

theorem noise_lt {p : Profile} (hp : Served p) {a : ℕ} (ha : a < 2) (seed : Bytes) (i : ℕ) (kid : Bytes := []) : |noiseAt p seed a i kid| < 2 ^ 45 := by
  have := (chain_small hp.toTabled ha).2
  exact (Refine.Moulin.Draw.gaOf_le ..).trans_lt (by exact_mod_cast this)
variable [X : Ext]
theorem draw_spec {aes} (hX : Real X aes) (p : Profile) (a count : Usize) (seed : Digest) (hp : Served p) (ha : a.val < 2) :
    commit.draw p a count seed ⦃ v => ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (noiseAt p (bytes seed.val) a.val) ⦄ := by
  have pn := hp.panels_le a.val ha
  have ch := hp.late_eq
  have small := chain_small hp.toTabled ha
  have label : moulin_core.hash.labelled (Rust.toStr "core/seed") = text "moulin-core/seed" := by
    have : bytes (Rust.toStr "core/seed").val = text "core/seed" := toStr_text ⟨by decide +kernel, by decide +kernel⟩
    rw [moulin_core.hash.labelled, moulin_core.hash.spelled, this]
    decide +kernel
  have enc (l : List Bytes) : moulin_core.encoded l = l.flatMap Fips204.Keccak.encodeString := by
    rw [show Fips204.Keccak.encodeString = fun s => moulin_core.encoded [s] from funext Refine.MoulinCore.Keccak.encodeString_eq]
    simp only [moulin_core.encoded_form, List.flatMap_singleton]
  unfold commit.draw
  simp only [lift, bind_tc_ok, moulin_core.hash.seeded, label, enc]
  have e0 := usize_cast_u64 a
  step as ⟨f, hf⟩
  step as ⟨f1, hf1⟩
  step as ⟨f2, hf2⟩
  step as ⟨f3, hf3⟩
  step as ⟨t, ht⟩
  have et : t.val = panelSize p a.val := by rw [panelSize, Gr.nats_at, ht, getElem!_pos]
  step as ⟨h, hh⟩
  refine spec_bind (noise_spec p a h hp ha (by rw [hh, et])) fun g hg => ?_
  have w : Refine.Moulin.Draw.weightsOf g = _root_.Moulin.Sampler.weights (noiseChain p a.val).1 (noiseChain p a.val).2 := by rw [← hg]; rfl
  have d : g.draws.val = (noiseChain p a.val).1 := by rw [← hg]
  refine spec_mono (Refine.Moulin.Draw.sample_spec _ g count (t := fun l => oracle "moulin-core/seed"
    ([bytes seed.val, [], le 8 (4 * a.val + l)].flatMap Fips204.Keccak.encodeString)) (fun j hj => ?_) (by omega) (by rw [w]; omega))
    fun v hv => by rw [hv, w]; rfl
  have hj : j < 4 := by simpa using hj
  rw [e0] at hf
  interval_cases j <;> simp [Array.make, moulin_core.hash.opened, oracle, hf, hf1, hf2, hf3, Std.Array.empty] <;>
    exact congrArg (fun Y : moulin_core.Ext => Y.g _ _) hX.hashes
theorem draw_named_spec {aes} (hX : Real X aes) (G : Group) (a count : Usize) (seed : Digest) (hp : Served G.profile) (ha : a.val < 2) :
    commit.draw_named G a count seed ⦃ v => ints (show alloc.vec.Vec I64 from v).val =
      (List.range count.val).map (noiseAt G.profile (bytes seed.val) a.val · (bytes G.kid.val)) ⦄ := by
  have pn := hp.panels_le a.val ha
  have ch := hp.late_eq
  have small := chain_small hp.toTabled ha
  have label : moulin_core.hash.labelled (Rust.toStr "core/seed") = text "moulin-core/seed" := by
    have : bytes (Rust.toStr "core/seed").val = text "core/seed" := toStr_text ⟨by decide +kernel, by decide +kernel⟩
    rw [moulin_core.hash.labelled, moulin_core.hash.spelled, this]
    decide +kernel
  have enc (l : List Bytes) : moulin_core.encoded l = l.flatMap Fips204.Keccak.encodeString := by
    rw [show Fips204.Keccak.encodeString = fun s => moulin_core.encoded [s] from funext Refine.MoulinCore.Keccak.encodeString_eq]
    simp only [moulin_core.encoded_form, List.flatMap_singleton]
  unfold commit.draw_named
  simp only [lift, bind_tc_ok, moulin_core.hash.seeded, label, enc]
  have e0 := usize_cast_u64 a
  step as ⟨f, hf⟩
  step as ⟨t, ht⟩
  step as ⟨f1, hf1⟩
  step as ⟨f2, hf2⟩
  step as ⟨f3, hf3⟩
  have et : t.val = panelSize G.profile a.val := by rw [panelSize, Gr.nats_at, ht, getElem!_pos]
  step as ⟨h, hh⟩
  refine spec_bind (noise_spec G.profile a h hp ha (by rw [hh, et])) fun g hg => ?_
  have w : Refine.Moulin.Draw.weightsOf g = _root_.Moulin.Sampler.weights (noiseChain G.profile a.val).1 (noiseChain G.profile a.val).2 := by rw [← hg]; rfl
  have d : g.draws.val = (noiseChain G.profile a.val).1 := by rw [← hg]
  refine spec_mono (Refine.Moulin.Draw.sample_spec _ g count (t := fun l => oracle "moulin-core/seed"
    ([bytes seed.val, bytes G.kid.val, le 8 (4 * a.val + l)].flatMap Fips204.Keccak.encodeString)) (fun j hj => ?_) (by omega) (by rw [w]; omega))
    fun v hv => by rw [hv, w]; rfl
  have hj : j < 4 := by simpa using hj
  rw [e0] at hf
  interval_cases j <;> simp [Array.make, moulin_core.hash.opened, oracle, hf, hf1, hf2, hf3, Std.Array.empty] <;>
    exact congrArg (fun Y : moulin_core.Ext => Y.g _ _) hX.hashes
omit X in
/-- The noise of a part, on streams that name kid if the key is sealed. -/
def noiseOf (sh : Share) (seed : Bytes) (a i : ℕ) : ℤ := noiseAt sh.group.profile seed a i (if Guarded sh.group.profile then bytes sh.group.kid.val else [])
theorem drawn_spec {aes} (hX : Real X aes) (sh : Share) (a count : Usize) (seed : Digest) (hp : Served sh.group.profile) (ha : a.val < 2) :
    (if decide (Guarded sh.group.profile) = true then commit.draw_named sh.group a count seed else commit.draw sh.group.profile a count seed) ⦃ v =>
      ints (show alloc.vec.Vec I64 from v).val = (List.range count.val).map (noiseOf sh (bytes seed.val) a.val) ⦄ := by
  unfold noiseOf
  by_cases c : Guarded sh.group.profile <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true]
  exacts [draw_named_spec hX _ a count seed hp ha, draw_spec hX _ a count seed hp ha]
end Commit

end Refine.Frazil.Proof
