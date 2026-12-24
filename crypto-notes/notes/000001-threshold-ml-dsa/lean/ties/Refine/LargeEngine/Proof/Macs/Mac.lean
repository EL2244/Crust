import Refine.LargeEngine.Statement.Macs
import Refine.LargeEngine.Proof.Keys.Base
/-! # MACs toward and from all others, the chain and the streams of pads -/
noncomputable section
namespace Refine.LargeEngine.Proof.Pairs
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.keys (Keys Salt Request)
open large_engine.list (Part)
open seed_engine (Abort)
open Common (Bytes)
open Calls
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable [W : Fact Words64]

theorem xorAll_snoc (l : List Bytes) (y : Bytes) : xorAll (l ++ [y]) = xorBytes (xorAll l) y := by simp [xorAll]
theorem mac_spec (k : Keys) (use : U8) (g : Digest) (a b : Usize) (w : U64) (hk : Fit k) (ha : a.val < k.terms.n.val)
    (hb : b.val < k.terms.n.val) (h : a = k.me ∨ b = k.me) :
    macs.mac k use g (a, b) w ⦃ r => bytes r.val = macOn k use.val (bytes g.val) a.val b.val ⦄ := by
  have := umax; have := hk.terms.small; have := hk.pairs
  have h' : a.val = k.me.val ∨ b.val = k.me.val := h.imp (congrArg _) (congrArg _)
  have : k.me.val ≤ a.val + b.val ∧ a.val + b.val - k.me.val < k.terms.n.val := by omega
  unfold macs.mac
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨p, hp⟩
  step as ⟨r⟩
  step as ⟨o, ho⟩
  subst ho
  simp only [lift, bind_tc_ok]
  step as ⟨e, he⟩
  step as ⟨x, hx⟩
  have one : (UScalar.cast_fromBool .U8 (decide ¬false = true)).val = 1 := by simp
  step as ⟨x', hx'⟩
  step as ⟨y, hy⟩
  step as ⟨y', hy'⟩
  refine spec_mono (short_spec _ _ _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  have ex : x' = x := UScalar.eq_of_val_eq (by rw [hx', one, one_mul])
  have ey : y' = y := UScalar.eq_of_val_eq (by rw [hy', one, one_mul])
  have ee : e.val = [x, y] := by
    obtain ⟨u, v, c⟩ := List.length_eq_two.1 e.property
    simp [hx, hy, c]
  rw [hr, macOn, hp, pair_at, hj, hi, ← he, ee, ex, ey, le_one]
  simp [joined, parts, Array.make]

theorem put_macs_spec (k : Keys) (use : U8) (g : Digest) (out : alloc.vec.Vec U8) (w : U64) (hk : Fit k) (h : out.val.length < 2 ^ 60) :
    macs.put_macs k use g out w ⦃ r => bytes r.val = bytes out.val ++ macsTo k use.val (bytes g.val) ⦄ := by
  have := umax; have := hk.terms.small; have := hk.me
  have L : macs.put_macs_loop ⟨0#usize, k.terms.n⟩ k.terms.n k.terms.f k.terms.slots k.terms.base k.terms.numbers k.me k.«name» k.holders
      k.pairs k.groups use g out w ⦃ r => out.val.length ≤ r.val.length ∧ bytes r.val = bytes out.val ++ macsTo k use.val (bytes g.val) ⦄ := by
    unfold macs.put_macs_loop
    refine index_loop _ (fun i (x : alloc.vec.Vec U8) => out.val.length ≤ x.val.length ∧ x.val.length ≤ out.val.length + 32 * i ∧
      bytes x.val = bytes out.val ++ (others i k.me.val).flatMap (macOn k use.val (bytes g.val) k.me.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro l it it' x hl e ⟨h1, h2, h3⟩
      simp only [macs.put_macs_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      split <;> rename_i c
      · have c : l.val ≠ k.me.val := by scalar_tac
        step with mac_spec k use g k.me l w hk hk.me hl (.inl rfl) as ⟨m, hm⟩
        step with extend_spec x m.to_slice (by simp; omega) as ⟨y, hy⟩
        refine ⟨_, rfl, by simp [hy]; omega, by simp [hy]; omega, ?_⟩
        rw [hy, bytes_append, h3, others_succ, if_neg c, to_slice_val, hm]; simp
      · have c : l.val = k.me.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, h1, by omega, by rw [h3, others_succ, if_pos c, List.append_nil]⟩
    · rintro it it' x e ⟨h1, -, h3⟩
      simp only [macs.put_macs_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩
  unfold macs.put_macs
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  subst ho
  step with L as ⟨r, h1, h2⟩
  step as ⟨s, hs⟩
  step
  exact h2

theorem holds_inner (want one : zeroize.Zeroizing (Array U8 32#usize)) : macs.holds_loop0_loop0 ⟨0#usize, 32#usize⟩ want one ⦃ r =>
    bytes r.val.val = xorBytes (bytes want.val.val) (bytes one.val.val) ⦄ := by
  unfold macs.holds_loop0_loop0
  refine index_loop _ (fun i (x : zeroize.Zeroizing (Array U8 32#usize)) => Xored i want.val.val one.val.val x.val.val) _ _ _ _ (by simp)
    (Xored.zero _ _) ?_ ?_
  · intro i it it' x hi e h
    simp only [macs.holds_loop0_loop0.body, e, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_⟩
    rw [hc, Array.set_val_eq]
    exact h.step (by simpa using hi) (by rw [ha, hb, getElem!_pos, getElem!_pos])
  · intro it it' x e h
    simp only [macs.holds_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.done want.val.property one.val.property⟩
theorem holds_spec (k : Keys) (use : U8) (g : Digest) (sum : Slice U8) (w : U64) (hk : Fit k) :
    macs.holds k use g sum w ⦃ r => (r = true ↔ bytes sum.val = macsFrom k use.val (bytes g.val)) ⦄ := by
  have L (z : zeroize.Zeroizing (Array U8 32#usize)) (hz : bytes z.val.val = zeros 32) :
      macs.holds_loop0 ⟨0#usize, k.terms.n⟩ k.terms.n k.terms.f k.terms.slots k.terms.base k.terms.numbers k.me k.«name» k.holders
      k.pairs k.groups use g w z ⦃ r => bytes r.val.val = macsFrom k use.val (bytes g.val) ⦄ := by
    unfold macs.holds_loop0
    refine index_loop _ (fun i (x : zeroize.Zeroizing (Array U8 32#usize)) =>
      bytes x.val.val = xorAll ((others i k.me.val).map fun l => macOn k use.val (bytes g.val) l k.me.val)) _ _ _ _ (by simp) hz ?_ ?_
    · rintro l it it' x hl e h
      simp only [macs.holds_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.new]
      split <;> rename_i c
      · have c : l.val ≠ k.me.val := by scalar_tac
        step with mac_spec k use g l k.me w hk hl hk.me (.inr rfl) as ⟨m, hm⟩
        step with holds_inner as ⟨y, hy⟩
        exact ⟨_, rfl, by rw [hy, h, hm, others_succ, if_neg c, List.map_append, List.map_singleton, xorAll_snoc]⟩
      · have c : l.val = k.me.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, by rw [h, others_succ, if_pos c, List.append_nil]⟩
    · rintro it it' x e h
      simp only [macs.holds_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  unfold macs.holds
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, full_slice]
  step with L ⟨Array.repeat 32#usize 0#u8⟩ (zero_bytes _) as ⟨r, hr⟩
  refine spec_mono (same_spec _ _) fun b hb => ?_
  rw [hb, ← hr, bytes_inj, to_slice_val, eq_comm]

omit W in
theorem chain_spec (r : Usize) (g : Digest) (b : Slice U8) :
    macs.chain r g b ⦃ d => bytes d.val = chained r.val (bytes g.val) (bytes b.val) ⦄ := by
  simp only [macs.chain, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun d h => ?_
  rw [h, chained, ← le_two_cast]; simp [joined, parts, Array.make]
omit W in
theorem list_name_spec (which : U8) (g : Digest) : macs.list_name which g ⦃ d => bytes d.val = listName which.val (bytes g.val) ⦄ := by
  simp only [macs.list_name, lift, bind_tc_ok]
  refine spec_mono (digest_spec _ _ ⟨by decide +kernel, by decide +kernel⟩) fun d h => ?_
  rw [h, listName, le_one]; simp [joined, parts, Array.make]

theorem pads_spec (k : Keys) (r : Usize) (g : Digest) (hk : Fit k) : macs.pads k r g ⦃ st => AreFrom st.val (padsOf k r.val (bytes g.val)) ⦄ := by
  have := umax; have := hk.terms.small; have := hk.pairs
  unfold macs.pads macs.pads_loop
  refine index_loop _ (fun i (x : alloc.vec.Vec mldsa.keccak.Stream) => AreFrom x.val ((List.range i).map fun l =>
    (prf (pairAt k l) "large-engine/pad" (le 2 r.val ++ bytes g.val ++ both k.terms k.me.val l), 0))) _ _ _ _ (by simp) .nil ?_ ?_
  · intro l it it' x hl e h
    have lx : x.val.length = l.val := by simpa using h.length_eq
    simp only [macs.pads_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with Calls.Terms.ends_spec k.terms a b as ⟨t, ht⟩
    step as ⟨p, hp⟩
    step with prf_spec p "large-engine/pad" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨s, hs⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, List.range_succ, List.map_append]
    refine List.rel_append h (.cons ?_ .nil)
    have ea : a.val = min k.me.val l.val := by rw [ha]; simp
    have eb : b.val = max k.me.val l.val := by rw [hb]; simp
    rw [hp, pair_at] at hs
    beta_reduce
    rw [both, ← ea, ← eb, ← ht, ← le_two_cast]
    simpa [From, joined, parts, Array.make] using hs
  · intro it it' x e h
    simp only [macs.pads_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.LargeEngine.Proof.Pairs
