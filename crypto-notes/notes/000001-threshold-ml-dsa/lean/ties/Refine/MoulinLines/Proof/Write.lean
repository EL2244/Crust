import Refine.MoulinLines.Proof.Calls
import Refine.MoulinLines.Proof.Terms
/-! # The classes and the factors of q parallel lines -/
noncomputable section
namespace Refine.MoulinLines.Factor
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

variable {D : profile.Profile} {M : Profile} {first : Fin 3 → M.Line} {N : Source M.Public M.Secret M.attempts}
theorem profile_eta (D : profile.Profile) : (⟨D.prime, D.levels, D.directions, D.mixed, D.counts, D.weights, D.lengths,
    D.own_short, D.own_long, D.attempts, D.variance, D.noise⟩ : profile.Profile) = D := rfl
/-- A small multiple of a value and a sum do not wrap. -/
theorem own_add (w : U64) {x s : U64} {a : Fp} (hx : Fp1 x a) (hw : w.val ≤ 40) (hs : s.val ≤ 128 * 12 * P) :
    ((core.num.U64.wrapping_add (core.num.U64.wrapping_mul w x) s).val : Fp) = w.val * a + s.val := by
  have hx' : x.val < 16476570255361 := hx.1
  have hs' : s.val ≤ 128 * 12 * 16476570255361 := hs
  have m : w.val * x.val ≤ 40 * 16476570255361 := Nat.mul_le_mul hw hx'.le
  have size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, size, Nat.mod_eq_of_lt (a := _ * _) (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.cast_add, Nat.cast_mul, hx.2]
variable (L : Layout D M first N) (G : Good M first)
include L G

/-- The classes of the q lines of direction a and offset b. -/
theorem kinds_spec (kinds : alloc.vec.Vec Usize) (a b : Usize) (hk : kinds.val.length = M.q) (ha : a.val < directions M)
    (hb : b.val < M.q) : sums.factors_loop0_loop0_loop0 ⟨0#usize, D.prime⟩ D.prime D.levels D.directions D.mixed D.counts
      D.weights D.lengths D.own_short D.own_long D.attempts D.variance D.noise kinds a b ⦃ r =>
      nats r.val = (List.range M.q).map fun c => classAt M first (M.q ^ 2 * a.val + (M.q * b.val + c)) ⦄ := by
  have hq := L.sized.prime
  have q8 := G.q
  unfold sums.factors_loop0_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => s.val.length = M.q ∧
    ∀ j < k, s.val[j]!.val = classAt M first (M.q ^ 2 * a.val + (M.q * b.val + j))) _ _ _ _ (by simp) ⟨hk, by simp⟩ ?_ ?_
  · rintro c it it' s hc e ⟨len, hs⟩
    rw [hq] at hc
    have lt := place_lt hb hc
    have cap : M.q ^ 2 < 2 ^ 16 := by nlinarith
    unfold sums.factors_loop0_loop0_loop0.body
    simp only [e, bind_tc_ok, profile_eta]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step with L.kind a j ha as ⟨k, hk⟩
    step as ⟨x, back, hx, hback⟩
    refine ⟨_, rfl, by simp [hback, len], fun u hu => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, getElem!_pos (s.val.set _ _) _ (by simp; omega), List.getElem_set]
    split
    · rw [hk, hj, hi, hq, ‹c.val = u›]
    · rw [← hs u (by omega), getElem!_pos s.val]
  · rintro it it' s e ⟨len, hs⟩
    unfold sums.factors_loop0_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [nats, len]) fun i h1 h2 => ?_⟩
    have hi : i < s.val.length := by simpa [nats] using h1
    simpa [nats, getElem!_pos s.val i hi] using hs i (by omega)

variable (y : Slice U8) (e : Slice U64)
/-- Both vectors hold their factors at the lines with places below m. -/
def Both (M : Profile) (y : Slice U8) (e : Slice U64) (m : ℕ) (s t : alloc.vec.Vec U64) : Prop :=
  Filled M (short M (publicOf M (bytes y.val)) (vals e.val)) m s.val ∧
    Filled M (long M (publicOf M (bytes y.val)) (vals e.val)) m t.val
/-- The words v hold the sums of the q lines of direction a and offset b over the levels from lo to hi. -/
def Summed (first : Fin 3 → M.Line) (y : Slice U8) (e : Slice U64) (a b lo hi : ℕ) (v : List U64) : Prop :=
  v.length = M.q ∧ ∀ c < M.q, v[c]!.val ≤ 128 * 12 * P ∧ (v[c]!.val : Fp) = ∑ k ∈ Ico lo hi,
    term M first (bytes y.val) (vals e.val) (classAt M first (M.q ^ 2 * a + (M.q * b + c))) a b c k

/-- The factors of the kept lines of direction a and offset b are written to their places. -/
theorem write_spec (scale : U64) (s t near far : alloc.vec.Vec U64) (kinds : alloc.vec.Vec Usize) (a b : Usize)
    (he : outerAt M ≤ e.length) (hr : Reduced e.val) (hs : Fp1 scale 4⁻¹) (ha : a.val < directions M) (hb : b.val < M.q)
    (hk : nats kinds.val = (List.range M.q).map fun c => classAt M first (M.q ^ 2 * a.val + (M.q * b.val + c)))
    (hn : Summed first y e a.val b.val 0 4 near.val) (hf : Summed first y e a.val b.val 4 M.length far.val)
    (h : Both M y e (M.q ^ 2 * a.val + M.q * b.val) s t) :
    sums.factors_loop0_loop0_loop1 ⟨0#usize, D.prime⟩ D.prime D.levels D.directions D.mixed D.counts D.weights D.lengths
      D.own_short D.own_long D.attempts D.variance D.noise e scale s t kinds a b near far ⦃ r =>
      Both M y e (M.q ^ 2 * a.val + M.q * (b.val + 1)) r.1 r.2 ⦄ := by
  obtain ⟨hq, -, -, -, points, -, second, -⟩ := L.sized
  have q8 := G.q
  have klen : kinds.val.length = M.q := by simpa [nats] using congrArg List.length hk
  unfold sums.factors_loop0_loop0_loop1
  refine index_loop _ (fun c (x : alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
    Both M y e (M.q ^ 2 * a.val + (M.q * b.val + c)) x.1 x.2) _ _ _ _ (by simp) h ?_ ?_
  · rintro c it it' ⟨s, t⟩ hc en h
    rw [hq] at hc
    have lt := place_lt hb hc
    have cap : M.q ^ 2 < 2 ^ 16 := by nlinarith
    have nlen := hn.1
    have flen := hf.1
    unfold sums.factors_loop0_loop0_loop1.body
    simp only [en, bind_tc_ok, profile_eta, secret_deref, secret_deref_mut, moulin_core.field.Fp.value, Std.lift]
    step as ⟨κ, hκ⟩
    have eκ : κ.val = classAt M first (M.q ^ 2 * a.val + (M.q * b.val + c.val)) := by
      simpa [nats, hκ] using List.getElem_of_eq hk (i := c.val) (by simpa [nats, klen] using hc)
    have kept := G.kept (m := M.q ^ 2 * a.val + (M.q * b.val + c.val)) (by nlinarith)
    have three : κ < profile.KINDS ↔ κ.val < 3 := by unfold profile.KINDS; rfl
    rw [← eκ, ← three] at kept
    split
    · obtain ⟨l, hl⟩ := kept.1 ‹_›
      have out : pointCount M + 2 * M.lines ≤ e.val.length := he
      have top := e.property
      have ll := l.isLt
      have slen := h.1.1
      have tlen := h.2.1
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      step with L.place a j ha as ⟨u, hu, _⟩
      have eu : u.val = l := hu l (by rw [hl, hj, hi, hq])
      step with points as ⟨p, hp⟩
      step as ⟨p1, hp1⟩
      step as ⟨x, hx⟩
      step with second as ⟨o, ho⟩
      step as ⟨o1, ho1⟩
      step as ⟨z, hz⟩
      have fx : Fp1 x (vals e.val (pointCount M + l)) := by rw [← hp, ← eu, ← hp1, hx]; exact hr.fps.get _
      have fz : Fp1 z (vals e.val (pointCount M + M.lines + l)) := by rw [← ho, ← eu, ← ho1, hz]; exact hr.fps.get _
      step as ⟨n, en⟩
      step with Circ.reduce_spec as ⟨v, hv⟩
      step with Circ.mul_spec _ _ _ _ hs hv as ⟨w, hw⟩
      step as ⟨_, back, _, hback⟩
      step as ⟨f, ef⟩
      step with Circ.reduce_spec as ⟨v', hv'⟩
      step as ⟨_, back', _, hback'⟩
      have hn := hn.2 c.val hc
      have hf := hf.2 c.val hc
      rw [getElem!_pos _ _ (by omega), ← en] at hn
      rw [getElem!_pos _ _ (by omega), ← ef] at hf
      obtain ⟨-, e1, e2, -⟩ := L.numbers
      have small := G.own
      rw [own_add _ fx (by omega) hn.1, hn.2, e1] at hw
      rw [own_add _ fz (by omega) hf.1, hf.2, ← Int.cast_natCast, e2] at hv'
      refine ⟨_, rfl, ?_, ?_⟩
      · rw [hback, alloc.vec.Vec.set_val_eq, eu]
        exact h.1.set hl (by rwa [short_eq G hb hc hl])
      · rw [hback', alloc.vec.Vec.set_val_eq, eu]
        exact h.2.set hl (by rwa [long_eq G hb hc hl])
    · exact (spec_ok _).2 ⟨_, rfl, h.1.skip (mt kept.2 ‹_›), h.2.skip (mt kept.2 ‹_›)⟩
  · rintro it it' ⟨s, t⟩ en h
    unfold sums.factors_loop0_loop0_loop1.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hq, ← Nat.mul_succ] at h⟩
end Refine.MoulinLines.Factor
