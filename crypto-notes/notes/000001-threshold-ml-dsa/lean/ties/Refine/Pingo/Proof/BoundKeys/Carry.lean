import Refine.Pingo.Statement.BoundKeys
import Refine.Pingo.Proof.Keys
/-! # The carried sum -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open ControlFlow
open Coin (Row)
open List (range ofFn)
namespace BoundKeys
open Kg
open Rp Rs
variable [Keys]
theorem add_spec (p : Polys) (lp : p.val.length = 11) (good : Bool) (v : Slice I64) (lv : v.val.length = 2816) : ramp.carry.add p good v ⦃ y => y.val.length = 2816 ∧
    ∀ c < 2816, (y.val[c]!).val = ((v.val[c]!).val + if good then get p.val (c / 256) (c % 256) else 0).bmod (2 ^ 64) ⦄ := by
  obtain ⟨keep, e, hk⟩ : ∃ keep, core.num.I64.wrapping_neg (IScalar.cast_fromBool .I64 good) = ok keep ∧ ∀ x : I64, (x &&& keep).val = if good then x.val else 0 := by
    refine ⟨_, rfl, fun x => ?_⟩
    cases good
    · show (x.bv &&& -(0#64)).toInt = 0; simp
    · show (x.bv &&& -(1#64)).toInt = x.bv.toInt
      rw [show -(1#64) = BitVec.allOnes 64 by decide, BitVec.and_allOnes]
  unfold ramp.carry.add ramp.carry.add_loop
  simp only [lift, bind_tc_ok, Kg.size_eq]
  rw [show pingo.core.hint.black_box (IScalar.cast_fromBool .I64 good) = ok (IScalar.cast_fromBool .I64 good) from rfl, bind_tc_ok, e, bind_tc_ok]
  refine index_loop _ (fun n (y : Slice I64) => y.val.length = 2816 ∧ ∀ c < 2816, (y.val[c]!).val =
    if c < n then ((v.val[c]!).val + if good then get p.val (c / 256) (c % 256) else 0).bmod (2 ^ 64) else (v.val[c]!).val) _ _ _ _ (by simp) ⟨lv, by simp⟩ ?_ ?_
  · rintro c it it' y hc e ⟨h1, h2⟩
    simp only [ramp.carry.add_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have hc : c.val < 2816 := hc
    step with Sto.sget y c (by omega) as ⟨x, ex⟩
    step as ⟨j, ej⟩; step as ⟨t, et⟩
    step with Sto.sget p j (by omega) as ⟨a, ea⟩
    step with Sto.aget a t (by simp; omega) as ⟨u, eu⟩
    step as ⟨w, ew⟩
    refine ⟨_, rfl, by simpa [ew] using h1, fun b hb' => ?_⟩
    rw [ew, Slice.set_val_eq, Sto.bang_set _ _ _ _ (by omega)]
    split
    · next q =>
      have w : (IScalar.cast .I64 u).val = u.val := by scalar_tac
      rw [q, if_pos (by omega), core.num.I64.wrapping_add_val_eq, hk, w, ex, h2 c hc, if_neg (show ¬ c.val < c.val by omega), eu, ea, ej, et]; rfl
    · rw [h2 b hb']; simp only [show b < c.val + 1 ↔ b < c.val by omega]
  · rintro it it' y e ⟨h1, h2⟩
    simp only [ramp.carry.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, fun c hc => by simpa [hc] using h2 c hc⟩
theorem drawn_eq (s b o) : ramp.carry.drawn s b o = ramp.drawn s b o := by
  simp only [ramp.carry.drawn, ramp.drawn, ct.open, bind_tc_ok]
variable {ρ : Row} (k : Keyed ρ)
/-- v holds S plus the pieces of the holders l. -/
def Sums (v : List I64) (S : ℕ → ℤ) (l : List ℕ) : Prop := v.length = 2816 ∧ ∀ c < 2816, (v[c]!).val = S c + (l.map fun w => pc k w (c / 256) (c % 256)).sum
theorem sum_le (h : ρ ∈ Coin.rows.take 10) (l : List ℕ) (j t) : |(l.map fun w => pc k w j t).sum| ≤ l.length * 2 ^ 20 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (abs_add_le ..).trans (add_le_add ih (pc_le k h a j t))
theorem drew (h : ρ ∈ Coin.rows.take 10) {w g out} (hw : w ∈ k.held) (d : Draws (rampOf ρ).piece (pieceFlow k w) g out) (j t) (hj : j < 11) (ht : t < 256) :
    (if g then get out j t else 0) = pc k w j t := by
  obtain ⟨V, -, rfl⟩ := (mem_held k h).1 hw
  have pf : k.piece V = Rime.gaussianSample ((rampOf ρ).piece.1, 1) ((rampOf ρ).piece.2, 1)
      fun n => fix 136 (read (pieceFlow k (word V.1ᶜ)) (136 * n) 136) := by rw [pieceFlow, word_compl]; rfl
  obtain ⟨-, d1, -, d2⟩ := d
  rw [← pf] at d1 d2
  rw [pc_word, show k.draw.piece V = (k.piece V).getD 0 by simp only [Keyed.draw]]
  rcases e : k.piece V with _ | x <;> rw [e] at d1 d2
  · rw [if_neg (by simpa using d1)]; simp
  · rw [if_pos (by simpa using d1)]; exact held_pair (d2 x rfl) hj ht
theorem carry_spec {d g} (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g)) (hw : Words64) (sid salt : Digest) (hs : bytes sid.val = k.sid)
    (ht : bytes salt.val = k.salt) (H : Slice U64) (seeds : Slice U8) (hH : ∀ x ∈ H.val, x.val ∈ k.held) (hb : bytes seeds.val = (nats H.val).flatMap k.seed)
    (hl : ∀ H ∈ k.held, (k.seed H).length = 32) (lH : H.val.length ≤ 16) (v : Slice I64) (S) (hv : Sums k v.val S []) (bS : ∀ c < 2816, |S c| ≤ 2 ^ 50) :
    ramp.carry.Ramp.carry g sid salt H seeds v ⦃ r y => r = .Ok () ∧ Sums k y.val S (nats H.val) ⦄ := by
  have r := is_ramp h hg
  obtain ⟨s1, s2, s3, -⟩ := sizes_of ρ h.2
  have LA := Rn.LANES_val
  have nm : Named (Rust.toStr "pingo/key-piece") "pingo/key-piece" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  have ln : (nats H.val).length = H.val.length := by simp [nats]
  unfold ramp.carry.Ramp.carry
  step with Four.new_spec nm as ⟨lab, hlab⟩
  step with Gauss.blocks_spec r.piece as ⟨n, hn⟩
  step as ⟨i, ei⟩
  step with Mem.room_spec (core.clone.CloneArray 136#usize core.clone.CloneU8) _ i _ (clone_array _ _ fun _ => rfl) as ⟨z, _, eqz, hz⟩
  have lz : z.val.val.length = 1280 := by rw [hz, List.length_replicate, ei, hn, LA]
  simp only [eqz, branch_ok, zeroize.Zeroizing.new, bind_tc_ok, Dr.L_eq, Dr.K_eq]
  step as ⟨i3, e3⟩
  step with zeros_spec (core.clone.CloneArray 256#usize core.clone.CloneI32) _ i3 (clone_array _ _ fun _ => rfl) as ⟨p, hp⟩
  have lp : p.val.length = 11 := by rw [hp, List.length_replicate]; simpa using e3
  simp only [core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default]
  rw [if_neg (by simp [stream.LANES]), bind_tc_ok]
  refine spec_bind (Pₘ := fun y : Slice I64 => Sums k y.val S (nats H.val)) ?_ fun y hy => (spec_ok _).2 ⟨rfl, hy⟩
  unfold ramp.carry.Ramp.carry_loop0
  refine Sq.step_loop _ (fun a (x : Slice I64 × Nc.Blocks × zeroize.Zeroizing Input × zeroize.Zeroizing (alloc.vec.Vec Poly)) =>
    Sums k x.1.val S ((nats H.val).take a) ∧ x.2.1.val.val.length = 1280 ∧ x.2.2.2.val.val.length = 11) _ _ _ _ _ (by omega) (by simp) ⟨hv, lz, lp⟩ ?_ ?_
  · rintro a it it' ⟨o, bl, x, pc'⟩ ha e ⟨q1, q2, q3⟩
    dsimp only at q1 q2 q3
    have ha : a.val < H.val.length := by simpa using ha
    simp only [ramp.carry.Ramp.carry_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
    step as ⟨i2, e2⟩
    step as ⟨u, eu⟩
    have vu : u.val = min 4 (H.val.length - a.val) := by rw [eu, core.cmp.impls.OrdUsize.min_val, LA, e2]; simp
    refine spec_bind (load_loop k g.n r.n s3 sid salt hs ht H seeds hH hb hl a u (by omega) (by omega) x) fun x' hx => ?_
    step with Four.labelled_spec hlab nm.2.1 nm.2.2 x'.val as ⟨f, hf⟩
    refine spec_bind (squeeze_spec (laws hw) n hn _ q2 f _ hf) ?_
    rintro ⟨f', rows⟩ ⟨w1, w2⟩
    refine spec_bind (Pₘ := fun y => Sums k y.1.val S ((nats H.val).take (a.val + u.val)) ∧ y.2.val.val.length = 11) ?_ ?_
    · unfold ramp.carry.Ramp.carry_loop0_loop1
      refine index_loop _ (fun l (y : Slice I64 × zeroize.Zeroizing (alloc.vec.Vec Poly)) => Sums k y.1.val S ((nats H.val).take (a.val + l)) ∧ y.2.val.val.length = 11)
        _ _ _ _ (by simp) ⟨q1, q3⟩ ?_ ?_
      · rintro l it it' ⟨o, t⟩ hl' e ⟨p1, p2⟩
        dsimp only at p1 p2
        simp only [ramp.carry.Ramp.carry_loop0_loop1.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, alloc.vec.Vec.deref_mut, drawn_eq]
        have big := @usize_big
        step with Usize.mul_spec (x := l) (y := n) (by rw [hn]; omega) as ⟨i11, e11⟩
        step as ⟨i12, e12⟩
        step with Usize.mul_spec (x := i12) (y := n) (by rw [hn]; omega) as ⟨i13, e13⟩
        rw [hn] at e11 e13
        simp only [alloc.vec.Vec.index]
        refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i11, i13⟩ rows (show i11.val ≤ i13.val by omega) (by show i13.val ≤ rows.val.length; omega)) ?_
        rintro t1 ⟨t2, t3⟩
        dsimp only at t2 t3
        have mem : (H.val[a.val + l.val]!).val ∈ k.held := hH _ (Sto.bang_mem (by omega))
        refine spec_bind (drawn_spec r.piece (pieceFlow k (H.val[a.val + l.val]!).val) t1 (by simp at t3; omega) (fun j hj => by
          rw [t2, Dr.slice_get _ _ _ _ (by omega) (by omega), ← hx l hl', e11, mul_comm]; exact w2 l (by omega) j hj) _ p2) ?_
        rintro ⟨g1, t'⟩ dr
        simp only [uncurry_apply_pair]
        refine spec_bind (add_spec _ (by rw [deref_val]; exact dr.1) g1 o p1.1) fun o' ⟨o1, o2⟩ => (spec_ok _).2 ⟨_, rfl, ⟨o1, fun c hc => ?_⟩, dr.1⟩
        have tk : (nats H.val).take (a.val + (l.val + 1)) = (nats H.val).take (a.val + l.val) ++ [(H.val[a.val + l.val]!).val] := by
          rw [← add_assoc, List.take_succ_eq_append_getElem (by omega), getElem!_pos H.val _ (by omega)]; simp [nats]
        have b1 := abs_le.1 (sum_le k h.2 ((nats H.val).take (a.val + (l.val + 1))) (c / 256) (c % 256))
        have b2 := abs_le.1 (bS c hc)
        have b3 : ((nats H.val).take (a.val + (l.val + 1))).length ≤ 16 := (List.length_take_le' ..).trans (by omega)
        rw [o2 c hc, p1.2 c hc, deref_val]
        erw [drew k h.2 mem dr _ _ (by omega) (by omega)]
        rw [tk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at b1 ⊢
        rw [tk] at b3
        rw [add_assoc]
        exact Int.bmod_eq_of_le (by omega) (by omega)
      · rintro it it' ⟨o, t⟩ e q
        simp only [ramp.carry.Ramp.carry_loop0_loop1.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, q⟩
    · rintro ⟨o', t⟩ ⟨p1, p2⟩
      have : min (a.val + stream.LANES.val) H.len.val = a.val + u.val := by simp [LA]; omega
      exact (spec_ok _).2 ⟨_, rfl, this ▸ p1, w1, p2⟩
  · rintro it it' ⟨o, bl, x, t⟩ e ⟨q1, -⟩
    simp only [ramp.carry.Ramp.carry_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ln])] at q1⟩

end BoundKeys
end Refine.Pingo
