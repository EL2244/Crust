import Refine.Pingo.Proof.Steps.Answer.Respond
import Refine.Pingo.Proof.Keys.Image
import Refine.Pingo.Proof.Keys.Compare
/-! # Round 3 -/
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
namespace Kg
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
variable {ρ : Row} {k : keygen.KeyGen} {s : Run ρ}

/-- 2816 words that hold the integers F modulo 2^32. -/
def Words (v : List U32) (F : ℕ → ℤ) : Prop := v.length = 2816 ∧ ∀ c < 2816, ((v[c]!).val : ℤ) % 2 ^ 32 = F c % 2 ^ 32
theorem Words.set {v F} (h : Words v F) (c : ℕ) (hc : c < 2816) (y : U32) (z : ℤ) (e : (y.val : ℤ) % 2 ^ 32 = z % 2 ^ 32) : Words (v.set c y) (Function.update F c z) := by
  refine ⟨by simp [h.1], fun d hd => ?_⟩
  rw [Sto.bang_set _ _ _ _ (by rw [h.1]; exact hc)]
  split
  · rename_i g; rw [g, Function.update_self]; exact e
  · rw [Function.update_of_ne ‹_›]; exact h.2 d hd
theorem Words.congr {v F G} (h : Words v F) (e : ∀ c < 2816, F c = G c) : Words v G := ⟨h.1, fun c hc => e c hc ▸ h.2 c hc⟩
theorem lift_loop (x : Slice I64) (l : List ℤ) (hx : ints x.val = l) (ll : l.length = 2816) (hb : ∀ c ∈ x.val, |c.val| < 2 ^ 45) (step : U32)
    (hs : step.val < Common.q ∧ (step.val : Fq) = (1024 : Fq)⁻¹) (a b) (ha : Words a.val.val 0) (hb' : Has b.val.val 11 0) :
    keygen.KeyGen.contribute_loop0 ⟨0#usize, 2816#usize⟩ x step a b ⦃ a b => Words a.val.val (l[·]!) ∧ Has b.val.val 11 fun c => (l[c]! : ℤ) * (1024 : Fq)⁻¹ ⦄ := by
  have lx : x.val.length = 2816 := by rw [← ll, ← hx]; simp [ints]
  unfold keygen.KeyGen.contribute_loop0
  generalize (1024 : Fq)⁻¹ = u at *
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U32) × zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) =>
    Words y.1.val.val (fun c => if c < n then l[c]! else 0) ∧ Has y.2.val.val 11 fun c => if c < n then (l[c]! : ℤ) * u else 0) _ _ _ _ (by simp)
    ⟨ha.congr (by simp), hb'.congr (by simp)⟩ ?_ ?_
  · rintro c it it' ⟨a, b⟩ hc e ⟨q1, q2⟩
    have hc : c.val < 2816 := hc
    simp only [keygen.KeyGen.contribute_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨v, hv⟩
    have ev : v.val = l[c.val]! := by rw [hv, ← hx, getElem!_pos _ c.val (by simp [ints]; omega)]; simp [ints]
    refine spec_bind (umut a.val c (by rw [q1.1]; exact hc)) ?_
    rintro ⟨_, back⟩ ⟨-, h1⟩
    simp only [uncurry_apply_pair]
    step as ⟨v', hv'⟩
    obtain rfl : v = v' := hv.trans hv'.symm
    have := hb v (hv ▸ List.getElem_mem _)
    step with Mldsa.reduce_signed_spec v (by rw [abs_lt] at this; omega) as ⟨r, hr⟩
    have r1 : r.val < Common.q := by have := Int.emod_lt_of_pos v.val (show (0 : ℤ) < Fips204.q by decide); rw [← hr] at this; exact_mod_cast this
    step with Mldsa.mul_spec r step r1 hs.1 as ⟨w, w1, w2⟩
    step as ⟨j, hj⟩
    refine spec_bind (umut b.val j (by rw [q2.1]; omega)) ?_
    rintro ⟨_, back2⟩ ⟨rfl, h2⟩
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step as ⟨p, hp⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [h1]
      refine (q1.set c.val hc _ l[c.val]! (by rw [IScalar.hcast_val_eq, ev]; simp only [UScalarTy.numBits]; omega)).congr fun d _ => ?_
      by_cases g : d = c.val
      · rw [g, Function.update_self, if_pos (by omega)]
      · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
    · simp only [h2, hp]
      refine (q2.set c j i (by omega) hj hi w w1).congr fun d _ => ?_
      by_cases g : d = c.val
      · rw [g, Function.update_self, if_pos (by omega), w2, hs.2, ← ev, ← Int.cast_natCast r.val, hr, ZMod.intCast_mod]
      · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨a, b⟩ e ⟨q1, q2⟩
    simp only [keygen.KeyGen.contribute_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q1.congr fun c hc => if_pos hc, q2.congr fun c hc => if_pos hc⟩
theorem frac_loop (i j : Usize) (a) (F) (h : Words a.val.val F) (mask f) (hm : Gives mask f 0) :
    keygen.KeyGen.contribute_loop1_loop1 ⟨0#usize, 2816#usize⟩ i a j mask ⦃ r =>
      Words r.val.val fun c => F c + (if i.val < j.val then (1 : ℤ) else -1) * number (read f (2 * c) 2) ⦄ := by
  unfold keygen.KeyGen.contribute_loop1_loop1
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U32) × mldsa.keccak.Stream) => Gives y.2 f (2 * n) ∧
    Words y.1.val.val fun c => if c < n then F c + (if i.val < j.val then (1 : ℤ) else -1) * number (read f (2 * c) 2) else F c) _ _ _ _ (by simp)
    ⟨hm, h.congr (by simp)⟩ ?_ ?_
  · rintro c it it' ⟨a, m⟩ hc e ⟨q1, q2⟩
    have hc : c.val < 2816 := hc
    simp only [keygen.KeyGen.contribute_loop1_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step with Mldsa.byte_spec m q1 as ⟨b0, m1, e0, g1⟩
    step with Mldsa.byte_spec m1 g1 as ⟨b1, m2, e1, g2⟩
    step as ⟨x, hx, _⟩
    have ev : (UScalar.cast .U32 b0 ||| x).val = number (read f (2 * c.val) 2) ∧ (UScalar.cast .U32 b0 ||| x).val < 2 ^ 16 := by
      have ha := b0.hBounds; have hb := b1.hBounds
      simp only [UScalarTy.numBits] at ha hb
      rw [show read f (2 * c.val) 2 = [byte b0, byte b1] by simp [Mldsa.read, List.ofFn_succ, e0, e1]]
      simp only [UScalar.val_or, hx, Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits, UScalar.cast_val_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (a := b1.val) (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm, mul_comm b1.val,
        ← Nat.two_pow_add_eq_or_of_lt ha]
      exact ⟨by simp [number, byte, Nat.ofDigits]; omega, by omega⟩
    generalize UScalar.cast .U32 b0 ||| x = v at ev ⊢
    have old := q2.2 c.val hc
    dsimp only at old
    rw [if_neg (lt_irrefl _)] at old
    refine spec_bind (Pₘ := fun u : U32 => (u.val : ℤ) % 2 ^ 32 = (F c.val + (if i.val < j.val then (1 : ℤ) else -1) * v.val) % 2 ^ 32) ?_ fun u hu => ?_
    · split
      · step with uget a.val c (by rw [q2.1]; exact hc) as ⟨y, ey⟩
        rw [← ey] at old
        rw [if_pos (by scalar_tac), core.num.U32.wrapping_add_val_eq]; simp only [UScalar.size, UScalarTy.numBits]; omega
      · step with uget a.val c (by rw [q2.1]; exact hc) as ⟨y, ey⟩
        rw [← ey] at old
        rw [if_neg (by scalar_tac), core.num.U32.wrapping_sub_val_eq]; simp only [UScalar.size, UScalarTy.numBits]; omega
    refine spec_bind (umut a.val c (by rw [q2.1]; exact hc)) ?_
    rintro ⟨_, back⟩ ⟨-, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, g2, ?_⟩
    simp only [h1]
    refine (q2.set c.val hc u _ hu).congr fun d _ => ?_
    by_cases g : d = c.val
    · rw [g, Function.update_self, if_pos (Nat.lt_succ_self _), ev.1]
    · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨a, b⟩ e ⟨-, q⟩
    simp only [keygen.KeyGen.contribute_loop1_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q.congr fun c hc => if_pos hc⟩
theorem cut_loop (a) (F) (h : Words a.val.val F) : keygen.KeyGen.contribute_loop2 ⟨0#usize, 2816#usize⟩ a ⦃ r =>
    r.val.val.length = 2816 ∧ ∀ c < 2816, (r.val.val[c]!).val = (F c % 1024).toNat ⦄ := by
  unfold keygen.KeyGen.contribute_loop2
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U32)) => Words y.val.val fun c => if c < n then F c % 1024 else F c) _ _ _ _ (by simp)
    (h.congr (by simp)) ?_ ?_
  · rintro c it it' a hc e q
    have hc : c.val < 2816 := hc
    simp only [keygen.KeyGen.contribute_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, step_spec.1]
    step as ⟨m, hm⟩
    refine spec_bind (umut a.val c (by rw [q.1]; exact hc)) ?_
    rintro ⟨y, back⟩ ⟨ey, h1⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [h1]
    have old := q.2 c.val hc
    dsimp only at old
    rw [if_neg (lt_irrefl _), ← ey] at old
    refine (q.set c.val hc (y &&& m) (F c.val % 1024) ?_).congr fun d _ => ?_
    · rw [UScalar.val_and, show m.val = 2 ^ 10 - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]; omega
    · by_cases g : d = c.val
      · rw [g, Function.update_self, if_pos (Nat.lt_succ_self _)]
      · rw [Function.update_of_ne g]; exact if_congr (by omega) rfl rfl
  · rintro it it' a e q
    simp only [keygen.KeyGen.contribute_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, q.1, fun c hc => ?_⟩
    have e1 := q.2 c hc; have := (a.val.val[c]!).hBounds
    dsimp only at e1
    rw [if_pos (by exact hc)] at e1; simp only [UScalarTy.numBits] at this; omega
theorem pack_row (hw : Words64) {v g} (h : Has v 6 g) (j : ℕ) (hj : j < 6) (base : Bytes) (lb : base.length ≤ 2 ^ 20) (out : alloc.vec.Vec U8)
    (q : bytes out.val = base ++ le (736 * j) (An.packed (fun c => (g c).val) (256 * j))) : wire.pack (v[j]!).to_slice 23#u32 out ⦃ o =>
      bytes o.val = base ++ le (736 * (j + 1)) (An.packed (fun c => (g c).val) (256 * (j + 1))) ⦄ := by
  have ly := congrArg List.length q
  rw [bytes_length, List.length_append, le_length] at ly
  have at' (i : ℕ) (hi : i < 256) : ((v[j]!).val[i]!).val = (g (256 * j + i)).val := by
    rw [← (h.at hj hi).2, ZMod.val_natCast, Nat.mod_eq_of_lt (h.at hj hi).1, cell]
  refine spec_mono (pack_spec hw 23#u32 (by simp) _ out (fun x m => ?_) (by simp; omega)) fun o ho => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    have := (h.at hj (i := i) (by simpa using hi)).1
    rw [cell, getElem!_pos _ i (by simpa using hi)] at this
    simpa using this.trans (show Common.q < 2 ^ 23 by decide)
  · rw [ho, q, An.packed_step _ _ fun i _ => (ZMod.val_lt _).trans (show Common.q < 2 ^ 23 by decide), List.append_assoc]
    refine congrArg _ (congrArg _ ?_)
    rw [show (v[j]!).to_slice.length = 256 by simp]
    refine An.putBits_packed _ 256 _ fun i hi => ?_
    rw [← at' i hi, to_slice_val, getElem!_pos _ i (by simpa [nats] using hi), getElem!_pos _ i (by simpa using hi)]; simp [nats]
theorem packed_all (g : ℕ → Fq) (t : List ℕ) (h : ∀ i < 1536, t[i]! = (g i).val) :
    le (736 * 6) (An.packed (fun c => (g c).val) (256 * 6)) = putBits (.replicate 1536 23) t := (An.putBits_packed _ 1536 t h).symm
theorem pack_loop (hw : Words64) (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (lz : z.val.val.length ≤ 2 ^ 20) (im) (g) (h : Has im.val.val 6 g) (t : List ℕ)
    (ht : ∀ i < 1536, t[i]! = (g i).val) :
    keygen.KeyGen.contribute_loop3 ⟨0#usize, 6#usize⟩ z im ⦃ r => bytes r.val.val = bytes z.val.val ++ putBits (.replicate 1536 23) t ⦄ := by
  unfold keygen.KeyGen.contribute_loop3
  rw [← packed_all g t ht]
  refine index_loop _ (fun n (y : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes y.val.val = bytes z.val.val ++ le (736 * n) (An.packed (fun c => (g c).val) (256 * n)))
    _ _ _ _ (by simp) (by simp [le]) ?_ ?_
  · rintro j it it' y hj e q
    simp only [keygen.KeyGen.contribute_loop3.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (vget im.val j (by rw [h.1]; exact hj)) ?_
    rintro _ rfl
    exact spec_bind (pack_row hw h _ hj _ (by simpa using lz) _ q) fun o ho => (spec_ok _).2 ⟨_, rfl, ho⟩
  · rintro it it' y e q
    simp only [keygen.KeyGen.contribute_loop3.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, q⟩

theorem zip_snoc {α β : Type} [Inhabited α] (l : List α) (m : List β) (y : β) (h : m.length < l.length) : l.zip (m ++ [y]) = l.zip m ++ [(l[m.length]!, y)] := by
  induction m generalizing l with
  | nil => cases l; simp at h; simp
  | cons a m ih => cases l; simp at h; rename_i b l; simpa using ih l (by simpa using h)
def flowOf (s : Run ρ) (l : String) (j : ℕ) : Flow := cshake l (s.k.salt ++ le 8 (2 ^ s.k.i.val + 2 ^ j) ++ s.pairRoot j)
def signOf (s : Run ρ) (j : ℕ) : ℤ := if s.k.i < j then 1 else -1
set_option maxRecDepth 20000 in
theorem masks_runs (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (ht : bytes k.salt.val = s.k.salt) (others : alloc.vec.Vec Usize)
    (e1 : nats others.val = s.others) (e3 : ∀ j ∈ others.val, j.val < ρ.N ∧ j.val ≠ s.k.i) (a b) (F G) (ha : Words a.val.val F) (hb : Has b.val.val 6 G) (m : Bytes) :
    Runs (keygen.KeyGen.contribute_loop1 ⟨0#usize, others.len⟩ k.s k.i k.round k.lasting k.run k.held k.dealers k.seeds k.sent k.own k.listed k.sid k.salt k.rho
      k.part k.sd a b others) (s.others.mapM (fun j => ends (Run.below (flowOf s "pingo/key-mask" j))) m).run fun r y => ∃ ms, y = .ok (ms, m) ∧
        Words r.1.val.val (fun c => F c + (s.others.map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) ∧
        Has r.2.val.val 6 fun c => G c + ((s.others.zip ms).map fun y => (signOf s y.1 : Fq) * (y.2[c]! : ℕ)).sum := by
  have l : others.val.length = s.others.length := by simpa [nats] using congrArg List.length e1
  have := h.n; have := h.i; have := s.k.i.2
  unfold keygen.KeyGen.contribute_loop1
  rw [mapM_range, ← l]
  refine mapM_loop _ _ (fun ms m' (x : zeroize.Zeroizing (alloc.vec.Vec U32) × zeroize.Zeroizing (alloc.vec.Vec Mldsa.Poly)) => m' = m ∧
    Words x.1.val.val (fun c => F c + ((s.others.take ms.length).map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) ∧
    Has x.2.val.val 6 fun c => G c + ((s.others.zip ms).map fun y => (signOf s y.1 : Fq) * (y.2[c]! : ℕ)).sum) _ others.len _ _
    ⟨rfl, ha.congr (by simp), hb.congr (by simp)⟩ ?_ ?_
  · rintro n it it' ⟨a, b⟩ ms _ hn e lm ⟨rfl, q1, q2⟩
    have hn : n.val < others.val.length := by simpa using hn
    simp only [keygen.KeyGen.contribute_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, size_eq]
    refine Runs.step ?_; step as ⟨j, hj⟩
    refine Runs.step ?_; step as ⟨j', hj'⟩
    obtain rfl : j = j' := hj.trans hj'.symm
    have jn := e3 j (hj ▸ List.getElem_mem _)
    have ej := nats_get e1 _ hn
    rw [← ej, ← hj]
    refine Runs.step ?_; step with h.pair_root hs j jn as ⟨root, hr⟩
    refine Runs.step ?_; step with Sto.one_shl k.i (by omega) as ⟨x, hx⟩
    refine Runs.step ?_; step with Sto.one_shl j (by omega) as ⟨y, hy⟩
    have ef {l u} (hu : Hx u l (List.map (bytes ·.val) (Array.make 3#usize [k.salt.to_slice, (core.num.U64.to_le_bytes (x ||| y)).to_slice, root.val.to_slice]).to_slice.val).flatten) :
        mldsa.keccak.Xof.finish u ⦃ p => Gives p (flowOf s l j.val) 0 ⦄ := by
      simpa [flowOf, ht, u64_le, h.pair j jn x y hx hy, hr, -UScalar.val_or] using finish_spec hu
    refine Runs.step (spec_mono (hash_spec "pingo/key-mask" _ (by decide +kernel) (by decide) (by decide) _) fun u hu => ?_)
    refine Runs.step (spec_mono (ef hu) fun p hp => ?_)
    rw [run_ends]
    refine Runs.map (mask_loop k.i j b _ q2 p _ hp) fun b' ys _ hb' => ?_
    refine spec_bind (hash_spec "pingo/key-fraction" _ (by decide +kernel) (by decide) (by decide) _) fun u hu => ?_
    step with ef hu as ⟨p', hp'⟩
    step with frac_loop k.i j a _ q1 p' _ hp' as ⟨a', ha'⟩
    have tk : s.others.take (ms.length + 1) = s.others.take ms.length ++ [j.val] := by
      rw [List.take_add_one, lm, List.getElem?_eq_getElem (by omega), hj, ej, getElem!_pos s.others n.val (by omega)]; rfl
    have zp : s.others.zip (ms ++ [ys]) = s.others.zip ms ++ [(j.val, ys)] := by
      rw [zip_snoc _ _ _ (by omega), lm, hj, ej, getElem!_pos s.others n.val (by omega)]
    refine ⟨(a', b'), rfl, ha'.congr fun c _ => ?_, hb'.congr fun c _ => ?_⟩
    · simp only [List.length_append, List.length_singleton, tk, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc, signOf, h.i]
    · simp only [zp, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, add_assoc, signOf, h.i]
  · rintro it it' ⟨a, b⟩ ms _ e lm ⟨rfl, q1, q2⟩
    simp only [keygen.KeyGen.contribute_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ms, rfl, by rwa [List.take_of_length_le (by simp at lm; omega)] at q1, q2⟩
theorem coeffs_length (y : Common.Pair) : (Run.coeffs y).length = 2816 := by simp only [Run.coeffs, List.length_append, List.length_ofFn]
def partOf (s : Run ρ) (y : Common.Pair) (masks : List (List ℕ)) : Bytes :=
  putBits (.replicate 2816 10) ((Run.coeffs y).mapIdx fun c v =>
    ((v + (s.others.map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat) ++
  putBits (.replicate 1536 23) (ofFn fun c => (Run.imageOf s.rho y c + ((s.others.zip masks).map fun y => (signOf s y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val)
set_option maxRecDepth 20000 in
theorem contribute_runs (hw : Words64) (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (ht : bytes k.salt.val = s.k.salt) (hr : bytes k.rho.val = s.rho)
    (ho : k.part.val.val = []) (x : Slice I64) (y : Common.Pair) (hx : ints x.val = Run.coeffs y) (hb : ∀ c ∈ x.val, |c.val| < 2 ^ 45) (m : Bytes) :
    Runs (keygen.KeyGen.contribute k x) (s.others.mapM (fun j => ends (Run.below (flowOf s "pingo/key-mask" j))) m).run fun r q => ∃ ms z, q = .ok (ms, m) ∧
      r = { k with part := z } ∧ bytes z.val.val = partOf s y ms ∧ z.val.val.length = 7936 := by
  have := hw.max
  unfold keygen.KeyGen.contribute
  simp only [step_spec.1, size_eq, k_eq, l_eq, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair, Nm.full_index]
  refine Runs.step (spec_mono step_spec.2 fun st hst => ?_)
  refine Runs.step ?_; step as ⟨v, hv, _⟩
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine Runs.step (spec_mono (grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 n) fun g ⟨g1, g2⟩ => ?_)
  have n11 : n.val = 11 := by simpa using hn
  refine Runs.step (spec_mono (lift_loop x _ hx (coeffs_length y) hb st hst ⟨v⟩ ⟨g⟩ ⟨by rw [hv]; exact List.length_replicate, fun c hc => by
    rw [hv, getElem!_pos _ c (by rw [List.length_replicate]; exact hc), List.getElem_replicate]; rfl⟩
    ⟨g1.trans n11, fun c hc => by rw [g2 _ (by omega) _ (by omega)]; exact ⟨by decide, rfl⟩⟩) ?_)
  rintro ⟨a, b⟩ ⟨ha, hb'⟩
  simp only [uncurry_apply_pair]
  refine Runs.step (spec_mono (image_of_spec k.rho b.val.deref y (by rw [deref_val]; exact hb')) fun im him => ?_)
  refine Runs.step (spec_mono h.others fun others ⟨o1, _, _, o4⟩ => ?_)
  rw [← Option.map_id' (x := ExceptT.run _)]
  refine Runs.map (masks_runs h hs ht others o1 (fun j c => o4 j c) a ⟨im⟩ _ _ ha him m) ?_
  rintro ⟨a2, b2⟩ _ - ⟨ms, rfl, q1, q2⟩
  simp only [uncurry_apply_pair]
  step with cut_loop a2 _ q1 as ⟨a3, l3, e3⟩
  have G : ramp.GRID.val = 10 := by simp [ramp.GRID]
  refine spec_bind (pack_spec hw ramp.GRID (by omega) a3.val.deref k.part.val (fun u c => ?_) (by simp [ho, l3])) fun o1 h1 => ?_
  · rw [deref_val] at c
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem c
    rw [← getElem!_pos a3.val.val i hi, e3 i (by omega), G]; omega
  have e1 : nats a3.val.deref.val = (Run.coeffs y).mapIdx fun c v =>
      ((v + (s.others.map fun j => signOf s j * number (read (flowOf s "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat := by
    refine List.ext_getElem (by rw [List.length_mapIdx, coeffs_length, deref_val, nats, List.length_map, l3]) fun i i1 i2 => ?_
    rw [List.length_mapIdx] at i2
    simp only [nats, deref_val, List.getElem_map, List.getElem_mapIdx]
    rw [← getElem!_pos a3.val.val i, e3 i (coeffs_length y ▸ i2), getElem!_pos _ i i2]
  rw [ho, e1, G, show a3.val.deref.length = 2816 by rw [Slice.length, deref_val, l3]] at h1
  have l1 : o1.val.length = 3520 := by
    rw [← bytes_length, h1, List.length_append, putBits_length, List.sum_replicate, smul_eq_mul]; rfl
  refine spec_bind (pack_loop hw ⟨o1⟩ (by rw [l1]; decide) b2 _ q2 (ofFn fun c => (Run.imageOf s.rho y c +
    ((s.others.zip ms).map fun y => (signOf s y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val) fun i hi => ?_) fun z hz => ?_
  · rw [getElem!_pos _ i (by rw [List.length_ofFn]; exact hi), List.getElem_ofFn, spread, dif_pos hi, hr]
  have l2 : z.val.val.length = 7936 := by
    rw [← bytes_length, hz, List.length_append, bytes_length, l1, putBits_length, List.sum_replicate, smul_eq_mul]
  refine (spec_ok _).2 ⟨ms, _, rfl, rfl, ?_, l2⟩
  rw [hz, h1]; rfl
theorem opened_spec (h : Fixed k s) (ll : bytes k.listed.val = s.listed ∧ s.listed.length = 64 * ρ.N) (coins : Slice U8) (lc : coins.val.length = 64 * ρ.N) :
    keygen.KeyGen.opened k coins ⦃ b => (b = true ↔ ∀ j < ρ.N, hashed "pingo/key-coin" (didOf s.desc ++ two j ++ slice (bytes coins.val) 64 j) 64 = slice s.listed 64 j) ⦄ := by
  have n := h.n
  have l : k.listed.val.length = 64 * ρ.N := by rw [← bytes_length, ll.1, ll.2]
  unfold keygen.KeyGen.opened keygen.KeyGen.opened_loop
  refine span_scan stepsSize _ (fun n => ∀ j < n, hashed "pingo/key-coin" (didOf s.desc ++ two j ++ slice (bytes coins.val) 64 j) 64 = slice s.listed 64 j) _ _ _ (by simp) ?_ ?_
  · rintro j it it' - hj e p
    rw [n.1] at hj
    simp only [keygen.KeyGen.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair, keygen.KeyGen.coin_of, lift, bind_assoc]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨t, ht, _⟩
    step with number_spec j as ⟨w, ew⟩
    refine spec_bind (hash_spec "pingo/key-coin" _ (by decide +kernel) (by decide) (by decide) _) fun x hx => ?_
    step with digest64_spec hx as ⟨d, hd⟩
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    step as ⟨c', hc'⟩
    step as ⟨u, hu, _⟩
    have ed : bytes d.val = hashed "pingo/key-coin" (didOf s.desc ++ two j.val ++ slice (bytes coins.val) 64 j.val) 64 := by
      rw [hd, ← cut_slice _ 64 j.val _ _ ha (by omega : c.val = _), ← ht]; simp [h.setup.1.did, ew]
    rw [Array.Insts.CoreCmpPartialEqSlice.ne, same_list, ed, hu, cut_slice _ 64 j.val _ _ ha' (by omega), ll.1]
    by_cases q : hashed "pingo/key-coin" (didOf s.desc ++ two j.val ++ slice (bytes coins.val) 64 j.val) 64 = slice s.listed 64 j.val
    · rw [decide_eq_true q]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 (.inl ⟨rfl, Nat.forall_lt_succ_right.2 ⟨p, q⟩⟩)
    · rw [decide_eq_false q]; simp only [map_eq_pure_bind, bind_tc_ok, pure_bind, Bool.not_false, if_true]
      exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false Bool.false_ne_true fun c => q (c _ hj)⟩)
  · rintro it it' e p
    simp only [keygen.KeyGen.opened_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [n.1] using p⟩
theorem flat_slice {α : Type} (l : List α) (f : α → Bytes) (hf : ∀ a, (f a).length = 32) (b : Bytes) (hb : b.length = 32 * l.length) :
    b = l.flatMap f ↔ ∀ a (h : a < l.length), f l[a] = slice b 32 a := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons x l ih =>
    have : b = f x ++ l.flatMap f ↔ b.take 32 = f x ∧ b.drop 32 = l.flatMap f :=
      ⟨fun e => by rw [e]; exact ⟨List.take_left' (hf x), List.drop_left' (hf x)⟩, fun e => by rw [← e.1, ← e.2, List.take_append_drop]⟩
    rw [List.flatMap_cons, this, ih _ (by simp [hb]; omega)]
    refine ⟨fun ⟨h1, h2⟩ a h => ?_, fun h => ⟨(h 0 (by simp)).symm, fun a ha => ?_⟩⟩
    · cases a with
      | zero => exact h1.symm
      | succ a => exact (h2 a (by simpa using h)).trans (by simp [slice, mul_add, add_comm])
    · exact (h (a + 1) (by simpa using ha)).trans (by simp [slice, mul_add, add_comm])
theorem agreed_spec (h : Fixed k s) (hs : bytes k.sid.val = s.k.sid) (hl : links k.sent.val = s.sent ∧ s.sent.length = s.others.length) (others : Slice Usize)
    (e1 : nats others.val = s.others) (e2 : s.others.length ≤ 25) (e3 : ∀ j ∈ others.val, j.val < ρ.N ∧ j.val ≠ s.k.i) (x : Slice U8) (lx : x.val.length = 32 * s.others.length) :
    keygen.KeyGen.agreed k others x ⦃ b => (b = true ↔ bytes x.val = (s.others.zip s.sent).flatMap fun y => s.same y.1 s.k.i y.1 y.2) ⦄ := by
  have l : others.val.length = s.others.length := by simpa [nats] using congrArg List.length e1
  have l2 : k.sent.val.length = s.others.length := by rw [← hl.2, ← hl.1]; simp [links]
  rw [flat_slice _ (fun y : ℕ × Bytes × Bytes => s.same y.1 s.k.i y.1 y.2) (fun _ => hashed_length ..) _ (by simp [lx, hl.2])]
  unfold keygen.KeyGen.agreed keygen.KeyGen.agreed_loop
  refine span_scan stepsSize _ (fun n => ∀ a (h : a < (s.others.zip s.sent).length), a < n → s.same (s.others.zip s.sent)[a].1 s.k.i (s.others.zip s.sent)[a].1
    (s.others.zip s.sent)[a].2 = slice (bytes x.val) 32 a) _ _ _ (by simp) ?_ ?_
  · rintro n it it' - hn e p
    have hn : n.val < others.val.length := by simpa using hn
    simp only [keygen.KeyGen.agreed_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index]
    step as ⟨j, hj⟩
    step as ⟨j', hj'⟩
    step as ⟨y, hy⟩
    obtain rfl : j = j' := hj.trans hj'.symm
    step with h.same_of hs j k.i j (e3 j (hj ▸ List.getElem_mem _)) y as ⟨u, hu⟩
    step with secret_spec hu 32#usize as ⟨z, hz⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨t, ht, lt⟩
    step with same_spec z.val.to_slice t (by simp [lt]; omega) as ⟨r, hr⟩
    have zl : n.val < (s.others.zip s.sent).length := by simp [hl.2]; omega
    have ez : (s.others.zip s.sent)[n.val] = (j.val, bytes y.1.val, bytes y.2.val.val) := by simp [← e1, ← hl.1, links, nats, hj, hy]
    rw [to_slice_val, hz, ht, cut_slice _ 32 n.val _ _ ha (by omega), h.i] at hr
    by_cases q : r = true
    · rw [if_pos q]
      refine (spec_ok _).2 (.inl ⟨rfl, fun a ha hl => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with g | rfl
      · exact p a ha g
      · rw [ez]; exact hr.1 q
    · rw [if_neg q]
      exact (spec_ok _).2 (.inr ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun c => q (hr.2 (by have := c _ zl; rwa [ez] at this))⟩)
  · rintro it it' e p
    simp only [keygen.KeyGen.agreed_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simp only [true_iff]; exact fun a ha => p a ha (by simp [hl.2] at ha ⊢; omega)⟩
theorem read_split (f : Flow) (a b : ℕ) : (read f 0 (a + b)).take a = read f 0 a ∧ (read f 0 (a + b)).drop a = read f a b := by
  constructor <;> refine List.ext_getElem (by simp [Mldsa.read]) fun i _ _ => by simp [Mldsa.read]
set_option maxRecDepth 20000 in
theorem commit_runs [Keys] (hw : Words64) (h : Stands ρ k s) (h2 : s.round = 2) (x : Slice U8) :
    Runs (keygen.KeyGen.commit k x) (s.commit (bytes x.val)).run fun r y => Res (fun o y => bytes o.val = y.1.2 ∧
      ∃ a b z d w, r.2 = { k with salt := a, rho := b, part := z, sd := d, own := w } ∧ y.1.1 = { s with
        rho := bytes b.val, k := { s.k with salt := bytes a.val }, part := bytes z.val.val, sd := bytes d.val.val, own := bytes w.val }) r.1 y := by
  have := h.toFixed.n; have := hw.max
  obtain ⟨l1, l2, l3⟩ := h.listed h2.ge
  rw [if_neg (by omega)] at l2
  have ho := h.tossed
  rw [if_pos h2.le] at ho
  unfold keygen.KeyGen.commit keygen.KeyGen.toss Run.commit
  simp only [bind_assoc]
  refine Runs.step ?_; step with reader_new_spec x as ⟨r, _, hr⟩
  refine Runs.step (spec_mono h.toFixed.others fun others ⟨o1, o2, o3, o4⟩ => ?_)
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hr n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step as ⟨n2, hn2⟩
  rw [run_bind]
  refine (take_at h1 n2 _ (by simp at hn2; omega)).bind (fun b r2 b' s2 _ hb h2' _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, bind_assoc]
  refine Runs.step ?_; step with done_spec h2' as ⟨d, hd⟩
  rw [hd, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, bind_assoc]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with opened_spec h.toFixed ⟨l1, l2⟩ a (by simpa using la) as ⟨c1, e1⟩
  by_cases q1 : c1 = true
  swap
  · rw [if_neg q1, if_neg fun c => q1 (e1.2 c.1)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos q1]
  simp only [bind_assoc]
  refine Runs.step (spec_mono (agreed_spec h.toFixed l3 h.sent others.deref (by rwa [deref_val]) o3 (by rwa [deref_val]) b (by simpa using lb)) fun c2 e2 => ?_)
  by_cases q2 : c2 = true
  swap
  · rw [if_neg q2, if_neg fun c => q2 (e2.2 c.2)]; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos q2, if_pos (And.intro (e1.1 q1) (e2.1 q2))]
  simp only [bind_assoc, lift, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
  refine Runs.step (spec_mono (hash_spec "pingo/key-toss" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with finish_spec hy as ⟨t0, g0⟩
  refine Runs.step (spec_mono (Mldsa.squeeze_spec t0 k.rho.to_slice g0) ?_)
  rintro ⟨t1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair, bind_assoc]
  refine Runs.step (spec_mono (Mldsa.squeeze_spec t1 k.salt.to_slice g1) ?_)
  rintro ⟨t2, v⟩ ⟨v1, v2, -⟩
  simp only [uncurry_apply_pair, bind_assoc, bind_tc_ok]
  have er : (hashed "pingo/key-toss" (s.k.sid ++ bytes a.val) 96).take 32 = bytes (k.rho.from_slice u).val := by
    rw [back_val _ _ (by simpa using u1), u2]; simp [hashed, l3, read_split _ 32 64]
  have es : (hashed "pingo/key-toss" (s.k.sid ++ bytes a.val) 96).drop 32 = bytes (k.salt.from_slice v).val := by
    rw [back_val _ _ (by simpa using v1), v2]; simp [hashed, l3, read_split _ 32 64]
  rw [er, es]
  generalize k.rho.from_slice u = rho, k.salt.from_slice v = salt
  simp only [branch_ok, bind_tc_ok]
  let s' : Run ρ := { s with rho := bytes rho.val, k := { s.k with salt := bytes salt.val } }
  have f : Fixed { k with salt := salt, rho := rho } s' := ⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩
  obtain ⟨m1, -, -, d, -, ed, hd⟩ := h.setup.1.row
  refine Runs.step (spec_mono (key_check_spec hw hd { k with salt := salt, rho := rho } s'.k ed.symm (ed ▸ m1) (ed ▸ h.setup.1.ramp) l3 rfl h.i h.held.1 h.held.2
    h.seeds.1 h.seeds.2) fun c hc => ?_)
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  split_ifs at hc with g
  swap
  · rw [hc, if_neg g]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨c, rfl, c1, c2⟩ := hc
  rw [if_pos g]
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, keygen.KeyGen.bind, bind_assoc, lift, ct.open, ct.open_slice,
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, Array.to_slice_mut, Nm.full_index, uncurry_apply_pair]
  rw [run_bind]
  refine Runs.bind (contribute_runs hw f l3 rfl rfl ho c.val.deref _ (by rw [deref_val]; exact c1) (by rw [deref_val]; exact c2) _) ?_
  rintro _ _ - ⟨ms, z, rfl, rfl, hz, lz⟩
  refine Runs.some ?_
  have := h.i; have := s.k.i.2
  step with Sto.one_shl k.i (by omega) as ⟨g, eg⟩
  refine spec_bind (key_root_spec s'.k k.sid g _ _ l3 (by rw [deref_val]; exact h.held.1) (by rw [deref_val]; exact h.seeds.1) h.seeds.2
    (by rw [eg, h.i]; exact Nat.testBit_two_pow_self)) fun root hr => ?_
  refine spec_bind (draw_on_spec 64#usize _ 3#u8 root.val) fun sd hs => ?_
  have hs : bytes sd.val.val = s'.drawOn 3 (s'.k.root (2 ^ s'.k.i.val)) 64 := by rw [hs, hr, eg, h.i, h.lasting.2]; rfl
  refine spec_bind (sealing_spec k.sid k.i sd.val.to_slice) fun p hp => ?_
  rw [l3, to_slice_val, hs, h.i] at hp
  refine spec_bind (Mldsa.squeeze_spec p k.own.to_slice hp) ?_
  rintro ⟨p1, u⟩ ⟨u1, u2, g1⟩
  simp only [uncurry_apply_pair]
  step with cover_spec p1 _ _ g1 z.val.slice as ⟨pw, hw'⟩
  obtain ⟨_, w⟩ := pw
  simp only [uncurry_apply_pair] at hw' ⊢
  have eu : bytes (k.own.from_slice u).val = read (s'.sealing s'.k.i (s'.drawOn 3 (s'.k.root (2 ^ s'.k.i.val)) 64)) 0 64 := by
    rw [back_val _ _ (by simpa using u1), u2, show k.own.to_slice.val.length = 64 by simp]; rfl
  have ew : bytes w.val = xor (partOf s' (∑ V with dealer ρ (word V.1ᶜ) = s'.k.i, s'.k.draw.piece V) ms) (read (s'.sealing s'.k.i (s'.drawOn 3 (s'.k.root (2 ^ s'.k.i.val)) 64)) 64 7936) := by
    rw [hw', show z.val.slice.val = z.val.val from rfl, hz, lz, show k.own.to_slice.val.length = 64 by simp]; rfl
  have lw : w.val.length ≤ 7936 := by
    rw [← bytes_length, ew, Pingo.xor, List.length_zipWith, Mldsa.read, List.length_ofFn]; exact min_le_right ..
  step as ⟨out, eout⟩
  refine spec_bind (extend_spec _ _ (by simp [eout]; omega)) fun o eo => (spec_ok _).2 ?_
  exact ⟨by rw [eo, bytes_append, eout, to_slice_val, eu, deref_val]; exact congrArg _ ew, salt, rho, _, sd, _, rfl, by rw [eu, hs]; exact ew ▸ rfl⟩

end Kg

end Refine.Pingo
