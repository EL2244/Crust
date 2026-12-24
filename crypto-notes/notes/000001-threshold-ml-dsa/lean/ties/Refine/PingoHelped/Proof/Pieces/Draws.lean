import Refine.PingoHelped.Proof.Plans
import Refine.PingoHelped.Statement.Rounds
import Refine.Pingo.Proof.Ramp.Sample
import Refine.Pingo.Proof.Store.Model
/-! # Roots and single draws -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo (HoldsPair)
open Refine.Pingo.Sto (cell co z Z64 bang_set cell_set sget aget vget uget vmut umut z_add z_mul z_sub z_val)
open Refine.Mldsa (Took cshakeHead)
open ControlFlow
open Refine.Pingo.Rp (Draws head_of zeros_spec clone_array)

/-- These values hold the seeds of k. -/
def Seeded (k : Keyed) (held : List U64) (seeds : List U8) : Prop :=
  nats held = k.held ∧ bytes seeds = k.held.flatMap k.seed ∧ ∀ H ∈ k.held, (k.seed H).length = 32
def IsHeld (h : pieces.Held) (k : Keyed) : Prop := bytes h.sid.val = k.sid ∧ bytes h.salt.val = k.salt ∧ Seeded k h.groups.val h.seeds.val
/-- Eleven polynomials hold x. -/
def IsLong (v : List (Std.Array I64 256#usize)) (x : Fin 11 → Fin 256 → ℤ) : Prop := v.length = 11 ∧ ∀ j : Fin 11, IntsAre (v[j.val]!).val (x j)

theorem root_spec (k : Keyed) (sid : Digest) (G : U64) (held : Slice U64) (seeds : Slice U8) (hs : bytes sid.val = k.sid)
    (h : Seeded k held.val seeds.val) (hG : G.val.testBit k.i) : pieces.root sid G held seeds ⦃ r => bytes r.val.val = k.root G.val ⦄ := by
  obtain ⟨hh, hb, hl⟩ := h
  unfold pieces.root pieces.root_loop
  step with Refine.Pingo.Rp.root_head sid G as ⟨x, hx⟩
  have lh : held.val.length = k.held.length := by rw [← hh]; simp [nats]
  refine spec_bind (Pₘ := fun y => Took y 136 24 0x04 (cshakeHead [] (label "pingo/key-root") ++
    (k.sid ++ le 8 G.val ++ (k.held.filter fun H => H &&& G.val = G.val).flatMap k.seed))) ?_ fun y hy => ?_
  · refine index_loop _ (fun m y => Took y 136 24 0x04 (cshakeHead [] (label "pingo/key-root") ++
      (k.sid ++ le 8 G.val ++ ((k.held.take m).filter fun H => H &&& G.val = G.val).flatMap k.seed))) _ _ _ _ (by simp) (by simpa [hs] using hx) ?_ ?_
    · rintro m it it' y hm e q
      have hm : m.val < k.held.length := by simpa [lh] using hm
      have ls : seeds.val.length = 32 * k.held.length := by rw [← (Refine.Pingo.Rp.seed_at _ _ hl _ hm).1, ← hb, bytes_length]
      have := seeds.property
      simp only [pieces.root_loop.body, e, bind_tc_ok, lift]
      step as ⟨H, hH⟩
      have eH : k.held[m.val] = H.val := by simp [← hh, nats, hH]
      rw [List.take_succ_eq_append_getElem hm, List.filter_append, eH]
      split_ifs with c
      · have c' : H.val &&& G.val = G.val := by rw [← UScalar.val_and, c]
        step as ⟨a, ha⟩
        step as ⟨a', ha'⟩
        step as ⟨b, hb'⟩
        step with Refine.Pingo.Rp.seed_slice _ _ hl seeds hb m a b hm (by omega) (by omega) as ⟨s, es⟩
        step with Mldsa.absorb_spec y s q as ⟨y', q'⟩
        exact ⟨_, rfl, by simpa [c', es, eH] using q'⟩
      · have c' : H.val &&& G.val ≠ G.val := fun q => c (UScalar.eq_of_val_eq (by rw [UScalar.val_and, q]))
        exact (spec_ok _).2 ⟨_, rfl, by simpa [c'] using q⟩
    · rintro it it' y e q
      simp only [pieces.root_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lh])] at q⟩
  · step with Mldsa.digest64_spec y hy as ⟨a, ha⟩
    simp only [zeroize.Zeroizing.new, spec_ok]
    rw [ha, ← Refine.Pingo.Four.cshake_eq _ (by decide), Keyed.root, Keyed.held, List.filter_filter, List.filter_congr (q := fun H => H &&& G.val = G.val) fun H _ => ?_]
    · rfl
    · by_cases c : H &&& G.val = G.val
      · rw [← c, Nat.testBit_and, Bool.and_eq_true] at hG; simp [c, hG.1]
      · simp [c]

namespace Pc
abbrev Row32 := Std.Array I32 256#usize
theorem stream_spec {k : Keyed} {h} (hh : IsHeld h k) (l : String) (lab : Slice U8) (e : bytes lab.val = label l) (h0 : label l ≠ [])
    (h1 : (label l).length < 32) (set G : U64) (hG : G.val.testBit k.i) : pieces.stream lab h set G ⦃ s => Gives s (k.flow l set.val G.val) 0 ⦄ := by
  unfold pieces.stream
  step with root_spec k h.sid G h.groups h.seeds hh.1 hh.2.2 hG as ⟨root, hr⟩
  step with head_of l lab e h0 h1 as ⟨x, k0⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Refine.Pingo.Nm.full_index]
  step with Mldsa.with_spec x _ k0 as ⟨y1, k1⟩
  step with Mldsa.with_spec y1 _ k1 as ⟨y2, k2⟩
  step with Mldsa.with_spec y2 _ k2 as ⟨y3, k3⟩
  refine spec_mono (Mldsa.finish_spec y3 k3) fun r q => ?_
  rwa [to_slice_val, to_slice_val, to_slice_val, u64_to_le, List.append_assoc, List.append_assoc, ← List.append_assoc (bytes h.salt.val),
    ← Refine.Pingo.Four.cshake_eq l h0, hh.2.1, hr] at q

theorem gaussian_spec {s : gauss.Shape} {v : ℕ × ℕ} (h : Gauss.IsShape s (v.1, 1) (v.2, 1) 5 6) (r) (f : Flow) (hr : Gives r f 0)
    (out : Slice Row32) (lo : out.val.length = 11) : pieces.gaussian s r out ⦃ good _ out' => Draws v f good out'.val ⦄ := by
  unfold pieces.gaussian
  simp only [bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step with Gauss.blocks_spec h as ⟨n, hn⟩
  step with zeros_spec (core.clone.CloneArray 136#usize core.clone.CloneU8) _ n (clone_array _ _ fun _ => rfl) as ⟨b, hb⟩
  have lb : b.val.length = 320 := by rw [hb, List.length_replicate, hn]
  refine spec_bind (Pₘ := fun z : mldsa.keccak.Stream × Refine.Pingo.Nc.Blocks => z.2.val.length = 320 ∧
    ∀ k < 320, bytes (z.2.val.val[k]!).val = read f (136 * k) 136) ?_ ?_
  · unfold pieces.gaussian_loop
    refine index_loop _ (fun k (z : mldsa.keccak.Stream × Refine.Pingo.Nc.Blocks) => Gives z.1 f (136 * k) ∧ z.2.val.length = 320 ∧
      ∀ j < k, bytes (z.2.val.val[j]!).val = read f (136 * j) 136) _ _ _ _ (by simp) ⟨hr, lb, by simp⟩ ?_ ?_
    · rintro i it it' ⟨t, z⟩ hi e ⟨m1, m2, m3⟩
      have hi : i.val < 320 := by simpa [lb] using hi
      simp only [pieces.gaussian_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair,
        Array.to_slice_mut]
      step as ⟨a, back, ea, eb⟩
      step with Mldsa.squeeze_spec t _ m1 as ⟨t', y, g1, g2, g3⟩
      have la : a.to_slice.val.length = 136 := by simp
      rw [la] at g1 g2 g3
      refine ⟨_, rfl, g3, by simpa [eb] using m2, fun j hj => ?_⟩
      simp only [eb, alloc.vec.Vec.set_val_eq]
      by_cases c : j = i.val
      · rw [c, getElem!_pos (List.set _ _ _) _ (by rw [List.length_set]; scalar_tac), List.getElem_set_self, Refine.Pingo.Four.back_val _ _ g1, g2]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]; exact m3 j (by omega)
    · rintro it it' ⟨t, z⟩ e ⟨-, m2, m3⟩
      simp only [pieces.gaussian_loop.body, e, bind_tc_ok]
      exact ⟨_, rfl, m2, fun k hk => m3 k (by simpa [lb] using hk)⟩
  rintro ⟨t, zs⟩ ⟨lb, hb⟩
  dsimp only at lb hb
  simp only [uncurry_apply_pair, Refine.Pingo.Dr.L_eq, bind_tc_ok]
  generalize eb : zs.val.deref = blocks
  have lb : blocks.val.length = 320 := by rw [← eb]; simpa using lb
  have hb : ∀ n < 320, bytes (blocks.val[n]!).val = read f (136 * n) 136 := by rw [← eb]; simpa using hb
  step as ⟨one, two, back, s1, s2, s3, s4, s5⟩
  step with Gauss.sample_spec h blocks one two lb (by simpa using s1) (by simp at s2; omega) as ⟨good, one1, two1, hd⟩
  step as ⟨b, hb'⟩
  have ag := Gauss.agrees _ _ _ _ _ _ hd
  have st : Gauss.strings blocks.val = fun n => fix 136 (read f (136 * n.val) 136) := funext fun n => by
    rw [← hb n n.isLt]; rfl
  obtain ⟨l1, l2⟩ := hd.lengths
  have e : (back (one1, two1)).val = one1.val ++ two1.val := (s5 one1 two1 (by simpa using l1)
    (by simp at s2 ⊢; omega)).1
  have get (j : ℕ) (hj : j < 11) : (one1.val ++ two1.val)[j]! = if j < 5 then one1.val[j]! else two1.val[j - 5]! := by
    split_ifs with c
    · rw [getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_left (by omega), getElem!_pos one1.val j (by omega)]
    · rw [getElem!_pos (_ ++ _) j (by simp; omega), List.getElem_append_right (by omega), getElem!_pos two1.val _ (by omega)]; simp [l1]
  rw [st] at ag
  rw [e, hb']
  refine ⟨by simp; omega, by rw [ag]; cases good <;> simp, fun p hp y hy => ?_, fun y hy => ⟨by simp; omega, fun j => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hy
    have hc' : c < 256 := by simpa using hc
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    · have := hd.one_le.2 j (by omega) c hc'
      rw [Gauss.coeff, getElem!_pos one1.val j hj, getElem!_pos _ c hc] at this; exact .inl this
    · have := hd.two_le.2 j (by omega) c hc'
      rw [Gauss.coeff, getElem!_pos two1.val j hj, getElem!_pos _ c hc] at this; exact .inr this
  · rw [ag] at hy
    split_ifs at hy
    · cases hy
      refine Refine.Pingo.Rp.ints_of (by simp) fun t => ?_
      have := t.isLt
      rw [get j j.isLt, Pieces.coeff]
      split_ifs with c <;> simp only [Gauss.flat, Gauss.coeff]
      · rw [show (256 * j.val + t.val) / 256 = j.val by omega, show (256 * j.val + t.val) % 256 = t.val by omega]
      · rw [show (256 * (j.val - 5) + t.val) / 256 = j.val - 5 by omega, show (256 * (j.val - 5) + t.val) % 256 = t.val by omega]
    · cases hy

/-- The half-bytes of byte n. -/
theorem half_even (f : Flow) (n : ℕ) : half f (2 * n) = (f n).val % 16 ∧ half f (2 * n + 1) = (f n).val / 16 := by
  have := (f n).isLt
  unfold half
  rw [show 2 * n / 2 = n by omega, show (2 * n + 1) / 2 = n by omega, show 2 * n % 2 = 0 by omega, show (2 * n + 1) % 2 = 1 by omega]
  exact ⟨by simp, by simp; omega⟩
theorem low_half (b : U8) : ((UScalar.hcast .I32 b : I32) &&& 15#i32).val = (b.val % 16 : ℕ) ∧ (UScalar.hcast .I32 b : I32).val = b.val := by
  have : ∀ x : BitVec 8, ((UScalar.hcast .I32 (⟨x⟩ : U8) : I32) &&& 15#i32).val = (x.toNat % 16 : ℕ) ∧
    (UScalar.hcast .I32 (⟨x⟩ : U8) : I32).val = x.toNat := by decide +kernel
  exact this b.bv
/-- The first c values of a stock vector stand in out. -/
def Filled (f : Flow) (out : List Row32) (c : ℕ) : Prop :=
  out.length = 11 ∧ ∀ d < c, (cell out (d / 256) (d % 256)).val = 4 - (half f (Nat.nth (half f · < 9) d) : ℤ)
theorem Filled.put {f} {out : Slice Row32} {c : Usize} (h : Filled f out.val c.val) (hc : c.val < 2816) (m : ℕ) (hm : half f m < 9)
    (e : c.val = Nat.count (half f · < 9) m) (x : I32) (hx : x.val = half f m) {γ} (k : Slice Row32 → Usize → Result γ) (Q : γ → Prop)
    (hk : ∀ s c', Filled f s.val c'.val → c'.val = c.val + 1 → k s c' ⦃ Q ⦄) :
    (do let i2 ← 4#i32 - x
        let i3 ← c / 256#usize
        let i4 ← c % 256#usize
        let (a, back) ← Slice.index_mut_usize out i3
        let a1 ← Array.update a i4 i2
        let c2 ← c + 1#usize
        k (back a1) c2) ⦃ Q ⦄ := by
  have l := h.1
  step as ⟨y, ey⟩
  step as ⟨j, ej⟩
  step as ⟨i, ei⟩
  step as ⟨a, back, ea, eb⟩
  step as ⟨a1, e1⟩
  step as ⟨c2, e2⟩
  refine hk _ _ ⟨by simp [eb, l], fun d hd => ?_⟩ e2
  have ea' : a = out.val[j.val]! := by rw [ea, getElem!_pos]
  rw [eb, Slice.set_val_eq, e1, ea', cell_set _ _ _ (by omega) (by omega)]
  split
  · have : d = c.val := by omega
    rw [this, e, Nat.nth_count (p := (half f · < 9)) hm, ey, hx]
  · exact h.2 d (by omega)
theorem stock_turn {f} {t} {out : Slice Row32} {c : Usize} (n : ℕ) (ht : Gives t f n) (h : Filled f out.val c.val) (hc : c.val < 2816)
    (e : c.val = Nat.count (half f · < 9) (2 * n)) : pieces.stock_loop.body t out c ⦃ r => ∃ t' out' c', r = cont (t', out', c') ∧
      Gives t' f (n + 1) ∧ Filled f out'.val c'.val ∧ c'.val = min 2816 (Nat.count (half f · < 9) (2 * (n + 1))) ⦄ := by
  unfold pieces.stock_loop.body
  simp only [Refine.Pingo.Sto.size_eq, bind_tc_ok, lift, ct.open]
  rw [if_pos (by scalar_tac)]
  step with Mldsa.byte_spec t ht as ⟨b, t', eb, g⟩
  obtain ⟨l1, l2⟩ := low_half b
  obtain ⟨h1, h2⟩ := half_even f n
  have fb : (f n).val = b.val := by rw [← eb]; rfl
  rw [fb] at h1 h2
  step as ⟨hi, ehi⟩
  have vh : hi.val = half f (2 * n + 1) := by rw [ehi, l2, h2, Int.shiftRight_eq_div_pow]; simp
  generalize (UScalar.hcast .I32 b : I32) &&& 15#i32 = lo at l1 ⊢
  rw [← h1] at l1
  rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.count_succ, Nat.count_succ]
  have rest (s : Slice Row32) (d : Usize) (hs : Filled f s.val d.val) (ed : d.val = Nat.count (half f · < 9) (2 * n + 1)) (hd : d.val ≤ 2816) :
      (if decide (hi < 9#i32) = true then if d < 2816#usize then do
          let i3 ← 4#i32 - hi
          let i4 ← d / 256#usize
          let i5 ← d % 256#usize
          let (a, back) ← Slice.index_mut_usize s i4
          let a1 ← Array.update a i5 i3
          let c2 ← d + 1#usize
          ok (cont (t', back a1, c2))
        else ok (cont (t', s, d)) else ok (cont (t', s, d)) : Result (ControlFlow _ (mldsa.keccak.Stream × Slice Row32))) ⦃ r =>
        ∃ t'' out' c', r = cont (t'', out', c') ∧ Gives t'' f (n + 1) ∧ Filled f out'.val c'.val ∧
          c'.val = min 2816 (Nat.count (half f · < 9) (2 * n + 1) + if half f (2 * n + 1) < 9 then 1 else 0) ⦄ := by
    split
    · have q : half f (2 * n + 1) < 9 := by scalar_tac
      split
      · refine hs.put (by scalar_tac) _ q ed hi vh (fun s c => ok (cont (t', s, c))) _ fun s' c' a1 a2 => (spec_ok _).2 ⟨_, _, _, rfl, g, a1, ?_⟩
        scalar_tac
      · exact (spec_ok _).2 ⟨_, _, _, rfl, g, hs, by scalar_tac⟩
    · have q : ¬ half f (2 * n + 1) < 9 := by scalar_tac
      exact (spec_ok _).2 ⟨_, _, _, rfl, g, hs, by rw [if_neg q]; omega⟩
  rw [← Nat.count_succ]
  split
  · have q : half f (2 * n) < 9 := by scalar_tac
    refine spec_bind (h.put hc _ q e lo l1 (fun s c => ok (s, c)) (fun r => Filled f r.1.val r.2.val ∧ r.2.val = c.val + 1)
      fun s c' a1 a2 => (spec_ok _).2 ⟨a1, a2⟩) ?_
    rintro ⟨s, c'⟩ ⟨a1, a2⟩
    dsimp only at a1 a2
    exact rest s c' a1 (by rw [Nat.count_succ, if_pos q]; omega) (by omega)
  · have q : ¬ half f (2 * n) < 9 := by scalar_tac
    simp only [bind_tc_ok, uncurry_apply_pair]
    exact rest out c h (by rw [Nat.count_succ, if_neg q]; omega) hc.le
theorem stock_runs (t) (f : Flow) (ht : Gives t f 0) (out : Slice Row32) (lo : out.val.length = 11) :
    Runs (pieces.stock t out) (if Rich f then some () else none) fun r _ => Filled f r.2.val 2816 := by
  unfold pieces.stock pieces.stock_loop
  let I (n : ℕ) (x : mldsa.keccak.Stream × Slice Row32 × Usize) : Prop :=
    Gives x.1 f n ∧ Filled f x.2.1.val x.2.2.val ∧ x.2.2.val = min 2816 (Nat.count (half f · < 9) (2 * n))
  have h0 : I 0 (t, out, 0#usize) := ⟨ht, ⟨lo, by simp⟩, by simp⟩
  split
  · rename_i r
    obtain ⟨N, hN⟩ := r
    have key (m : ℕ) : ∀ n x, I n x → N ≤ n + m → loop (fun (y : mldsa.keccak.Stream × Slice Row32 × Usize) => pieces.stock_loop.body y.1 y.2.1 y.2.2) x ⦃
        r => Filled f r.2.val 2816 ⦄ := by
      have stop (x : mldsa.keccak.Stream × Slice Row32 × Usize) (n) (h : I n x) (c : x.2.2.val = 2816) :
          loop (fun (y : mldsa.keccak.Stream × Slice Row32 × Usize) => pieces.stock_loop.body y.1 y.2.1 y.2.2) x ⦃ r => Filled f r.2.val 2816 ⦄ := by
        rw [Glaze.loop_turn, pieces.stock_loop.body]
        simp only [Refine.Pingo.Sto.size_eq, bind_tc_ok]
        rw [if_neg (by scalar_tac)]
        simpa using c ▸ h.2.1
      induction m with
      | zero =>
        intro n x h hn
        have := Nat.count_monotone (half f · < 9) (show N ≤ 2 * n by omega)
        exact stop x n h (by have := h.2.2; omega)
      | succ m ih =>
        intro n x h hn
        by_cases c : x.2.2.val < 2816
        · rw [Glaze.loop_turn]
          refine spec_bind (stock_turn n h.1 h.2.1 c (by have := h.2.2; omega)) ?_
          rintro _ ⟨t', o', c', rfl, a⟩
          exact ih (n + 1) _ a (by omega)
        · exact stop x n h (by have := h.2.2; omega)
    exact key N 0 _ h0 (by omega)
  · rename_i r
    have few (n) : Nat.count (half f · < 9) n < 2816 := by by_contra c; exact r ⟨n, by omega⟩
    refine Glaze.loop_div _ (fun x => ∃ n, I n x) ?_ _ ⟨0, h0⟩
    rintro x ⟨n, h⟩
    have e : x.2.2.val = _ := h.2.2.trans (min_eq_right (few _).le)
    refine spec_mono (stock_turn n h.1 h.2.1 (e ▸ few _) e) ?_
    rintro _ ⟨t', o', c', rfl, a⟩
    exact ⟨_, rfl, n + 1, a⟩
theorem Filled.holds {f out} (h : Filled f out 2816) {j i : ℕ} (hj : j < 11) (hi : i < 256) : (cell out j i).val = co j i (stockOf f) := by
  have := h.2 (256 * j + i) (by omega)
  rw [show (256 * j + i) / 256 = j by omega, show (256 * j + i) % 256 = i by omega] at this
  rw [this, show co j i (stockOf f) = _ from Refine.Pingo.Sto.co_fin _ ⟨j, hj⟩ ⟨i, hi⟩, Pieces.coeff]
  split
  · rfl
  · show _ = 4 - ((half f (Nat.nth _ (1280 + (256 * (j - 5) + i))) : ℕ) : ℤ)
    rw [show 1280 + (256 * (j - 5) + i) = 256 * j + i by simp at *; omega]

/-! ## The samplers of a row -/

/-- What the draws read of a line. -/
def Drawable (l : Line) : Prop := (l.stock = false → Gauss.Fits (l.piece.1, 1) (l.piece.2, 1) 5 6) ∧ l.estimates.length ≤ 3 ∧
  ∀ e ∈ l.estimates, 0 < e.1 ∧ e.1 ≤ 7 ∧ e.1 ≤ l.base.N ∧ Gauss.Fits (e.2.1.1, 1) (e.2.1.2, 1) 5 6 ∧ ∀ a < 7, e.2.2.getD a 0 < 2 ^ 19
theorem drawable {l} (hl : l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines) : Drawable l := by
  have : ∀ l ∈ online ++ aheadLines ++ dealtLines, Drawable l := by unfold Drawable; decide +kernel
  exact this l (by simpa [or_assoc] using hl)
def IsLaws (w : pieces.Laws) (l : Line) : Prop :=
  (if l.stock then w.piece = none else ∃ s, w.piece = some s ∧ Gauss.IsShape s (l.piece.1, 1) (l.piece.2, 1) 5 6) ∧
  List.Forall₂ (fun s e => Gauss.IsShape s (e.2.1.1, 1) (e.2.1.2, 1) 5 6) w.noises.val l.estimates
/-- The estimate in slot s. -/
theorem slot_spec {r l} (h : IsLine r l) (s : Usize) (hs : s.val < 3) : Array.index_usize r.estimates s ⦃ e =>
    let x := l.estimates.getD s.val (0, (0, 0), []); e.size.val = x.1 ∧ nats e.noise.val = [x.2.1.1, x.2.1.2] ∧
      ∀ a : Usize, a.val < 7 → Array.index_usize e.beta a ⦃ y => y.val = (x.2.2.getD a.val 0 : ℕ) ⦄ ⦄ := by
  step as ⟨e, he⟩
  have := List.getElem_of_eq h.2.2.2.2.2.2 (i := s.val) (by simpa using hs)
  simp only [List.getElem_map, List.getElem_range, ← he, Prod.mk.injEq] at this
  refine ⟨this.1, this.2.1, fun a ha => ?_⟩
  step as ⟨y, hy⟩
  have := List.getElem_of_eq this.2.2 (i := a.val) (by simpa [ints] using ha)
  simpa [ints, hy] using this
theorem two_of {v : Std.Array U64 2#usize} {a b : ℕ} (h : nats v.val = [a, b]) :
    Array.index_usize v 0#usize ⦃ x => x.val = a ⦄ ∧ Array.index_usize v 1#usize ⦃ x => x.val = b ⦄ := by
  constructor <;> step as ⟨x, e⟩
  · simpa [nats, e] using List.getElem_of_eq h (i := 0) (by simp [nats])
  · simpa [nats, e] using List.getElem_of_eq h (i := 1) (by simp [nats])
theorem laws_spec {r l} (h : IsLine r l) (d : Drawable l) : pieces.Laws.new r ⦃ w => IsLaws w l ⦄ := by
  unfold pieces.Laws.new
  have one : pieces.law r ⦃ o => if l.stock then o = none else ∃ s, o = some s ∧ Gauss.IsShape s (l.piece.1, 1) (l.piece.2, 1) 5 6 ⦄ := by
    unfold pieces.law
    rw [h.2.2.1]
    split
    · simp
    · rename_i c
      step with (two_of h.2.2.2.1).1 as ⟨a, ea⟩
      step with (two_of h.2.2.2.1).2 as ⟨b, eb⟩
      simp only [Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, bind_tc_ok]
      step with Gauss.new_spec (a, 1#u64) (b, 1#u64) 5#usize 6#usize (by simpa [ea, eb] using d.1 (by simpa using c)) as ⟨s, hs⟩
      exact ⟨s, rfl, by simpa [ea, eb] using hs⟩
  step with one as ⟨o, ho⟩
  have many : pieces.Laws.new_loop ⟨0#usize, 3#usize⟩ r (.new _) ⦃ v =>
      List.Forall₂ (fun s e => Gauss.IsShape s (e.2.1.1, 1) (e.2.1.2, 1) 5 6) v.val l.estimates ⦄ := by
    unfold pieces.Laws.new_loop
    refine index_loop _ (fun n (v : alloc.vec.Vec gauss.Shape) =>
      List.Forall₂ (fun s e => Gauss.IsShape s (e.2.1.1, 1) (e.2.1.2, 1) 5 6) v.val (l.estimates.take n)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro s it it' v hs e q
      simp only [pieces.Laws.new_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with slot_spec h s hs as ⟨x, x1, x2, _⟩
      have lv := q.length_eq
      by_cases c : s.val < l.estimates.length
      · rw [List.getD_eq_getElem _ _ c] at x1 x2
        have g := d.2.2 _ (List.getElem_mem c)
        rw [if_pos (by scalar_tac)]
        step with (two_of x2).1 as ⟨a, ea⟩
        step with (two_of x2).2 as ⟨b, eb⟩
        simp only [Refine.Pingo.Dr.L_eq, Refine.Pingo.Dr.K_eq, bind_tc_ok]
        step with Gauss.new_spec (a, 1#u64) (b, 1#u64) 5#usize 6#usize (by simpa [ea, eb] using g.2.2.2.1) as ⟨y, hy⟩
        have : v.val.length ≤ 3 := by have := d.2.1; rw [lv]; simp; omega
        step as ⟨w, hw⟩
        refine ⟨_, rfl, ?_⟩
        rw [hw, List.take_succ_eq_append_getElem c]
        exact List.rel_append q (.cons (by simpa [ea, eb] using hy) .nil)
      · rw [List.getD_eq_default _ _ (by omega)] at x1
        rw [if_neg (by scalar_tac)]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at q ⊢⟩
    · rintro it it' v e q
      simp only [pieces.Laws.new_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rwa [List.take_of_length_le (by simpa using d.2.1)] at q⟩
  step with many as ⟨v, hv⟩
  exact ⟨ho, hv⟩

/-- Eleven polynomials of a draw hold u. -/
def Has32 (x : List Row32) (u : Pair) : Prop := ∀ j < 11, ∀ i < 256, (cell x j i).val = co j i u
/-- The verdict and the values of a draw o. -/
def Got (o : Option Pair) (good : Bool) (x : List Row32) : Prop := x.length = 11 ∧ (good = true ↔ o.isSome) ∧ ∀ u ∈ o, Has32 x u
theorem got_of {v f good x} (h : Draws v f good x) : Got (sampled v f) good x :=
  ⟨h.1, h.2.1, fun u hu _ hj _ hi => Refine.Pingo.Sto.held_pair (h.2.2.2 u hu) hj hi⟩
variable {k : Keyed} {h} (hh : IsHeld h k) {w} (hl : IsLaws w k.x.line) (G : U64) (hG : G.val.testBit k.i) (out : Slice Row32) (lo : out.val.length = 11)
include hh hl hG lo
theorem piece_runs {p} (ha : rows.Plan.all p ⦃ v => v.val = k.x.all ⦄) : Runs (pieces.Laws.impl.piece w p h G out)
    (if k.x.line.stock → Rich (k.pieceFlow G.val) then some () else none) fun r _ => Got (k.piece G.val) r.1 r.2.val := by
  unfold pieces.Laws.impl.piece
  simp only [lift, bind_tc_ok]
  refine Runs.step ?_; step with ha as ⟨a, ea⟩
  refine Runs.step (spec_mono (stream_spec hh "pingo/key-piece" _ (by decide +kernel) (by decide) (by decide) _ G hG) fun t ht => ?_)
  rw [UScalar.val_xor, ea, ← Keyed.pieceFlow] at ht
  have := hl.1
  unfold Keyed.piece
  split at this
  · rename_i c
    rw [this, if_pos c]
    simp only [c, forall_const]
    have := stock_runs t _ ht out lo
    split at this <;> rename_i q
    · rw [if_pos q]
      refine Runs.some (spec_bind this ?_)
      rintro ⟨t', o⟩ f
      exact (spec_ok _).2 ⟨f.1, by simp, fun u hu _ hj _ hi => by cases hu; exact f.holds hj hi⟩
    · rw [if_neg q]
      show _ = Result.div
      rw [show pieces.stock t out = .div from this]; simp
  · rename_i c
    obtain ⟨s, e, hs⟩ := this
    rw [e, if_neg c, if_pos fun q => (c q).elim]
    refine Runs.some ?_
    step with gaussian_spec hs t _ ht out lo as ⟨b, t', o, q⟩
    exact got_of q
theorem noise_spec (s : Usize) (hs : s.val < k.x.line.estimates.length) :
    pieces.Laws.noise w h s G out ⦃ good x => Got (k.noise k.x.line.estimates[s.val].2.1 G.val) good x.val ⦄ := by
  unfold pieces.Laws.noise
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_spec hh "pingo/key-noise" _ (by decide +kernel) (by decide) (by decide) G G hG) fun t ht => ?_
  have l := hl.2.length_eq
  step as ⟨y, ey⟩
  step with gaussian_spec (s := y) (v := k.x.line.estimates[s.val].2.1) (by rw [ey]; exact hl.2.get (by omega) hs) t _ ht out lo as ⟨b, t', o, q⟩
  exact got_of q
end Pc

theorem laws_ok {r l} (h : IsLine r l) (hl : l ∈ online ∨ l ∈ aheadLines ∨ l ∈ dealtLines) : ∃ w, pieces.Laws.new r = ok w :=
  (spec_imp_exists (Pc.laws_spec h (Pc.drawable hl))).imp fun _ q => q.1

end Refine.PingoHelped
