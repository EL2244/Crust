import Refine.Pingo.Proof.Keys.Load
/-! # Round 1 -/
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
theorem byte_xor (x y : U8) : byte (x ^^^ y) = byte x ^^^ byte y := by
  apply Fin.ext
  rw [Fin.xor_val_of_two_pow (w := 8)]
  simp [byte]
theorem flat_get (l : List ℕ) (f : ℕ → Bytes) (hf : ∀ H ∈ l, (f H).length = 32) (m b : ℕ) (hm : m < l.length) (hb : b < 32) :
    (l.flatMap f)[32 * m + b]? = (f l[m]!)[b]? := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a l ih =>
    have := hf a (by simp)
    cases m with
    | zero => simp [List.getElem?_append_left (show b < (f a).length by omega)]
    | succ m =>
      rw [List.flatMap_cons, List.getElem?_append_right (by omega), show 32 * (m + 1) + b - (f a).length = 32 * m + b by omega,
        ih (fun H h => hf H (by simp [h])) m (by simpa using hm)]; rfl
theorem flat_length (l : List ℕ) (f : ℕ → Bytes) (hf : ∀ H ∈ l, (f H).length = 32) : (l.flatMap f).length = 32 * l.length := by
  rw [List.length_flatMap, List.map_congr_left hf]; simp [mul_comm]
theorem flat_ext (l : List ℕ) (f : ℕ → Bytes) (hf : ∀ H ∈ l, (f H).length = 32) (v : Bytes) (h1 : v.length = 32 * l.length)
    (h : ∀ m < l.length, ∀ b < 32, v[32 * m + b]? = (f l[m]!)[b]?) : v = l.flatMap f := by
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < 32 * l.length
  · rw [← Nat.div_add_mod i 32, h _ (by omega) _ (by omega), flat_get _ _ hf _ _ (by omega) (by omega)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [flat_length _ _ hf]; omega)]
def padded (f : Flow) (a : Bytes) : Bytes := xor a (read f 0 a.length)
theorem padded_snoc (f : Flow) (a : Bytes) (x) : padded f (a ++ [x]) = padded f a ++ [x ^^^ f a.length] := by
  simp only [padded, Pingo.xor, Mldsa.read, List.length_append, List.length_singleton, List.ofFn_succ_last]
  rw [List.zipWith_append (by simp)]; simp
theorem padded_length (f a) : (padded f a).length = a.length := by simp [padded, Pingo.xor, Mldsa.read]
theorem padded_get (f : Flow) (a : Bytes) (i : ℕ) (h : i < a.length) : (padded f a)[i]? = some (a[i] ^^^ f i) := by
  simp [padded, Pingo.xor, Mldsa.read, List.getElem?_zipWith, h]
theorem mapM_range {α β : Type} [Inhabited α] (l : List α) (g : α → P β) : l.mapM g = (range l.length).mapM fun a => g l[a]! := by
  conv_lhs => rw [show l = (range l.length).map (l[·]!) from List.ext_getElem (by simp) fun i h _ => by simp [h]]
  rw [List.mapM_map]; rfl
theorem nats_get {ty} {v : List (UScalar ty)} {l : List ℕ} (h : nats v = l) (i : ℕ) (hi : i < v.length) : v[i].val = l[i]! := by
  rw [← h, getElem!_pos _ _ (by simpa [nats] using hi)]; simp [nats]

variable {ρ : Row}
theorem held_loop {s} (h : Dealt s ρ) (hN : ρ.N ≤ 25) (k : Keyed ρ) (i : Usize) (hi : i.val = k.i) :
    keygen.KeyGen.begin_loop0 ⟨0#usize, s.seeds.len⟩ s.seeds i (.new _) (.new _) ⦃ a b => nats a.val = k.held ∧ nats b.val = k.held.map (dealer ρ) ⦄ := by
  have L := holders_length hN
  have := k.i.2
  unfold keygen.KeyGen.begin_loop0
  refine index_loop _ (fun n (x : alloc.vec.Vec U64 × alloc.vec.Vec Usize) => nats x.1.val = ((holderSets ρ).take n).filter (·.testBit k.i) ∧
    nats x.2.val = (((holderSets ρ).take n).filter (·.testBit k.i)).map (dealer ρ)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro m it it' ⟨a, b⟩ hm e ⟨q1, q2⟩
    have hm : m.val < s.seeds.val.length := by simpa using hm
    obtain ⟨g1, g2⟩ := h.get.2 _ hm
    have la : a.val.length ≤ 2 ^ 25 ∧ b.val.length = a.val.length := by
      have e1 := congrArg List.length q1; have e2 := congrArg List.length q2
      simp only [nats, List.length_map] at e1 e2
      exact ⟨e1 ▸ (List.length_filter_le ..).trans ((List.length_take_le' ..).trans L), e2.trans e1.symm⟩
    simp only [keygen.KeyGen.begin_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨x, y, hxy⟩
    rw [← hxy] at g1 g2
    step with Rp.bit_iff x i (by omega) as ⟨z, hz⟩
    rw [take_filter _ _ _ (h.get.1 ▸ hm), ← g1, ← hi]
    rw [← hi] at q1 q2
    split
    · rename_i c
      step as ⟨x', y', hxy'⟩
      rw [← hxy] at hxy'; cases hxy'
      step as ⟨a', ha⟩
      step as ⟨x', y', hxy'⟩
      rw [← hxy] at hxy'; cases hxy'
      step as ⟨b', hb⟩
      refine ⟨_, rfl, ?_⟩
      rw [if_pos (hz.1 c), List.map_append, ← q2, ← q1, ha, hb]
      simp [nats, g2, g1]
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (mt hz.2 c), List.append_nil]; exact ⟨q1, q2⟩⟩
  · rintro it it' ⟨a, b⟩ e q
    simp only [keygen.KeyGen.begin_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [h.get.1])] at q
    exact ⟨_, rfl, q⟩
variable {k : keygen.KeyGen} {s : Run ρ}
theorem own_seeds (h : Fixed k s) (h0 : s.k.seed = fun _ => .replicate 32 0) :
    keygen.KeyGen.begin_loop1 ⟨0#usize, k.held.len⟩ k.i k.s.row.t k.s.row.n k.s.row.f k.s.row.active k.s.row.dev1 k.s.row.dev2 k.s.row.b k.s.row.level
      k.s.row.chain k.s.ramp k.s.did k.s.keys k.s.seeds k.lasting k.run k.held k.dealers k.seeds k.sent k.own k.listed k.sid k.salt k.rho k.part k.sd ⦃ z =>
      bytes z.val.val = s.k.held.flatMap fun H => if dealer ρ H = s.k.i then s.draw 1 (s.k.held.idxOf H) 32 else .replicate 32 0 ⦄ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lens
  unfold keygen.KeyGen.begin_loop1
  refine index_loop _ (fun n (z : zeroize.Zeroizing (alloc.vec.Vec U8)) => z.val.val.length = 32 * s.k.held.length ∧ ∀ m < s.k.held.length, ∀ b < 32,
    (bytes z.val.val)[32 * m + b]? = (if m < n ∧ dealer ρ s.k.held[m]! = s.k.i then s.draw 1 m 32 else .replicate 32 0)[b]?) _ _ _ _ (by simp)
    ⟨l3, fun m hm b hb => by rw [h.seeds.1, flat_get _ _ h.seeds.2 _ _ hm hb, h0]; simp⟩ ?_ ?_
  · rintro m it it' z hm e ⟨q1, q2⟩
    have hm : m.val < s.k.held.length := by simpa [l1] using hm
    simp only [keygen.KeyGen.begin_loop1.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, Nm.full_index]
    step as ⟨d, hd⟩
    have ed : d.val = dealer ρ s.k.held[m.val]! := by
      rw [hd, nats_get h.held.2, getElem!_pos _ m.val (by simpa using hm), List.getElem_map, getElem!_pos s.k.held m.val hm]
    split
    · rename_i c
      have c : dealer ρ s.k.held[m.val]! = s.k.i := by rw [← ed, c, h.i]
      refine spec_bind (draw_spec 32#usize _ 1#u8 m) fun w hw => ?_
      step as ⟨a, ha⟩
      step as ⟨a', ha'⟩
      step as ⟨b, hb⟩
      step as ⟨t, back, t1, t2, t3⟩
      step as ⟨u, hu⟩
      refine ⟨_, rfl, by simp [t3, q1], fun n hn j hj => ?_⟩
      have ew : bytes w.val.val = s.draw 1 m.val 32 := by rw [hw, h.lasting.2]; rfl
      simp only [t3, hu, bytes, List.getElem?_map, to_slice_val,
        show ∀ l, (z.val.setSlice! a.val l).val = z.val.val.setSlice! a.val l from fun _ => by simp [alloc.vec.Vec.setSlice!]; rfl] at q2 ew ⊢
      by_cases g : n = m.val
      · rw [List.setSlice!_getElem?_middle _ _ _ _ (by simp; omega), if_pos ⟨by omega, g ▸ c⟩, g, ← ew, ha, List.getElem?_map]
        congr 2; omega
      · rw [List.setSlice!_getElem?_same _ _ _ _ (by simp; omega), q2 n hn j hj]
        congr 2; exact propext (and_congr_left' (by omega))
    · rename_i c
      refine (spec_ok _).2 ⟨_, rfl, q1, fun n hn j hj => (q2 n hn j hj).trans ?_⟩
      have c : dealer ρ s.k.held[m.val]! ≠ s.k.i := fun e => c (by rw [UScalar.eq_equiv, ed, e, h.i])
      congr 2; exact propext ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨by by_contra; exact c ((show n = m.val by omega) ▸ x.2), x.2⟩⟩
  · rintro it it' z e ⟨q1, q2⟩
    simp only [keygen.KeyGen.begin_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, flat_ext _ _ (fun H _ => by split <;> simp [Run.draw, hashed_length]) _ (by simpa using q1) fun m hm b hb => ?_⟩
    rw [q2 m hm b hb, getElem!_pos s.k.held m hm, (held_nodup _).idxOf_getElem]
    congr 2; simp [l1, hm]
theorem seal_loop (h : Fixed k s) (j : Usize) (hj : j.val < 64) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 40) (hw : Words64) (pad f) (hp : Gives pad f 0) :
    keygen.KeyGen.begin_loop2_loop0 ⟨0#usize, k.held.len⟩ k.i out k.held k.dealers k.seeds j pad ⦃ o =>
      bytes o.val = bytes out.val ++ padded f ((s.k.held.filter fun H => dealer ρ H = s.k.i ∧ H.testBit j.val).flatMap s.k.seed) ∧
      o.length ≤ out.length + 2 ^ 30 ⦄ := by
  obtain ⟨l1, l2, l3, l4⟩ := h.lens
  have := hw.max
  unfold keygen.KeyGen.begin_loop2_loop0
  let pl (n : ℕ) := ((s.k.held.take n).filter fun H => dealer ρ H = s.k.i ∧ H.testBit j.val).flatMap s.k.seed
  have pll (n : ℕ) : (pl n).length ≤ 32 * n := by
    rw [flat_length _ _ fun H m => h.seeds.2 H (List.mem_of_mem_take (List.mem_of_mem_filter m))]
    exact Nat.mul_le_mul_left _ ((List.length_filter_le ..).trans (List.length_take_le ..))
  refine index_loop _ (fun n (x : alloc.vec.Vec U8 × mldsa.keccak.Stream) => bytes x.1.val = bytes out.val ++ padded f (pl n) ∧ Gives x.2 f (pl n).length) _ _ _ _
    (by simp) ⟨by simp [pl, padded, Pingo.xor], by simpa [pl] using hp⟩ ?_ ?_
  · rintro m it it' ⟨o, p⟩ hm e ⟨q1, q2⟩
    have hm : m.val < s.k.held.length := by simpa [l1] using hm
    have nx : pl (m.val + 1) = pl m.val ++ if dealer ρ s.k.held[m.val]! = s.k.i ∧ s.k.held[m.val]!.testBit j.val then s.k.seed s.k.held[m.val]! else [] := by
      simp only [pl]; rw [take_filter _ _ _ hm, List.flatMap_append]; simp only [decide_eq_true_eq]; split <;> simp
    simp only [keygen.KeyGen.begin_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨d, hd⟩
    have ed : d.val = dealer ρ s.k.held[m.val]! := by
      rw [hd, nats_get h.held.2, getElem!_pos _ m.val (by simpa using hm), List.getElem_map, getElem!_pos s.k.held m.val hm]
    split
    swap
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun x => c (by rw [UScalar.eq_equiv, ed, x.1, h.i]), List.append_nil]; exact ⟨q1, q2⟩⟩
    rename_i c
    step as ⟨H, hH⟩
    have eH := hH ▸ nats_get h.held.1 m.val (by omega)
    step with Rp.bit_iff H j hj as ⟨y, hy⟩
    rw [eH] at hy
    split
    swap
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, by rw [nx, if_neg fun x => c (hy.2 x.2), List.append_nil]; exact ⟨q1, q2⟩⟩
    rename_i c2
    rw [if_pos ⟨by rw [← ed, c, h.i], hy.1 c2⟩] at nx
    have ls := h.seeds.2 s.k.held[m.val]! (by rw [getElem!_pos s.k.held m.val hm]; exact List.getElem_mem _)
    have := pll m.val
    have inner : keygen.KeyGen.begin_loop2_loop0_loop0 ⟨0#usize, 32#usize⟩ o k.seeds p m ⦃ o' p' =>
        bytes o'.val = bytes out.val ++ padded f (pl (m.val + 1)) ∧ Gives p' f (pl (m.val + 1)).length ⦄ := by
      unfold keygen.KeyGen.begin_loop2_loop0_loop0
      refine index_loop _ (fun b (x : alloc.vec.Vec U8 × mldsa.keccak.Stream) => bytes x.1.val = bytes out.val ++ padded f (pl m.val ++ (s.k.seed s.k.held[m.val]!).take b) ∧
        Gives x.2 f (pl m.val ++ (s.k.seed s.k.held[m.val]!).take b).length) _ _ _ _ (by simp) (by simpa using ⟨q1, q2⟩) ?_ ?_
      · rintro b it it' ⟨o, p⟩ hb e ⟨r1, r2⟩
        have hb : b.val < 32 := hb
        simp only [keygen.KeyGen.begin_loop2_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        step as ⟨a, ha⟩
        step as ⟨a', ha'⟩
        step as ⟨x, hx⟩
        step with Mldsa.byte_spec p r2 as ⟨y, p', y1, y2⟩
        have lo : o.val.length ≤ out.val.length + 32 * m.val + 32 := by
          have := congrArg List.length r1; simp [padded_length] at this; omega
        step as ⟨o', ho'⟩
        have ex : (s.k.seed s.k.held[m.val]!)[b.val]? = some (byte x) := by
          rw [← flat_get _ _ h.seeds.2 _ _ hm hb, ← h.seeds.1, hx, bytes, List.getElem?_map, ← ha, ← ha', List.getElem?_eq_getElem]; rfl
        refine ⟨_, rfl, ?_⟩
        rw [List.take_add_one, ex, Option.toList_some, ← List.append_assoc, padded_snoc, ho', bytes_append, r1, ← y1, ← byte_xor]
        exact ⟨by simp [bytes], by rw [List.length_append]; exact y2⟩
      · rintro it it' ⟨o, p⟩ e q
        simp only [keygen.KeyGen.begin_loop2_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        rw [List.take_of_length_le (by exact ls.le), ← nx] at q
        exact ⟨_, rfl, q⟩
    step with inner as ⟨o', p', r1, r2⟩
    exact ⟨_, rfl, r1, r2⟩
  · rintro it it' ⟨o, p⟩ e ⟨q, -⟩
    simp only [keygen.KeyGen.begin_loop2_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    have := pll k.held.len.val
    refine ⟨_, rfl, by rw [q]; simp only [pl]; rw [List.take_of_length_le (by simp [l1])], ?_⟩
    have e := congrArg List.length q
    simp [padded_length] at e this ⊢; omega
variable [Keys] {C : Crypto} (hC : Obeys C) (hw : Words64)
include hC hw
def parcelOf (C : Crypto) (s : Run ρ) (j : ℕ) : P ((Bytes × Bytes) × Bytes) := do
  let l ← orElse .Refused (C.encaps (kemOf s.desc j) (s.draw 2 j 32))
  let x := Run.keyed (didOf s.desc) s.k.i j s.own l
  let plain := (s.k.held.filter fun H => dealer ρ H = s.k.i ∧ H.testBit j).flatMap s.k.seed
  let sealed := xor plain (hashed "pingo/key-pad" x plain.length)
  pure (l, l.1 ++ sealed ++ hashed "pingo/key-tag" (x ++ sealed) 32)
theorem parcels (h : Fixed k s) (ho : bytes k.own.val = s.own) (h0 : k.sent.val = []) (out : alloc.vec.Vec U8) (lo : out.length = 64) (others : alloc.vec.Vec Usize)
    (e1 : nats others.val = s.others) (e2 : s.others.length ≤ 25) (e3 : ∀ j ∈ others.val, j.val < ρ.N ∧ j.val ≠ s.k.i) (m : Bytes) :
    Runs (keygen.KeyGen.begin_loop2 ⟨0#usize, others.len⟩ k.i out k.s.row.t k.s.row.n k.s.row.f k.s.row.active k.s.row.dev1 k.s.row.dev2 k.s.row.b k.s.row.level
      k.s.row.chain k.s.ramp k.s.did k.s.keys k.s.seeds k.lasting k.run k.held k.dealers k.seeds k.sent k.own k.listed k.sid k.salt k.rho k.part k.sd others)
      (s.others.mapM (parcelOf C s) m).run (Res fun r y => (∃ v, r.1 = { k with round := 1#u8, sent := v } ∧ links v.val = y.1.map (·.1)) ∧
        y.1.length = s.others.length ∧ bytes r.2.val = bytes out.val ++ y.1.flatMap (·.2)) := by
  have l : others.val.length = s.others.length := by simpa [nats] using congrArg List.length e1
  have := hw.max; have := h.n
  unfold keygen.KeyGen.begin_loop2
  rw [mapM_range, ← l]
  refine mapM_loop _ _ (fun ys _ (x : alloc.vec.Vec U8 × alloc.vec.Vec _) => links x.2.val = ys.map (·.1) ∧ bytes x.1.val = bytes out.val ++ ys.flatMap (·.2) ∧
    x.1.length ≤ 64 + 2 ^ 31 * ys.length) _ others.len _ _ ⟨by simp [links, h0], by simp, by simp [lo]⟩ ?_ ?_
  · rintro a it it' ⟨o, v⟩ ys m ha e ly ⟨q1, q2, q3⟩
    have ha : a.val < others.val.length := by simpa using ha
    simp only [keygen.KeyGen.begin_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine Runs.step ?_; step as ⟨j, hj⟩
    have jn := e3 j (hj ▸ List.getElem_mem _)
    rw [← nats_get e1 _ ha, ← hj]
    refine Runs.step (spec_mono (kem_spec h.setup.1 j jn.1) fun ek e4 => ?_)
    refine Runs.step (spec_mono (draw_spec 32#usize _ 2#u8 j) fun z hz => ?_)
    refine Runs.step (spec_mono (hC.encaps ek z.val) fun r ⟨hr, lr⟩ => ?_)
    rw [e4, hz, h.lasting.2] at hr
    simp only [parcelOf, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
    rw [show C.encaps (kemOf s.desc j.val) (s.draw 2 j.val 32) = _ from hr.symm]
    rcases r with _ | ⟨ct, ss⟩
    · simp only [core.option.Option.ok_or, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    have lc := lr _ rfl
    simp only [core.option.Option.ok_or, branch_ok, bind_tc_ok, Option.map_some, Option.elim, run_pure]
    refine Runs.some ?_
    refine spec_bind (keyed_spec "pingo/key-pad" _ (by decide +kernel) (by decide) (by decide) ..) fun x hx => ?_
    step with finish_spec hx as ⟨pad, hp⟩
    have : 2 ^ 31 * ys.length ≤ 2 ^ 31 * 25 := Nat.mul_le_mul_left _ (by omega)
    refine spec_bind (extend_spec _ _ (by simp at lc q3 ⊢; omega)) fun o1 h1 => ?_
    have l1 : o1.val.length = o.val.length + ct.val.length := by simp [h1]
    step with seal_loop h j (by omega) o1 (by simp at lc q3 ⊢; omega) hw pad _ hp as ⟨o2, h2, l2⟩
    refine spec_bind (keyed_spec "pingo/key-tag" _ (by decide +kernel) (by decide) (by decide) ..) fun x1 hx1 => ?_
    have l3 : o1.val.length ≤ o2.val.length := by simpa using (congrArg List.length h2).ge.trans' (by simp)
    step as ⟨t, ht, _⟩
    step with with_spec hx1 t as ⟨x2, hx2⟩
    step with digest32_spec hx2 as ⟨d, hd⟩
    refine spec_bind (extend_spec _ _ (by simp at lc q3 l2 ⊢; omega)) fun o3 h3 => ?_
    have lv : v.val.length = ys.length := by simpa [links] using congrArg List.length q1
    step as ⟨v', hv⟩
    rw [ht, bytes_drop, h2, List.drop_left' (by simp)] at hd
    simp only [to_slice_val, deref_val, h.setup.1.did, h.i, ho] at hd h2 h1
    refine ⟨_, rfl, by simp [links, hv, ← q1], ?_, by simp [h3] at lc q3 l2 ⊢; omega⟩
    rw [h3, bytes_append, h2, h1, bytes_append, q2, to_slice_val, hd]
    simp [padded, hashed]
  · rintro it it' ⟨o, v⟩ ys m e ly ⟨q1, q2, -⟩
    simp only [keygen.KeyGen.begin_loop2.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ⟨_, rfl, q1⟩, by simpa using ly, q2⟩
/-- Round 1 after (G0). -/
def dealing (C : Crypto) (seed : Bytes) (i : ℕ) (desc fresh : Bytes) (ρ : Row) : P (Σ ρ : Row, Run ρ × Bytes) :=
  if h : i < ρ.N ∧ slice (desc.drop 161) 4160 i = enrolled C seed then do
    let s : Run ρ := ⟨desc, seed, hashed "pingo/key-run" (seed ++ didOf desc ++ two i ++ fresh) 64, 1, ⟨[], [], [], ⟨i, h.1⟩, fun _ => []⟩, [], [], [], [], [], []⟩
    let own := hashed "pingo/key-coin" (didOf desc ++ two i ++ s.draw 0 0 64) 64
    let mine (H : ℕ) := if dealer ρ H = i then s.draw 1 (s.k.held.idxOf H) 32 else .replicate 32 0
    let y ← s.others.mapM fun j => do
      let l ← orElse .Refused (C.encaps (kemOf desc j) (s.draw 2 j 32))
      let x := Run.keyed (didOf desc) i j own l
      let plain := (s.k.held.filter fun H => dealer ρ H = i ∧ H.testBit j).flatMap mine
      let sealed := xor plain (hashed "pingo/key-pad" x plain.length)
      pure (l, l.1 ++ sealed ++ hashed "pingo/key-tag" (x ++ sealed) 32)
    pure ⟨ρ, { s with own, sent := y.map (·.1), k := { s.k with seed := mine } }, own ++ y.flatMap (·.2)⟩
  else throw .Refused
theorem begin_runs (seed : Digest) (i : Usize) (desc : Slice U8) (fresh : Digest) {st ρ} (h : IsSetup st ρ (bytes desc.val)) (hd : Dealt st ρ) :
    Runs (keygen.KeyGen.begin st seed i fresh) (dealing C (bytes seed.val) i.val (bytes desc.val) (bytes fresh.val) ρ []).run
      (Res fun r y => Stands y.1.1 r.1 y.1.2.1 ∧ bytes r.2.val = y.1.2.2 ∧ y.1.2.1.round = 1) := by
  have n := h.row.n; have := h.keys.2; have := hw.max
  unfold keygen.KeyGen.begin dealing
  by_cases c : i.val < ρ.N
  swap
  · rw [if_pos (by scalar_tac), dif_neg fun x => c x.1]; exact Runs.ok rfl
  have : 4160 * (i.val + 1) ≤ 4160 * ρ.N := Nat.mul_le_mul_left _ c
  rw [if_neg (by scalar_tac)]
  simp only [keys_eq, part_eq, bind_tc_ok, vec_full, lift, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Nm.full_index, ct.open]
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨b, hb⟩
  refine Runs.step ?_; step as ⟨e, he⟩
  refine Runs.step ?_; step as ⟨t, ht, _⟩
  refine Runs.step ?_; step with enrol_spec hC seed as ⟨v, hv⟩
  rw [ne_of_eq _ (slice_eq ..), bind_tc_ok]
  have same : t.val = v.deref.val ↔ slice ((bytes desc.val).drop 161) 4160 i.val = enrolled C (bytes seed.val) := by
    rw [← bytes_inj, deref_val, hv, ht, cut_slice _ 4160 i.val _ _ ha (by omega), h.keys.1]
  by_cases c2 : t.val = v.deref.val
  swap
  · rw [if_pos (by simpa using c2), dif_neg fun x => c2 (same.2 x.2)]; exact Runs.ok rfl
  rw [if_neg (by simpa using c2), dif_pos ⟨c, same.1 c2⟩]
  let s : Run ρ := ⟨bytes desc.val, bytes seed.val, hashed "pingo/key-run" (bytes seed.val ++ didOf (bytes desc.val) ++ two i.val ++ bytes fresh.val) 64, 1,
    ⟨[], [], [], ⟨i.val, c⟩, fun _ => .replicate 32 0⟩, [], [], [], [], [], []⟩
  refine Runs.step (spec_mono h.count fun _ _ => ?_)
  simp only [Mem.space_eq, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono h.count fun _ _ => ?_)
  refine Runs.step (spec_mono (held_loop hd n.2 s.k i rfl) ?_)
  rintro ⟨held, dealers⟩ ⟨e1, e2⟩
  simp only [uncurry_apply_pair]
  have lh : held.val.length = s.k.held.length := by simpa [nats] using congrArg List.length e1
  have := held_length n.2 s.k
  refine Runs.step ?_; step as ⟨n8, e8⟩
  refine Runs.step (spec_mono (Mem.room_spec core.clone.CloneU8 _ n8 0#u8 rfl) ?_)
  rintro _ ⟨⟨v1⟩, rfl, ev⟩
  dsimp only at ev
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (first_spec hw h hd s.k i) fun _ _ => ?_)
  refine Runs.step ?_; step with number_spec i as ⟨w, ew⟩
  refine Runs.step (spec_mono (hash_spec "pingo/key-run" _ (by decide +kernel) (by decide) (by decide) _) fun x hx => ?_)
  refine Runs.step ?_; step with secret_spec hx 64#usize as ⟨z, hz⟩
  have fx (own : Digest) (sd) (f : ℕ → Bytes) (o) (q : bytes sd.val.val = s.k.held.flatMap f ∧ ∀ H ∈ s.k.held, (f H).length = 32) :
      Fixed ⟨st, i, 1#u8, ⟨seed⟩, z, held, dealers, sd, .with_capacity _ st.row.n, own, .new _, .repeat _ 0#u8, .repeat _ 0#u8, .repeat _ 0#u8,
        ⟨.with_capacity _ 7936#usize⟩, ⟨.repeat _ 0#u8⟩⟩ { s with own := o, k := { s.k with seed := f } } :=
    ⟨⟨h, hd⟩, rfl, ⟨rfl, by rw [hz]; simp [s, h.did, ew]⟩, ⟨e1, e2⟩, q⟩
  have z0 : bytes v1.val = s.k.held.flatMap s.k.seed ∧ ∀ H ∈ s.k.held, (s.k.seed H).length = 32 :=
    ⟨flat_ext _ _ (fun _ _ => by simp [s]) _ (by simp [ev, e8, lh]) fun m hm b hb => by
      simp only [ev, bytes, List.map_replicate, s]; rw [List.getElem?_replicate, List.getElem?_replicate, if_pos (by simp [e8, lh]; omega), if_pos hb]; rfl,
      fun _ _ => by simp [s]⟩
  refine Runs.step (spec_mono ((fx _ ⟨v1⟩ _ [] z0).draw 64#usize 0#u8 0#usize) fun coin ec => ?_)
  refine Runs.step ?_; step with number_spec i as ⟨w', ew'⟩
  refine Runs.step (spec_mono (hash_spec "pingo/key-coin" _ (by decide +kernel) (by decide) (by decide) _) fun y hy => ?_)
  refine Runs.step ?_; step with digest64_spec hy as ⟨own, eo⟩
  refine Runs.step (spec_mono (own_seeds (fx own ⟨v1⟩ _ [] z0) rfl) fun sd es => ?_)
  refine Runs.step (spec_mono (extend_spec _ _ (by simp [alloc.vec.Vec.with_capacity]; omega)) fun out eout => ?_)
  replace eout : out.val = own.to_slice.val := by simpa [alloc.vec.Vec.with_capacity] using eout
  have f1 := fx own sd _ (bytes own.val) ⟨es, fun H _ => by split <;> simp [Run.draw, hashed_length]⟩
  refine Runs.step (spec_mono f1.others fun others ⟨o1, _, o3, o4⟩ => ?_)
  have eo' : bytes own.val = hashed "pingo/key-coin" (didOf (bytes desc.val) ++ two i.val ++ s.draw 0 0 64) 64 := by
    rw [eo]; simp [h.did, ew', show bytes coin.val.val = s.draw 0 0 64 from ec]
  have := parcels hC hw f1 rfl rfl out (by simp [eout]) others o1 o3 o4 []
  rw [eo'] at this f1
  rw [run_bind, ← bind_pure (keygen.KeyGen.begin_loop2 ..)]
  refine Runs.bind this ?_
  rintro (⟨_, o⟩ | e) (e' | y) - q
  · exact q.elim
  · obtain ⟨⟨v, rfl, q1⟩, q2, q3⟩ := q
    exact Runs.ok ⟨⟨⟨f1.setup, f1.i, f1.lasting, f1.held, f1.seeds⟩, ⟨q1, (List.length_map ..).trans q2⟩, eo', ⟨rfl, le_rfl, show 1 ≤ 4 by decide⟩,
      fun c => absurd c (show ¬ 2 ≤ 1 by decide), rfl⟩, by rw [q3, eout, to_slice_val, eo']; rfl, rfl⟩
  · exact Runs.ok q
  · exact q.elim

theorem start_runs (seed served : Digest) (i : Usize) (desc : Slice U8) (fresh : Digest) : Runs (keygen.KeyGen.start seed served i desc fresh)
    (begin C (bytes seed.val) (bytes served.val) i.val (bytes desc.val) (bytes fresh.val) []).run (Res fun r y => Stands y.1.1 r.1 y.1.2.1 ∧ bytes r.2.val = y.1.2.2) := by
  unfold keygen.KeyGen.start begin
  rw [run_bind]
  refine An.doing_bind (read_does hC desc) [] (fun s0 ρ h0 => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, serves_eq h0.1]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  by_cases c : didOf (bytes desc.val) = bytes served.val
  swap
  · rw [if_neg c, if_neg c]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  rw [if_pos c, if_pos c]
  simp only [branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (deal_spec h0.1) ?_)
  rintro _ ⟨st, rfl, h, hd⟩
  simp only [branch_ok, bind_tc_ok]
  exact (begin_runs hC hw seed i desc fresh h hd).mono fun
    | .Ok _, .ok _, _, q => ⟨q.1, q.2.1⟩ | .Err _, .error _, _, q => q | .Ok _, .error _, _, q => q | .Err _, .ok _, _, q => q

end Kg

end Refine.Pingo
