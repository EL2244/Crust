import Refine.MoulinMajorityFull.Proof.ClassDist
import Refine.MoulinMajorityFull.Proof.PackedRunBlockStage
import Refine.MoulinMajorityFull.Proof.PackedRunCoinSpecs
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.hadamard moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Aeneas.Std.WP
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

def build4 (p : packed.program.Packed) (c tries : Usize) :
    Result (alloc.vec.Vec (Std.Array program.Masked 3#usize) × program.Masked × program.Program) := do
  let a ← program.Wires.dealt { start := 0#usize, «end» := p.layout.signs }
  let i4 ← dist.ATTEMPTS
  let blocks ← tries / i4
  let sums := alloc.vec.Vec.with_capacity (Std.Array program.Masked 3#usize) blocks
  let (p1, sums1) ← audit_rounds_loop1 { start := 0#usize, «end» := blocks } p.wide p.delta c a sums
  let i5 ← packed.prepare.RUNS
  let i6 ← i5 * PALEY
  let i7 ← i6 * c
  let first_coin ← i7 * blocks
  let coin_a ← program.Wires.slice a { start := first_coin, «end» := p.layout.signs }
  let coin_d ← program.Wires.slice p.delta { start := first_coin, «end» := p.layout.signs }
  let f3 ← program.HALF
  let b ← program.By.number f3
  let s1 ← Std.lift (Array.to_slice (Array.make 1#usize [ (coin_a, b) ]))
  let (half_a, p2) ← program.Program.lanes p1 s1
  let w ← program.Program.one p2
  let i8 ← program.Wires.impl.len coin_a
  let w1 ← program.Wires.repeat w i8
  let f4 ← program.HALF
  let b1 ← program.By.number f4
  let s2 ← Std.lift (Array.to_slice (Array.make 1#usize [ (w1, b1) ]))
  let (half, p3) ← program.Program.lanes p2 s2
  let i9 ← program.Wires.impl.len coin_a
  let (m, p4) ← program.Program.masked p3 program.Dealt.Plain i9 (Array.make 2#usize [ half_a, coin_d ]) (some half)
  ok (sums1, m, p4)

omit X in
theorem sums_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Prog.Is c m) (f : m.Fine pts) {a d : program.Wires}
    {A D : ℕ → Fp} {N : ℕ} (ha : Circ.Holds m a N fun _ => A) (hd : Circ.Holds m d N fun _ => D) (cc K : Usize) {n : ℕ} (hn : n = 44 * cc.val)
    (c0 : 0 < cc.val) (hN : n * (22 * K.val) ≤ N) (hN' : N < 2 ^ 32) (hK : K.val ≤ 8) (t : m.PreTake false (3 * n * K.val))
    (sp : Space m (92 * n * K.val)) {v : alloc.vec.Vec (Std.Array program.Masked 3#usize)} (hv : v.val = []) :
    audit_rounds_loop1 ⟨0#usize, K⟩ c d cc a v ⦃ z => ∃ m', Did pts c m z.1 m' (92 * n * K.val)
      ((List.range K.val).flatMap fun b => (List.range 3).flatMap fun e => (List.range n).map fun p =>
        sumLow A D n b e p (pts false (m.taken false + n * (3 * b + e) + p))) (3 * n * K.val) 0 ∧ m'.kept = m.kept ∧
      z.2.val.length = K.val ∧ ∀ b (hb : b < z.2.val.length) e (he : e < z.2.val[b].val.length), (wv z.2.val[b].val[e].values).listed = 0 ∧
        m'.Has (wv z.2.val[b].val[e].values) n fun ys i => pts false (m.taken false + n * (3 * b + e) + i) + ys (m.count + n * (3 * b + e) + i) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold audit_rounds_loop1
  refine span_loop _ (fun k (z : program.Program × alloc.vec.Vec (Std.Array program.Masked 3#usize)) => ∃ m', Did pts c m z.1 m' (92 * n * k)
      ((List.range k).flatMap fun b => (List.range 3).flatMap fun e => (List.range n).map fun p =>
        sumLow A D n b e p (pts false (m.taken false + n * (3 * b + e) + p))) (3 * n * k) 0 ∧ m'.kept = m.kept ∧
      z.2.val.length = k ∧ ∀ b (hb : b < z.2.val.length) e (he : e < z.2.val[b].val.length), (wv z.2.val[b].val[e].values).listed = 0 ∧
        m'.Has (wv z.2.val[b].val[e].values) n fun ys i => pts false (m.taken false + n * (3 * b + e) + i) + ys (m.count + n * (3 * b + e) + i))
    _ _ _ _ (by simp) ⟨m, .refl h f _, rfl, by simp [hv], by simp [hv]⟩ ?_ ?_
  · rintro b it it' ⟨c1, u⟩ _ hb e ⟨m1, d1, k1, l1, w1⟩
    have hb' : b.val + 1 ≤ K.val := hb
    have g1 := d1.went.grows
    simp only [audit_rounds_loop1.body, e, bind_tc_ok]
    refine spec_bind (runs_spec d1.went.is (ha.grows g1) (hd.grows g1) cc b c0
      (le_trans (by rw [← hn]; exact Nat.mul_le_mul_left _ (by omega)) hN) hN') ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [← hn] at hx hy
    have e3 : 3 * n * (b.val + 1) ≤ 3 * n * K.val := Nat.mul_le_mul_left _ hb'
    have T := d1.taken.1
    have Cn : m1.count = m.count + 3 * n * b.val := by
      rw [d1.count.1]; simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]; ring
    refine spec_bind (block_sums_spec d1.went.is d1.went.fine hx hy (by omega)
      (by have t' : _ ≤ _ := t; show _ ≤ _; rw [T, g1.same.2.2.1]; rw [Nat.mul_succ] at e3; omega)
      (sp.rest d1 (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb'))) ?_
    rintro ⟨r, c2⟩ ⟨m2, d2, k2, w2⟩
    dsimp only at l1 ⊢
    step as ⟨u2, hu2⟩
    have sh (z e i : ℕ) : z + 3 * n * b.val + n * e + i = z + n * (3 * b.val + e) + i := by ring
    refine ⟨_, rfl, m2, (d1.trans d2).cast (by rw [Nat.mul_succ]) ?_ (by rw [Nat.mul_succ]) rfl, k2.trans k1, by simp [hu2, l1], fun q hq => ?_⟩
    · rw [List.range_succ (n := b.val), List.flatMap_append, List.flatMap_singleton]
      simp only [T, sh]
    simp only [hu2] at hq ⊢
    by_cases hl : q < u.val.length
    · simp only [List.getElem_append_left hl]
      exact fun e he => ⟨(w1 q hl e he).1, (w1 q hl e he).2.grows d2.went.grows⟩
    · obtain rfl : q = b.val := by simp at hq; omega
      simp only [List.getElem_append_right (show u.val.length ≤ b.val by omega), l1, Nat.sub_self, List.getElem_cons_zero]
      intro e he
      have := w2 e he
      simpa only [T, Cn, sh] using this
  · rintro it it' ⟨c1, u⟩ e I
    simp only [audit_rounds_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

omit X in
theorem tailing_four {t : MoulinMajority.Task G} (ht : Ok t) (V : Dealt) : (tailing t 4).map (evalP V) =
    ((List.range (t.attempts / 4)).flatMap fun b => (List.range 3).flatMap fun e => (List.range (44 * polysPerUnit t)).map fun p =>
      sumLow (fun j => MoulinMajority.read V (plainValue t j)) (fun j => MoulinMajority.read V (Packed.given t false 3 (roots t + j))) (44 * polysPerUnit t) b e p
        (MoulinMajority.read V (plainValue t (Packed.start t 4 + 44 * polysPerUnit t * (3 * b + e) + p)))) ++
    (List.range (764 * attemptGroups t)).map fun j => ([(2⁻¹ * MoulinMajority.read V (plainValue t (22 * polysPerVector t + j)),
      MoulinMajority.read V (Packed.given t false 3 (roots t + (22 * polysPerVector t + j))))], 2⁻¹ * 1 - MoulinMajority.read V (plainValue t (Packed.start t 4 + 3 * polysPerVector t + j))) := by
  have F := ht.facts
  have c0 : 0 < 44 * polysPerUnit t := by have := F.c_pos; omega
  have z (f : ℕ → Relation Affine) (g : Relation Affine × ℕ → SlotRelation) (N : ℕ) :
      (((List.range N).map f).zipIdx.map g) = (List.range N).map fun j => g (f j, j) :=
    List.ext_getElem (by simp) fun j _ _ => by simp
  rw [tailing, show claimsAt t 4 = (List.range (zeroed t 4)).map _ from rfl, z, zeroed_4, List.range_add,
    List.map_append, List.map_append]
  congr 1
  · rw [show 3 * polysPerVector t = 44 * polysPerUnit t * (3 * (t.attempts / 4)) by rw [F.B_blocks]; ring, range_mul, range_mul 3]
    simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map, List.map_map]
    refine List.flatMap_congr fun b hb => List.flatMap_congr fun e he => List.map_congr_left fun p hp => ?_
    have hb := List.mem_range.1 hb; have he := List.mem_range.1 he; have hp := List.mem_range.1 hp
    have lt : ¬ 44 * polysPerUnit t * (3 * (t.attempts / 4)) ≤ 44 * polysPerUnit t * (3 * b + e) + p := by
      have : 44 * polysPerUnit t * (3 * b + e + 1) ≤ 44 * polysPerUnit t * (3 * (t.attempts / 4)) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have ib (r : ℕ) : inBlock t 22 r (inBlock t 1 b p) = 44 * polysPerUnit t * (22 * b + r) + p := by
      simp only [inBlock, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, Nat.mul_zero, Nat.zero_add, (pair_at hp).1, (pair_at hp).2]
    simp only [Function.comp, if_neg lt, (pair_at hp).1, (pair_at hp).2, (pair_at he).1, (pair_at he).2, Nat.add_assoc]
    interval_cases e
    · simp only [if_true, evalP, sumLow, signs_read V _ ib]
      rfl
    · simp only [one_ne_zero, if_false, if_true, evalP, sumLow, signAt, Packed.sign, ib, List.range'_eq_map_range, List.map_map,
        Function.comp_def, div_eq_mul_inv]
      rfl
    · simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, evalP, sumLow, signAt, Packed.sign, ib]
      rfl
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp, if_pos (Nat.le_add_right _ j), evalP, Packed.sign, show 19 * polysPerVector t + (3 * polysPerVector t + j) = 22 * polysPerVector t + j by omega,
      Nat.add_assoc]
    rfl

omit X in
theorem build4_calls {pts : Bool → ℕ → Fp} {p : packed.program.Packed} {m : Prog} (h : Prog.Is p.wide m) (f : m.Fine pts) {A D : ℕ → Fp}
    (c tries : Usize) {K B N : ℕ} (hK : K = tries.val / 4) (hB : 44 * c.val * K = B) (c0 : 0 < c.val) (c1 : c.val ≤ 128) (hK8 : K ≤ 8)
    (hB1 : B ≤ 45056) (N0 : 0 < N) (N1 : N ≤ 12224) (hs : p.layout.signs.val = 22 * B + N)
    (ha : program.Wires.dealt ⟨0#usize, p.layout.signs⟩ ⦃ a => Circ.Holds m a (22 * B + N) fun _ => A ⦄)
    (hd : Circ.Holds m p.delta (22 * B + N) fun _ => D) (t : m.PreTake false (3 * B + N)) (sp : Space m (2 ^ 23)) :
    build4 p c tries ⦃ z => ∃ m', Did pts p.wide m z.2.2 m' (2 ^ 23)
      (((List.range K).flatMap fun b => (List.range 3).flatMap fun e => (List.range (44 * c.val)).map fun q =>
        sumLow A D (44 * c.val) b e q (pts false (m.taken false + 44 * c.val * (3 * b + e) + q))) ++
        (List.range N).map fun j => ([(2⁻¹ * A (22 * B + j), D (22 * B + j))], 2⁻¹ * 1 - pts false (m.taken false + 3 * B + j)))
      (3 * B + N) 0 ∧ m'.count = m.count + (3 * B + N) ∧ m'.kept = m.kept ∧ z.1.val.length = K ∧
      (∀ b (hb : b < z.1.val.length) e (he : e < z.1.val[b].val.length), (wv z.1.val[b].val[e].values).listed = 0 ∧
        m'.Has (wv z.1.val[b].val[e].values) (44 * c.val) fun ys i =>
          pts false (m.taken false + 44 * c.val * (3 * b + e) + i) + ys (m.count + 44 * c.val * (3 * b + e) + i)) ∧
      (∃ W, wv z.2.1.values = Wv.run W N) ∧
      m'.Has (wv z.2.1.values) N fun ys i => pts false (m.taken false + 3 * B + i) + ys (m.count + 3 * B + i) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have t' : m.taken false + (3 * B + N) ≤ m.dealt false := t
  have hP : PALEY.val = 44 := by unfold PALEY; rfl
  unfold build4
  refine spec_bind ha fun a ha => ?_
  step with dist_attempts_spec as ⟨i4, h4⟩
  step as ⟨k, hk⟩
  obtain rfl : K = k.val := by rw [hk, hK, h4]
  refine spec_bind (sums_loop_spec h f ha hd c k rfl c0 (by rw [Nat.mul_left_comm, hB]; omega) (by omega) hK8
    (by show _ ≤ _; rw [Nat.mul_assoc 3, hB]; omega) (sp.mono (by rw [Nat.mul_assoc 92, hB]; omega)) rfl) ?_
  rintro ⟨c1, sums⟩ ⟨m1, d1, k1, l1, w1⟩
  rw [Nat.mul_assoc 92, Nat.mul_assoc 3, hB] at d1
  step with runs_const as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  have e7 : i7.val * k.val = 22 * B := by rw [h7, h6, h5, hP, ← hB]; ring
  step as ⟨fc, hfc⟩
  have hfc : fc.val = 22 * B := hfc.trans e7
  refine spec_bind (slice_wired d1.went.is (ha.grows d1.went.grows) fc _ (by omega) hs.le) fun ca hca => ?_
  refine spec_bind (slice_wired d1.went.is (hd.grows d1.went.grows) fc _ (by omega) hs.le) fun cd hcd => ?_
  rw [show p.layout.signs.val - fc.val = N by omega, hfc] at hca hcd
  step with half_const_spec as ⟨f3, hf3⟩
  refine spec_bind (number_spec f3 _ hf3) fun b hb => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (lane_spec d1.went.is d1.went.fine (.of_holds hca _) hb (sp.rest d1 (by omega)).1 _ rfl) ?_
  rintro ⟨hf, c2⟩ ⟨m2, d2, k2, w2⟩
  have D2 := d1.trans d2
  step with one_spec D2.went.is as ⟨o, ho⟩
  step with Wires.len_spec (hca.isW c2) as ⟨i8, h8⟩
  have h8 : i8.val = N := h8.trans hca.has.len
  step with Wires.repeat_spec c2 o i8 (by omega) as ⟨rep, hrep⟩
  have wr : Wired c2 m2 rep N fun _ => 1 := by
    have e : wv rep = Wv.rep m2.one N := h8 ▸ ho ▸ hrep.1.symm
    refine ⟨hrep.1 ▸ hrep, e ▸ has_rep D2.went.fine.val_one _, e ▸ fun ⟨j, _, hj⟩ => ?_⟩
    simp [Wv.get, Wv.rep, (D2.went.fine.dealt _ le_rfl).1] at hj
  step with half_const_spec as ⟨f4, hf4⟩
  refine spec_bind (number_spec f4 _ hf4) fun b1 hb1 => ?_
  refine spec_bind (lane_spec D2.went.is D2.went.fine wr hb1 (sp.rest D2 (by omega)).1 _ rfl) ?_
  rintro ⟨hh, c3⟩ ⟨m3, d3, k3, w3⟩
  have D3 := D2.trans d3
  step with Wires.len_spec (hca.isW c3) as ⟨i9, h9⟩
  obtain rfl : N = i9.val := (h9.trans hca.has.len).symm
  have T3 : m3.taken false = m.taken false + 3 * B := D3.taken.1
  have C3 : m3.count = m.count + 3 * B := by
    rw [d3.count.1, d2.count.1, d1.count.1]
    simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, List.length_nil]
    rw [← hB]; ring
  refine spec_bind (mask_spec D3.went.is D3.went.fine .Plain i9 (per := 1) (by rw [one_mul]; exact .of_holds (w2.grows d3.went.grows) _)
    (by rw [one_mul]; exact .of_holds (hcd.grows (d2.trans d3).went.grows) _) (some hh) (Wired.of_holds w3 c3) N0
    (by show m3.taken false + _ ≤ m3.dealt false; rw [T3, D3.went.grows.same.2.2.1]; omega) (sp.rest D3 (by omega))) ?_
  rintro ⟨mk, c4⟩ ⟨m4, d4, k4, r4, w4⟩
  have C4 := d4.count.1
  simp only [dealtKind, T3, C3, List.length_map, List.length_range] at w4 C4
  refine (spec_ok _).2 ⟨m4, (D3.trans d4).cast (by omega) ?_ rfl rfl, by omega, by rw [k4, k3, k2, k1], l1,
    fun b hb e he => ⟨(w1 b hb e he).1, (w1 b hb e he).2.grows ((d2.trans d3).trans d4).went.grows⟩, r4, w4⟩
  simp only [dealtKind, T3, List.append_nil, List.range_one, List.map_cons, List.map_nil, one_mul, Nat.add_zero, after]

theorem build4_spec (hC : C.Ok) {x : Self} {s : S} {γ : ℕ → Broadcast G} {fl : packed.prepare.Flow} {mw ms : Prog}
    (h : Stage C 4 x s γ fl mw ms) (c : Usize) (hc : c.val = polysPerUnit C.t) :
    build4 fl.packed c fl.attempts ⦃ z => ∃ mw', Built C.t 4 mw ms mw' ms ∧
      Packed.Is { fl.packed with wide := z.2.2 } C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s))
        (covers C.t C.i (C.p.own s)) γ 4 mw' ms ∧
      Boardable { fl.packed with wide := z.2.2 } C.t C.party (C.V s) γ 4 mw' ∧
      ∀ V', Agrees C.t 4 (C.V s) V' → SumsAt C.t V' (nextW C V' (γ 3) 4 mw') z.1.val ∧
        BitsAt C.t V' (nextW C V' (γ 3) 4 mw') z.2.1.values ⦄ := by
  have ht := hC.task
  have F := ht.facts
  have := F.B_le; have := F.T_le; have := F.c_le; have := F.c_pos; have := F.K32; have hB := F.B_blocks
  obtain ⟨cn, cl, cv⟩ := h.count le_rfl
  have tk : mw.taken false = Packed.start C.t 4 := h.rests.taken.1
  have dl : mw.dealt false = rest C.t false + Packed.start C.t 11 + 24 := h.pk.dealt.1.trans plain_count
  obtain ⟨hd, ha⟩ := h.signs ht le_rfl
  refine spec_mono (build4_calls h.pk.wide.1 h.pk.wide.2.1 c fl.attempts (K := C.t.attempts / 4) (B := polysPerVector C.t) (N := 764 * attemptGroups C.t)
    (by rw [h.attempts]) (by rw [hB, hc]) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h.pk.layout.signs ha hd
    (by show _ ≤ _; rw [tk, dl]; simp; omega) ((h.space ht le_rfl (by omega)).mono (by omega))) ?_
  rintro ⟨sums, mk, c4⟩ ⟨m4, D4, C4, k4, l1, w1, r4, w4⟩
  simp only [tk, hc, cn] at D4 C4 w4 w1
  have msk {j : ℕ} (hj : j < 3 * polysPerVector C.t + 764 * attemptGroups C.t) : Packed.start C.t 4 + j < Packed.start C.t 11 := by simp; omega
  have blk {b e p : ℕ} (hb : b < C.t.attempts / 4) (he : e < 3) (hp : p < 44 * polysPerUnit C.t) : 44 * polysPerUnit C.t * (3 * b + e) + p < 3 * polysPerVector C.t := by
    have : 44 * polysPerUnit C.t * (3 * b + e + 1) ≤ 44 * polysPerUnit C.t * (3 * (C.t.attempts / 4)) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ, Nat.mul_left_comm _ 3, ← hB] at this; omega
  have out4 (V' : Dealt) (hV : Agrees C.t 4 (C.V s) V') {j : ℕ} (hj : j < 3 * polysPerVector C.t + 764 * attemptGroups C.t) :
      ptsW C.t (C.V s) false (Packed.start C.t 4 + j) + landedAt C.t V' (γ 3) 4 j = MoulinMajority.read V' (out C.t 4 j) := by
    rw [ptsW_a _ (msk hj), ← agrees_a hV (by omega) (msk hj), landedAt, kindAt_tail ht _ (by omega) (by simp [Packed.ahead]) (by simpa using hj)]
    rfl
  have cv' : m4.values.length = placesTo C.t 4 := D4.went.grows.same.2.2.2.2 ▸ cv
  refine ⟨m4, ⟨⟨D4.went.grows.mono (by omega), by rw [D4.taken.1, tk]; simp; omega, by rw [D4.taken.2, h.rests.taken.2],
    by have := D4.products; omega, fun _ => by rw [k4, h.rests.room.2.2.2.2.1 (by omega)]⟩,
    ⟨.refl _ _, by omega, h.rests.room.2.2.2.1, h.rests.summed.2.2.2.1, h.rests.summed.1, h.rests.summed.2.2.2.2⟩⟩, is_went h.pk D4.went,
    ⟨fun ys => ?_, ?_, ?_, ?_⟩, fun V' hV => ⟨⟨l1, fun b hb e he => ?_⟩, r4, ?_⟩⟩
  · rw [waiting_claims D4.went.grows (cn.trans cl.symm) D4.board, showsAt_tailing _ _ le_rfl (by omega),
      show leading C.t (γ 3) 4 = [] from rfl, List.nil_append, tailing_four ht]
    congr 1
    · refine List.flatMap_congr fun b hb => List.flatMap_congr fun e he => List.map_congr_left fun p hp => ?_
      rw [Nat.add_assoc, ptsW_a _ (msk ((blk (List.mem_range.1 hb) (List.mem_range.1 he) (List.mem_range.1 hp)).trans_le (by omega)))]
    · refine List.map_congr_left fun j hj => ?_
      have hj := List.mem_range.1 hj
      rw [Nat.add_assoc, ptsW_a _ (msk (by omega))]
  · rw [C4, D4.went.grows.same.2.2.2.1, cl, shown_4]
  · simp [h.rests.named le_rfl]
  · intro j _ hj
    simp [Named, Packed.ahead] at hj
  · have he3 : e < 3 := by simpa using he
    have hb' : b < C.t.attempts / 4 := l1 ▸ hb
    have W := w1 b hb e he
    refine holds_next (by omega) cv' W.1 (j0 := 44 * polysPerUnit C.t * (3 * b + e)) W.2 (by
        have := blk hb' he3 (p := 44 * polysPerUnit C.t - 1) (by omega); simp; omega) fun i hi => ?_
    rw [Nat.add_assoc, out4 V' hV ((blk hb' he3 hi).trans_le (by omega))]
    simp only [inBlock, (pair_at hi).1, (pair_at hi).2]
  · obtain ⟨B4, r4⟩ := r4
    refine holds_next (by omega) cv' (congrArg Wv.listed r4) (j0 := 3 * polysPerVector C.t) w4 (by simp) fun i hi => ?_
    rw [Nat.add_assoc, out4 V' hV (by omega)]
end Refine.MoulinMajorityFull.PackedRun
