import Refine.MoulinUnaided.Proof.Engine.Terms
import Refine.MoulinUnaided.Proof.Engine.Sample
/-! # src/engine/multiply.rs: the products of pairs -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
open engine.multiply
open ring.evals
/-- The summed ciphertexts, and the party's phases. -/
def CtsAre (l : List ring.residues.Residues) (D : Scene G) : Prop :=
  l.length = D.L.cts ∧ ∀ k ∈ D.cts, Holds l[k.val]! .Q1 1 1 fun _ => D.ct k
def PhasesAre (l : List I64) (D : Scene G) (ph : Fin 176 → O) : Prop := Short l 1 D.L.cts (nth ph) (2 ^ 52)
deriving instance Inhabited for engine.multiply.Side
/-- Four transforms, one for each prime. -/
def Fourfold (v : alloc.vec.Vec Evals) (s : ℕ) (x : ℕ → ℕ → ℤ) : Prop := v.val.length = 4 ∧ ∀ g < 4, EvalsAre v.val[g]! 14 1 3 s 16384 (x g)
structure SideIs (s : Side) (D : Scene G) (ph : Fin 176 → O) (sk : O) (k : Fin 176) : Prop where
  (a : Fourfold s.a 0 fun g => centredAt g (D.s.a k)) (ct : Fourfold s.ct 0 fun g => centredAt g (D.ct k))
  keyed : Fourfold s.keyed 0 fun g => times (centredAt g (D.s.a k)) (co sk)
  phase : EvalsAre s.phase 14 1 2 0 16384 (co (ph k)) ∧ size (ph k) ≤ 2 ^ 52
/-- The factors sk and w, the flag of place 0, and the kept transforms of the ciphertexts held. -/
structure Keeps (p : Pairs) (D : Scene G) (ph : Fin 176 → O) (least : Prop) (sk w : O) (held : List ℕ) (time : ℕ) : Prop where
  (first : Mask p.first least) (key : EvalsAre p.sk 14 1 3 1 16384 (co sk)) (small : size sk ≤ 48)
  (w : Fourfold p.w 1 fun g => centredAt g w) (recent : RecentIs p.recent held time) (count : p.sides.val.length = held.length)
  sides : ∀ (s : ℕ) (k : Fin 176), held[s]? = some k.val → SideIs p.sides.val[s]! D ph sk k
/-- The same after time calls of side. -/
def PairsAre (p : Pairs) (D : Scene G) (ph : Fin 176 → O) (least : Prop) (sk w : O) (time : ℕ) : Prop :=
  ∃ held, Keeps p D ph least sk w held time
theorem Fourfold.push {v v' : alloc.vec.Vec Evals} {s k e} {x : ℕ → ℕ → ℤ}
    (h : v.val.length = k ∧ ∀ g < k, EvalsAre v.val[g]! 14 1 3 s 16384 (x g)) (hv : v'.val = v.val ++ [e])
    (he : EvalsAre e 14 1 3 s 16384 (x k)) : v'.val.length = k + 1 ∧ ∀ g < k + 1, EvalsAre v'.val[g]! 14 1 3 s 16384 (x g) := by
  refine ⟨by simp [hv, h.1], fun g hg => ?_⟩
  by_cases c : g = k
  · rw [hv, c, ← h.1, getElem!_pos _ _ (by simp)]; simpa [h.1] using he
  · rw [hv, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact h.2 g (by omega)
theorem own_bits : OWN_BITS ⦃ r => r.val = 118 ⦄ := by unfold OWN_BITS PHASE_BITS; step*
theorem pair_bits : PAIR_BITS ⦃ r => r.val = 176 ⦄ := by unfold PAIR_BITS; step*
variable [X : Ext] {H : Calls} {P : Signer G} {D : Scene G} {c : crs.Crs} {ph : Fin 176 → O}
theorem of_whole (b : U32) (hb : b.val ≤ 181) {l : Slice I64} {x} (hl : Ints l.val 16384 x) (small : ∀ i < 16384, |x i| < 2 ^ 61) :
    Evals.of ring.N b l ⦃ v => EvalsAre v 14 1 (primesFor b.val) 0 16384 x ⦄ :=
  evals_of (by omega) _ n_val b hb l hl (by norm_num) small
/-- The transform of a centred row. -/
theorem centred_bind {β : Type} {r x} (h : Residues r .Q1 16384 (co x)) (g : Usize) (hg : g.val < 4) {f : Evals → Result β} {post}
    (k : ∀ e, EvalsAre e 14 1 3 0 16384 (centredAt g x) → f e ⦃ post ⦄) :
    (do let s ← ring.residues.Residues.centred_row r g 0#usize ring.N
        let i ← PAIR_BITS
        let e ← Evals.of ring.N i (alloc.vec.Vec.deref s)
        f e) ⦃ post ⦄ := by
  refine spec_bind (centred_row_spec h g _ _ ⟨Nat.zero_le _, hg⟩ (by simp [n_val])) fun s hs => spec_bind pair_bits fun i hi => ?_
  refine spec_bind (of_whole i (by omega) (x := centredAt g x) ?_ fun j _ => (centredAt_le ..).trans_lt (by norm_num)) fun e he => k e (by rwa [hi] at he)
  rw [deref_val]; rw [n_val] at hs; exact ⟨hs.1, fun j hj => (hs.2 j hj).trans (by simp [centredAt])⟩
theorem own_product_spec {u v k k' x y} (hu : EvalsAre u 14 1 k 0 16384 (co x)) (hv : EvalsAre v 14 1 k' 0 16384 (co y))
    (hk : 2 ≤ k ∧ 2 ≤ k') (small : size x ≤ 2 ^ 52 ∧ size y ≤ 2 ^ 52) :
    own_product u v ⦃ r => Ints r.val 16384 (co (x * y)) ∧ size (x * y) ≤ 2 ^ 118 ⦄ := by
  have b : ∀ i < 16384, |co (x * y) i| ≤ 2 ^ 118 := fun i hi => by
    rw [co_times x y hi]
    exact (nega_abs_le (fun j _ => abs_co small.1 j) (fun j _ => abs_co small.2 j) hi).trans (by norm_num)
  have e : ∀ i < 16384, (0 + matVec (2 ^ 14) 1 (co x) (co y)) i = co (x * y) i := fun i hi => by
    have := at_row (n := 2 ^ 14) (c := 0) hi
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [co_times x y hi, zero_add, matVec, this.1, this.2, sum_range_one]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  unfold own_product
  refine spec_bind own_bits fun i hi => spec_bind (sums_zero (e := 14) (by omega) _ n_val i (by omega) _ (by simp [n_val])) fun s hs => ?_
  rw [hi, n_val] at hs
  refine spec_bind (add_product_spec (cols := 1) hs one_pos hu hv hk) fun s' hs' => ?_
  refine spec_mono (sums_integers hs' fun j hj => e j hj ▸ (b j hj).trans (by simp [cap, aux, prod_range_succ])) fun r hr => ?_
  refine ⟨⟨hr.1, fun j hj => (hr.2 j hj).trans (e j hj)⟩, Finset.sup_le fun j hj => ?_⟩
  have := abs_le.1 (b j (mem_range.1 hj)); omega
theorem Short.one {l x b} (h : Short l 1 1 (fun _ => x) b) : Ints l 16384 (co x) :=
  ⟨h.ints.1, fun i hi => (h.ints.2 i hi).trans (coefs_one x hi)⟩
theorem pairs_new (place : Usize) {l l' : Slice I64} {sk w b} (h : Short l.val 1 1 (fun _ => sk) 48) (h' : Short l'.val 1 1 (fun _ => w) b) :
    Pairs.new place l l' ⦃ p => PairsAre p D ph (place.val = 0) sk w 0 ⦄ := by
  unfold Pairs.new
  refine spec_bind (residues_of _ l' h'.one (by norm_num)) fun r hr => ?_
  refine spec_bind (Pₘ := fun v => Fourfold v 1 fun g => centredAt g w) ?_ fun v hv => ?_
  · unfold Pairs.new_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Evals) => v.val.length = k ∧ ∀ g < k, EvalsAre v.val[g]! 14 1 3 1 16384 (centredAt g w))
      _ _ _ _ (by simp) ⟨rfl, by simp⟩ (fun g it it' v hg hn h => ?_) fun it it' v hn h => ?_
    · unfold Pairs.new_loop.body
      simp only [hn, bind_tc_ok, secret_deref]
      refine centred_bind hr g hg fun e he => spec_bind (raised_spec he) fun e' he' => ?_
      have := h.1
      step as ⟨v', hv'⟩
      exact ⟨v', rfl, Fourfold.push h hv' he'⟩
    · unfold Pairs.new_loop.body
      simp only [hn, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (Pₘ := fun f => Mask f (place.val = 0)) ?_ fun f hf => spec_bind pair_bits fun i hi => ?_
  · split
    · exact (spec_ok _).2 ⟨fun _ => by simp [core.num.U64.MAX, U64.rMax], fun e => absurd (by scalar_tac) e⟩
    · exact (spec_ok _).2 ⟨fun e => by scalar_tac, fun _ => rfl⟩
  refine spec_bind (of_whole i (by omega) h.one fun j _ => (abs_co (h.small 0 one_pos) j).trans_lt (by norm_num)) fun e he => ?_
  rw [hi] at he
  exact spec_bind (raised_spec he) fun e' he' => spec_bind recent_new fun r hr => (spec_ok _).2
    ⟨[], hf, he', h.small 0 one_pos, hv, hr, rfl, by simp⟩
theorem row_cut {β : Type} {v : alloc.vec.Vec Evals} {s x} (h : Fourfold v s x) (g c : Usize) (hg : g.val < 4) (hc : c.val < 3)
    {f : Slice U64 → Result β} {post} (k : ∀ a : Slice U64,
      Loose _ (aux c.val) a.val 16384 (fun i => 2 ^ (64 * s) * transform c 14 1 (x g) i) → f a ⦃ post ⦄) :
    (do let e ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Evals) v g
        let r ← Evals.row e c
        let a ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) r { «end» := ring.N }
        f a) ⦃ post ⦄ := by
  have := h.1; have := n_val
  step as ⟨e, he⟩
  refine spec_bind (evals_row (get_of he ▸ h.2 g hg) c hc) fun r hr => ?_
  have := hr.1
  step as ⟨a, a1, a2⟩
  exact k a (by rw [a1]; simpa [List.slice, List.take_of_length_le, *] using hr)
theorem row_mut_patch (s : Sums) (hn : s.len.val = 16384) (hl : s.values.val.length = 3 * 16384) (c : Usize) (hc : c.val < 3) :
    Sums.row_mut s c ⦃ r => r.1.val.length = 16384 ∧ ∀ (l : Slice U64) (P : ℕ → U64 → Prop), l.val.length = 16384 →
      (∀ i < 16384, P (16384 * c.val + i) l.val[i]!) → Patch s.values.val (r.2 l).values.val (16384 * c.val) 16384 P ∧
        (r.2 l).degree = s.degree ∧ (r.2 l).len = s.len ∧ (r.2 l).primes = s.primes ⦄ := by
  have e0 : s.len.val * c.val = 16384 * c.val := by rw [hn]
  unfold Sums.row_mut
  simp only [bind_tc_ok, aux_deref_mut_eq]
  step as ⟨a, ha⟩
  step as ⟨c1, hc1⟩
  have e1 : s.len.val * c1.val = 16384 * c.val + 16384 := by rw [hc1, hn, Nat.mul_succ]
  step as ⟨b, hb⟩
  step as ⟨o, back, t1, t2, t3⟩
  refine ⟨by scalar_tac, fun l P ll h => ?_⟩
  rw [t3, ha, e0]; exact Patch.vec ll (by omega) h
theorem terms_spec {p least sk w held time} (h : Keeps p D ph least sk w held time) (g x y : Usize) (hg : g.val < 4) {k k' : Fin 176}
    (hx : held[x.val]? = some k.val) (hy : held[y.val]? = some k'.val) : Pairs.terms p g x y ⦃ s =>
      let c := centredAt g
      SumsAre s 14 3 16384 (pairSum least (c (D.s.a k)) (c (D.ct k)) (times (c (D.s.a k)) (co sk)) (c (D.s.a k')) (c (D.ct k'))
        (times (c (D.s.a k')) (co sk)) (c w)) ⦄ := by
  have := h.count; have := (List.getElem?_eq_some_iff.1 hx).1; have := (List.getElem?_eq_some_iff.1 hy).1; have nv := n_val
  unfold Pairs.terms
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have U := get_of hu ▸ h.sides x k hx; have V := get_of hv ▸ h.sides y k' hy
  refine spec_bind pair_bits fun i hi => spec_bind (sums_zero (e := 14) (by omega) _ n_val i (by omega) _ (by simp [n_val])) fun s hs => ?_
  rw [hi, n_val] at hs
  change SumsAre s 14 3 16384 0 at hs
  have k3 := hs.primes; have hl := hs.length
  generalize hz : pairSum least _ _ _ _ _ _ _ = z
  unfold Pairs.terms_loop0
  refine blocks (fun s : Sums => s.values.val) (fun t => t.degree = s.degree ∧ t.len = s.len ∧ t.primes = s.primes)
    (RowsMeet 16384 fun c i a => a * 2 ^ 64 = transform c 14 1 z i) 0 16384 _ _ _ s ⟨rfl, rfl, rfl⟩
    (fun c it it' t hc hn hJ hl' _ => ?_) fun it it' t hn hJ h => ?_
  · unfold Pairs.terms_loop0.body
    simp only [hn, bind_tc_ok]
    have c3 : c.val < 3 := k3 ▸ hc
    refine row_cut U.a g c hg c3 fun a ha => row_cut U.ct g c hg c3 fun ct hct => row_cut U.keyed g c hg c3 fun ky hky => ?_
    refine row_cut V.a g c hg c3 fun a' ha' => row_cut V.ct g c hg c3 fun ct' hct' => row_cut V.keyed g c hg c3 fun ky' hky' => ?_
    refine aux_bind c3 fun T hT => row_cut h.w g c hg c3 fun w' hw' => ?_
    refine spec_bind (row_mut_patch t (hJ.2.1 ▸ hs.len) (hl'.trans hl) c c3) fun ⟨o, back⟩ ⟨o1, o2⟩ => ?_
    dsimp only at o1 o2
    step as ⟨o', back', t1, t2, t3⟩
    refine spec_bind (terms_row hT (aux_two_unit c) h.first ha hct hky ha' hct' hky' hw' (by scalar_tac)) fun r hr => ?_
    have e : (back' r).val = r.val := by rw [t3]; simp [List.setSlice!, o1, hr.1]
    have := o2 (back' r) (RowsMeet 16384 fun c i a => a * 2 ^ 64 = transform c 14 1 z i) (e ▸ hr.1) fun j hj => by
      rw [e]
      refine (RowsMeet.at hj).2 ⟨(hr.2 j hj).1, ?_⟩
      rw [(hr.2 j hj).2, ← hz, tr_pair hj]; simp only [Nat.mul_zero, pow_zero, one_mul]
    exact (spec_ok _).2 ⟨_, rfl, this.2.1.trans hJ.1, this.2.2.1.trans hJ.2.1, this.2.2.2.trans hJ.2.2, by rw [Nat.zero_add]; exact this.1⟩
  · unfold Pairs.terms_loop0.body
    simp only [hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hJ.1 ▸ hs.degree, hJ.2.1 ▸ hs.len, hJ.2.2 ▸ hs.primes, hs.shape, h.1.trans hl,
      fun c hc i hi => h.rows c (k3 ▸ hc) i hi⟩
theorem side_spec {p least sk w held time} (h : Keeps p D ph least sk w held time) (ht : time < 2 ^ 31) (hc : CrsIs P D c)
    {ct : Slice _} (hct : CtsAre ct.val D) {l : Slice I64} (hp : PhasesAre l.val D ph) (i : Usize) {k : Fin 176} (hk : k ∈ D.cts)
    (hi : i.val = k.val) : Pairs.side p c ct l i ⦃ r => ∃ held', Keeps r.2 D ph least sk w held' (time + 1) ∧
      held'[r.1.val]? = some k.val ∧ (r.2.recent.used.val[r.1.val]!).val = time + 1 ∧
      (∀ s < held'.length, s ≠ r.1.val → (r.2.recent.used.val[s]!).val ≤ time) ∧
      ∀ s < held.length, (p.recent.used.val[s]!).val = time → (∀ s' < held.length, s' ≠ s → (p.recent.used.val[s']!).val < time) →
        held'[s]? = held[s]? ⦄ := by
  have kc : k.val < D.L.cts := by simpa [Scene.cts] using hk
  have nv := n_val; have := k.2; have cnt := h.count; have := h.recent.2.2.1
  unfold Pairs.side
  refine spec_bind (position_spec h.recent ht i) fun ⟨⟨a, fresh⟩, r⟩ ⟨held', r1, r2, r3, r4, r5, r6⟩ => ?_
  dsimp only at *
  rw [hi] at r2 r5
  change (if fresh = true then _ else _) ⦃ _ ⦄
  split
  · rw [if_pos ‹_›] at r5
    have len : l.val.length = 16384 * D.L.cts := hp.ints.1
    have f0 : ring.N.val * i.val = 16384 * k.val := by rw [nv, hi]
    step as ⟨i0, a0⟩
    step as ⟨i1, a1⟩
    have f1 : ring.N.val * i1.val = 16384 * k.val + 16384 := by rw [nv, a1, hi, Nat.mul_succ]
    step as ⟨i2, a2⟩
    step as ⟨s, s1, s2⟩
    have sm : size (ph k) ≤ 2 ^ 52 := by have := hp.small k kc; rwa [nth, dif_pos k.2] at this
    have hs : Ints s.val 16384 (co (ph k)) := ⟨by scalar_tac, fun j hj => by
      have := at_row (c := k.val) hj
      rw [s1, sliced_at (by omega), a0, f0, hp.ints.2 _ (by omega), coefs]
      simp only [Nat.div_one, one_mul, this.1, this.2, nth, dif_pos k.2]⟩
    refine spec_bind own_bits fun b hb => spec_bind (of_whole b (by omega) hs fun j _ => (abs_co sm j).trans_lt (by norm_num)) fun e he => ?_
    rw [hb] at he
    obtain ⟨A, hA, hA'⟩ := hc.a k hk
    refine spec_bind (Pₘ := fun r => SideIs ⟨r.1, r.2.1, r.2.2, e⟩ D ph sk k) ?_ fun ⟨v0, v1, v2⟩ hv => ?_
    · unfold Pairs.side_loop
      let up (n : ℕ) (v : alloc.vec.Vec Evals) (x : ℕ → ℕ → ℤ) := v.val.length = n ∧ ∀ g < n, EvalsAre v.val[g]! 14 1 3 0 16384 (x g)
      refine index_loop _ (fun n (v : alloc.vec.Vec Evals × alloc.vec.Vec Evals × alloc.vec.Vec Evals) =>
        up n v.1 (fun g => centredAt g (D.s.a k)) ∧ up n v.2.1 (fun g => centredAt g (D.ct k)) ∧
          up n v.2.2 fun g => times (centredAt g (D.s.a k)) (co sk)) _ _ _ _ (by simp) ⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, rfl, by simp⟩
        (fun g it it' ⟨u0, u1, u2⟩ hg hn ⟨h0, h1, h2⟩ => ?_) fun it it' ⟨u0, u1, u2⟩ hn h => ?_
      · unfold Pairs.side_loop.body crs.Crs.impl.a
        simp only [hn, bind_tc_ok, secret_deref]
        dsimp only at *
        have g4 : g.val < 4 := hg
        obtain ⟨lt, eA⟩ := List.getElem?_eq_some_iff.1 hA
        have := h0.1; have := h1.1; have := h2.1; have := hct.1
        step as ⟨A', hA2⟩
        obtain rfl : A' = A := by rw [hA2, ← eA]; simp [hi]
        refine centred_bind hA' g g4 fun e1 he1 => ?_
        step as ⟨w0, hw0⟩
        step as ⟨C, hC⟩
        refine centred_bind (holds_one.1 (get_of hC ▸ hi ▸ hct.2 k hk)) g g4 fun e2 he2 => ?_
        step as ⟨w1, hw1⟩
        have p0 := Fourfold.push h0 hw0 he1
        have := p0.1
        step as ⟨e3, he3⟩
        refine spec_bind (evals_times (get_of he3 ▸ p0.2 g (by omega)) h.key le_rfl) fun e4 he4 => ?_
        step as ⟨w2, hw2⟩
        exact ⟨(w0, w1, w2), rfl, p0, Fourfold.push h1 hw1 he2, Fourfold.push h2 hw2 he4⟩
      · unfold Pairs.side_loop.body
        simp only [hn, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h.1, h.2.1, h.2.2, he, sm⟩
    have same {j : Fin 176} (e : some k.val = some j.val) : k = j := Fin.ext (Option.some.inj e)
    change (if a = p.sides.len then _ else _) ⦃ _ ⦄
    split
    · have ea : a.val = held.length := by scalar_tac
      obtain ⟨rfl, -⟩ | ⟨-, lt⟩ := r5
      swap; · omega
      step as ⟨v3, hv3⟩
      refine ⟨_, ⟨h.first, h.key, h.small, h.w, r1, by simp [hv3, cnt], fun s j hj => ?_⟩, r2, r3, r4, r6⟩
      by_cases c : s < held.length
      · rw [List.getElem?_append_left c] at hj
        rw [hv3, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos]; exact h.sides s j hj
      · have := (List.getElem?_eq_some_iff.1 hj).1
        obtain rfl : s = a.val := by simp at this; omega
        rw [← same (r2.symm.trans hj), hv3, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simpa [cnt, ea] using hv
    · have ea : a.val ≠ held.length := by scalar_tac
      obtain ⟨-, e⟩ | ⟨rfl, lt⟩ := r5
      · omega
      step as ⟨_, back, _, t2⟩
      refine ⟨_, ⟨h.first, h.key, h.small, h.w, r1, by simp [t2, cnt], fun s j hj => ?_⟩, r2, r3, r4, r6⟩
      have st := Patch.set (l := p.sides.val) (a := a.val) (P := fun _ v => v = ⟨v0, v1, v2, e⟩) (by omega) rfl
      show SideIs (back _).val[s]! _ _ _ _
      rw [t2, alloc.vec.Vec.set_val_eq]
      by_cases c : s = a.val
      · subst c; rw [← same (r2.symm.trans hj), st.2.1 _ le_rfl (by omega)]; exact hv
      · rw [List.getElem?_set_ne (Ne.symm c)] at hj
        rw [st.2.2 s (by omega)]; exact h.sides s j hj
  · rw [if_neg ‹_›] at r5
    subst r5
    exact (spec_ok _).2 ⟨_, ⟨h.first, h.key, h.small, h.w, r1, cnt, h.sides⟩, r2, r3, r4, r6⟩
theorem product_pair {p least sk w time} (h : PairsAre p D ph least sk w time) (ht : time < 2 ^ 20) (hc : CrsIs P D c)
    {ct : Slice _} (hct : CtsAre ct.val D) {l : Slice I64} (hp : PhasesAre l.val D ph) (a : Array Usize 2#usize) {k k' : Fin 176}
    (hk : k ∈ D.cts ∧ k' ∈ D.cts) (ha : nats a.val = [k.val, k'.val]) : Pairs.product p c ct l a ⦃ r =>
      PairsAre r.2 D ph least sk w (time + 2) ∧ Ints r.1.2.val 16384 (co (ph k * ph k')) ∧ size (ph k * ph k') ≤ 2 ^ 118 ∧
      Holds r.1.1 .Q1 1 1 fun _ => D.s.a k * D.s.a k' * w - D.ct k * (D.s.a k' * sk) - D.ct k' * (D.s.a k * sk) +
        if least then D.ct k * D.ct k' else 0 ⦄ := by
  obtain ⟨held, h⟩ := h
  have a0 : (a.val[0]!).val = k.val ∧ (a.val[1]!).val = k'.val := by
    obtain ⟨u, v, e⟩ := List.length_eq_two.1 a.property
    rw [e] at ha ⊢; simpa [nats] using ha
  unfold Pairs.product
  step as ⟨i, hi⟩
  refine spec_bind (side_spec h (by omega) hc hct hp i hk.1 (get_of hi ▸ a0.1)) fun ⟨x, p1⟩ ⟨h1, k1, x1, x2, x3, _⟩ => ?_
  step as ⟨j, hj⟩
  refine spec_bind (side_spec k1 (by omega) hc hct hp j hk.2 (get_of hj ▸ a0.2)) fun ⟨y, p2⟩ ⟨h2, k2, y1, _, _, y4⟩ => ?_
  dsimp only at *
  have x5 : h2[x.val]? = some k.val :=
    (y4 x (List.getElem?_eq_some_iff.1 x1).1 x2 fun s hs ne => Nat.lt_succ_of_le (x3 s hs ne)).trans x1
  refine spec_bind (residues_zero .Q1 ring.N (by simp [n_val])) fun o ho => ?_
  rw [n_val] at ho
  generalize hz : D.s.a k * D.s.a k' * w - D.ct k * (D.s.a k' * sk) - D.ct k' * (D.s.a k * sk) + (if least then D.ct k * D.ct k' else 0) = z
  refine spec_bind (Pₘ := fun r => Residues r .Q1 16384 (co z)) ?_ fun r hr => ?_
  · unfold Pairs.product_loop
    refine spec_mono (rows_loop (fun g f => ∀ i < 16384, f i = co z i % prime g) _ (residues_iff.1 ho) rfl rfl
      (fun g it it' s F hg hn hs _ => ?_) fun it it' s hn => ?_) fun s ⟨F, h1, h2⟩ => h1.residues fun g hg i hi => by
        rw [h2 g hg i hi]; simp [first]
    · unfold Pairs.product_loop.body
      simp only [hn, bind_tc_ok]
      have g4 : g.val < 4 := hg.2
      refine spec_bind (terms_spec k2 g x y g4 x5 y1) fun t ht => prime_at g4 fun q hq => ?_
      refine spec_bind (row_mut_spec hs g hg) fun ⟨u, back⟩ ⟨u1, u2⟩ => spec_bind (sums_residues ht (by omega) hq u u1.1) fun v hv => ?_
      refine (spec_ok _).2 ⟨_, _, rfl, u2 v (fun i => co z i % prime g) ⟨hv.1, fun i hi => ?_⟩, fun _ _ => rfl⟩
      have := pair_fits (least := least) (g := g) (a := D.s.a k) (t := D.ct k) (a' := D.s.a k') (t' := D.ct k') (w := w) k2.small hi
      rw [(hv.2 i hi).2 this.1, ← hz]; exact this.2
    · unfold Pairs.product_loop.body
      simp only [hn, bind_tc_ok]; rfl
  have := k2.count; have := (List.getElem?_eq_some_iff.1 x5).1; have := (List.getElem?_eq_some_iff.1 y1).1
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  have U := (get_of hu ▸ k2.sides x k x5).phase; have V := (get_of hv ▸ k2.sides y k' y1).phase
  exact spec_bind (own_product_spec U.1 V.1 ⟨le_rfl, le_rfl⟩ ⟨U.2, V.2⟩) fun w hw => (spec_ok _).2
    ⟨⟨h2, k2⟩, hw.1, hw.2, holds_one.2 hr⟩
end Refine.MoulinUnaided.Engine
