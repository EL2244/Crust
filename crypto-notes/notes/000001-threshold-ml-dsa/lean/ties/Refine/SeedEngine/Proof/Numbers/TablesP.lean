import Refine.SeedEngine.Proof.Numbers.Base
/-! # Tables of weights modulo P and q -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {k : keys.Keys}

theorem sets_most (hk : Keyed k) : k.sets.val.length ≤ 2 ^ 22 := hk.sets.1
/-- The low and the high part of a held set lie in the tables, and their products give φ. -/
theorem set_halves (hk : Keyed k) {i half : ℕ} (hi : i < k.sets.val.length) (hh : half = k.terms.n.val / 2) :
    setAt k i % 2 ^ half < 2 ^ half ∧ setAt k i / 2 ^ half < 2 ^ (k.terms.n.val - half) ∧
    ∀ {R : Type} [CommRing R] (x : ℕ → R) (a : R), bitsProd half (fun u => phi x a (2 ^ u) k.me.val) (setAt k i % 2 ^ half) *
      bitsProd (k.terms.n.val - half) (fun u => phi x a (2 ^ (half + u)) k.me.val) (setAt k i / 2 ^ half) = phi x a (setAt k i) k.me.val := by
  have hn := hk.valid.2.2.1
  have hU := setAt_lt hk hi
  refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_, fun x a => ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; rwa [show _ - _ + _ = k.terms.n.val by omega]
  · rw [phi_bitsProd _ _ _ (show k.terms.n.val ≤ 32 by omega) hU, ← bitsProd_split half _ fun u => phi x a (2 ^ u) k.me.val]
    congr 1; omega

theorem table_p_spec (factors : Slice U64) (f : ℕ → Fp) (hn : factors.val.length ≤ 16)
    (hf : ∀ u < factors.val.length, IsP factors.val[u]! (f u)) :
    draw.numbers.table_p factors ⦃ v => v.val.length = 2 ^ factors.val.length ∧
      ∀ S < 2 ^ factors.val.length, IsP v.val[S]! (bitsProd factors.val.length f S) ⦄ := by
  have big : 2 ^ factors.val.length ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hn
  unfold draw.numbers.table_p
  refine spec_bind (table_shl _ (by simp; omega)) fun i1 h1 => ?_
  have h1 : i1.val = 2 ^ factors.val.length := by simpa using h1
  refine spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  unfold draw.numbers.table_p_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => 1 ≤ k ∧ v.val.length = 2 ^ factors.val.length ∧
    ∀ S < k, IsP v.val[S]! (bitsProd factors.val.length f S)) _ _ _ _ (by simp [ho, h1]) ?_ ?_ ?_
  · refine ⟨by simp, by simp [ho, h1], fun S hS => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    rw [bitsProd_zero, ho, getElem!_pos _ _ (by simp [h1])]
    simpa using isP_one
  · rintro set it it' v hs e ⟨p1, l, p⟩
    have hs : set.val < 2 ^ factors.val.length := by simpa [ho, h1] using hs
    simp only [draw.numbers.table_p_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = set.val &&& (set.val - 1) := by rw [hb, UScalar.val_and, ha]
    have bl : b.val < set.val := by rw [hb]; exact Nat.and_le_right.trans_lt (by omega)
    refine spec_bind (cell_spec v b (by omega)) fun c hc => ?_
    refine spec_bind (lowest_spec set (by omega) hs (by omega)) fun t ⟨t1, t2⟩ => ?_
    step as ⟨t', ht'⟩
    have ht' : t'.val = t.val := by rw [ht']; scalar_tac
    refine spec_bind (Residue.slice_at_spec factors t' (by omega)) fun g hg => ?_
    refine spec_bind (mulP c g (hc ▸ p _ bl) (hg ▸ hf _ (by omega))) fun r hr => ?_
    step as ⟨o, back, _, hback⟩
    refine ⟨_, rfl, by omega, by simp [hback, l], fun S hS => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega)]
    split
    · subst S; rwa [t1.prod t2, ← hb, ← ht']
    · exact p S (by omega)
  · rintro it it' v e ⟨-, l, p⟩
    simp only [draw.numbers.table_p_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun S hS => p S (by simpa [ho, h1] using hS)⟩

theorem push_get {α : Type} [Inhabited α] {l : List α} {x : α} {n : ℕ} (hl : l.length = n) {p : ℕ → α → Prop} (h : ∀ u < n, p u l[u]!)
    (hx : p n x) : ∀ u < n + 1, p u (l ++ [x])[u]! := fun u hu => by
  subst hl
  by_cases c : u = l.length
  · subst c; simpa using hx
  · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h u (by omega)

theorem prime_factors (hk : Keyed k) :
    draw.numbers.Primes.new_loop ⟨0#usize, k.terms.n⟩ k.me (alloc.vec.Vec.new U64) (alloc.vec.Vec.new U32) ⦃ a b =>
      (a.val.length = k.terms.n.val ∧ ∀ u < k.terms.n.val, IsP a.val[u]! (phi pointP 0 (2 ^ u) k.me.val)) ∧
      b.val.length = k.terms.n.val ∧ ∀ u < k.terms.n.val, IsQ b.val[u]! (ratioQ k u) ⦄ := by
  have hn := hk.valid.2.2.1
  have hm := hk.me
  unfold draw.numbers.Primes.new_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec U64 × alloc.vec.Vec U32) =>
    (x.1.val.length = j ∧ ∀ u < j, IsP x.1.val[u]! (phi pointP 0 (2 ^ u) k.me.val)) ∧
      x.2.val.length = j ∧ ∀ u < j, IsQ x.2.val[u]! (ratioQ k u)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro u it it' ⟨a, b⟩ hu ee ⟨⟨l, p⟩, l', p'⟩
    dsimp only at l p l' p'
    have := usize_big
    simp only [draw.numbers.Primes.new_loop.body, ee, bind_tc_ok]
    refine spec_bind (Deal.one_shl u (by omega)) fun U hU => ?_
    refine spec_bind (phiP_spec U k.me (by omega)) fun r hr => ?_
    step as ⟨a', ha'⟩
    refine spec_bind (Deal.one_shl u (by omega)) fun V hV => ?_
    refine spec_bind (phiQ_spec V k.me 0#usize (by omega) (by simp)) fun s hs => ?_
    step as ⟨b', hb'⟩
    rw [hU] at hr; rw [hV] at hs
    refine ⟨(a', b'), rfl, by simp [ha', l], ?_, by simp [hb', l'], ?_⟩
    · dsimp only; rw [ha']; exact push_get (p := fun u x => IsP x (phi pointP 0 (2 ^ u) k.me.val)) l p hr
    · dsimp only; rw [hb']; exact push_get (p := fun u x => IsQ x (ratioQ k u)) l' p' hs
  · rintro it it' ⟨a, b⟩ ee h
    simp only [draw.numbers.Primes.new_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem drop_get {α : Type} [Inhabited α] (l : List α) (a u : ℕ) : (l.drop a)[u]! = l[a + u]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, ← List.getElem!_eq_getElem?_getD]

theorem primes_new (_ : Words64) (hk : Keyed k) : draw.numbers.Primes.new k ⦃ WeighsP k ⦄ := by
  have hn := hk.valid.2.2.1
  unfold draw.numbers.Primes.new
  step as ⟨half, hh⟩
  refine spec_bind (prime_factors hk) fun ⟨f, r⟩ ⟨⟨lf, pf⟩, lr, pr⟩ => ?_
  step as ⟨a, ha, la⟩
  have la : a.val.length = half.val := la
  refine spec_bind (table_q_spec a (ratioQ k) (by omega) fun u hu => ?_) fun v hv => ?_
  · have := pr u (by omega)
    rwa [ha, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  step as ⟨b, hb, lb⟩
  have lb : b.val.length = k.terms.n.val - half.val := by have : b.val.length = _ := lb; simpa [lr] using this
  refine spec_bind (table_q_spec b (fun u => ratioQ k (half.val + u)) (by omega) fun u hu => ?_) fun v' hv' => ?_
  · rw [hb, drop_get]; exact pr (half.val + u) (by omega)
  step as ⟨c, hc, lc⟩
  have lc : c.val.length = half.val := lc
  refine spec_bind (table_p_spec c (fun u => phi pointP 0 (2 ^ u) k.me.val) (by omega) fun u hu => ?_) fun w hw => ?_
  · have := pf u (by omega)
    rwa [hc, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
  step as ⟨d, hd, ld⟩
  have ld : d.val.length = k.terms.n.val - half.val := by have : d.val.length = _ := ld; simpa [lf] using this
  refine spec_bind (table_p_spec d (fun u => phi pointP 0 (2 ^ (half.val + u)) k.me.val) (by omega) fun u hu => ?_) fun w' hw' => ?_
  · rw [hd, drop_get]; exact pf (half.val + u) (by omega)
  rw [la] at hv; rw [lb] at hv'; rw [lc] at hw; rw [ld] at hw'
  refine (spec_ok _).2 fun i hi => ?_
  obtain ⟨u1, u2, u3⟩ := set_halves hk hi hh
  have eU := setAt_eq hi
  refine ⟨?_, ?_⟩
  · have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
    unfold draw.numbers.Primes.of
    dsimp only
    step as ⟨j, hj⟩
    have hj : j.val = setAt k i := by rw [hj, eU]; scalar_tac
    refine spec_bind (table_shl half (by omega)) fun i1 h1 => ?_
    have := Nat.two_pow_pos half.val
    step as ⟨i2, h2⟩
    step as ⟨x, hx⟩
    have hx : x.val = setAt k i % 2 ^ half.val := by rw [hx, UScalar.val_and, hj, h2, h1, Nat.and_two_pow_sub_one_eq_mod]
    refine spec_bind (cell_spec w x (by rw [hw.1]; omega)) fun g hg => ?_
    step as ⟨j', hj'⟩
    have hj' : j'.val = setAt k i := by rw [hj', eU]; scalar_tac
    step as ⟨y, hy⟩
    have hy : y.val = setAt k i / 2 ^ half.val := by rw [hy, hj', Nat.shiftRight_eq_div_pow]
    refine spec_bind (cell_spec w' y (by rw [hw'.1]; omega)) fun g' hg' => ?_
    refine spec_mono (mulP g g' (by rw [hg, hx]; exact hw.2 _ u1) (by rw [hg', hy]; exact hw'.2 _ u2)) fun z pz => ?_
    rwa [u3] at pz
  · unfold draw.numbers.Primes.residue
    refine halves _ half (by omega) fun x y hx hy => ?_
    rw [← eU] at hx hy
    rw [Gr.aget _ _ (by simp), Gr.aget _ _ (by simp)]
    simp only [bind_tc_ok]
    refine spec_bind (cell_spec v x (by rw [hv.1]; omega)) fun g hg => ?_
    refine spec_bind (cell_spec v' y (by rw [hv'.1]; omega)) fun g' hg' => ?_
    refine spec_mono (mulQ_spec g g' (by rw [hg, hx]; exact hv.2 _ u1) (by rw [hg', hy]; exact hv'.2 _ u2)) fun z pz => ?_
    rw [Draw.weightQ, ← u3]; exact pz

theorem primes_all (p : draw.numbers.Primes) (hp : WeighsP k p) (sets : Slice U32) (e : sets.val = k.sets.val) :
    draw.numbers.Primes.all p sets ⦃ r => r.val.length = k.sets.val.length ∧ ∀ i < k.sets.val.length, IsP r.val[i]! (weightP k i) ⦄ := by
  unfold draw.numbers.Primes.all draw.numbers.Primes.all_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec U64) => r.val.length = j ∧ ∀ i < j, IsP r.val[i]! (weightP k i)) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro i it it' v hi ee ⟨l, h⟩
    have hi : i.val < sets.val.length := by simpa using hi
    have := sets.property
    simp only [draw.numbers.Primes.all_loop.body, ee, bind_tc_ok]
    step as ⟨U, hU⟩
    have hU : U = k.sets.val[i.val]'(e ▸ hi) := by simp [hU, e]
    refine spec_bind (hU ▸ (hp i.val (e ▸ hi)).1) fun r hr => ?_
    step as ⟨v', hv'⟩
    exact ⟨_, rfl, by simp [hv', l], by rw [hv']; exact push_get (p := fun u x => IsP x (weightP k u)) l h hr⟩
  · rintro it it' v ee h
    simp only [draw.numbers.Primes.all_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [e] using h⟩

end Refine.SeedEngine.Batch.Proof.Num
