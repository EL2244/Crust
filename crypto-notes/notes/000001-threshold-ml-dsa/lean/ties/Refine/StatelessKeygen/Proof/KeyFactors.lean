import Refine.StatelessKeygen.Proof.KeyHash
import Refine.StatelessKeygen.Proof.Extension
/-! # Powers, the factors of the trits, and the key from them -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem key_values : keygen.key.VALUES.val = 5635 := by unfold keygen.key.VALUES; rfl
theorem key_trits : keygen.key.TRITS.val = 5632 := by unfold keygen.key.TRITS; rfl
theorem key_rho_values : keygen.key.RHO_VALUES.val = 20 := by unfold keygen.key.RHO_VALUES; rfl
theorem ring_q : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
@[step] theorem key_coeffs_spec : keygen.key.COEFFS ⦃ r => r.val = 2816 ⦄ := by
  unfold keygen.key.COEFFS
  step as ⟨r, e⟩
  rw [e, key_trits]
theorem key_ite {α : Type} {c : Prop} [Decidable c] {x y : Result α} {P : α → Prop} (h : c → x ⦃ r => P r ⦄)
    (h' : ¬ c → y ⦃ r => P r ⦄) : (if c then x else y) ⦃ r => P r ⦄ := by
  split_ifs with w
  exacts [h w, h' w]

theorem power_loop_spec (e b o : U32) (hb : b.val < q) (ho : o.val < q) :
    keygen.key.power_loop e b o ⦃ r => r.val < q ∧ (r.val : Fq) = o.val * (b.val : Fq) ^ e.val ⦄ := by
  unfold keygen.key.power_loop
  refine loop.spec_decr_nat (fun x => x.1.val) (fun x => x.2.1.val < q ∧ x.2.2.val < q ∧
    (x.2.2.val : Fq) * (x.2.1.val : Fq) ^ x.1.val = o.val * (b.val : Fq) ^ e.val) _ _ _ ?_ ⟨hb, ho, rfl⟩
  rintro ⟨e', b', o'⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [keygen.key.power_loop.body]
  refine key_ite (fun c => ?_) fun c => ?_
  · have pos : 0 < e'.val := by scalar_tac
    step as ⟨i, ei⟩
    have iv : i.val = e'.val % 2 := by rw [ei, UScalar.val_and]; exact Nat.and_one_is_mod _
    have out : (if i = 1#u32 then mldsa.ring.mul o' b' else ok o') ⦃ r => r.val < q ∧
        (r.val : Fq) = o'.val * (b'.val : Fq) ^ (e'.val % 2) ⦄ := by
      split_ifs with d
      · have : e'.val % 2 = 1 := by rw [← iv, d]; rfl
        exact spec_mono (Mldsa.mul_spec o' b' h2 h1) fun r h => ⟨h.1, by rw [h.2, this, pow_one]⟩
      · have : e'.val % 2 = 0 := by
          have : i.val ≠ 1 := fun h => d (UScalar.eq_of_val_eq h)
          omega
        exact (spec_ok _).2 ⟨h2, by rw [this]; simp⟩
    step with out as ⟨o1, lo, eo⟩
    step as ⟨b1, lb, eb⟩
    step as ⟨e1, ee, _⟩
    have ev : e1.val = e'.val / 2 := by rw [ee, Nat.shiftRight_eq_div_pow]
    refine ⟨lb, lo, ?_, by omega⟩
    rw [← h3, eo, eb, ev, ← sq, ← pow_mul, mul_assoc, ← pow_add]
    congr 2; omega
  · have : e'.val = 0 := by scalar_tac
    exact (spec_ok _).2 ⟨h2, by rw [← h3, this]; simp⟩
theorem power_spec (x e : U32) (hx : x.val < q) :
    keygen.key.power x e ⦃ r => r.val < q ∧ (r.val : Fq) = (x.val : Fq) ^ e.val ⦄ :=
  spec_mono (power_loop_spec e x 1#u32 hx (by decide)) fun r h => ⟨h.1, by rw [h.2]; simp⟩
theorem fermat_inv (x : Fq) : x ^ (q - 2) = x⁻¹ := by
  by_cases h : x = 0
  · subst h; simp [q]
  · have := ZMod.pow_card_sub_one_eq_one h
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]; exact this
theorem key_inverse_spec (x : U32) (hx : x.val < q) :
    keygen.key.inverse x ⦃ r => r.val < q ∧ (r.val : Fq) = (x.val : Fq)⁻¹ ⦄ := by
  have := ring_q
  unfold keygen.key.inverse
  step as ⟨i, ei⟩
  refine spec_mono (power_spec x i hx) fun r h => ⟨h.1, ?_⟩
  rw [h.2, ei, this]; exact fermat_inv _

/-- The crate's factors hold the places of f, with α and β at each. -/
structure IsFactors (x : keygen.key.Factors) (f : List (Fq × ℕ)) : Prop where
  length : f.length = 5632
  places : nats x.places.val = f.map (·.2) ∧ ∀ y ∈ f, y.2 < 5635
  alpha : Low x.alpha.val ∧ vals x.alpha.val = f.map fun y => 1 / (1898495 * y.1 ^ 1862315)
  beta : Low x.beta.val ∧ vals x.beta.val = f.map fun y => -1 / (1898495 * (y.1 ^ 1862315) ^ 2)

/-- The nonzero values among the first k, with their places, at most 5632 of them. -/
def kept (l : List Fq) (k : ℕ) : List (Fq × ℕ) := ((l.zipIdx.take k).filter (·.1 ≠ 0)).take 5632
theorem kept_succ (l : List Fq) (k : ℕ) (h : k < l.length) : kept l (k + 1) =
    if l[k] ≠ 0 ∧ (kept l k).length < 5632 then kept l k ++ [(l[k], k)] else kept l k := by
  unfold kept
  rw [List.take_succ_eq_append_getElem (l := l.zipIdx) (i := k) (by simpa using h), List.filter_append, List.getElem_zipIdx, Nat.zero_add]
  by_cases z : l[k] = 0
  · simp [z]
  · simp only [ne_eq, z, not_false_eq_true, decide_true, List.filter_cons_of_pos, List.filter_nil, true_and, List.length_take]
    split_ifs with c
    · have c' : ((l.zipIdx.take k).filter fun x => decide ¬x.1 = 0).length < 5632 := by omega
      rw [List.take_of_length_le (by rw [List.length_append]; exact c'), List.take_of_length_le c'.le]
    · rw [List.take_append_of_le_length (by simp at c ⊢; omega)]
theorem Low.push {l : List U32} {x : U32} (h : Low l) (hx : x.val < q) : Low (l ++ [x]) := fun y hy => by
  rcases List.mem_append.1 hy with c | c
  exacts [h y c, List.mem_singleton.1 c ▸ hx]
theorem cast_zero_iff {x : U32} (h : x.val < q) : (x.val : Fq) = 0 ↔ x.val = 0 :=
  ⟨fun e => by rw [← val_cast h, e]; rfl, fun e => by rw [e]; rfl⟩

theorem alpha_eq (p : Fq) : p⁻¹ * ((1898495 : ℕ) : Fq)⁻¹ = 1 / (1898495 * p) := by
  rw [one_div, mul_inv, mul_comm, Nat.cast_ofNat]
theorem beta_eq (p : Fq) : 0 - p⁻¹ * p⁻¹ * ((1898495 : ℕ) : Fq)⁻¹ = -1 / (1898495 * p ^ 2) := by
  rw [zero_sub, neg_div, one_div, mul_inv, mul_comm, Nat.cast_ofNat, sq, mul_inv]

theorem factors_spec (c : Slice U32) (lo : Low c.val) (h : c.val.length = 5635) :
    keygen.key.factors c ⦃ r => Gives r (factors (vals c.val)) IsFactors ⦄ := by
  have big := usize_big; have hv := key_values; have ht := key_trits; have hq := ring_q
  unfold keygen.key.factors keygen.key.factors_loop
  rw [if_neg (by scalar_tac)]
  have sp : keygen.key.SPREAD.val = 1898495 := by unfold keygen.key.SPREAD; rfl
  have rp : keygen.key.ROOT_POWER.val = 1862315 := by unfold keygen.key.ROOT_POWER; rfl
  step with key_inverse_spec keygen.key.SPREAD (by rw [sp]; decide) as ⟨scale, ls, es⟩
  rw [sp] at es
  let I (k : ℕ) (x : alloc.vec.Vec Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32 × Bool) : Prop :=
    let f := kept (vals c.val) k
    nats x.1.val = f.map (·.2) ∧ (Low x.2.1.val ∧ vals x.2.1.val = f.map fun y => 1 / (1898495 * y.1 ^ 1862315)) ∧
    (Low x.2.2.1.val ∧ vals x.2.2.1.val = f.map fun y => -1 / (1898495 * (y.1 ^ 1862315) ^ 2)) ∧
    (x.2.2.2 = true ↔ ∀ y ∈ f, y.1 ^ ((q - 1) / 3) = 1)
  refine spec_bind (Pₘ := I 5635) (index_loop _ I _ _ _ _ (by simp) ?_ ?_ ?_) ?_
  · simp [I, kept, nats, vals, Low, alloc.vec.Vec.with_capacity]
  · rintro i it it' ⟨v, a, b, fine⟩ hi e ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩
    dsimp only at h1 h2 h2' h3 h3' h4
    have hi' : i.val < c.val.length := by omega
    have lv : v.val.length = (kept (vals c.val) i.val).length := by simpa using congrArg List.length h1
    have la : a.val.length = v.val.length := by rw [lv]; simpa using congrArg List.length h2'
    have lb : b.val.length = v.val.length := by rw [lv]; simpa using congrArg List.length h3'
    have ks := kept_succ (vals c.val) i.val (by simpa using hi')
    simp only [keygen.key.factors_loop.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have lx : x.val < q := ex ▸ lo _ (List.getElem_mem hi')
    have vx : (vals c.val)[i.val]'(by simpa using hi') = x.val := by simp [vals, ex]
    rw [vx] at ks
    simp only [ne_eq, cast_zero_iff lx] at ks
    refine key_ite (fun z => key_ite (fun t => ?_) fun t => ?_) fun z => ?_
    · have test : (if fine = true then do
          let i2 ← mldsa.ring.Q - 1#u32
          let i3 ← i2 / 3#u32
          let i4 ← keygen.key.power x i3
          ok (decide (i4 = 1#u32)) else ok false) ⦃ r => r = true ↔ fine = true ∧ (x.val : Fq) ^ ((q - 1) / 3) = 1 ⦄ := by
        split_ifs with d
        · step as ⟨i2, e2⟩
          step as ⟨i3, e3⟩
          step with power_spec x i3 lx as ⟨i4, l4, e4⟩
          rw [e3, e2, hq] at e4
          simp only [decide_eq_true_eq, d, true_and]
          refine ⟨fun h => by rw [← e4, h]; rfl, fun h => UScalar.eq_of_val_eq ?_⟩
          rw [← val_cast l4, e4, h]; rfl
        · simp [d]
      step with test as ⟨fine1, ef⟩
      step with power_spec x keygen.key.ROOT_POWER lx as ⟨p, lp, ep⟩
      step with key_inverse_spec p lp as ⟨u, lu, eu⟩
      step as ⟨v1, ev⟩
      step as ⟨al, ll, el⟩
      step as ⟨a1, ea⟩
      step as ⟨uu, luu, euu⟩
      step as ⟨us, lus, eus⟩
      step with Mldsa.sub_spec 0#u32 us (by decide) lus as ⟨be, lbe, ebe⟩
      step as ⟨b1, eb⟩
      rw [if_pos ⟨by scalar_tac, by scalar_tac⟩] at ks
      refine ⟨_, rfl, ?_⟩
      simp only [I, ks, ev, ea, eb, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
      refine ⟨by rw [← h1]; simp [nats], ⟨h2.push ll, ?_⟩, ⟨h3.push lbe, ?_⟩, ?_⟩
      · rw [← h2']; simp only [vals, List.map_append, List.map_singleton, el, eu, ep, es, rp, alpha_eq]
      · rw [← h3']; simp only [vals, List.map_append, List.map_singleton, ebe, eus, euu, eu, ep, es, rp, Nat.cast_zero, beta_eq]
      · rw [ef, h4]
        exact ⟨fun h y hy => hy.elim (h.1 y) fun e => by subst e; exact h.2,
          fun h => ⟨fun y hy => h y (.inl hy), h (_, i.val) (.inr rfl)⟩⟩
    · rw [if_neg (by scalar_tac)] at ks
      exact (spec_ok _).2 ⟨_, rfl, by simp only [I, ks]; exact ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩⟩
    · rw [if_neg (by scalar_tac)] at ks
      exact (spec_ok _).2 ⟨_, rfl, by simp only [I, ks]; exact ⟨h1, ⟨h2, h2'⟩, ⟨h3, h3'⟩, h4⟩⟩
  · rintro it it' ⟨v, a, b, fine⟩ e hI
    simp only [keygen.key.factors_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv ▸ hI⟩
  · rintro ⟨v, a, b, fine⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have k : kept (vals c.val) 5635 = ((vals c.val).zipIdx.filter (·.1 ≠ 0)).take 5632 := by
      unfold kept; rw [List.take_of_length_le (l := (vals c.val).zipIdx) (by simp [h])]
    have lv : v.val.length = (kept (vals c.val) 5635).length := by simpa using congrArg List.length h1
    have le : (kept (vals c.val) 5635).length ≤ 5632 := by simp [kept]
    unfold factors
    simp only [← k]
    refine key_ite (fun f => key_ite (fun t => ?_) fun t => ?_) fun f => ?_
    · rw [if_neg fun g => absurd g.1 (by scalar_tac)]; exact (spec_ok _).2 rfl
    · have l : (kept (vals c.val) 5635).length = 5632 := by scalar_tac
      rw [if_pos ⟨l, h4.1 f⟩]
      refine (spec_ok _).2 ⟨l, ⟨h1, fun y hy => ?_⟩, h2, h3⟩
      have := List.mem_zipIdx (List.mem_of_mem_filter (List.mem_of_mem_take (k ▸ hy)))
      have l' := vals_length c.val
      omega
    · rw [if_neg fun g => f (h4.2 g.2)]; exact (spec_ok _).2 rfl

theorem key_from_spec {x f} (hf : IsFactors x f) (a sq : Slice U32) {A S} (ha : Has 5635 a.val A) (hs : Has 5635 sq.val S) :
    keygen.key.key_from x a sq ⦃ r => Has 2816 r.val (keyFrom f A S) ⦄ := by
  have big := usize_big
  have lp : x.places.val.length = 5632 := by rw [← hf.length]; simpa using congrArg List.length hf.places.1
  have la : x.alpha.val.length = 5632 := by rw [← hf.length]; simpa using congrArg List.length hf.alpha.2
  have lb : x.beta.val.length = 5632 := by rw [← hf.length]; simpa using congrArg List.length hf.beta.2
  have at' (n : ℕ) (hn : n < 5632) : (x.places.val[n]!).val = f[n]!.2 ∧ f[n]!.2 < 5635 ∧
      ((x.alpha.val[n]!).val < q ∧ ((x.alpha.val[n]!).val : Fq) = 1 / (1898495 * f[n]!.1 ^ 1862315)) ∧
      (x.beta.val[n]!).val < q ∧ ((x.beta.val[n]!).val : Fq) = -1 / (1898495 * (f[n]!.1 ^ 1862315) ^ 2) := by
    have lf := hf.length
    rw [getElem!_pos x.places.val n (by omega), getElem!_pos f n (by omega), getElem!_pos x.alpha.val n (by omega),
      getElem!_pos x.beta.val n (by omega)]
    refine ⟨?_, hf.places.2 _ (List.getElem_mem _), ⟨hf.alpha.1 _ (List.getElem_mem _), ?_⟩, hf.beta.1 _ (List.getElem_mem _), ?_⟩
    · simpa [nats] using List.getElem_of_eq hf.places.1 (i := n) (by simp; omega)
    · simpa only [vals, List.getElem_map] using List.getElem_of_eq hf.alpha.2 (i := n) (by simp; omega)
    · simpa only [vals, List.getElem_map] using List.getElem_of_eq hf.beta.2 (i := n) (by simp; omega)
  have al := ha.length; have sl := hs.length
  unfold keygen.key.key_from keygen.key.key_from_loop
  step as ⟨n, en⟩
  step as ⟨s, es⟩
  step as ⟨n', en'⟩
  have ls : s.val.length = 2816 := by rw [es, List.length_replicate, en]
  refine spec_mono (Nunatak.vec_fill _ id id (fun i v => v.val < q ∧ (v.val : Fq) = keyFrom f A S i) 0#usize n' s (by simp)
    (by omega) ?_ ?_) ?_
  · intro i it it' y _ hi e ly _
    have hi' : i.val < 2816 := by omega
    obtain ⟨p1, q1, ⟨a1, a1'⟩, b1, b1'⟩ := at' i.val (by omega)
    obtain ⟨p2, q2, ⟨a2, a2'⟩, b2, b2'⟩ := at' (2816 + i.val) (by omega)
    simp only [keygen.key.key_from_loop.body, e, bind_tc_ok, id, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step with Nunatak.vec_read x.places i (by omega) as ⟨k1, e1⟩
    step as ⟨c, ec⟩
    step as ⟨j, ej⟩
    step with Nunatak.vec_read x.places j (by omega) as ⟨k2, e2⟩
    rw [ej, ec] at e2
    have v1 : k1.val = f[i.val]!.2 := e1 ▸ p1
    have v2 : k2.val = f[2816 + i.val]!.2 := e2 ▸ p2
    obtain ⟨A1, A1'⟩ := ha.get (i := k1.val) (by omega); obtain ⟨S1, S1'⟩ := hs.get (i := k1.val) (by omega)
    obtain ⟨A2, A2'⟩ := ha.get (i := k2.val) (by omega); obtain ⟨S2, S2'⟩ := hs.get (i := k2.val) (by omega)
    step with Nunatak.vec_read x.alpha i (by omega) as ⟨w1, f1⟩
    step with Nunatak.slice_read a k1 (by omega) as ⟨w2, f2⟩
    step with Mldsa.mul_spec w1 w2 (f1 ▸ a1) (f2 ▸ A1) as ⟨m1, l1, g1⟩
    step with Nunatak.vec_read x.beta i (by omega) as ⟨w3, f3⟩
    step with Nunatak.slice_read sq k1 (by omega) as ⟨w4, f4⟩
    step with Mldsa.mul_spec w3 w4 (f3 ▸ b1) (f4 ▸ S1) as ⟨m2, l2, g2⟩
    step as ⟨t1, lt1, et1⟩
    step as ⟨c2, ec2⟩
    step as ⟨j2, ej2⟩
    step with Nunatak.vec_read x.alpha j2 (by omega) as ⟨w5, f5⟩
    rw [ej2, ec2] at f5
    step with Nunatak.slice_read a k2 (by omega) as ⟨w6, f6⟩
    step with Mldsa.mul_spec w5 w6 (f5 ▸ a2) (f6 ▸ A2) as ⟨m3, l3, g3⟩
    step as ⟨c3, ec3⟩
    step as ⟨j3, ej3⟩
    step with Nunatak.vec_read x.beta j3 (by omega) as ⟨w7, f7⟩
    rw [ej3, ec3] at f7
    step with Nunatak.slice_read sq k2 (by omega) as ⟨w8, f8⟩
    step with Mldsa.mul_spec w7 w8 (f7 ▸ b2) (f8 ▸ S2) as ⟨m4, l4, g4⟩
    step as ⟨t2, lt2, et2⟩
    step with Mldsa.mul_spec 3#u32 t1 (by decide) lt1 as ⟨m5, l5, g5⟩
    step as ⟨z, lz, ez⟩
    step with Nunatak.vec_write y i (by omega) as ⟨_, back, _, eb⟩
    refine ⟨z, _, lz, ?_, eb z, rfl⟩
    rw [ez, g5, et1, et2, g1, g2, g3, g4, f1, f2, f3, f4, f5, f6, f7, f8, a1', a2', b1', b2', A1', A2', S1', S2', v1, v2]
    rfl
  · intro it it' y e
    simp [keygen.key.key_from_loop.body, e]
  · rintro _ ⟨y, rfl, ly, hy, -⟩
    exact has_of_get (ly.trans ls) fun i hi => hy i (by simp) (by omega)

end Refine.StatelessKeygen
