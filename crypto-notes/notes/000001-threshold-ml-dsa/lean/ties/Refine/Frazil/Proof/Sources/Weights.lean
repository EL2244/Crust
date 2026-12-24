import Refine.Frazil.Proof.Sources.Base
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.Fq
/-! # Tables of weights -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)

/-- The product of f over the bits of S under n. -/
def bitsProd {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → R) (S : ℕ) : R := ∏ u ∈ Finset.range n, if S.testBit u then f u else 1
theorem bitsProd_split {R : Type} [CommMonoid R] (a b : ℕ) (f : ℕ → R) (S : ℕ) :
    bitsProd (a + b) f S = bitsProd a f (S % 2 ^ a) * bitsProd b (fun u => f (a + u)) (S / 2 ^ a) := by
  rw [bitsProd, Finset.prod_range_add, bitsProd, bitsProd]
  congr 1
  · exact Finset.prod_congr rfl fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [Finset.mem_range.1 hu]
  · exact Finset.prod_congr rfl fun u _ => by rw [Nat.testBit_div_two_pow, Nat.add_comm]
theorem phi_bitsProd {R : Type} [CommRing R] (x : ℕ → R) (a : R) {n U : ℕ} (j : ℕ) (hn : n ≤ 32) (hU : U < 2 ^ n) :
    phi x a U j = bitsProd n (fun u => phi x a (2 ^ u) j) U := by
  rw [bitsProd, ← Finset.prod_filter, phi]
  have e : members U = (Finset.range n).filter fun u => U.testBit u := by
    ext u
    simp only [mem_members, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    by_contra c
    have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))
    simp [this] at h
  rw [e]
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [phi, members_two_pow (by have := (Finset.mem_filter.1 hu).1; simp at this; omega), Finset.prod_singleton]
theorem bitsProd_low {R : Type} [CommMonoid R] {n S : ℕ} (f : ℕ → R) (h : S < 2 ^ n) : bitsProd (n + 1) f S = bitsProd n f S := by
  rw [bitsProd, Finset.prod_range_succ, Nat.testBit_lt_two_pow h]; simp [bitsProd]
theorem bitsProd_high {R : Type} [CommMonoid R] {n S : ℕ} (f : ℕ → R) (h : S < 2 ^ n) :
    bitsProd (n + 1) f (2 ^ n + S) = bitsProd n f S * f n := by
  rw [bitsProd_split, Nat.add_mod_left, Nat.mod_eq_of_lt h, Nat.add_div_left _ (Nat.two_pow_pos n), Nat.div_eq_of_lt h]
  simp [bitsProd]

section
variable {T R : Type} [Inhabited T] [CommMonoid R] (Is : T → R → Prop)
/-- The products over all subsets of n factors. -/
def Table (n : ℕ) (f : ℕ → R) (v : List T) : Prop := v.length = 2 ^ n ∧ ∀ S < 2 ^ n, Is v[S]! (bitsProd n f S)
theorem Table.start {x : T} (h : Is x 1) (f : ℕ → R) : Table Is 0 f [x] := ⟨rfl, fun S hS => by
  obtain rfl : S = 0 := by simpa using hS
  simpa [bitsProd] using h⟩
/-- A loop that appends each entry times a factor. -/
theorem double_loop {n : ℕ} {f : ℕ → R} (hn : n ≤ 16) (out : alloc.vec.Vec T) (h : Table Is n f out.val)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec T) y, i.val < x.val.length → x.val.length < 2 ^ 18 → nextOf it = ok (some i, it') →
      Is x.val[i.val]! y → body (it, x) ⦃ r => ∃ x' v, r = .cont (it', x') ∧ x'.val = x.val ++ [v] ∧ Is v (y * f n) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, out.len⟩, out) ⦃ r => Table Is (n + 1) f r.val ⦄ := by
  have p : 2 ^ n ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hn
  have hl : out.len.val = 2 ^ n := by simp [h.1]
  refine index_loop _ (fun k (x : alloc.vec.Vec T) => x.val.length = 2 ^ n + k ∧ ∀ S < 2 ^ n + k, Is x.val[S]! (bitsProd (n + 1) f S))
    _ _ _ _ (by simp) ⟨by simpa using h.1, fun S hS => by rw [bitsProd_low f (by simpa using hS)]; exact h.2 S (by simpa using hS)⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, q⟩
    have q' := q i.val (by omega)
    rw [bitsProd_low f (by omega)] at q'
    refine spec_mono (hs i it it' x _ (by omega) (by omega) e q') ?_
    rintro _ ⟨x', v, rfl, hx, hv⟩
    refine ⟨_, rfl, by simp [hx, l, Nat.add_assoc], fun S hS => ?_⟩
    rw [hx]
    by_cases c : S = 2 ^ n + i.val
    · subst c; rw [bitsProd_high f (by omega), ← l]; simpa using hv
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact q S (by omega)
  · rintro it it' x e ⟨l, q⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, by rw [l, hl, pow_succ]; omega, fun S hS => q S (by rw [hl]; rw [pow_succ] at hS; omega)⟩
/-- The two entries that each function `of` of sources.rs reads. -/
theorem halves {a b : ℕ} {f : ℕ → R} {u v : List T} (hu : Table Is a f u) (hv : Table Is b (fun i => f (a + i)) v) {U : ℕ} (h : U < 2 ^ (a + b)) :
    U % 2 ^ a < u.length ∧ U / 2 ^ a < v.length ∧ ∃ x y, Is u[U % 2 ^ a]! x ∧ Is v[U / 2 ^ a]! y ∧ x * y = bitsProd (a + b) f U := by
  have h1 : U % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have h2 : U / 2 ^ a < 2 ^ b := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a), ← pow_add, Nat.add_comm]; exact h
  exact ⟨hu.1 ▸ h1, hv.1 ▸ h2, _, _, hu.2 _ h1, hv.2 _ h2, (bitsProd_split a b f U).symm⟩
end
theorem one_shl (u : Usize) (h : u.val < 32) : (1#u32 <<< u : Result U32) ⦃ r => r.val = 2 ^ u.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  rw [U32.size, U32.numBits]
  exact Nat.pow_lt_pow_right (by norm_num) h
/-- The places that each function `of` of sources.rs reads. -/
theorem low_place (U : U32) {half m : Usize} (hm : m.val = 2 ^ half.val - 1) : (UScalar.cast .Usize U &&& m).val = U.val % 2 ^ half.val := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]; congr 1; scalar_tac
theorem high_place (U : U32) (half : Usize) (h : half.val < 32) :
    (UScalar.cast .Usize U >>> half : Result Usize) ⦃ r => r.val = U.val / 2 ^ half.val ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftRight_eq_div_pow]; congr 1; scalar_tac

/-! ## Modulo P -/
theorem double_p_spec {n : ℕ} {f : ℕ → Fp} (hn : n ≤ 16) (out : alloc.vec.Vec U64) (h : Table IsP n f out.val) (x : U64) (hx : IsP x (f n)) :
    sources.double_p out x ⦃ r => Table IsP (n + 1) f r.val ⦄ := by
  unfold sources.double_p sources.double_p_loop
  refine double_loop IsP hn out h _ ?_ ?_
  · intro i it it' v y hi hl e hy
    have := usize_big
    simp only [sources.double_p_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [getElem!_pos v.val _ hi, ← ha] at hy
    step with Large.mulP a x hy hx as ⟨b, hb⟩
    step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, hb⟩
  · intro it it' v e
    simp [sources.double_p_loop.body, e]
theorem part_p_spec {k : seed_engine.keys.Keys} (hk : Seeded k) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ 31) (h : b.val - a.val ≤ 16) :
    sources.part_p k a b ⦃ r => Table IsP (b.val - a.val) (fun i => phi pointP 0 (2 ^ (a.val + i)) k.me.val) r.val ⦄ := by
  have hm : k.me.val < 32 := by have := hk.me; have := hk.valid.2.2.1; omega
  have := usize_big
  unfold sources.part_p sources.part_p_loop
  step as ⟨d, hd⟩
  refine spec_bind (shl_one d (by omega)) fun c hc => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun v hv => ?_
  rw [with_capacity_val, List.nil_append] at hv
  refine index_loop _ (fun j (x : alloc.vec.Vec U64) => a.val ≤ j ∧ Table IsP (j - a.val) (fun i => phi pointP 0 (2 ^ (a.val + i)) k.me.val) x.val)
    _ _ _ _ hab ⟨le_rfl, by rw [hv, Nat.sub_self]; exact Table.start IsP Large.isP_one _⟩ ?_ ?_
  · rintro u it it' x hu e ⟨l, q⟩
    simp only [sources.part_p_loop.body, e, bind_tc_ok]
    step with one_shl u (by omega) as ⟨U, hU⟩
    step with Large.phiP_spec U k.me hm as ⟨y, hy⟩
    step with double_p_spec (by omega) x q y (by rwa [hU, show u.val = a.val + (u.val - a.val) by omega] at hy) as ⟨z, hz⟩
    exact ⟨_, rfl, by omega, by rwa [show u.val + 1 - a.val = u.val - a.val + 1 by omega]⟩
  · rintro it it' x e ⟨-, q⟩
    simp only [sources.part_p_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem overP_spec {k : seed_engine.keys.Keys} (hk : Seeded k) : sources.OverP.new k ⦃ WeighsP k ⦄ := by
  have hn := hk.valid.2.2.1
  unfold sources.OverP.new
  step as ⟨half, hh⟩
  step with part_p_spec hk 0#usize half (by simp) (by omega) (by simp; omega) as ⟨u, hu⟩
  step with part_p_spec hk half k.terms.n (by omega) hn (by omega) as ⟨v, hv⟩
  intro U hU
  simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, Nat.zero_add] at hu
  have e : half.val + (k.terms.n.val - half.val) = k.terms.n.val := by omega
  obtain ⟨l1, l2, x, y, hx, hy, hxy⟩ := halves IsP hu hv (U := U.val) (by rwa [e])
  unfold sources.OverP.of
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with shl_one half (by omega) as ⟨c, hc⟩
  have := Nat.two_pow_pos half.val
  step as ⟨m, hm⟩
  have lo := low_place U (half := half) (m := m) (by omega)
  obtain rfl : a = u := by simpa using ha
  step as ⟨s, hs⟩
  step as ⟨b, hb⟩
  obtain rfl : b = v := by simpa using hb
  step with high_place U half (by omega) as ⟨i, hi⟩
  step as ⟨t, ht⟩
  rw [phi_bitsProd _ _ _ (by omega) hU, ← e, ← hxy]
  exact Large.mulP s t (by rwa [hs, ← getElem!_pos, lo]) (by rwa [ht, ← getElem!_pos, hi])

/-! ## Modulo q -/
theorem double_q_spec {n : ℕ} {f : ℕ → Fq} (hn : n ≤ 16) (out : alloc.vec.Vec U32) (h : Table IsQ n f out.val) (x : U32) (hx : IsQ x (f n)) :
    sources.double_q out x ⦃ r => Table IsQ (n + 1) f r.val ⦄ := by
  unfold sources.double_q sources.double_q_loop
  refine double_loop IsQ hn out h _ ?_ ?_
  · intro i it it' v y hi hl e hy
    have := usize_big
    simp only [sources.double_q_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [getElem!_pos v.val _ hi, ← ha] at hy
    step with mulQ_spec a x hy hx as ⟨b, hb⟩
    step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, hb⟩
  · intro it it' v e
    simp [sources.double_q_loop.body, e]
theorem part_q_spec {k : seed_engine.keys.Keys} (hk : Seeded k) (s a b : Usize) (hs : s.val ≤ 32) (hab : a.val ≤ b.val) (hb : b.val ≤ 31)
    (h : b.val - a.val ≤ 16) :
    sources.part_q k s a b ⦃ r => Table IsQ (b.val - a.val) (fun i => phi pointQ (-(s.val : Fq)) (2 ^ (a.val + i)) k.me.val) r.val ⦄ := by
  have hm : k.me.val < 32 := by have := hk.me; have := hk.valid.2.2.1; omega
  have := usize_big
  unfold sources.part_q sources.part_q_loop
  step as ⟨d, hd⟩
  refine spec_bind (shl_one d (by omega)) fun c hc => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun v hv => ?_
  rw [with_capacity_val, List.nil_append] at hv
  refine index_loop _ (fun j (x : alloc.vec.Vec U32) => a.val ≤ j ∧
    Table IsQ (j - a.val) (fun i => phi pointQ (-(s.val : Fq)) (2 ^ (a.val + i)) k.me.val) x.val)
    _ _ _ _ hab ⟨le_rfl, by rw [hv, Nat.sub_self]; exact Table.start IsQ ⟨by decide, by simp [res]⟩ _⟩ ?_ ?_
  · rintro u it it' x hu e ⟨l, q⟩
    simp only [sources.part_q_loop.body, e, bind_tc_ok]
    step with one_shl u (by omega) as ⟨U, hU⟩
    step with phiQ_spec U k.me s hm hs as ⟨y, hy⟩
    step with double_q_spec (by omega) x q y (by rwa [hU, show u.val = a.val + (u.val - a.val) by omega] at hy) as ⟨z, hz⟩
    exact ⟨_, rfl, by omega, by rwa [show u.val + 1 - a.val = u.val - a.val + 1 by omega]⟩
  · rintro it it' x e ⟨-, q⟩
    simp only [sources.part_q_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem overQ_spec {k : seed_engine.keys.Keys} (hk : Seeded k) (s : Usize) (hs : s.val ≤ 32) : sources.OverQ.new k s ⦃ WeighsQ k s.val ⦄ := by
  have hn := hk.valid.2.2.1
  unfold sources.OverQ.new
  step as ⟨half, hh⟩
  step with part_q_spec hk s 0#usize half hs (by simp) (by omega) (by simp; omega) as ⟨u, hu⟩
  step with part_q_spec hk s half k.terms.n hs (by omega) hn (by omega) as ⟨v, hv⟩
  intro U hU
  simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, Nat.zero_add] at hu
  have e : half.val + (k.terms.n.val - half.val) = k.terms.n.val := by omega
  obtain ⟨l1, l2, x, y, hx, hy, hxy⟩ := halves IsQ hu hv (U := U.val) (by rwa [e])
  unfold sources.OverQ.of
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with shl_one half (by omega) as ⟨c, hc⟩
  have := Nat.two_pow_pos half.val
  step as ⟨m, hm⟩
  have lo := low_place U (half := half) (m := m) (by omega)
  obtain rfl : a = u := by simpa using ha
  step as ⟨s', hs'⟩
  step as ⟨b, hb⟩
  obtain rfl : b = v := by simpa using hb
  step with high_place U half (by omega) as ⟨i, hi⟩
  step as ⟨t, ht⟩
  rw [phi_bitsProd _ _ _ (by omega) hU, ← e, ← hxy]
  exact mulQ_spec s' t (by rwa [hs', ← getElem!_pos, lo]) (by rwa [ht, ← getElem!_pos, hi])

/-! ## In E -/
/-- The table of all products. -/
def Products (m : ℕ) (v : List (Array U8 256#usize)) : Prop :=
  v.length = 2 ^ m ∧ ∀ a < 2 ^ m, ∀ b < 2 ^ m, IsE m (v[a]!).val[b]! (inE m a * inE m b)
theorem cast_byte (b : Usize) (h : b.val < 256) : (UScalar.cast .U8 b).val = b.val := by scalar_tac
theorem multiples_spec {m : ℕ} (e : seed_engine.small.Small) (he : IsSmall e m) (a : U8) (ha : a.val < 2 ^ m) :
    sources.multiples e a ⦃ r => ∀ b < 2 ^ m, IsE m r.val[b]! (inE m a.val * inE m b) ⦄ := by
  have m8 : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he.1.bounds.2.1
  have := he.1.bounds
  have := he.2.1
  unfold sources.multiples sources.multiples_loop
  step with shl_one e.m (by omega) as ⟨n, hn⟩
  rw [he.2.1] at hn
  refine spec_mono (fill_loop _ (fun b x => IsE m x (inE m a.val * inE m b)) 0#usize n _ (by simp) (by simp; omega) ?_ ?_)
    fun r h b hb => h.1 b (by simp) (by omega)
  · intro i it it' x _ hi ee _ _
    simp only [sources.multiples_loop.body, ee, bind_tc_ok, lift]
    have hc := cast_byte i (by omega)
    refine spec_bind (mulE_spec e a (UScalar.cast .U8 i) he (x := inE m a.val) (y := inE m i.val) ⟨ha, rfl⟩ ⟨by omega, by rw [hc]⟩) fun z hz => ?_
    step as ⟨w, hw⟩
    exact ⟨z, hz, by rw [hw]⟩
  · intro it it' x ee
    simp [sources.multiples_loop.body, ee]
theorem products_spec {m : ℕ} (e : seed_engine.small.Small) (he : IsSmall e m) (n : Usize) (hn : n.val = 2 ^ m)
    (v : alloc.vec.Vec (Array U8 256#usize)) (hv : v.val = []) :
    sources.OverE.new_loop ⟨0#usize, n⟩ e.m e.low v ⦃ r => Products m r.val ⦄ := by
  have m8 : 2 ^ m ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) he.1.bounds.2.1
  unfold sources.OverE.new_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array U8 256#usize)) => r.val.length = j ∧
    ∀ a < j, ∀ b < 2 ^ m, IsE m (r.val[a]!).val[b]! (inE m a * inE m b)) _ _ _ _ (by simp) ⟨by simp [hv], by simp⟩ ?_ ?_
  · rintro a it it' x ha ee ⟨l, q⟩
    have := usize_big
    simp only [sources.OverE.new_loop.body, ee, bind_tc_ok, lift]
    have hc := cast_byte a (by omega)
    refine spec_bind (multiples_spec e he (UScalar.cast .U8 a) (by omega)) fun row hrow => ?_
    step as ⟨w, hw⟩
    refine ⟨_, rfl, by simp [hw, l], fun c hc' => ?_⟩
    rw [hw]
    by_cases h : c = a.val
    · subst h; rw [hc] at hrow; simpa [← l] using (l ▸ hrow : ∀ b < 2 ^ m, IsE m row.val[b]! (inE m x.val.length * inE m b))
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact q c (by omega)
  · rintro it it' x ee ⟨l, q⟩
    simp only [sources.OverE.new_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, fun a ha => q a (by omega)⟩
theorem cast_up (x : U8) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
theorem double_e_spec {m n : ℕ} (hm : m ≤ 8) {f : ℕ → K} (hn : n ≤ 16) (out : alloc.vec.Vec U8) (h : Table (IsE m) n f out.val)
    (x : Array U8 256#usize) (hx : ∀ b < 2 ^ m, IsE m x.val[b]! (f n * inE m b)) : sources.double_e out x ⦃ r => Table (IsE m) (n + 1) f r.val ⦄ := by
  unfold sources.double_e sources.double_e_loop
  refine double_loop (IsE m) hn out h _ ?_ ?_
  · intro i it it' v y hi hl e hy
    have := usize_big
    simp only [sources.double_e_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    rw [getElem!_pos v.val _ hi, ← ha] at hy
    have hc := cast_up a
    have b8 : a.val < 256 := a.hBounds
    step as ⟨b, hb⟩
    rw [← getElem!_pos] at hb
    step as ⟨w, hw⟩
    exact ⟨_, _, rfl, hw, by rw [hb, hc, mul_comm, ← hy.2]; exact hx _ hy.1⟩
  · intro it it' v e
    simp [sources.double_e_loop.body, e]
/-- The weight in E of a set, at slot s. -/
def phiE (k : seed_engine.keys.Keys) (s U : ℕ) : K := phi (pointE (degreeOf k.terms)) (slotE k.terms s) U k.me.val
theorem part_e_spec {k : seed_engine.keys.Keys} (hk : Seeded k) (s : Usize) (hs : s.val < k.terms.slots.val) (product : Slice (Array U8 256#usize))
    (hp : Products (degreeOf k.terms) product.val) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ k.terms.n.val) (h : b.val - a.val ≤ 16) :
    sources.part_e k s product a b ⦃ r => Table (IsE (degreeOf k.terms)) (b.val - a.val) (fun i => phiE k s.val (2 ^ (a.val + i))) r.val ⦄ := by
  have hm := hk.me
  have hn := hk.valid.2.2.1
  have hd := degree_of hk.valid
  have h1 := hk.valid.2.2.2.2.1
  have := usize_big
  unfold sources.part_e sources.part_e_loop
  step with small_spec k.terms hk.valid as ⟨e, he⟩
  step as ⟨d, hd'⟩
  refine spec_bind (shl_one d (by omega)) fun c hc => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun v hv => ?_
  rw [with_capacity_val, List.nil_append] at hv
  refine index_loop _ (fun j (x : alloc.vec.Vec U8) => a.val ≤ j ∧ Table (IsE (degreeOf k.terms)) (j - a.val) (fun i => phiE k s.val (2 ^ (a.val + i))) x.val)
    _ _ _ _ hab ⟨le_rfl, by rw [hv, Nat.sub_self]; exact Table.start _ (isE_one hd.1) _⟩ ?_ ?_
  · rintro u it it' x hu ee ⟨l, q⟩
    simp only [sources.part_e_loop.body, ee, bind_tc_ok, lift]
    step with one_shl u (by omega) as ⟨U, hU⟩
    step with slot_spec k.terms s hk.valid hs as ⟨z, hz⟩
    step with phiE_spec k.terms.n.val e U k.me z he hz (by omega) (hU ▸ Nat.pow_lt_pow_right (by norm_num) (by omega)) hm (by omega) as ⟨y, hy⟩
    have hc := cast_up y
    have := hp.1
    have := hy.1
    step as ⟨row, hrow⟩
    rw [← getElem!_pos] at hrow
    step with double_e_spec hd.1.bounds.2.1 (by omega) x q row (fun t ht => by
      have := hp.2 _ hy.1 t ht
      rwa [hy.2, ← hc, ← hrow, hU, show u.val = a.val + (u.val - a.val) by omega] at this) as ⟨z, hz⟩
    exact ⟨_, rfl, by omega, by rwa [show u.val + 1 - a.val = u.val - a.val + 1 by omega]⟩
  · rintro it it' x ee ⟨-, q⟩
    simp only [sources.part_e_loop.body, ee, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
def WeighsE (k : seed_engine.keys.Keys) (s : ℕ) (o : sources.OverE) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  sources.OverE.of o U ⦃ r => IsE (degreeOf k.terms) r (phiE k s U.val) ⦄
theorem overE_spec {k : seed_engine.keys.Keys} (hk : Seeded k) (s : Usize) (hs : s.val < k.terms.slots.val) :
    sources.OverE.new k s ⦃ WeighsE k s.val ⦄ := by
  have hn := hk.valid.2.2.1
  have hd := degree_of hk.valid
  have := hd.1.bounds
  unfold sources.OverE.new
  step with small_spec k.terms hk.valid as ⟨e, he⟩
  have := he.2.1
  step as ⟨half, hh⟩
  step with shl_one e.m (by omega) as ⟨c0, _⟩
  step with shl_one e.m (by omega) as ⟨c1, hc1⟩
  step with products_spec e he c1 (by rw [hc1, he.2.1]) _ (with_capacity_val _) as ⟨product, hp⟩
  step with part_e_spec hk s hs product.deref (by simpa using hp) 0#usize half (by simp) (by omega) (by simp; omega) as ⟨u, hu⟩
  step with part_e_spec hk s hs product.deref (by simpa using hp) half k.terms.n (by omega) le_rfl (by omega) as ⟨v, hv⟩
  intro U hU
  simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, Nat.zero_add] at hu
  have e : half.val + (k.terms.n.val - half.val) = k.terms.n.val := by omega
  obtain ⟨l1, l2, x, y, hx, hy, hxy⟩ := halves _ hu hv (U := U.val) (by rwa [e])
  unfold sources.OverE.of
  simp only [lift, bind_tc_ok]
  step with shl_one half (by omega) as ⟨c, hc⟩
  have := Nat.two_pow_pos half.val
  step as ⟨m, hm⟩
  have lo := low_place U (half := half) (m := m) (by omega)
  step with high_place U half (by omega) as ⟨i, hi⟩
  step as ⟨a, ha⟩
  obtain rfl : a = u := by simpa using ha
  step as ⟨s', hs'⟩
  rw [← lo, getElem!_pos a.val _ (by omega), ← hs'] at hx
  have c1 := cast_up s'
  have := hx.1
  have := hp.1
  step as ⟨row, hrow⟩
  step as ⟨b, hb⟩
  obtain rfl : b = v := by simpa using hb
  step as ⟨t, ht⟩
  rw [← hi, getElem!_pos b.val _ (by omega), ← ht] at hy
  have c2 := cast_up t
  have b8 : t.val < 256 := t.hBounds
  step as ⟨z, hz⟩
  rw [← getElem!_pos] at hz
  have := hp.2 _ hx.1 _ hy.1
  rw [phiE, phi_bitsProd _ _ _ (by omega) hU, ← e]
  rw [hx.2, hy.2, hxy, ← c1, ← c2, getElem!_pos product.val _ (by omega), ← hrow, ← hz] at this
  exact this

end Refine.Frazil.Sources
