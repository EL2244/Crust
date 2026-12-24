import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Pack
import Refine.Glaze.Proof.Link
import Refine.Glaze.Proof.Prove.Rules
import Refine.Mldsa.Proof.Wipe
/-! # The response -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace Ans
open ControlFlow

theorem q_eq : q = 8380417 := rfl

theorem get_set {α : Type} [Inhabited α] (l : List α) (i x : ℕ) (v : α) (h : i < l.length) :
    (l.set i v)[x]! = if x = i then v else l[x]! := by
  by_cases c : x = i
  · subst c; simp [h]
  · simp [c, Ne.symm c]

theorem inverse_loop_spec (base e acc : U32) (hb : base.val < q) (ha : acc.val < q) :
    session.inverse_mod_q_loop base e acc ⦃ r => r.val < q ∧ (r.val : Fq) = acc.val * (base.val : Fq) ^ e.val ⦄ := by
  unfold session.inverse_mod_q_loop
  apply loop.spec_decr_nat (fun x => x.2.1.val)
    (fun x => x.1.val < q ∧ x.2.2.val < q ∧ (x.2.2.val : Fq) * (x.1.val : Fq) ^ x.2.1.val = acc.val * (base.val : Fq) ^ e.val)
  · rintro ⟨b, n, a⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold session.inverse_mod_q_loop.body
    dsimp only
    split
    · rename_i hn
      have hn' : 0 < n.val := by simpa using hn
      step as ⟨i, hi⟩
      have vi : i.val = n.val % 2 := by rw [hi, UScalar.val_and]; exact Nat.and_one_is_mod _
      have hd := Nat.div_add_mod n.val 2
      split
      · rename_i c
        have c' : n.val % 2 = 1 := by rw [← vi, c]; rfl
        step with Mldsa.mul_spec as ⟨a1, p1, p2⟩
        step with Mldsa.mul_spec as ⟨b1, q1, q2⟩
        step as ⟨n1, m1⟩
        rw [Nat.shiftRight_eq_div_pow, pow_one] at m1
        refine ⟨q1, p1, ?_, by omega⟩
        rw [← h3, p2, q2, m1]
        conv_rhs => rw [← hd, c']
        ring
      · rename_i c
        have c' : n.val % 2 = 0 := by
          have : i.val ≠ 1 := fun h => c (UScalar.eq_of_val_eq h)
          omega
        simp only [bind_tc_ok]
        step with Mldsa.mul_spec as ⟨b1, q1, q2⟩
        step as ⟨n1, m1⟩
        rw [Nat.shiftRight_eq_div_pow, pow_one] at m1
        refine ⟨q1, h2, ?_, by omega⟩
        rw [← h3, q2, m1]
        conv_rhs => rw [← hd, c']
        ring
    · rename_i hn
      have : n.val = 0 := by simpa using hn
      simp only [spec_ok]
      exact ⟨h2, by rw [← h3, this]; simp⟩
  · exact ⟨hb, ha, rfl⟩

theorem fq_pow_sub_two (y : Fq) : y ^ (8380417 - 2) = y⁻¹ := by
  rcases eq_or_ne y 0 with h | h
  · subst h; rw [ZMod.inv_zero, zero_pow (by decide)]
  · have : Fact (Nat.Prime q) := ⟨by rw [q_eq]; norm_num⟩
    have := ZMod.pow_card_sub_one_eq_one h
    refine (ZMod.inv_eq_of_mul_eq_one q _ _ ?_).symm
    rw [← pow_succ']
    exact this

theorem cast_mod {r : ℕ} {x : ℤ} (h : (r : ℤ) = x % q) : (r : Fq) = (x : Fq) := by
  have := congrArg (Int.cast : ℤ → Fq) h
  rw [Int.cast_natCast, ZMod.intCast_mod] at this
  exact this
theorem lt_q {r : ℕ} {x : ℤ} (h : (r : ℤ) = x % q) : r < q := by
  rw [q_eq] at h ⊢; omega

theorem inverse_mod_q_spec (x : I64) (h : x.val.natAbs < 2 ^ 50) :
    session.inverse_mod_q x ⦃ r => r.val < q ∧ (r.val : Fq) = (x.val : Fq)⁻¹ ⦄ := by
  unfold session.inverse_mod_q
  have hq : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
  step as ⟨b, hb⟩
  step as ⟨e, he⟩
  refine spec_mono (inverse_loop_spec b e 1#u32 (lt_q hb) (by decide)) fun r hr => ⟨hr.1, ?_⟩
  rw [hr.2, he, hq, cast_mod hb, fq_pow_sub_two]
  simp

theorem add_mask_spec (masks m : Slice I64) (up : Bool) (B : ℤ) (hB : B < 2 ^ 60) (hl : m.length = masks.length)
    (h1 : ∀ x < masks.length, 0 ≤ (masks.val[x]!).val ∧ (masks.val[x]!).val ≤ B)
    (h2 : ∀ x < masks.length, 0 ≤ (m.val[x]!).val ∧ (m.val[x]!).val < q) :
    session.add_mask masks m up ⦃ r => r.length = masks.length ∧ ∀ x < masks.length,
      (r.val[x]!).val = (masks.val[x]!).val + if up then (m.val[x]!).val else q - (m.val[x]!).val ⦄ := by
  have hQ := Q_val
  unfold session.add_mask
  split
  · unfold session.add_mask_loop0
    refine index_loop _ (fun k s => s.length = masks.length ∧ (∀ x < k, (s.val[x]!).val = (masks.val[x]!).val + (m.val[x]!).val) ∧
      ∀ x, k ≤ x → s.val[x]! = masks.val[x]!) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' s hi e ⟨l, a, b⟩
      have hi : i.val < masks.length := by simpa using hi
      have hi' : i.val < s.val.length := by simpa [← l] using hi
      simp only [session.add_mask_loop0.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have hu' : u = m.val[i.val]! := by rw [hu]; simp_lists
      have hv' : v = masks.val[i.val]! := by rw [← b _ le_rfl, hv]; simp_lists
      have := h1 _ hi
      have := h2 _ hi
      rw [q_eq] at this
      step as ⟨w, hw⟩
      step as ⟨s', hs⟩
      refine ⟨_, rfl, by simp [hs, l], fun x hx => ?_, fun x hx => ?_⟩
      · rw [hs, Slice.set_val_eq, get_set _ _ _ _ hi']
        split
        · rename_i c; rw [c, hw, hu', hv']
        · exact a x (by omega)
      · rw [hs, Slice.set_val_eq, get_set _ _ _ _ hi', if_neg (by omega), b x (by omega)]
    · rintro it it' s e ⟨l, a, -⟩
      simp only [session.add_mask_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨s, rfl, l, fun x hx => by simpa [*] using a x (by simpa using hx)⟩
  · unfold session.add_mask_loop1
    refine index_loop _ (fun k s => s.length = masks.length ∧
      (∀ x < k, (s.val[x]!).val = (masks.val[x]!).val + (q - (m.val[x]!).val)) ∧
      ∀ x, k ≤ x → s.val[x]! = masks.val[x]!) _ _ _ _ (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' s hi e ⟨l, a, b⟩
      have hi : i.val < masks.length := by simpa using hi
      have hi' : i.val < s.val.length := by simpa [← l] using hi
      simp only [session.add_mask_loop1.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      have hu' : u = m.val[i.val]! := by rw [hu]; simp_lists
      have := h1 _ hi
      have := h2 _ hi
      rw [q_eq] at this
      step as ⟨d, hd⟩
      step as ⟨v, hv⟩
      have hv' : v = masks.val[i.val]! := by rw [← b _ le_rfl, hv]; simp_lists
      step as ⟨w, hw⟩
      step as ⟨s', hs⟩
      refine ⟨_, rfl, by simp [hs, l], fun x hx => ?_, fun x hx => ?_⟩
      · rw [hs, Slice.set_val_eq, get_set _ _ _ _ hi']
        split
        · rename_i c; rw [c, hw, hd, hu', hv', hQ, q_eq]; rfl
        · exact a x (by omega)
      · rw [hs, Slice.set_val_eq, get_set _ _ _ _ hi', if_neg (by omega), b x (by omega)]
    · rintro it it' s e ⟨l, a, -⟩
      simp only [session.add_mask_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨s, rfl, l, fun x hx => by simpa [*] using a x (by simpa using hx)⟩

theorem wipe_i64 (v : Vec I64) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := Mldsa.each_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes).zeroize
    (fun _ => ⟨_, rfl⟩) v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

/-- The mask toward party j, with its sign. -/
def signed (κ : Key) (content : Bytes) (k x j : ℕ) : Fq :=
  if κ.id < j then mask cshake κ.pairs[j]! content k x else if j < κ.id then -mask cshake κ.pairs[j]! content k x else 0

theorem masks_loop (hw : Words64) (K : session.Key) (set : Slice Usize) (content) (gk l : Usize) (masks : Vec I64) (e : Usize)
    (he : e.val = set.length) (hl : l.val ≤ 8) (ht : set.length < 2 ^ 16) (hs : ∀ j ∈ nats set.val, j < K.pairs.length)
    (hn : masks.length = l.val * 256) (h0 : ∀ x < l.val * 256, (masks.val[x]!).val = 0) :
    session.respond_loop0 ⟨0#usize, e⟩ K set content gk l masks ⦃ K' r => K' = K ∧ r.length = l.val * 256 ∧
      ∀ x < l.val * 256, 0 ≤ (r.val[x]!).val ∧ (r.val[x]!).val ≤ 2 ^ 40 ∧
        (((r.val[x]!).val : ℤ) : Fq) = ((nats set.val).map (signed (keyOf K) (bytes content.val) gk.val x)).sum ⦄ := by
  unfold session.respond_loop0
  refine index_loop _ (fun k r => r.length = l.val * 256 ∧ ∀ x < l.val * 256, 0 ≤ (r.val[x]!).val ∧ (r.val[x]!).val ≤ (k : ℤ) * q ∧
    (((r.val[x]!).val : ℤ) : Fq) = (((nats set.val).take k).map (signed (keyOf K) (bytes content.val) gk.val x)).sum)
    _ _ _ _ (by simp) ⟨hn, fun x hx => by rw [h0 x hx]; simp⟩ ?_ ?_
  · rintro i it it' r hi e' ⟨n, a⟩
    have hi : i.val < set.val.length := by simpa [he] using hi
    simp only [session.respond_loop0.body, e', bind_tc_ok]
    step as ⟨other, ho⟩
    have hk : (nats set.val).take (i.val + 1) = (nats set.val).take i.val ++ [other.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi), ho]; simp [nats]
    have hmem : other.val ∈ nats set.val := by rw [ho]; exact List.mem_map_of_mem (List.getElem_mem _)
    have hq : (0 : ℤ) ≤ q := by positivity
    split
    · rename_i c
      have c' : other.val ≠ K.id.val := fun h => by simp [UScalar.eq_of_val_eq h] at c
      have hp := hs _ hmem
      step as ⟨a1, ha⟩
      step as ⟨m, hm⟩
      have pk : (keyOf K).pairs[other.val]! = bytes a1.val := by
        rw [ha, getElem!_pos _ _ (by simpa [keyOf, strs] using hp)]; simp [keyOf, strs]
      have sg : ∀ x, signed (keyOf K) (bytes content.val) gk.val x other.val = if K.id.val < other.val then
          mask cshake (bytes a1.val) (bytes content.val) gk.val x else -mask cshake (bytes a1.val) (bytes content.val) gk.val x := by
        intro x
        have id' : (keyOf K).id = K.id.val := rfl
        rw [signed, pk, id']
        split
        · rfl
        · rw [if_pos (by omega)]
      generalize mask cshake (bytes a1.val) (bytes content.val) gk.val = M at hm sg
      have ml : m.val.length = l.val * 256 := by simpa using congrArg List.length hm
      have mv : ∀ x < l.val * 256, (m.val[x]!).val = (M x).val := fun x hx => by
        have := congrArg (·[x]!) hm
        simp only [ints] at this
        rw [getElem!_pos _ x (by simpa [ml] using hx), getElem!_pos _ x (by simpa using hx)] at this
        rw [getElem!_pos _ x (by omega)]
        simpa using this
      simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexRangeFullSlice.index_mut, bind_tc_ok, pure]
      have hb : (i.val : ℤ) * q < 2 ^ 60 := by
        have : (i.val : ℤ) < 2 ^ 16 := by have : i.val < 2 ^ 16 := lt_trans hi (by simpa using ht); exact_mod_cast this
        rw [q_eq]; push_cast; omega
      have n' : r.slice.length = l.val * 256 := n
      step with add_mask_spec (B := i.val * q) as ⟨s2, s2l, s2v⟩
      · rw [n', ← ml]; simp
      · intro x hx; have := a x (n' ▸ hx); exact ⟨this.1, this.2.1⟩
      · intro x hx
        rw [deref_val, mv x (n' ▸ hx)]
        exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩
      step with wipe_i64
      refine ⟨_, rfl, s2l.trans n', fun x hx => ?_⟩
      have v := s2v x (n' ▸ hx)
      have := a x hx
      have lt : ((M x).val : ℤ) < q := by exact_mod_cast ZMod.val_lt _
      rw [deref_val, mv x hx] at v
      have v' : (s2.val[x]!).val = (r.val[x]!).val + if other > K.id then ((M x).val : ℤ)
        else q - (M x).val := by simp only [decide_eq_true_eq] at v; exact v
      show 0 ≤ (s2.val[x]!).val ∧ (s2.val[x]!).val ≤ _ ∧ (((s2.val[x]!).val : ℤ) : Fq) = _
      rw [v', hk, List.map_append, List.sum_append, ← this.2.2, List.map_singleton, List.sum_singleton, sg]
      by_cases u : other > K.id
      · have u' : K.id.val < other.val := u
        rw [if_pos u, if_pos u']
        refine ⟨by omega, ?_, by push_cast; simp⟩
        rw [Nat.cast_succ i.val, add_mul, one_mul]; linarith [this.2.1, Int.natCast_nonneg (M x).val]
      · have u' : ¬ K.id.val < other.val := u
        rw [if_neg u, if_neg u']
        refine ⟨by omega, ?_, by push_cast; simp⟩
        rw [Nat.cast_succ i.val, add_mul, one_mul]; linarith [this.2.1, Int.natCast_nonneg (M x).val]
    · rename_i c
      have c' : other.val = K.id.val := by simpa using c
      refine (spec_ok _).2 ⟨r, rfl, n, fun x hx => ?_⟩
      have := a x hx
      refine ⟨this.1, by have b := this.2.1; rw [q_eq] at b ⊢; omega, ?_⟩
      rw [hk, List.map_append, List.sum_append, ← this.2.2]
      simp [signed, keyOf, c']
  · rintro it it' r e' ⟨n, a⟩
    simp only [session.respond_loop0.body, e', bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, n, fun x hx => ?_⟩
    have := a x hx
    rw [he, List.take_of_length_le (by simp)] at this
    refine ⟨this.1, this.2.1.trans ?_, this.2.2⟩
    have : (set.length : ℤ) < 2 ^ 16 := by exact_mod_cast ht
    rw [q_eq]; push_cast; omega

theorem ip_at (a : Ints) (i : ℕ) (hi : i < 256) : (ip a)[i]! = (a.val[i]!).val := by
  rw [getElem!_pos _ i hi]; simp only [ip, Vector.getElem_ofFn]
theorem small_get {e} {a : Ints} (h : Small e (ip a)) (i : ℕ) (hi : i < 256) : |(a.val[i]!).val| < 2 ^ e := by
  rw [← ip_at a i hi, getElem!_pos _ i hi]; exact h _ (Vector.getElem_mem hi)

theorem row_loop (hw : Words64) (y : Slice Ints) (vals : Vec U64) (masks : Vec I64) (inv : U32) (j : Usize) (cs : Ints)
    (f : ℕ → Fq) (hj : j.val < y.length) (h8 : j.val < 8) (hy : Small 45 (ip y.val[j.val]!)) (hc : Small 49 (ip cs)) (hi : inv.val < q)
    (hm : (j.val + 1) * 256 ≤ masks.length) (hv : nats vals.val = (List.range (j.val * 256)).map fun x => (f x).val)
    (hb : ∀ x < masks.length, 0 ≤ (masks.val[x]!).val ∧ (masks.val[x]!).val ≤ 2 ^ 40)
    (hf : ∀ i < 256, f (j.val * 256 + i) = (((y.val[j.val]!).val[i]!).val : ℤ) + (((cs.val[i]!).val : ℤ) : Fq) * inv.val +
      (((masks.val[j.val * 256 + i]!).val : ℤ) : Fq))
    (e : Usize) (he : e.val = 256) : session.respond_loop1_loop0 ⟨0#usize, e⟩ y vals masks inv j cs ⦃ v =>
      nats v.val = (List.range ((j.val + 1) * 256)).map fun x => (f x).val ⦄ := by
  have big := hw.max
  unfold session.respond_loop1_loop0
  refine index_loop _ (fun k v => nats v.val = (List.range (j.val * 256 + k)).map fun x => (f x).val) _ _ _ _ (Nat.zero_le _) 
    (by rw [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero]; exact hv) ?_ ?_
  · rintro i it it' v hi' e a
    have hi' : i.val < 256 := he ▸ hi'
    have vl : v.val.length = j.val * 256 + i.val := by simpa using congrArg List.length a
    simp only [session.respond_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    have e1' : i1 = cs.val[i.val]! := by rw [e1]; simp_lists
    have b1 := small_get hc _ hi'
    rw [← e1', abs_lt] at b1
    have : i1.val.natAbs < 2 ^ 50 := by omega
    step with Mldsa.reduce_signed_spec as ⟨i2, e2⟩
    have := lt_q e2
    step with Mldsa.mul_spec as ⟨i3, l3, e3⟩
    step as ⟨sh, es⟩
    have es' : sh.val = i3.val := by
      rw [es, UScalar.hcast_val_eq]; rw [q_eq] at l3
      exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
    step as ⟨a1, ea⟩
    step as ⟨i4, e4⟩
    have e4' : i4 = (y.val[j.val]!).val[i.val]! := by rw [e4, ea]; simp_lists
    have b4 := small_get hy _ hi'
    rw [← e4', abs_lt] at b4
    rw [q_eq] at l3
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    have h7 : i7.val < masks.val.length := by have : masks.length = masks.val.length := rfl; omega
    step as ⟨i8, e8⟩
    have e8' : i8 = masks.val[j.val * 256 + i.val]! := by rw [e8, ← e6, ← e7]; simp_lists
    have b8 := hb _ h7
    rw [e7, e6, ← e8'] at b8
    step as ⟨z, ez⟩
    have : z.val.natAbs < 2 ^ 50 := by omega
    step with Mldsa.reduce_signed_spec as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨v1, ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, nats_append, a, ← Nat.add_assoc, List.range_succ, List.map_append]
    congr 1
    have : i10.val = i9.val := by rw [e10]; simp
    simp only [nats, List.map_cons, List.map_nil, List.cons.injEq, and_true, this]
    rw [hf _ hi', ← e4', ← e1', ← e8', ← cast_mod e2, ← e3, ← ZMod.val_cast_of_lt (lt_q e9), cast_mod e9, ez, e5, es']
    push_cast; rfl
  · rintro it it' v e a
    simp only [session.respond_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨v, rfl, by rw [a, Nat.add_mul, he]⟩

theorem rows_loop (hw : Words64) (v : Vec Ints) (c : Ints) (y : Slice Ints) (vals : Vec U64) (masks : Vec I64) (inv : U32) (l : Usize)
    (hl : l.val ≤ 7) (h1 : l.val ≤ v.length) (h2 : l.val ≤ y.length) (hv : ∀ a ∈ v.val, Small 40 (ip a))
    (hy : ∀ a ∈ y.val, Small 45 (ip a)) (hc : Small 1 (ip c)) (hi : inv.val < q) (hm : masks.length = l.val * 256) (h0 : vals.val = [])
    (hb : ∀ x < masks.length, 0 ≤ (masks.val[x]!).val ∧ (masks.val[x]!).val ≤ 2 ^ 40) :
    session.respond_loop1 ⟨0#usize, l⟩ v c y vals masks inv ⦃ r => nats r.val = (List.range (l.val * 256)).map fun x =>
      ((((ip y.val[x / 256]!)[x % 256]! : ℤ) : Fq) + (((intProduct (ip v.val[x / 256]!) (ip c))[x % 256]! : ℤ) : Fq) * inv.val +
        (((masks.val[x]!).val : ℤ) : Fq)).val ⦄ := by
  generalize hf : (fun x => (((ip y.val[x / 256]!)[x % 256]! : ℤ) : Fq) +
    (((intProduct (ip v.val[x / 256]!) (ip c))[x % 256]! : ℤ) : Fq) * inv.val + (((masks.val[x]!).val : ℤ) : Fq)) = f
  have hf' : ∀ x, (((ip y.val[x / 256]!)[x % 256]! : ℤ) : Fq) +
    (((intProduct (ip v.val[x / 256]!) (ip c))[x % 256]! : ℤ) : Fq) * inv.val + (((masks.val[x]!).val : ℤ) : Fq) = f x :=
    fun x => congrFun hf x
  simp only [hf']
  unfold session.respond_loop1
  refine index_loop _ (fun k r => nats r.val = (List.range (k * 256)).map fun x => (f x).val) _ _ _ _ (Nat.zero_le _)
    (by rw [h0]; rfl) ?_ ?_
  · rintro j it it' r hj e a
    have j1 : j.val < v.val.length := lt_of_lt_of_le hj h1
    have j2 : j.val < y.val.length := lt_of_lt_of_le hj h2
    simp only [session.respond_loop1.body, e, bind_tc_ok]
    step as ⟨a1, ea⟩
    have := hv a1 (ea ▸ List.getElem_mem _)
    step as ⟨cs, e1, e2⟩
    have hm' : (j.val + 1) * 256 ≤ masks.length := by rw [hm]; exact Nat.mul_le_mul_right _ hj
    have hy' : Small 45 (ip y.val[j.val]!) := by rw [getElem!_pos y.val j.val j2]; exact hy _ (List.getElem_mem _)
    step with row_loop hw y r masks inv j cs f j2 (by omega) hy' e2 hi hm' a hb as ⟨r', er⟩
    · intro i hi
      have d1 : (j.val * 256 + i) / 256 = j.val := by omega
      have d2 : (j.val * 256 + i) % 256 = i := by omega
      rw [← hf' (j.val * 256 + i), d1, d2, ip_at _ _ hi,
        getElem!_pos v.val _ j1, ← ea, ← e1, ip_at _ _ hi]
    exact ⟨_, rfl, er⟩
  · rintro it it' r e a
    simp only [session.respond_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, a⟩

theorem respond_spec (hw : Words64) (g : session.Group) (K : session.Key) (O : Outside) (hH : O.H = cshake) (P : Pool)
    (set : Slice Usize) (content) (gk : Usize) (c : Ints) (y : Slice Ints) (hP : P.set = nats set.val) (hK : (keyOf K).Ok)
    (hf : (keyOf K).Fits O (setting g)) (ht : set.length < 2 ^ 16) (hs : ∀ j ∈ P.set, j < (setting g).n) (hc : Small 1 (ip c))
    (hy : NonceOk (setting g) (y.val.map ip)) :
    session.respond g K set content gk c y ⦃ v =>
      text v = P.respond O (setting g) (keyOf K) (bytes content.val) gk.val (ip c) (y.val.map ip) ⦄ := by
  have big := hw.max
  have kl := setting_kl g
  have hsh : K.share.val.length = (setting g).l + (setting g).k := by
    unfold Key.Fits at hf; have : (keyOf K).share.length = (setting g).l + (setting g).k := by tauto
    simpa [keyOf] using this
  have hpa : K.pairs.val.length = (setting g).n := by
    unfold Key.Fits at hf; have : (keyOf K).pairs.length = (setting g).n := by tauto
    simpa [keyOf, strs] using this
  have s0 : 0 < K.scale.val ∧ K.scale.val < q := by
    unfold Key.Fits at hf; have : 0 < (keyOf K).scale ∧ (keyOf K).scale < q := by tauto
    exact this
  have yl : y.val.length = (setting g).l + (setting g).k := by simpa using hy.1
  unfold session.respond
  step as ⟨l, hl⟩
  have hl' : l.val = (setting g).l := hl
  have l8 : l.val ≤ 7 := by omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨masks, hm⟩
  step with masks_loop hw K set content gk l masks set.len (by simp) (by omega) ht
    (fun j hj => lt_of_lt_of_eq (hs j (hP ▸ hj)) hpa.symm) as ⟨K', m1, eK, ml, mv⟩
  · intro x hx
    rw [hm, getElem!_pos _ _ (by simpa [hi1] using hx)]; simp
  subst eK
  have : K'.scale.val.natAbs < 2 ^ 50 := by rw [q_eq] at s0; omega
  step with inverse_mod_q_spec as ⟨inv, i0, iv⟩
  step with rows_loop hw K'.share c y (alloc.vec.Vec.with_capacity U64 i) m1 inv l l8
    (by show _ ≤ K'.share.val.length; omega) (by show _ ≤ y.val.length; omega)
    (fun a ha => hK.1 _ (List.mem_map_of_mem ha)) (fun a ha => hy.2 _ (List.mem_map_of_mem ha)) hc i0 ml rfl
    (fun x hx => ⟨(mv x (ml ▸ hx)).1, (mv x (ml ▸ hx)).2.1⟩) as ⟨vals, hv⟩
  step with wipe_i64
  unfold session.Group.response_bytes
  step as ⟨j0, e0⟩
  have e0' : j0.val = (setting g).l := e0
  step as ⟨j1, e1⟩
  step as ⟨j2, e2⟩
  step as ⟨j3, e3⟩
  have vl : vals.val.length = l.val * 256 := by simpa using congrArg List.length hv
  have hv' : nats vals.val = (List.range ((setting g).l * 256)).map fun x =>
      (Pool.bare (keyOf K') (ip c) (y.val.map ip) x + P.masks O (keyOf K') (bytes content.val) gk.val x).val := by
    rw [hv, ← hl']
    refine List.map_congr_left fun x hx => ?_
    have hx : x < l.val * 256 := by simpa using hx
    have x1 : x / 256 < y.val.length := by omega
    have x2 : x / 256 < K'.share.val.length := by omega
    rw [(mv x hx).2.2, iv, Pool.bare, Rules.map_get ip x1, getElem!_pos y.val _ x1, getElem!_pos K'.share.val _ x2,
      show (keyOf K').share[x / 256]! = ip K'.share.val[x / 256] from Rules.map_get ip x2, Pool.masks, hH, hP]
    rfl
  refine spec_mono (pack_bits_spec hw _ _ _ (by decide) (by decide) ?_ ?_) fun v e => ?_
  · rw [deref_val, hv']
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    exact (ZMod.val_lt _).trans (by decide)
  · simp only [Slice.length, deref_val, vl, alloc.vec.Vec.length, with_capacity_val, List.length_nil]; omega
  · rw [e, deref_val, hv']; rfl

end Ans
end Refine.Glaze
