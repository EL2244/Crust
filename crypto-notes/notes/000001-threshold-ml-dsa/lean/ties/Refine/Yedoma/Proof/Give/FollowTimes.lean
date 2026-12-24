import Refine.Yedoma.Proof.Give.FollowLists
import Refine.Yedoma.Proof.Short
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Round
import Refine.Mldsa.Proof.Wipe
/-! # The challenge times points -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign Refine.Mldsa
open Common (Vec Fq q scale)

/-- The words l are the residues of v. -/
def Are (m n : ℕ) (l : List U32) (v : Vec n (ZMod m)) : Prop :=
  l.length = n * 256 ∧ ∀ k (h : k < n * 256), (l[k]!).val < m ∧ ((l[k]!).val : ZMod m) = v ⟨k, h⟩
theorem Are.values {m n l v} (h : Are m n l v) : nats l = values v := by
  apply List.ext_getElem (by simp [nats, Sign.values, h.1])
  intro k h1 h2
  have hk : k < n * 256 := by simpa [Sign.values] using h2
  have hl : k < l.length := h.1 ▸ hk
  obtain ⟨a, b⟩ := h.2 k hk
  rw [get_pos hl] at a b
  simp [nats, Sign.values, ← b, ZMod.val_natCast, Nat.mod_eq_of_lt a]
theorem are_vector {m n : ℕ} {l : List U32} (h : Residues m (n * 256) (nats l)) : Are m n l (vector m n (nats l)) :=
  have hl : l.length = n * 256 := by simpa [nats] using h.1
  ⟨hl, fun k hk => ⟨h.2 _ (by rw [get_pos (by omega)]; exact List.mem_map_of_mem (List.getElem_mem _)), by
    simp only [vector, nats_getD]⟩⟩

theorem signed_spec (points : Slice U32) (i : Usize) (s : SignedPoly) (h : 256 * i.val + 256 ≤ points.val.length)
    (hp : ∀ k < points.val.length, (points.val[k]!).val < 2 ^ 31) :
    give.signed points i s ⦃ r => ∀ k < 256, (r.val[k]!).val = (points.val[256 * i.val + k]!).val ⦄ := by
  unfold give.signed give.signed_loop
  have := points.property
  refine spec_mono (fill_loop _ (fun k (x : I32) => x.val = (points.val[256 * i.val + k]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (by simp) (by simpa using hk)
  · intro k it it' x _ hk e _ _
    have hk : k.val < 256 := by simpa using hk
    simp only [give.signed_loop.body, e, bind_tc_ok]
    step*
    have hi : i2.val < points.val.length := by omega
    have := hp _ hi
    rw [get_pos hi] at this
    refine ⟨i4, ?_, by simp [*]⟩
    rw [i4_post, signed_val (by rwa [i3_post]), i3_post, ← i1_post, ← i2_post, get_pos hi]
  · intro it it' x e
    simp [give.signed_loop.body, e]

/-- The modulus of a call. -/
def modulusOf (short : Bool) : ℕ := if short then 1021 else q
theorem lifted {x : I32} {c : U32} {m : ℕ} (hc : c.val = 49 * m) (hm : m ≤ q) (hx : x.val.natAbs ≤ 49 * m) :
    ((core.num.U32.wrapping_add (IScalar.hcast .U32 x) c).val : ℤ) = x.val + 49 * m := by
  have ey : ((IScalar.hcast .U32 x).val : ℤ) = x.val % 2 ^ 32 := by
    rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  have : (q : ℕ) = 8380417 := rfl
  simp only [core.num.U32.wrapping_add_val_eq, hc, UScalar.size, UScalarTy.numBits]
  omega
theorem cast_lifted {m : ℕ} {x : ℤ} {y : ℕ} (h : (y : ℤ) = x + 49 * m) : ((y % m : ℕ) : ZMod m) = (x : ZMod m) := by
  rw [ZMod.natCast_mod, ← Int.cast_natCast, h]; simp

theorem put_reduced_spec (out : alloc.vec.Vec U32) (sum : SignedPoly) (short : Bool) (room : out.val.length < lanes)
    (hs : ∀ k < 256, (sum.val[k]!).val.natAbs ≤ 49 * modulusOf short) :
    give.put_reduced out sum short ⦃ r => ∃ l, r.val = out.val ++ l ∧ l.length = 256 ∧
      ∀ k < 256, (l[k]!).val < modulusOf short ∧ ((l[k]!).val : ZMod (modulusOf short)) = ((sum.val[k]!).val : ℤ) ⦄ := by
  unfold give.put_reduced give.put_reduced_loop
  have big := usize_big
  have hq : (q : ℕ) = 8380417 := rfl
  refine index_loop _ (fun i (x : alloc.vec.Vec U32 × Bool) => x.2 = short ∧ ∃ l, x.1.val = out.val ++ l ∧ l.length = i ∧
    ∀ k < i, (l[k]!).val < modulusOf short ∧ ((l[k]!).val : ZMod (modulusOf short)) = ((sum.val[k]!).val : ℤ)) _ _ _ _ (by simp)
    ⟨rfl, [], by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, b⟩ hi e ⟨rfl, l, h1, h2, h3⟩
    have hi : i.val < 256 := by simpa using hi
    have hx : x.val.length < Usize.max := by simp only [lanes] at room; dsimp only at h1; rw [h1, List.length_append]; omega
    have next : ∀ (v : U32) (y : alloc.vec.Vec U32), y.val = x.val ++ [v] → v.val < modulusOf b →
        (v.val : ZMod (modulusOf b)) = ((sum.val[i.val]!).val : ℤ) → ∃ l, y.val = out.val ++ l ∧ l.length = i.val + 1 ∧
        ∀ k < i.val + 1, (l[k]!).val < modulusOf b ∧ ((l[k]!).val : ZMod (modulusOf b)) = ((sum.val[k]!).val : ℤ) := fun v y e1 e2 e3 => by
      refine ⟨l ++ [v], by dsimp only at h1; rw [e1, h1, List.append_assoc], by simp [h2], fun k hk => ?_⟩
      by_cases c : k = i.val
      · subst c; rw [← h2]; simp only [List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
        rw [h2, ← List.getElem!_eq_getElem?_getD]; exact ⟨e2, e3⟩
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        exact h3 k (by omega)
    have hb := hs _ hi
    rw [get_pos (by simpa using hi)] at hb next
    simp only [give.put_reduced_loop.body, e, bind_tc_ok]
    cases b
    · have hQ : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
      simp only [Bool.false_eq_true, if_false]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      have e3 := lifted (x := a) (c := a2) (m := q) (by rw [ha2, hQ]) le_rfl (by rw [ha]; exact hb)
      rw [← ha1, ← ha3] at e3
      step as ⟨a4, ha4⟩
      have h4 : a4.val = a3.val := by rw [ha4]; scalar_tac
      step as ⟨a5, ha5⟩
      step as ⟨y, hy⟩
      exact ⟨_, rfl, rfl, next _ _ hy (by rw [ha5]; exact Nat.mod_lt _ (by decide)) (by rw [ha5, h4, ← ha]; exact cast_lifted e3)⟩
    · have hM := short_mod
      simp only [if_true]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      have e3 := lifted (x := a) (c := a2) (m := 1021) (by rw [ha2]; exact congrArg _ hM) (by omega) (by rw [ha]; exact hb)
      rw [← ha1, ← ha3] at e3
      step as ⟨a5, ha5⟩
      step as ⟨y, hy⟩
      exact ⟨_, rfl, rfl, next _ _ hy (by rw [ha5]; exact Nat.mod_lt _ (by decide)) (by rw [ha5, ← ha]; exact cast_lifted e3)⟩
  · rintro it it' ⟨x, b⟩ e ⟨rfl, h⟩
    simp only [give.put_reduced_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem chal_eq {c : Poly} (h : Ball (nats c.val)) : Red c ∧ ∀ k : Fin 256, (centre1 (rq c))[k] = chal (nats c.val) k := by
  have hr : Red c := fun j hj => h.1.2 _ (by
    rw [get_pos (by simpa using hj)]; exact List.mem_map_of_mem (List.getElem_mem _))
  refine ⟨hr, fun k => ?_⟩
  have := hr k k.isLt
  rw [Fin.getElem_fin, centre1_get c hr _ k.isLt, chal, nats_getD, ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt this]
  simp only [Common.modpm, Common.q] at this ⊢
  split_ifs <;> omega
/-- At most 49 coefficients are not zero. -/
structure Light (a : Fips204.R) : Prop where (le : ∑ j : Fin 256, a[j].natAbs ≤ 49)
theorem product_small (a b : Fips204.R) {B : ℕ} (ha : Light a) (hb : ∀ j : Fin 256, b[j].natAbs ≤ B) (k : Fin 256) :
    (intProduct a b)[k].natAbs ≤ 49 * B := by
  rw [intProduct, Fin.getElem_fin, Vector.getElem_ofFn]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc _ ≤ ∑ e : Fin 256, a[k - e].natAbs * B := Finset.sum_le_sum fun e _ => by
        rw [Int.natAbs_mul]
        refine Nat.mul_le_mul (le_of_eq ?_) (hb e)
        split <;> simp
    _ = (∑ j : Fin 256, a[j].natAbs) * B := by
        rw [← Finset.sum_mul]
        exact congrArg (· * B) (Fintype.sum_equiv (Equiv.subLeft k) (fun e => a[k - e].natAbs) (fun j => a[j].natAbs) fun _ => rfl)
    _ ≤ 49 * B := Nat.mul_le_mul_right _ ha.le

theorem times_spec (c : Poly) (points : Slice U32) (short : Bool) {n : ℕ} (hn : n ≤ 6) (hc : Ball (nats c.val))
    (hp : Residues (modulusOf short) (n * 256) (nats points.val)) :
    give.times c points short ⦃ r => Are (modulusOf short) n r.val (scale (chal (nats c.val)) (vector _ n (nats points.val))) ⦄ := by
  obtain ⟨hr, hch⟩ := chal_eq hc
  obtain ⟨hl, hv⟩ := are_vector hp
  have hm : modulusOf short ≤ 8380417 := by cases short <;> decide
  have h1 : norm1 (centre1 (rq c)) ≤ 1 := (norm1_le _ _).2 fun j => by rw [hch]; exact hc.2.1 j
  have h49 : Light (centre1 (rq c)) := ⟨by simp only [hch]; exact hc.2.2⟩
  unfold give.times give.times_loop
  step as ⟨i2, h2⟩
  have h2 : i2.val = n := by rw [h2]; simp [hl]
  have main : loop (fun x : Span × alloc.vec.Vec U32 × SignedPoly => give.times_loop.body c points short x.1 x.2.1 x.2.2)
      (⟨0#usize, i2⟩, alloc.vec.Vec.with_capacity U32 points.len, Array.repeat 256#usize 0#i32) ⦃ out _ =>
      Are (modulusOf short) n out.val (scale (chal (nats c.val)) (vector _ n (nats points.val))) ⦄ := by
    refine index_loop _ (fun i (x : alloc.vec.Vec U32 × SignedPoly) => x.1.val.length = i * 256 ∧ ∀ k (h : k < n * 256), k < i * 256 →
      (x.1.val[k]!).val < modulusOf short ∧ ((x.1.val[k]!).val : ZMod (modulusOf short)) =
        scale (chal (nats c.val)) (vector _ n (nats points.val)) ⟨k, h⟩) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨out, s⟩ hi e ⟨ho, hx⟩
      dsimp only at ho hx
      simp only [give.times_loop.body, e, bind_tc_ok]
      step with signed_spec points i s (by omega) (fun k hk => (hv k (by omega)).1.trans_le (by omega)) as ⟨s1, hs1⟩
      have hb : ∀ j : Fin 256, (si s1)[j].natAbs ≤ modulusOf short := fun j => by
        rw [Fin.getElem_fin, si_getElem s1 j j.isLt, hs1 j j.isLt, Int.natAbs_natCast]
        exact (hv _ (by omega)).1.le
      step with challenge_times_spec c s1 hr h1 ((Nat.mul_le_mul h49.le (((norm1_le _ _).2 hb).trans hm)).trans_lt (by decide))
        as ⟨sum, hsum⟩
      have get : ∀ k : Fin 256, (sum.val[k.val]!).val = (intProduct (centre1 (rq c)) (si s1))[k] := fun k => by
        rw [← hsum, Fin.getElem_fin, si_getElem sum k k.isLt]
      step with put_reduced_spec out sum short (by simp only [lanes]; omega)
        (fun k hk => by rw [get ⟨k, hk⟩]; exact product_small _ _ h49 hb _) as ⟨out1, l, e1, e2, e3⟩
      obtain ⟨z, hz⟩ := array_zeroize_returns (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) sum
      simp only [hz, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, by simp [e1, e2, ho]; omega, fun k hk hk' => ?_⟩
      by_cases lo : k < i.val * 256
      · dsimp only
        rw [e1, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hx k hk lo
      · dsimp only
        rw [e1, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, ho]
        obtain ⟨a, b⟩ := e3 (k - i.val * 256) (by omega)
        refine ⟨a, b.trans ?_⟩
        have em : (⟨k, hk⟩ : Fin (n * 256)).modNat = ⟨k - i.val * 256, by omega⟩ := Fin.ext (by simp only [Fin.modNat]; omega)
        rw [get ⟨_, by omega⟩, scale, Common.ringMul, em, intProduct, Fin.getElem_fin, Vector.getElem_ofFn, Int.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Int.cast_mul, Fin.getElem_fin (si s1), si_getElem s1 j j.isLt, hs1 j j.isLt, Int.cast_natCast, (hv _ (by omega)).2]
        have ej : finProdFinEquiv ((⟨k, hk⟩ : Fin (n * 256)).divNat, j) = ⟨256 * i.val + j.val, by omega⟩ :=
          Fin.ext (by simp only [finProdFinEquiv_apply_val, Fin.coe_divNat]; omega)
        rw [ej, apply_ite (Int.cast : ℤ → ZMod (modulusOf short)), Int.cast_neg, hch]
    · rintro it it' ⟨out, s⟩ e ⟨ho, hx⟩
      simp only [give.times_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [← h2]; exact ho, fun k hk => hx k hk (h2 ▸ hk)⟩
  step with main as ⟨out, s, ho⟩
  obtain ⟨z, hz⟩ := array_zeroize_returns (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) s
  simp only [hz, bind_tc_ok]
  exact (spec_ok _).2 ho

end Refine.Yedoma.Proof.Give
