import Refine.RimeEarned.Proof.Groups.Shamir
import Refine.RimeEarned.Proof.Groups.Body
import Refine.RimeEarned.Proof.Groups.Deal.Grid
/-! # The shares of a deal -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
open Deal Signed
namespace Deal
theorem word_spec {d f w} (h : Mldsa.Gives d f (8 * w)) :
    groups.draw.Draw.word d ⦃ x d' => x.val = word f w ∧ Mldsa.Gives d' f (8 * (w + 1)) ⦄ := by
  unfold groups.draw.Draw.word
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  refine spec_bind (Mldsa.squeeze_spec d _ h) fun ⟨t, y⟩ ⟨h1, h2, h3⟩ => (spec_ok _).2 ⟨?_, by simpa [Nat.mul_succ] using h3⟩
  rw [u64_from_le, Array.from_slice_val _ _ (by simpa using h1), h2, word]
  congr 1
theorem below_spec {d f w n} (h : Mldsa.Gives d f (8 * w)) (hc : Nat.count (Good f) w = n) (he : Enough f (n + 1)) :
    groups.draw.Draw.below_prime d ⦃ x d' => x.val < prime ∧ (x.val : ZMod prime) = below f n ∧
      ∃ w', Mldsa.Gives d' f (8 * w') ∧ Nat.count (Good f) w' = n + 1 ⦄ := by
  obtain ⟨W, hW⟩ := he
  have pe := prime_eq
  unfold groups.draw.Draw.below_prime
  simp only [lift, bind_tc_ok]
  refine spec_bind prime_val fun P hP => ?_
  step as ⟨i1, h1⟩
  have h1 : i1.val = 2 ^ 64 := by rw [h1]; simp [U128.size, U128.numBits]
  refine spec_bind prime_val fun P' hP' => ?_
  have c3 : (core.convert.num.FromU128U32.from P').val = prime := hP'
  have cn : (core.convert.num.FromU64U32.from P).val = prime := hP
  generalize core.convert.num.FromU64U32.from P = N at cn
  step as ⟨M, hM⟩
  have hM : M.val = 17592236376208 := by rw [hM, h1, c3, pe]; norm_num
  refine spec_bind (word_spec h) fun ⟨x, d1⟩ ⟨e1, g1⟩ => ?_
  have run : groups.draw.Draw.below_prime_loop d1 N M x ⦃ d2 x1 => ∃ v, x1.val = word f v ∧ Good f v ∧ Nat.count (Good f) v = n ∧
      Mldsa.Gives d2 f (8 * (v + 1)) ⦄ := by
    unfold groups.draw.Draw.below_prime_loop
    refine ghost_loop (fun k (z : groups.draw.Draw × U64) => ∃ v, W - v = k ∧ z.2.val = word f v ∧ Nat.count (Good f) v = n ∧
      Mldsa.Gives z.1 f (8 * (v + 1))) _ _ ?_ _ _ ⟨w, rfl, e1, hc, g1⟩
    rintro k ⟨d1, x⟩ ⟨v, hk, hx, hn, hg⟩
    dsimp only at hx hg
    have lt : v < W := by
      by_contra c
      have := Nat.count_monotone (Good f) (not_lt.1 c)
      omega
    show groups.draw.Draw.below_prime_loop.body N M d1 x ⦃ _ ⦄
    unfold groups.draw.Draw.below_prime_loop.body
    simp only [lift, bind_tc_ok, ct.open]
    have cN : (core.convert.num.FromU128U64.from N).val = prime := cn
    step as ⟨i2, h2⟩
    have good : core.convert.num.FromU128U64.from x < i2 ↔ Good f v := by
      show x.val < i2.val ↔ _
      rw [h2, cN, hM, hx, Good, pe]; norm_num
    by_cases c : Good f v
    · rw [if_pos (decide_eq_true (good.2 c))]
      exact (spec_ok _).2 (.inl ⟨_, rfl, v, hx, c, hn, hg⟩)
    · rw [if_neg fun q => c (good.1 (of_decide_eq_true q))]
      exact spec_bind (word_spec hg) fun ⟨x', d'⟩ ⟨e', g'⟩ => (spec_ok _).2 (.inr ⟨_, rfl, _, by omega, v + 1, rfl, e',
        by rw [Nat.count_succ, if_neg c, hn]; rfl, g'⟩)
  refine spec_bind run fun ⟨d2, x1⟩ ⟨v, e2, gv, cv, g2⟩ => ?_
  have lt : x1.val < 17592236376208 * 1048573 := by rw [e2]; have := gv; rwa [Good, pe] at this
  have e5 : (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from x1) M).val = x1.val * 17592236376208 := by
    rw [core.num.U128.wrapping_mul_val_eq, Scalar.size_eq, hM]
    exact Nat.mod_eq_of_lt (show x1.val * 17592236376208 < 2 ^ 128 by omega)
  step as ⟨i6, h6⟩
  rw [e5, Nat.shiftRight_eq_div_pow] at h6
  have e7 : (UScalar.cast .U64 i6).val = i6.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)
  have e8 : (core.num.U64.wrapping_mul (UScalar.cast .U64 i6) N).val = i6.val * 1048573 := by
    rw [core.num.U64.wrapping_mul_val_eq, Scalar.size_eq, e7, cn, pe]
    exact Nat.mod_eq_of_lt (show i6.val * 1048573 < 2 ^ 64 by omega)
  have er : (core.num.U64.wrapping_sub x1 (core.num.U64.wrapping_mul (UScalar.cast .U64 i6) N)).val = x1.val - i6.val * 1048573 := by
    rw [core.num.U64.wrapping_sub_val_eq, e8, Scalar.size_eq]
    show (x1.val + (2 ^ 64 - _)) % 2 ^ 64 = _
    omega
  generalize core.num.U64.wrapping_sub x1 _ = r at er
  have r2 : r.val < 2 * 1048573 := by omega
  have el : (core.num.U64.wrapping_sub r N).val = (r.val + (2 ^ 64 - 1048573)) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_sub_val_eq, cn, Scalar.size_eq, pe]; rfl
  generalize core.num.U64.wrapping_sub r N = less at el
  step as ⟨i9, h9⟩
  rw [Nat.shiftRight_eq_div_pow] at h9
  have h9' : i9.val = if r.val < 1048573 then 1 else 0 := by rw [h9, el]; split_ifs <;> omega
  simp only [core.hint.black_box, bind_tc_ok]
  step as ⟨i11, h11⟩
  have fin : (UScalar.cast .U32 (core.num.U64.wrapping_add less (N &&& i11))).val = x1.val % 1048573 := by
    have m : (N &&& i11).val = if r.val < 1048573 then 1048573 else 0 := by
      rw [(Scalar.Mask.of_val (m := i11) (c := r.val < 1048573) (by
        rw [h11, h9']; show _ = if _ then 2 ^ 64 - 1 else 0; split_ifs <;> norm_num)).and_right, cn, pe]
    rw [UScalar.cast_val_eq, core.num.U64.wrapping_add_val_eq, m, Scalar.size_eq, el]
    show (_ + _) % 2 ^ 64 % 2 ^ 32 = _
    clear h11 h9 h9' m el
    have : x1.val % 1048573 = r.val % 1048573 := by
      rw [show x1.val = r.val + i6.val * 1048573 by omega, Nat.add_mul_mod_self_right]
    rw [this]
    clear this er h6 e7 e8 e5
    generalize r.val = z at r2
    split_ifs with c
    · rw [Nat.mod_add_mod, show z + (2 ^ 64 - 1048573) + 1048573 = z + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (a := z) (by omega), Nat.mod_eq_of_lt (a := z) (by omega), Nat.mod_eq_of_lt c]
    · rw [show z + (2 ^ 64 - 1048573) = z - 1048573 + 2 ^ 64 by omega, Nat.add_mod_right, Nat.add_zero,
        Nat.mod_eq_of_lt (a := z - _) (by omega), Nat.mod_eq_of_lt (a := z - _) (by omega), Nat.mod_eq_of_lt (a := z - _) (by omega)]
      omega
  refine ⟨by rw [fin, pe]; omega, ?_, v + 1, g2, by rw [Nat.count_succ, if_pos gv, cv]⟩
  rw [fin, ← pe, ZMod.natCast_mod, below, ← cv, Nat.nth_count gv, e2]
instance : Inhabited groups.store.Body := ⟨⟨default, ⟨default, default⟩, default, default⟩⟩
/-- The bodies hold the shares f. -/
def Shares (n : ℕ) (v : List groups.store.Body) (f : ℕ → ℕ → ZMod prime) : Prop := v.length = n ∧ ∀ i < n, Residues 7 (v[i]!).share.val (f i)
/-- The bodies w hold the pair keys and seeds of v. -/
def Keeps (v w : List groups.store.Body) : Prop := ∀ i : ℕ, (w[i]!).pairs = (v[i]!).pairs ∧ (w[i]!).seeds = (v[i]!).seeds
omit [rime_earned.Ext] in
theorem res_deref {n x} {v : alloc.vec.Vec Poly} (h : Residues n v.val x) : Residues n v.deref.val x := by rwa [deref_val]
theorem fill_spec {d f w n} (h : Mldsa.Gives d f (8 * w)) (hc : Nat.count (Good f) w = n) (he : Enough f (n + 1792)) (out : Slice Poly)
    (ho : out.val.length = 7) : groups.deal.fill d out ⦃ d' r => Residues 7 r.val (fun p => below f (n + p)) ∧
      ∃ w', Mldsa.Gives d' f (8 * w') ∧ Nat.count (Good f) w' = n + 1792 ⦄ := by
  have := @usize_big
  unfold groups.deal.fill
  step as ⟨e, he'⟩
  have he' : e.val = 1792 := by simpa [ho] using he'
  unfold groups.deal.fill_loop
  refine grid_loop (σ := groups.draw.Draw × Slice Poly) (·.2.val) _ (fun p (u : U32) => u.val < prime ∧ (u.val : ZMod prime) = below f (n + p))
    (fun p z => ∃ w', Mldsa.Gives z.1 f (8 * w') ∧ Nat.count (Good f) w' = n + p) _ _ _ (by rw [he', ho]) ⟨w, h, hc⟩ ?_ ?_
  · rintro p it it' ⟨d1, x⟩ hp en hl - ⟨w1, g1, c1⟩
    have lx : x.val.length = 7 := hl.trans ho
    unfold groups.deal.fill_loop.body
    simp only [en, bind_tc_ok]
    refine spec_bind (below_spec g1 c1 (he.imp fun _ q => by omega)) fun ⟨u, d2⟩ ⟨u1, u2, u3⟩ => ?_
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    step as ⟨y, back, hy, hback⟩
    step as ⟨z, hz⟩
    exact ⟨(d2, back z), u, i2, u1, u2, h2, by rw [hback, hz, hy, Slice.set_val_eq, ← h1, getElem!_pos], u3, rfl⟩
  · rintro it it' ⟨d1, x⟩ en hl h1 h2
    unfold groups.deal.fill_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, res_of (hl.trans ho) fun p hp => h1 p (by omega), he' ▸ h2⟩
theorem step_all_spec (v : Slice groups.store.Body) {n f} (h : Shares n v.val f) (hn : n ≤ 32) (next : Slice Poly) {y} (hy : Residues 7 next.val y) :
    groups.deal.step_all v next ⦃ r => Shares n r.val (fun i p => f i p * (i + 1) + y p) ∧ Keeps v.val r.val ⦄ := by
  unfold groups.deal.step_all groups.deal.step_all_loop
  refine spec_mono (fill_list (·.val) _ (fun i (b : groups.store.Body) => Residues 7 b.share.val (fun p => f i p * (i + 1) + y p) ∧
    b.pairs = (v.val[i]!).pairs ∧ b.seeds = (v.val[i]!).seeds) _ _ v (by simp) (by simp) ?_ ?_) fun r ⟨a1, a2, a3⟩ =>
      ⟨⟨a1.trans h.1, fun i hi => (a2 i (by simp) (by simpa [h.1] using hi)).1⟩, fun i => ?_⟩
  · intro i it it' x _ hi en lx _ same
    have hi : i.val < n := by simpa [h.1] using hi
    have := h.1
    unfold groups.deal.step_all_loop.body
    simp only [en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step as ⟨b, back, hb, hback⟩
    have hb : b = v.val[i.val]! := by rw [← same _ (.inr le_rfl), hb, getElem!_pos]
    refine spec_bind (step_spec _ next (hb ▸ h.2 _ hi) hy (by norm_num) i (by omega)) fun s hs => (spec_ok _).2
      ⟨_, { b with share := ⟨s⟩ }, hs, hb ▸ rfl, hb ▸ rfl, by rw [hback, Slice.set_val_eq], rfl⟩
  · intro it it' x en
    unfold groups.deal.step_all_loop.body
    simp [en]
  · by_cases c : i < v.val.length
    · exact (a2 i (by simp) (by simpa using c)).2
    · rw [a3 i (.inr (by simpa using c))]; exact ⟨rfl, rfl⟩
omit [rime_earned.Ext] in
theorem horner (c : ℕ → ZMod prime) (x : ZMod prime) (r : ℕ) :
    (∑ j ∈ range r, c j * x ^ (r - 1 - j)) * x = ∑ j ∈ range r, c j * x ^ (r - j) := by
  rw [sum_mul]
  exact sum_congr rfl fun j hj => by rw [mul_assoc, ← pow_succ, show r - 1 - j + 1 = r - j by have := mem_range.1 hj; omega]
theorem share_out_spec (h3 : Three ρ) (t : Usize) (ht : t.val = ρ.T) (key : Array U8 64#usize) (first : Slice Poly) {s : ℕ → ℤ}
    (hs : Residues 7 first.val fun p => s p) (v : Slice groups.store.Body) (hv : Shares ρ.N v.val fun _ _ => 0)
    (he : Enough (Hx "deal-shares" [bytes key.val]) (256 * ρ.l * (ρ.T - 1))) :
    groups.deal.share_out t key first v ⦃ r => Shares ρ.N r.val (shared ρ (bytes key.val) s) ∧ Keeps v.val r.val ⦄ := by
  have n := h3.nums
  rw [n.2.1] at he
  unfold groups.deal.share_out
  simp only [lift, bind_tc_ok, wipe.Wiped.new]
  refine spec_bind (hx_spec _ "deal-shares" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => ?_
  refine spec_bind (h0.part _ (by simp)) fun x1 h1 => spec_bind h1.stream fun d hd => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun o lo => ?_
  simp only [List.nil_append, Array.val_to_slice] at hd
  generalize hf : Hx "deal-shares" [bytes key.val] = f at he hd
  have run : groups.deal.share_out_loop ⟨1#usize, t⟩ v d o ⦃ r => Keeps v.val r.val ∧
      Shares ρ.N r.val fun i p => ∑ j ∈ range (ρ.T - 1), below f (1792 * j + p) * (i + 1) ^ (ρ.T - 1 - 1 - j) ⦄ := by
    unfold groups.deal.share_out_loop
    refine index_loop _ (fun k (z : Slice groups.store.Body × groups.draw.Draw × alloc.vec.Vec Poly) => 1 ≤ k ∧ Keeps v.val z.1.val ∧
      Shares ρ.N z.1.val (fun i p => ∑ j ∈ range (k - 1), below f (1792 * j + p) * (i + 1) ^ (k - 1 - 1 - j)) ∧ z.2.2.val.length = 7 ∧
      ∃ w, Mldsa.Gives z.2.1 f (8 * w) ∧ Nat.count (Good f) w = 1792 * (k - 1)) _ _ _ _ (by show 1 ≤ _; omega)
      ⟨le_rfl, fun _ => ⟨rfl, rfl⟩, by simpa using hv, by simpa [show first.val.length = 7 from hs.1] using lo, 0, hd, by simp⟩ ?_ ?_
    · rintro k it it' ⟨b, d1, nx⟩ hk en ⟨k1, a1, a2, a3, w, a4, a5⟩
      unfold groups.deal.share_out_loop.body
      simp only [en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (fill_spec a4 a5 (he.imp fun _ q => by omega) _ a3) fun ⟨d2, s1⟩ ⟨f1, w', f2, f3⟩ => ?_
      refine spec_bind (step_all_spec b a2 (by omega) _ (res_deref (v := ⟨s1⟩) f1)) fun b' ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, by omega,
        fun i => ⟨(g2 i).1.trans (a1 i).1, (g2 i).2.trans (a1 i).2⟩, ⟨g1.1, fun i hi => res_congr (g1.2 i hi) fun p _ => ?_⟩, f1.1, w', f2,
        by rw [f3]; omega⟩
      obtain ⟨r, hr⟩ : ∃ r, k.val = r + 1 := ⟨k.val - 1, by omega⟩
      simp only [hr, Nat.add_sub_cancel]
      rw [horner, sum_range_succ]; simp
    · rintro it it' ⟨b, d1, nx⟩ en ⟨_, a1, a2, _⟩
      unfold groups.deal.share_out_loop.body
      simp only [en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, ht ▸ a2⟩
  refine spec_bind run fun b ⟨a1, a2⟩ => spec_mono (step_all_spec b a2 (by omega) first hs) fun r ⟨g1, g2⟩ =>
    ⟨⟨g1.1, fun i hi => res_congr (g1.2 i hi) fun p _ => ?_⟩, fun i => ⟨(g2 i).1.trans (a1 i).1, (g2 i).2.trans (a1 i).2⟩⟩
  dsimp only
  rw [horner, shared, n.2.1, add_comm, hf]
theorem residues_spec (s : Slice SignedPoly) {y} (h : Holds 7 s.val y) : groups.deal.residues s ⦃ r => Residues 7 r.val fun p => y p ⦄ := by
  have := @usize_big
  have ls : s.val.length = 7 := h.1
  unfold groups.deal.residues
  simp only [wipe.Wiped.new, bind_tc_ok]
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun o lo => ?_
  have lo : o.val.length = 7 := by simpa [ls] using lo
  step as ⟨e, he⟩
  have he : e.val = 1792 := by simpa [ls] using he
  unfold groups.deal.residues_loop
  refine grid_loop (·.val) _ (fun p (u : U32) => u.val < prime ∧ (u.val : ZMod prime) = y p) (fun _ _ => True) _ _ o (by rw [he, lo]) trivial ?_ ?_
  · rintro p it it' x hp en hl - -
    have lx : x.val.length = 7 := hl.trans lo
    have a1 : (cell s.val p.val).val = y p.val := h.2 _ (by omega)
    unfold groups.deal.residues_loop.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine read_cell s p i1 i2 h1 h2 (by omega) ?_
    have e3 : (core.convert.num.FromI64I32.from (cell s.val p.val)).val = y p.val := by rw [← a1]; simp
    refine spec_bind (reduce_signed_spec _ (by rw [e3, ← a1, abs_lt]; scalar_tac)) fun r hr => ?_
    rw [e3] at hr
    step as ⟨i5, h5⟩
    refine spec_bind (vec_mut x i5 (by omega)) fun ⟨z, back⟩ ⟨hz, hback⟩ => ?_
    dsimp only at hz hback ⊢
    step as ⟨i6, h6⟩
    step as ⟨z', hz'⟩
    refine ⟨_, r, i6, ?_, ?_, h6, by rw [hback, hz', hz, h5], rfl⟩
    · have := Int.emod_lt_of_pos (y p.val) (show (0 : ℤ) < prime by rw [prime_eq]; norm_num)
      omega
    · rw [← Int.cast_natCast, hr, ZMod.intCast_mod]
  · rintro it it' x en hl h1 -
    unfold groups.deal.residues_loop.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, res_of (hl.trans lo) fun p hp => h1 p (by omega)⟩
end Deal
end Refine.RimeEarned.Groups
