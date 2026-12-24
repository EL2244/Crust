import Refine.Serac.Statement.Party
import Refine.Serac.Proof.Profile.Facts
import Refine.Serac.Proof.Pool.Steps
import Refine.NunatakCores.Proof.Pool.Counts
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (deg block)
open Refine.NunatakCores.Pool (index_eq sum_take)

namespace Pool
/-- A loop that adds g of each entry, where g stays under c. -/
theorem sum_loop {α : Type} (v : alloc.vec.Vec α) (g : α → ℕ) (c : ℕ) (bits : Usize) (hg : ∀ x ∈ v.val, g x ≤ c)
    (h : bits.val + v.val.length * c ≤ Usize.max) (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize))
    (hs : ∀ (i : Usize) it it' (x : Usize) (hi : i.val < v.val.length), nextOf it = ok (some i, it') → x.val + g v.val[i.val] ≤ Usize.max →
      body (it, x) ⦃ r => ∃ y : Usize, r = cont (it', y) ∧ y.val = x.val + g v.val[i.val] ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, bits) ⦃ r => r.val = bits.val + (v.val.map g).sum ∧ r.val ≤ bits.val + v.val.length * c ⦄ := by
  have top : (v.val.map g).sum ≤ v.val.length * c := by
    simpa using List.sum_le_card_nsmul (v.val.map g) c fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hg y hy
  refine index_loop _ (fun k (x : Usize) => x.val = bits.val + ((v.val.take k).map g).sum) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < v.val.length := by simpa using hi
    obtain ⟨h1, h2⟩ := sum_take g v.val hi
    refine spec_mono (hs i it it' x hi e (by omega)) ?_
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨_, rfl, by omega⟩
  · intro it it' x e hx
    rw [List.take_of_length_le (by simp)] at hx
    rw [hd it it' x e, spec_ok]
    exact ⟨_, rfl, hx, by omega⟩

def itemBits : pool.Item → ℕ
  | .Block b => 23 * b.points.val.length + 64 * (b.bits.val.map (·.val.length)).sum
  | .Nonce y _ => 17 * y.share.val.length + 49 * y.u.val.length
variable {p : profile.Profile} {j : ℕ}
theorem deg_le (p : profile.Profile) : deg p.cores ≤ 8 := by unfold deg degree; split_ifs <;> omega
theorem block_bits (h : Row p) {b : attempts.Block} (hb : FitBlock p b) : ∃ h0 : (0#usize).val < b.bits.val.length,
    (b.bits.val.map (·.val.length)).sum = b.bits.val.length * b.bits.val[(0#usize).val].val.length ∧
    b.bits.val.length ≤ 13 ∧ b.bits.val[(0#usize).val].val.length ≤ 192 ∧ b.points.val.length ≤ 1536 := by
  have s := h.sizes
  have d := deg_le p
  have n : block p.cores ≤ 1536 := Nat.div_le_self _ _
  have h0 : (0#usize).val < b.bits.val.length := by rw [hb.bits.1]; simp
  have e := hb.bits.2 _ (List.getElem_mem h0)
  refine ⟨h0, ?_, by rw [hb.bits.1]; omega, e ▸ (Nat.mul_le_mul d (by omega : _ ≤ 24)), hb.points.1 ▸ n⟩
  rw [List.map_congr_left hb.bits.2, e]; simp
theorem item_le (h : Row p) {x : pool.Item} (hx : FitItem p j x) : itemBits x ≤ 2 ^ 18 := by
  cases x with
  | Block b =>
    obtain ⟨h0, a, b1, b2, b3⟩ := block_bits h hx
    have := Nat.mul_le_mul b1 b2
    simp only [itemBits, a]; omega
  | Nonce y g =>
    have a := hx.1.share.1
    have b := hx.1.u.1
    simp only [itemBits]; split at a <;> omega
end Pool
open Pool

theorem pool_bytes_spec (_W : Words64) {p j} (pl : pool.Pool) (m w : Usize) (h : Row p) (hf : FitMemory p j (memory id pl))
    (hc : (memory id pl).count ≤ 8192) (hm : m.val = deg p.cores) (hw : w.val = kept p) :
    pool.Pool.bytes pl m w ⦃ r => r.val = heldBytes p (memory id pl) ⦄ := by
  have s := h.sizes
  have d := deg_le p
  have big := usize_big
  simp only [Memory.count, items_length, kits_length, pools_length, attempts_length] at hc
  obtain ⟨t, ht, et⟩ : ∃ t, t ≤ 18 ∧ (if p.kind = .First then T p + 1 else 0) = t := ⟨_, by split <;> omega, rfl⟩
  have tag : tagging p + (if 0 < tagging p then 1 else 0) = t := by rw [← et]; unfold tagging; split <;> simp; omega
  have hi : ∀ x ∈ pl.items.val, FitItem p j x.item := fun x hx => hf.items _ (List.mem_map_of_mem hx)
  have hk : ∀ x ∈ pl.kits.val, x.2.factors.val.length = tagging p := fun x hx => (hf.kits _ (List.mem_map_of_mem hx)).1.factors.1
  have ha : ∀ x ∈ pl.attempts.val, FitAttempt p x.data := fun x hx => (hf.attempts _ (List.mem_map_of_mem hx)).2.1
  unfold pool.Pool.bytes
  step as ⟨a, ea⟩
  step as ⟨pair, ep⟩
  have ep : pair.val = 550 := by scalar_tac
  refine spec_bind (sum_loop pl.items (fun x => itemBits x.item) (2 ^ 18) 0#usize (fun x hx => item_le h (hi x hx)) (by simp; omega) _ ?_ ?_) ?_
  · intro i it it' x hi' e hx
    have fit := hi _ (List.getElem_mem hi')
    simp only [pool.Pool.bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi']
    generalize pl.items.val[i.val].item = y at hx fit ⊢
    cases y with
    | Block b =>
      obtain ⟨h0, a, b1, b2, b3⟩ := block_bits h fit
      have := Nat.mul_le_mul b1 b2
      simp only [itemBits, a, index_eq _ _ h0, bind_tc_ok, bind_assoc] at hx ⊢
      generalize b.bits.val[(0#usize).val] = z at *
      step as ⟨c1, e1⟩
      step as ⟨c2, e2⟩
      have e3' : c2.val * z.val.length = 64 * (b.bits.val.length * z.val.length) := by rw [e2]; simp [Nat.mul_assoc]
      step as ⟨c3, e3⟩
      rw [vec_len_val, e3'] at e3
      step as ⟨c4, e4⟩
      step as ⟨c5, e5⟩
      exact ⟨_, rfl, by scalar_tac⟩
    | Nonce y g =>
      simp only [itemBits, bind_assoc] at hx ⊢
      step*
  · intro it it' x e
    simp only [pool.Pool.bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
  rintro b0 ⟨e0, l0⟩
  simp only [show (0#usize).val = 0 from rfl, Nat.zero_add] at e0 l0
  refine spec_bind (sum_loop pl.kits (fun _ => 49 + 63 * deg p.cores + 550 * t) (2 ^ 18) b0 (fun _ _ => by omega) (by omega) _ ?_ ?_) ?_
  · intro i it it' x hi' e hx
    have fit := hk _ (List.getElem_mem hi')
    simp only [pool.Pool.bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi']
    generalize pl.kits.val[i.val] = y at fit ⊢
    obtain ⟨n, κ⟩ := y
    have e3 : (UScalar.cast_fromBool .Usize (decide (alloc.vec.Vec.len κ.factors > 0#usize))).val = if 0 < tagging p then 1 else 0 := by
      rw [← fit]; clear fit tag hk; split <;> simp_all
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    step as ⟨c1, e1⟩
    step as ⟨c2, e2⟩
    step as ⟨c4, e4⟩
    have e4 : c4.val = t := by rw [e4, e3, vec_len_val, fit, tag]
    step as ⟨c5, e5⟩
    rw [ep, e4] at e5
    step as ⟨c6, e6⟩
    step as ⟨c7, e7⟩
    exact ⟨_, rfl, by scalar_tac⟩
  · intro it it' x e
    simp only [pool.Pool.bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
  rintro b1 ⟨e1, l1⟩
  refine spec_bind (sum_loop pl.attempts (fun _ => kept p * 1536 + 4 * deg p.cores * 1536 + 23 * 1280 + 512 * t) (2 ^ 18) b1
    (fun _ _ => by omega) (by omega) _ ?_ ?_) ?_
  · intro i it it' x hi' e hx
    have fit := ha _ (List.getElem_mem hi')
    simp only [pool.Pool.bytes_loop2.body, e, bind_tc_ok, uncurry_apply_pair, index_eq _ _ hi']
    generalize pl.attempts.val[i.val].data = y at fit ⊢
    have h0 : (0#usize).val < y.w.val.length := by rw [fit.w.1]; simp
    have w0 := fit.w.2 _ (List.getElem_mem h0)
    have f1 := fit.difference
    have f2 := fit.y.1
    have f3 := fit.zeta.1
    have e3 : (UScalar.cast_fromBool .Usize (decide (¬ y.zeta.val.isEmpty = true))).val = if 0 < tagging p then 1 else 0 := by
      rw [← f3]; cases y.zeta.val <;> simp
    simp only [index_eq _ _ h0, bind_tc_ok, alloc.vec.Vec.is_empty, lift]
    generalize y.w.val[(0#usize).val] = z at w0 ⊢
    step as ⟨c1, e1⟩
    rw [vec_len_val, f1, hw] at e1
    step as ⟨c2, e2⟩
    obtain rfl : c2 = 256#usize := by scalar_tac
    step as ⟨c3, e3'⟩
    step as ⟨c4, e4⟩
    step as ⟨c5, e5⟩
    step as ⟨c6, e6⟩
    step as ⟨c7, e7⟩
    step as ⟨c8, e8⟩
    have e8 : c8.val = t := by rw [e8, e3, vec_len_val, f3, tag]
    step as ⟨c9, e9⟩
    step as ⟨c10, e10⟩
    exact ⟨_, rfl, by scalar_tac⟩
  · intro it it' x e
    simp only [pool.Pool.bytes_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
  rintro b2 ⟨e2, l2⟩
  step as ⟨c1, f1⟩
  rw [ep, vec_len_val] at f1
  step as ⟨c2, f2⟩
  step as ⟨r, hr⟩
  have items : ((memory id pl).items.map fun h => itemBits h.item).sum = (pl.items.val.map fun x => itemBits x.item).sum := by
    simp [memory, keptOf, Function.comp_def]
  change _ = (((memory id pl).items.map fun h => itemBits h.item).sum + _ + _ + _ + 7) / 8
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at e1 e2
  rw [items, et, kits_length, pools_length, attempts_length, hr, f2, f1, e2, e1, e0]
  congr 1
  omega

end Refine.Serac.Proof
