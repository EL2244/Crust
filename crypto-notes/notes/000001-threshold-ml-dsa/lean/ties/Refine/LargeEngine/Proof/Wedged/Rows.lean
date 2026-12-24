import Refine.LargeEngine.Proof.Wedged.Blocks
import Refine.LargeEngine.Proof.Supply.Mix
/-! The places of the blocks, and one plane of a group in two rows. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)
variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) {p : Pool} [L : Laws B p.ρ] (hp : p.Ok)

/-- The place of each block among the lanes. -/
def Placed (p : Pool) (me deals : ℕ) (l : List Usize) : Prop := l.length = 2 * p.t.n.val ∧ ∀ k < 2 * p.t.n.val, Picks p me k →
  ∃ i < (p.blocks me).length, l[k]!.val = i * deals ∧ (p.blocks me).getD i (0, 0) = blockAt p.t.n.val me k
include L hp
theorem blocks_spec {d : supply.Dealt Self (UScalar ty)} (hc : d.count.val = p.count) (hf : d.first.val = p.first) (me deals e : Usize)
    (hme : me.val < p.t.n.val) (hd : deals.val < 2 ^ 40) (he : e.val = 2 * p.t.n.val) (l : alloc.vec.Vec Usize) (hl : l.val.length = 2 * p.t.n.val) :
    wedge.rows_loop0 B p.t ⟨0#usize, e⟩ me d deals p.t.n p.t.f p.t.slots p.t.base p.t.numbers (.new _) l ⦃ blocks l' =>
      blocks.val.map pairOf = p.blocks me.val ∧ Placed p me.val deals.val l'.val ⦄ := by
  have sz := sizes hp.1
  have big := Calls.wide
  unfold wedge.rows_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec Usize) =>
    s.1.val.map pairOf = ((List.range k).filter (Picks p me.val)).map (blockAt p.t.n.val me.val) ∧ s.2.val.length = 2 * p.t.n.val ∧
    ∀ j < k, Picks p me.val j → ∃ i < s.1.val.length, s.2.val[j]!.val = i * deals.val ∧
      (s.1.val.map pairOf).getD i (0, 0) = blockAt p.t.n.val me.val j) _ _ _ _ (by simp) ⟨by simp, hl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨b, a⟩ hk nx ⟨p1, p2, p3⟩
    dsimp only at p1 p2 p3
    have lb : b.val.length ≤ k.val := by
      rw [← List.length_map pairOf, p1, List.length_map]; exact (List.length_filter_le ..).trans List.length_range.le
    have skip (c : ¬ Picks p me.val k.val) : (ok (cont (it', b, a)) : Result (ControlFlow _ (alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec Usize))) ⦃ r => ∃ s', r = cont (it', s') ∧
        s'.1.val.map pairOf = ((List.range (k.val + 1)).filter (Picks p me.val)).map (blockAt p.t.n.val me.val) ∧ s'.2.val.length = 2 * p.t.n.val ∧
        ∀ j < k.val + 1, Picks p me.val j → ∃ i < s'.1.val.length, s'.2.val[j]!.val = i * deals.val ∧
          (s'.1.val.map pairOf).getD i (0, 0) = blockAt p.t.n.val me.val j ⦄ :=
      (spec_ok _).2 ⟨_, rfl, by simp [List.range_succ, c, p1], p2, fun j hj z => p3 j (by by_contra; exact c (by rwa [show k.val = j by omega])) z⟩
    have take (c : Picks p me.val k.val) (x : Usize × Usize) (hx : pairOf x = blockAt p.t.n.val me.val k.val) (first : Usize)
        (h : first.val = b.val.length * deals.val) : (do let b' ← alloc.vec.Vec.push b x; ok (cont (it', b', a.set k first)) :
          Result (ControlFlow _ (alloc.vec.Vec (Usize × Usize) × alloc.vec.Vec Usize))) ⦃ r => ∃ s', r = cont (it', s') ∧
        s'.1.val.map pairOf = ((List.range (k.val + 1)).filter (Picks p me.val)).map (blockAt p.t.n.val me.val) ∧ s'.2.val.length = 2 * p.t.n.val ∧
        ∀ j < k.val + 1, Picks p me.val j → ∃ i < s'.1.val.length, s'.2.val[j]!.val = i * deals.val ∧
          (s'.1.val.map pairOf).getD i (0, 0) = blockAt p.t.n.val me.val j ⦄ := by
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun b' hb => (spec_ok _).2
        ⟨_, rfl, by simp [List.range_succ, c, p1, hb, hx], by simpa using p2, fun j hj z => ?_⟩
      simp only [hb, alloc.vec.Vec.set_val_eq, List.map_append, List.length_append, List.length_singleton]
      by_cases y : j = k.val
      · exact ⟨b.val.length, by omega, by rw [y, set_same (by omega), h], by simp [y, hx]⟩
      · obtain ⟨i, h1, h2, h3⟩ := p3 j (by omega) z
        exact ⟨i, by omega, by rwa [set_other _ (Ne.symm y)], by rwa [List.getD_append _ _ _ _ (by simpa)]⟩
    simp only [wedge.rows_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i3, e3⟩
    split <;> rename_i c <;> rw [bne_val, e3] at c
    case isFalse => exact skip fun z => c z.1
    refine spec_bind (Pₘ := fun (j : Usize) => j.val = if k.val < p.t.n.val then k.val else me.val) (by split <;> simp_all) fun j hj => ?_
    refine spec_bind (Supply.deals_spec B hp hc hf j (by split at hj <;> omega)) fun z hz => ?_
    split <;> rename_i c' <;> rw [hz, hj] at c'
    case isFalse => exact skip fun z => c' z.2
    have : b.val.length * deals.val ≤ 512 * 2 ^ 40 := Nat.mul_le_mul (by omega) hd.le
    refine spec_bind (Usize.mul_spec (by rw [vec_len_val]; omega)) fun first h1 => ?_
    rw [vec_len_val] at h1
    simp only [vmut a k (by omega), vmut' a k (by omega), bind_tc_ok, Std.uncurry_apply_pair]
    split <;> rename_i y
    · exact take ⟨c, c'⟩ _ (by rw [blockAt, if_pos (by scalar_tac)]; rfl) first h1
    · step as ⟨i5, e5⟩
      exact take ⟨c, c'⟩ _ (by rw [blockAt, if_neg (by scalar_tac), ← e5]; rfl) first h1
  · rintro it it' ⟨b, a⟩ nx ⟨p1, p2, p3⟩
    simp only [wedge.rows_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [he, ← blocks_eq] at p1
    exact (spec_ok _).2 ⟨_, rfl, p1, p2, fun k hk z => by simpa only [p1, ← List.length_map pairOf] using p3 k (he ▸ hk) z⟩

/-- The values v, added on the first c coordinates of holder b in the block y. -/
def onRow (p : Pool) (me deals : ℕ) (y : ℕ × ℕ) (b c : ℕ) (v : ℕ → ℤ) (k l : ℕ) : ℤ :=
  if b ≠ me ∧ (p.blocks me).getD (l / deals) (0, 0) = y ∧ k / coords p.ρ = b ∧ k % coords p.ρ < c then v (k % coords p.ρ * deals + l % deals) else 0
theorem place_spec {β : Type} {post : β → Prop} (next : Planes Self (UScalar ty) → Result β) {x : Planes Self (UScalar ty)} {g : ℕ → ℕ → ℤ}
    {me deals w j a b c : Usize} {l : alloc.vec.Vec Usize} {v : alloc.vec.Vec (UScalar ty)} {f : ℕ → ℤ} (hl : Placed p me.val deals.val l.val)
    (hw : w.val = coords p.ρ) (hc : c.val < w.val) (hv : Plane p.ρ (coords p.ρ * deals.val) v.val f) (hd : deals.val < 2 ^ 40)
    (lt : j.val < p.t.n.val ∧ a.val < p.t.n.val ∧ b.val < p.t.n.val) (hj : p.Deals j.val) (ne : b.val ≠ me.val ∧ j.val ≠ a.val)
    (one : me.val = j.val ∨ me.val = a.val) (hx : Holds p.ρ x ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
      g k l + onRow p me.val deals.val (j.val, a.val) b.val c.val f k l⟩)
    (h : ∀ y, Holds p.ρ y ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
      g k l + onRow p me.val deals.val (j.val, a.val) b.val (c.val + 1) f k l⟩ → next y ⦃ post ⦄) : (do
      let p1 ← if j = me then p.t.n + a else ok j
      let z ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) l p1
      let i ← b * w
      let i1 ← i + c
      let (s, back) ← Planes.plane_mut B x i1
      let i2 ← c * deals
      let s2 ← B.add_lanes s z v.deref i2 deals
      next (back s2)) ⦃ post ⦄ := by
  have sz := sizes hp.1
  have big := Calls.wide
  have caps := hx.caps
  have le := coords_le p.ρ
  refine spec_bind (Pₘ := fun (k : Usize) => k.val < 2 * p.t.n.val ∧ Picks p me.val k.val ∧ blockAt p.t.n.val me.val k.val = (j.val, a.val)) ?_
    fun k ⟨k1, k2, k3⟩ => ?_
  · split <;> rename_i e
    · subst e
      step as ⟨k, hk⟩
      refine ⟨by omega, ⟨?_, by rwa [if_neg (by omega)]⟩, by rw [blockAt, if_neg (by omega), hk, Nat.add_sub_cancel_left]⟩
      rw [hk, Nat.add_mod_left, Nat.mod_eq_of_lt lt.2.1]; omega
    · rw [eq_val] at e
      refine (spec_ok _).2 ⟨by omega, ⟨?_, by rwa [if_pos lt.1]⟩, by rw [blockAt, if_pos lt.1, show me.val = a.val by omega]⟩
      rwa [Nat.mod_eq_of_lt lt.1]
  obtain ⟨i, i1, i2, i3⟩ := hl.2 _ k1 k2
  have r1 := index_lt lt.2.2 (hw ▸ hc)
  have r2 := succ_mul_le (n := deals.val) i1
  have r3 := succ_mul_le (n := deals.val) (hw ▸ hc)
  have r4 : coords p.ρ * deals.val ≤ 8 * 2 ^ 40 := Nat.mul_le_mul le hd.le
  dsimp only at caps
  simp only [vget l k (hl.1 ▸ k1), bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun u hu => ?_
  rw [hw] at hu
  step as ⟨u1, hu1⟩
  refine spec_bind (Calls.Planes.plane_mut_spec B x _ hx u1 (by dsimp only; omega)) fun ⟨pl, back⟩ ⟨h1, h2⟩ => ?_
  refine spec_bind (Usize.mul_spec (by omega)) fun u2 hu2 => spec_bind (add_lanes_plane B pl v.deref _ u2 deals h1 (by rwa [deref_val])
    (by dsimp only; omega) (by omega) (by dsimp only; omega) (by omega)) fun s hs => h _ ((back_add h2 hs).congr_int rfl rfl fun r hr q hq => ?_)
  dsimp only at hr hq ⊢
  have pos : 0 < deals.val := Nat.pos_of_mul_pos_left (by omega : 0 < (p.blocks me.val).length * deals.val)
  have lq : q / deals.val < (p.blocks me.val).length := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have mq := Nat.mod_lt q pos
  have eq := Nat.div_add_mod' q deals.val
  simp only [onRow, ← k3, ← i3, blocks_inj lq i1, i2, span_iff pos le_rfl, hu1, hu, spot_iff (hw ▸ hc), hu2, add_assoc, ne.1, ne_eq,
    not_false_eq_true, true_and, mq, and_true]
  congr 1
  split_ifs <;> first | omega | (rw [zero_add]; congr 1; simp_all; omega)
theorem planes_spec {up down : Planes Self (UScalar ty)} {g g' : ℕ → ℕ → ℤ} {me deals w j a b : Usize} {l : alloc.vec.Vec Usize}
    {v : alloc.vec.Vec (UScalar ty)} {f : ℕ → ℤ} (hl : Placed p me.val deals.val l.val) (hw : w.val = coords p.ρ)
    (hv : Plane p.ρ (coords p.ρ * deals.val) v.val f) (hd : deals.val < 2 ^ 40) (lt : j.val < p.t.n.val ∧ a.val < b.val ∧ b.val < p.t.n.val)
    (hj : p.Deals j.val) (ne : j.val ≠ a.val ∧ j.val ≠ b.val) (one : me.val = j.val ∨ me.val = a.val ∨ me.val = b.val)
    (hu : Holds p.ρ up ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, g⟩)
    (hd' : Holds p.ρ down ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, g'⟩) :
    wedge.rows_loop1_loop0 B p.t ⟨0#usize, w⟩ me deals w l up down v j a b ⦃ x y =>
      Holds p.ρ x ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
        g k l + onRow p me.val deals.val (j.val, a.val) b.val (coords p.ρ) f k l⟩ ∧
      Holds p.ρ y ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
        g' k l + onRow p me.val deals.val (j.val, b.val) a.val (coords p.ρ) f k l⟩ ⦄ := by
  unfold wedge.rows_loop1_loop0
  refine index_loop _ (fun c (s : Planes Self (UScalar ty) × Planes Self (UScalar ty)) =>
    Holds p.ρ s.1 ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
      g k l + onRow p me.val deals.val (j.val, a.val) b.val c f k l⟩ ∧
    Holds p.ρ s.2 ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
      g' k l + onRow p me.val deals.val (j.val, b.val) a.val c f k l⟩) _ _ _ _ (by simp)
    ⟨hu.congr_int rfl rfl (by simp [onRow]), hd'.congr_int rfl rfl (by simp [onRow])⟩ ?_ ?_
  · rintro c it it' ⟨x, y⟩ hc nx ⟨p1, p2⟩
    simp only [wedge.rows_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun z => z.2 = it' ∧ Holds p.ρ z.1 ⟨p.t.n.val * coords p.ρ, (p.blocks me.val).length * deals.val, fun k l =>
      g k l + onRow p me.val deals.val (j.val, a.val) b.val (c.val + 1) f k l⟩) ?_ fun ⟨x', _⟩ ⟨rfl, q1⟩ => ?_
    · split <;> rename_i e <;> rw [bne_val] at e
      · exact place_spec B hp (fun z => ok (z, it')) hl hw hc hv hd (by omega) hj ⟨e, ne.1⟩ (by omega) p1 fun z hz => (spec_ok _).2 ⟨rfl, hz⟩
      · exact (spec_ok _).2 ⟨rfl, p1.congr_int rfl rfl (by simp [onRow, not_not.1 e])⟩
    simp only [Std.uncurry_apply_pair]
    split <;> rename_i e <;> rw [bne_val] at e
    · exact place_spec B hp (fun z => ok (cont (_, x', z))) hl hw hc hv hd (by omega) hj ⟨e, ne.2⟩ (by omega) p2
        fun z hz => (spec_ok _).2 ⟨_, rfl, q1, hz⟩
    · exact (spec_ok _).2 ⟨_, rfl, q1, p2.congr_int rfl rfl (by simp [onRow, not_not.1 e])⟩
  · rintro it it' ⟨x, y⟩ nx q
    simp only [wedge.rows_loop1_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hw ▸ q⟩

end Refine.LargeEngine.Proof.Wedge
