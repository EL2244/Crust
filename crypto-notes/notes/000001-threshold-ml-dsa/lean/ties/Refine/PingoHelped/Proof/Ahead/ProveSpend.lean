import Refine.PingoHelped.Proof.Ahead.Block
/-! # Helpers ahead: Prove takes the series -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo hiding First dig Stage pairs Block nodeOf Named blocking folding Pick Roots Masked Weighs Pool
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Holder (put)
variable {Γ : Family} {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside}

/-- The pool after a block of series s has taken it. -/
def taken (H : Holder Γ) (r : Ready) (s : ℕ) : Ready :=
  { r with x := { r.x with series := r.x.series.set s none, blocks := r.x.blocks.mapIdx fun i y => if i / H.Z.blocks = s then .used else y } }
theorem spend_spec (hw : Words64) {z r q} (hz : IsSizes z Γ H.Z) (hq : ReadyIs key H O z r q) (s : Usize) (hs : s.val < H.Z.series) :
    blocks.spend q z s ⦃ u q' => SeriesIs H r.x.pid r.x.μ s.val u r.x.series[s.val]! ∧ ReadyIs key H O z (taken H r s.val) q' ⦄ := by
  have mx := hw.max
  have l := hq.lengths
  obtain ⟨-, -, eb, -, -, -, f1, f2, -, f4, f5, -⟩ := hz
  have pos : 0 < H.Z.blocks := Nat.pos_of_ne_zero fun h => by simp [h] at f5
  have top : (s.val + 1) * H.Z.blocks ≤ H.Z.series * H.Z.blocks := Nat.mul_le_mul_right _ hs
  have low : s.val * H.Z.blocks ≤ (s.val + 1) * H.Z.blocks := Nat.mul_le_mul_right _ (by omega)
  unfold blocks.spend blocks.spend_loop
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨n, hn⟩
  rw [eb] at hi
  rw [hj, eb] at hn
  refine spec_bind (index_loop _ (fun k (y : pool.Ready) => i.val ≤ k ∧ ∃ w, y = { q with pool := { q.pool with blocks := w } } ∧
      w.val = q.pool.blocks.val.mapIdx fun a u => if i.val ≤ a ∧ a < k then .Used else u)
    (fun y : pool.Ready => ∃ w, y = { q with pool := { q.pool with blocks := w } } ∧
      w.val = q.pool.blocks.val.mapIdx fun a u => if a / H.Z.blocks = s.val then .Used else u) _ _ _ (by omega)
    ⟨le_rfl, _, rfl, List.ext_getElem (by simp) fun a _ _ => by simp⟩ ?_ ?_) ?_
  · rintro k it it' _ hk e ⟨h1, w, rfl, hw⟩
    have lw : w.val.length = H.Z.series * H.Z.blocks := by simp [hw, l.1]
    simp only [blocks.spend_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, by omega, _, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, hw]
    refine List.ext_getElem (by simp) fun a _ _ => ?_
    rw [List.getElem_set]
    simp only [List.getElem_mapIdx]
    split
    · rw [if_pos (by omega)]
    · congr 1; simp; omega
  · rintro it it' _ e ⟨-, w, rfl, hw⟩
    simp only [blocks.spend_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, w, rfl, hw.trans (congrArg (List.mapIdx · _) (funext fun a => funext fun u => ?_))⟩
    congr 1
    rw [hi, hn, Nat.div_eq_iff pos, eq_iff_iff, Nat.add_mul]; omega
  rintro _ ⟨w, rfl, hw⟩
  step as ⟨u, back, hu, hback⟩
  obtain ⟨sg, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩, rest⟩ := hq
  refine ⟨p9 _ _ (by rw [hu]; exact List.getElem?_eq_getElem _), sg, ⟨p1, p2, p3, p4, p5, by simp [hback, taken, l], by simp [hw, taken, l],
    fun _ => ⟨by simp [taken, l], by simp [taken, l]⟩, fun a v hv => ?_, fun a v hv => ?_⟩, rest⟩
  · simp only [hback, alloc.vec.Vec.set_val_eq] at hv
    by_cases e : s.val = a
    · subst e
      obtain rfl : .Spent = v := by simpa [List.getElem?_set_self (show s.val < q.pool.series.val.length by omega)] using hv
      rw [show (taken H r s.val).x.series[s.val]! = none by simp [taken, show s.val < r.x.series.length by omega]]; trivial
    · rw [show (taken H r s.val).x.series[a]! = r.x.series[a]! by simp [taken, List.getElem?_set_ne e]]
      exact p9 a v (by simpa [List.getElem?_set_ne e] using hv)
  · dsimp only at hv
    rw [hw, List.getElem?_mapIdx] at hv
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hv
    have la : a < r.x.blocks.length := by have := (List.getElem?_eq_some_iff.1 hy).1; omega
    rw [show (taken H r s.val).x.blocks[a]! = if a / H.Z.blocks = s.val then .used else r.x.blocks[a]! by simp [taken, la]]
    split
    · trivial
    · exact BlockIs.move (r := r) rfl rfl rfl (p10 a y hy)
theorem taken_put (r : Ready) (b : ℕ) (y) : put (taken H (put r b .used) (b / H.Z.blocks)) b y = put (taken H r (b / H.Z.blocks)) b y := by
  simp only [put, taken]
  congr 2
  refine List.ext_getElem (by simp) fun a _ _ => ?_
  simp only [List.getElem_set, List.getElem_mapIdx]
  split <;> rfl
theorem put_taken (r : Ready) (b : ℕ) : put (taken H r (b / H.Z.blocks)) b .used = taken H (put r b .used) (b / H.Z.blocks) := by
  simp only [put, taken]
  congr 2
  refine List.ext_getElem (by simp) fun a _ _ => ?_
  simp only [List.getElem_set, List.getElem_mapIdx]
  split
  · subst a; simp
  · rfl

end Refine.PingoHelped.Ahead
