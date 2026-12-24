import Refine.PingoHelped.Witness.AheadHelper
import Refine.PingoHelped.Statement.AheadDesk
import Refine.PingoHelped.Proof.Desk.Base
/-! # Helpers ahead: the premises on parts, proofs and the coordinator can be met -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo Refine.Pingo Refine.Pingo.Witness
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Ahead (Holder Form IsSizes IsShown getAll)
open List (range ofFn)

theorem holds_same (n : ℕ) (h : n ≤ 2 ^ 17) : Holds (same n field.Fe.ZERO).val (.replicate n 0) := by
  rw [same_val _ h]
  exact ⟨fun _ h => List.eq_of_mem_replicate h ▸ zero_is.1, by rw [List.map_replicate, zero_is.2]⟩
/-- Values of a proof with either count of field values meet IsShown. -/
theorem aheadShown (n : ℕ) (h : n ≤ 30) : ∃ p s, IsShown p s ∧ s.v.length = n := by
  have e (k : ℕ) (hk : k ≤ 2 ^ 17) {ty} (z : IScalar ty) (hz : z.val = 0) : ints (alloc.vec.Vec.deref (same k z)).val = .replicate k 0 := by
    rw [deref_val, same_val _ hk, ints, List.map_replicate, hz]
  refine ⟨⟨⟨alloc.vec.Vec.deref (.new _), .repeat _ 0#i64, alloc.vec.Vec.deref (same (257 * 257) 0#i32), 0#u64, 0#u16⟩,
    alloc.vec.Vec.deref (same 311 0#i128), 0#u16, alloc.vec.Vec.deref (same n field.Fe.ZERO)⟩, ⟨⟨0, 0, 0, 0⟩, [], .replicate 311 0, 0, .replicate n 0⟩,
    ⟨⟨rfl, by simp [Short], ?_, by simp, ?_, by simp, rfl, rfl⟩, e _ (by norm_num) _ rfl, List.length_replicate, fun x m => ?_, rfl,
      by rw [deref_val]; exact holds_same n (by omega)⟩, List.length_replicate⟩
  · rw [IntsAre, Array.repeat_val, ints, List.map_replicate]; exact (List.ofFn_const _ _).symm
  · rw [e _ (by norm_num) _ rfl]
    show _ = (ofFn fun _ : Fin 257 => ofFn fun _ : Fin 257 => (0 : ℤ)).flatten
    rw [List.ofFn_const, List.ofFn_const, List.flatten_replicate_replicate]
  · rw [List.eq_of_mem_replicate m]; norm_num

def sizes₁ (coin : Bool) : glaze_helped.ahead.Sizes := ⟨coin, 1#usize, 1#usize, 1#usize, 5#usize, 3#usize⟩
theorem sizes_is (coin : Bool) : IsSizes (sizes₁ coin) triangle ⟨coin, 1, 1, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Form.Fine]⟩
theorem pair_eats (τ : Tower) (n n' : ℕ) : ∃ v, Eats (Ahead.pair τ n n') ((List.replicate n 0).flatMap putF ++ .replicate (32 * n') 0) v :=
  ⟨_, (Eats.take (by simp [putF_length, mul_comm])).bind ((eats_sure (by simpa using getAll_put (.replicate n 0))).bind0 (Eats.take List.length_replicate).last)⟩

/-- A coordinator with roots and sums of zero on the group of a key. -/
theorem desk_of {key} (H : Holder triangle) (h : IsKey key H.K) (k1 : H.K.named = true) {coin} (hZ : H.Z = ⟨coin, 1, 1, 1⟩) {B b} (hb : B b) :
    ∃ co D, Ahead.IsDesk B co H D ∧ co.group = key.group ∧ D.prime ≠ [] ∧ D.pid = .replicate 64 0 ∧ D.roots.length = 3 := by
  obtain ⟨K, τ, π, hπ, _⟩ := H
  obtain rfl : _ = Form.mk coin 1 1 1 := hZ
  let H : Holder triangle := ⟨K, τ, π, hπ, ⟨coin, 1, 1, 1⟩⟩
  have big := usize_big
  have lr : (Ahead.request K.signers K.active H.Z).length ≤ 23 := by
    have twos (l : List ℕ) : (l.flatMap two).length = 2 * l.length := by simpa [input] using input_length [] l
    have k3 : K.active.length = 3 := by rw [Signer.active, if_pos k1, List.length_take, List.length_ofFn]; rfl
    simp only [Ahead.request, List.length_append, twos, two_length, signers_count, k3]; rfl
  let n := H.Z.ofSeries triangle
  have ln : 0 < n ∧ n ≤ 1032 := by
    show 0 < 3 * ((if coin then 96 else 343) + 1) ∧ 3 * ((if coin then 96 else 343) + 1) ≤ 1032
    split <;> norm_num
  let z : Bytes := .replicate 64 0
  refine ⟨⟨key.group, key.order, .from (unbytes (Ahead.request K.signers K.active H.Z)) (by simp; omega), sizes₁ coin, b, zeros _,
      1#usize, none, ⟨same 1 0#u16, zeros _⟩, same 3 ⟨same 128 0#i128, same 1 (zeros _)⟩, zeros _, zeros _, .ZERO, same 384 .ZERO, same n .ZERO, same 6 .ZERO⟩,
    ⟨z, z, z, z, [0], 1, none, .replicate 3 (.replicate 128 0, [z]), 0, .replicate 384 0, .replicate n 0,
      (same 6 glaze_helped.ahead.binary.Big.ZERO).val.map (Ahead.bigVal τ)⟩,
    ⟨⟨h.group, k1, h.set.2.2.1, by simp; rfl⟩, ⟨sizes_is coin, fun _ => hb⟩, ⟨zeros_bytes _, zeros_bytes _, zeros_bytes _, zeros_bytes _⟩,
      ⟨by rw [same_val _ (by norm_num)]; rfl, rfl, le_rfl, Nat.succ_pos _, fun _ _ => .none⟩,
      ⟨?_, zero_is, holds_same _ (by norm_num), holds_same _ (by omega), rfl⟩,
      .inr rfl, le_rfl, fun _ => nofun, fun _ => ⟨rfl, List.length_replicate, List.length_replicate.trans (Nat.one_mul _).symm, ?_⟩⟩,
    rfl, List.ne_nil_of_length_pos (by rw [List.length_replicate]; exact ln.1), rfl, rfl⟩
  · have : Ahead.IsRoots H.Z ⟨same 128 0#i128, same 1 (zeros _)⟩ (.replicate 128 0, [z]) :=
      ⟨by rw [same_val _ (by norm_num), ints, List.map_replicate]; rfl, by rw [same_val _ (by norm_num), List.map_replicate, zeros_bytes]; rfl,
        List.length_replicate, rfl⟩
    rw [same_val _ (by norm_num)]
    exact .cons this (.cons this (.cons this .nil))
  · rw [List.length_map, same_val _ (by norm_num)]; rfl

/-- In either form, parts of a key with a rig and sizes meet the premises on values and powers, and some coordinator with roots and sums
meets IsDesk, where named, echoed, committed and reveal reply. -/
theorem aheadDesk (hw : Words64) (coin : Bool) (B) (hB : glaze_helped.ahead.fold.Basis.new true ⦃ B ⦄) :
    ∃ (Γ : Family) (H : Holder Γ) (co : _) (D : Ahead.Desk H.τ) (p : _), H.Z.coin = coin ∧ IsParts p H.rig.K 1 ∧ Counts Γ.places ∧ IsSizes co.z Γ H.Z ∧
      Ahead.IsDesk B co H D ∧ D.prime ≠ [] ∧ (∃ m, ((H.named m).run.run D).1.isOk) ∧ (∃ m, ((H.echoed m).run.run D).1.isOk) ∧
      ∃ m x, H.committed m D 0 = .ok x ∧ (H.asks D x [] []).isOk := by
  obtain ⟨key, σ, h₀, -⟩ := exists_key (Γ := triangle) hw triangle_row (fun _ => rfl) (.refl (Fin 5)) (0 : Fin 5) true 0
    (by norm_num) .Triangle nofun sides public₁ (.new _)
  have h := formed_key h₀ rfl 3#u8 (by decide)
  obtain ⟨τ, π, hπ⟩ := exists_field h.parts
  obtain ⟨b, -, hb⟩ := spec_imp_exists hB
  generalize hK : ({ signer (Γ := triangle) (.refl (Fin 5)) (0 : Fin 5) σ true 0 with online := false } : Signer triangle) = K at h
  obtain ⟨k1, k2⟩ : K.named = true ∧ K.turns = 1 := by subst hK; exact ⟨rfl, rfl⟩
  let H : Holder triangle := ⟨K, τ, π, hπ, ⟨coin, 1, 1, 1⟩⟩
  obtain ⟨co, D, hd, -, ne, -, l3⟩ := desk_of H h k1 rfl hb
  let n := H.Z.ofSeries triangle
  let z : Bytes := .replicate 64 0
  have pa := h.parts
  obtain ⟨w, lw⟩ : ∃ w : Bytes, w.length = 1984 := ⟨.replicate 1984 0, List.length_replicate⟩
  refine ⟨triangle, H, co, D, _, rfl, ⟨k2 ▸ pa.row, pa.set, pa.place, pa.seeds, pa.pairs⟩, fun _ => rfl, hd.sizes.1, hd, ne,
    ⟨.replicate 5 (.replicate 32 0), ?_⟩, ?_, .replicate 3 w, ?_⟩
  · unfold Holder.named
    rw [Q.must_bind, if_pos ⟨rfl, fun x m => by rw [List.eq_of_mem_replicate m]; rfl⟩]; rfl
  · obtain ⟨a, ea⟩ := pair_eats τ 385 1
    obtain ⟨s, es⟩ := pair_eats τ n 4
    obtain ⟨c, ec⟩ := pair_eats τ 0 1
    obtain ⟨x, lx, v, ev⟩ : ∃ x : Bytes, x.length = 32 * 3 + H.Z.deposits triangle ∧ ∃ v, Ahead.front x H.deposit = .ok v := by
      have := (Eats.take (n := 32 * 3) (m := .replicate 96 0) List.length_replicate).bind (f := fun _ => do
        let a ← Ahead.pair τ 385 1
        let s ← Pingo.many 1 (Ahead.pair τ n 4)
        let b ← Ahead.pair τ 0 1
        pure (a.1, s.flatMap (·.1), a.2 ++ s.flatMap (·.2) ++ b.2)) (ea.bind ((Eats.many 1 _ (fun _ => s) fun _ => es).bind ec.last))
      obtain ⟨t, e⟩ := this.ends'
      refine ⟨_, ?_, _, by rw [Ahead.front, show H.deposit _ = _ from rfl]; exact congrArg (fun y => (y.getD (.error .Malformed)).map (·.1)) e⟩
      simp only [List.length_append, List.length_replicate, List.length_flatMap, List.range_one, List.map_replicate, putF_length, List.sum_replicate,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
      show _ = 32 * 3 + 32 * (2 + 128 * 3 + 1 * (n + 1 + 3 + 1 * 1))
      omega
    refine ⟨[z, z, z, x, x], ?_⟩
    unfold Holder.echoed
    rw [Q.get_bind, Q.must_bind, if_pos ⟨rfl, l3⟩, Q.must_bind, if_pos ⟨⟨rfl, fun y m => by rw [List.eq_of_mem_replicate (n := 3) m]; rfl⟩, rfl,
        fun y m => by rw [List.eq_of_mem_replicate (n := 2) m]; exact lx⟩, Q.lift_bind,
      show List.mapM (Ahead.front · H.deposit) ([z, z, z, x, x].drop triangle.row.active) = .ok [v, v] by
        show List.mapM _ [x, x] = _
        simp only [List.mapM_cons, List.mapM_nil, ev]; rfl]
    rfl
  · unfold Holder.committed Holder.asks
    rw [if_neg (not_not.2 ⟨Nat.one_pos, ne⟩), if_neg (not_not.2 ⟨rfl, fun x m => (congrArg List.length (List.eq_of_mem_replicate m)).trans (lw.trans (by
        show 1984 = 64 + 1 * 1920; norm_num))⟩),
      show muOf H.K.tr [] [] = some _ from if_pos (by simp)]
    exact ⟨_, rfl, by dsimp only; rw [if_pos rfl]; rfl⟩

end Refine.PingoHelped.Witness
