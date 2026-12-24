import Refine.PingoHelped.Proof.Desk.Relay
import Refine.Pingo.Witness.World
/-! # A coordinator that meets the premises, and steps that reply -/
noncomputable section
namespace Refine.PingoHelped.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Pingo.Witness (family group₀ same same_val zeros exists_seeds)
open glaze_helped.coordinator (Coordinator)

/-- All five holders sign on the first row, three approve, and a pool has one block with one attempt. -/
def public₅ : Signer family :=
  { S := .refl _, j := (0 : Fin 5), kid := .replicate 64 0, tr := .replicate 64 0, seed := fun _ => [], pair := fun _ => [], part := fun _ => none,
    blocks := 1, size := 1, named := false, online := true, free := false, approvers := 3, link := fun _ => [] }
def desk₀ : Desk := ⟨.replicate 64 0, .replicate 64 0, .replicate 64 0, .replicate 64 0, [0], none⟩
def group₅ (d : params.Derived) : glaze_helped.key.Group :=
  let g := group₀ d
  { plan := ⟨⟨d.row, .Ramp, false, .repeat _ 0#u64, .repeat _ ⟨0#usize, .repeat _ 0#u64, .repeat _ 0#i64⟩, 10#u32, false⟩,
      3#usize, false, .new _, 0#usize, 0#u8⟩
    d, kid := zeros _, «public» := { g.public with tr := zeros _ }, fraction := g.fraction, steering := g.steering, sid := zeros _, salt := zeros _, did := zeros _,
    engine := d, samplers := ⟨g.samplers.variances, 0#u64, g.samplers.shape, g.samplers.rounder⟩, laws := ⟨none, .new _⟩ }

/-- Some coordinator meets IsDesk with its coins, and named, coins and committed reply on some lists. -/
theorem desk (hw : Words64) : ∃ (co : Coordinator) (K : Signer family) (D : Desk), IsDesk co K D ∧ D.coins.length = K.blocks * K.size ∧
    (∃ m, ((K.listed m).run.run D).1.isOk) ∧ (∃ m, ((K.relays m).run.run D).1.isOk) ∧ ∃ m, (K.committed m D 0).isOk := by
  obtain ⟨d, set, -, -, hd, hs, -⟩ := exists_seeds hw
  have big := usize_big
  have z : bytes (zeros 64#usize).val = .replicate 64 0 := by simp [zeros, bytes]; rfl
  let request : alloc.vec.Vec U8 := .from (unbytes (public₅.request 1 1)) (by
    have : (public₅.request 1 1).length ≤ 14 := by
      have := List.length_filter_le (fun i => decide (∃ p, public₅.party p = i)) (List.range family.row.N)
      have l := input_length [] public₅.signers
      simp only [input, List.nil_append, List.length_nil] at l
      simp only [Signer.request, Refine.Pingo.request, List.length_append, two_length, l]
      have : public₅.signers.length ≤ 5 := this
      show _ + ([] : Bytes).length ≤ _
      simp; omega
    simp; omega)
  refine ⟨⟨⟨group₅ d⟩, set, request, ⟨1#usize, 1#usize⟩, zeros _, none, ⟨same 1 0#u16, zeros _⟩, zeros _, zeros _⟩, public₅, desk₀,
    ⟨⟨⟨⟨⟨hd.1, by decide +kernel⟩, rfl, fun _ => rfl⟩,
      ⟨by simp [public₅, group₅], by simp [public₅, group₅], ⟨nofun, fun h => absurd h.1 (lt_irrefl 5)⟩, rfl⟩, rfl, z, z⟩,
      hs, by simp [request, public₅]⟩, by simp [public₅], ⟨z, z, z⟩, ⟨z, by rw [same_val _ (by norm_num)]; rfl, by simp [desk₀]⟩, .none⟩, rfl,
    ⟨.replicate 5 (.replicate 32 0), ?_⟩, ⟨.replicate 5 (.replicate ((Rig.width family 1 1 + 7) / 8) 0), ?_⟩, .replicate 3 (.replicate 1984 0), ?_⟩
  · unfold Signer.listed
    rw [Q.must_bind, if_pos ⟨rfl, fun x m => by rw [List.eq_of_mem_replicate m]; rfl⟩]; rfl
  · have y := ((relayed_run (Γ := family) 1 (.replicate 5 (.replicate ((Rig.width family 1 1 + 7) / 8) 0)) ⟨1, desk₀.pid, []⟩ rfl
      (w := Rig.width family 1 1) (if_neg (by dsimp only; omega)).symm rfl).2 ⟨rfl, by dsimp only; omega⟩).2 (fun x m => by
        rw [List.eq_of_mem_replicate m]
        refine ⟨by simp, Nat.lt_pow_two_of_testBit _ fun i _ => ?_⟩
        rw [Eng.testBit_number, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp)
    rw [relays_run]
    exact (show public₅.blocks * public₅.size = 1 from rfl) ▸ (show desk₀.relay.getD ⟨1, desk₀.pid, []⟩ = ⟨1, desk₀.pid, []⟩ from rfl) ▸
      y.2 (by dsimp only; omega) ▸ rfl
  · unfold Signer.committed
    rw [if_neg (not_not.2 ⟨Nat.one_pos, rfl⟩), if_neg (not_not.2 ⟨rfl, fun x m => by rw [List.eq_of_mem_replicate m, List.length_replicate]; rfl⟩)]; rfl

end Refine.PingoHelped.Witness
