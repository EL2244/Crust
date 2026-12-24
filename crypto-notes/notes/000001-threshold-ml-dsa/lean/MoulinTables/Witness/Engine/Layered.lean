import MoulinTables.Statement.Engine.Layered
import MoulinTables.Witness.Engine.Bytes
import MoulinTables.Witness.Engine.Specified

/-! # Layer keys, pads and seeds that meet the premises, in three rounds

A pad is read from a stream as one number, modulo the number of values. This reading is not the sampler of the specification. -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Finset Function Classical SeedEngine Opened Opened.Witness Layer.Witness _root_.MoulinTables.Run.Frame

theorem card_bytes (n : ℕ) : Nat.card (Fin n → Fin 256) = 2 ^ (8 * n) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
/-- A stream that is 300 bits longer than its values. -/
theorem long_near (T : Type) [Fintype T] [Nonempty T] :
    statDist ((unif (Fin (2 ^ (Nat.clog 2 (Fintype.card T) + 300)))).map (modulo T _)) (unif T) ≤ 1 / 2 ^ 300 :=
  modulo_near (by rw [Fintype.card_fin, pow_add]; exact Nat.mul_le_mul_right _ (Nat.le_pow_clog one_lt_two _))
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
instance (l : Wire.Label p) : Fintype (l.Msg F.R) := match l with | .commit _ | .list _ | .step _ => inferInstance
/-- **The premises on layers can be met** on each build that meets `AsSpecified`, under each pair of chains that fit: keys of 32 bytes, 48 fresh bytes, seeds of 64, noise
from 516,096 bytes, and `δ = 2^-300`. -/
theorem layers_exist (V : Build (F.setting C C')) (h : AsSpecified V) {d : Chains} (fit : ChainsFit d) : ∃ L : Layers V,
    Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512 ∧ Nat.card L.Streams = 2 ^ (8 * 516096) ∧
      L.Near (drawn 17 d) (1 / 2 ^ 300) := by
  obtain ⟨x, hx⟩ := h.layer
  obtain ⟨f, e⟩ := drawn_bytes 17 fit
  refine ⟨{
    label := x, Raw := fun l => Fin (2 ^ (Nat.clog 2 (Fintype.card (l.Msg F.R)) + 300)), pad := fun l => modulo (l.Msg F.R) _
    Fresh := Fin 48 → Fin 256, Seed := Fin 64 → Fin 256, Streams := Fin 516096 → Fin 256, noise := f },
    hx, card_bytes 48, card_bytes 64, card_bytes _, fun l => ?_, fun a => ?_⟩
  · cases l <;> exact long_near _
  · exact (statDist_eq_zero.2 (e a)).trans_le (by positivity)

end MoulinTables.Run.Witness
