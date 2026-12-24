import Refine.Seed.Statement.Cells
import Refine.Seed.Proof.Hash
/-! # Each use of a hash reads a cell of its own -/
namespace Refine.Seed.Cells
open Aeneas Aeneas.Std varve_hash Refine.Seed.Hash
open Common (Bytes)
open Rust (bytes)

def Use.kind : Use → Fin 19
  | .draw .. => 0
  | .sid .. => 1
  | .kem .. => 2
  | .own .. => 3
  | .process .. => 4
  | .run .. => 5
  | .part .. => 6
  | .post .. => 7
  | .stream .. => 8
  | .weigh .. => 9
  | .counted .. => 10
  | .listed .. => 11
  | .key .. => 12
  | .pad .. => 13
  | .seed .. => 14
  | .capsules .. => 15
  | .leaf .. => 16
  | .node .. => 17
  | .root .. => 18
def names : Fin 19 → String := !["draw", "session", "kem", "own", "process", "run", "part", "post", "stream", "weigh",
  "counted", "listed", "key", "pad", "seed", "capsules", "leaf", "node", "table"]
theorem name_eq (u : Use) : u.name = names u.kind := by cases u <;> rfl
theorem names_apart : (∀ a b, label (names a) = label (names b) → a = b) ∧ ∀ a, label (names a) ≠ [] := by
  decide +kernel
theorem input_inj {u v : Use} (k : u.kind = v.kind) (e : u.input = v.input) : u = v := by
  obtain ⟨-, -, s1, s2, s3, s4, s5, s6, s7, s8, -⟩ := separate
  cases u <;> cases v <;> try cases k
  all_goals simp only [Use.input] at e
  · cases s1 (a₁ := (_, _, _, _, _)) (a₂ := (_, _, _, _, _)) e; rfl
  · obtain ⟨rfl, d⟩ := (arr_app ..).1 e; rw [sl_inj d]
  · rw [arr_inj e]
  · rw [arr_inj e]
  · cases s2 (a₁ := (_, _, _, _)) (a₂ := (_, _, _, _)) e; rfl
  · obtain ⟨rfl, d⟩ := (arr_app ..).1 e; rw [sl_inj d]
  · rw [sl_inj e]
  · cases s3 (a₁ := (_, _, _)) (a₂ := (_, _, _)) e; rfl
  · cases s4 (a₁ := (_, _, _, _, _)) (a₂ := (_, _, _, _, _)) e; rfl
  · cases s5 (a₁ := (_, _, _, _)) (a₂ := (_, _, _, _)) e; rfl
  · obtain ⟨rfl, d⟩ := (arr_app ..).1 e; rw [sl_inj d]
  · obtain ⟨rfl, d⟩ := (arr_app ..).1 e; rw [sl_inj d]
  · cases s6 (a₁ := (_, _, _, _, _)) (a₂ := (_, _, _, _, _)) e; rfl
  · cases s6 (a₁ := (_, _, _, _, _)) (a₂ := (_, _, _, _, _)) e; rfl
  · cases s7 (a₁ := (_, _, _)) (a₂ := (_, _, _)) e; rfl
  · rw [sl_inj e]
  · cases s8 (a₁ := (_, _, _)) (a₂ := (_, _, _)) e; rfl
  · obtain ⟨rfl, d⟩ := (arr_app ..).1 e; rw [arr_inj d]
  · obtain ⟨d, rfl⟩ := (app_arr ..).1 e; rw [sl_inj d]
theorem hashes : Hashes := by
  refine ⟨fun u v e =>
    input_inj (names_apart.1 _ _ (by rw [← name_eq, ← name_eq]; exact (Prod.mk.inj e).1)) (Prod.mk.inj e).2,
    fun u => ⟨by rw [name_eq]; exact names_apart.2 _, ?_⟩⟩
  change u.Reads (H u.name u.input)
  cases u <;> dsimp only [Use.Reads, Use.name, Use.input]
  · exact ⟨t_dk .., t_dw .., t_dv _ _ _ _ _⟩
  · exact t_sid _ _
  · exact t_kem _
  · exact t_own _
  · exact t_process _ _ _ _
  · exact t_run _ _
  · exact t_part _
  · exact t_post _ _ _
  · exact t_stream _ _ _ _ _
  · exact t_weigh _ _ _ _
  · exact t_counted _ _
  · exact t_listed _ _
  · exact t_key _ _ _ _ _
  · exact t_pad _ _ _ _ _
  · exact t_seed _ _ _
  · exact t_caps _
  · exact t_leaf _ _ _
  · exact t_node _ _
  · exact t_root _ _

def Coin.cell (sid : Dig) : Coin → Dig × ℕ × ℕ
  | .kem => (sid, 0, 0) | .sign => (sid, 6, 0) | .phase => (sid, 7, 0) | .hedge => (sid, 3, 0)
  | .deal r j => (r, 1, j.val) | .file r j => (r, 5, j.val) | .part r => (r, 4, 0) | .blind r => (r, 2, 0)
theorem coins : Coins := fun st => by
  refine ⟨Coin.cell (dig st.sid), fun a b e => ?_, fun H π => ⟨rfl, ?_, fun h => ?_, rfl, rfl,
    fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · cases a <;> cases b <;> simp_all [Coin.cell, ZMod.val_injective _ |>.eq_iff]
  · simp only [Session.phaseKeys, Coin.cell]
    cases H.phasePair (H.drawKey π.seed π.me (dig st.sid) 6 0) with
    | none => simp
    | some a =>
      cases H.phasePair (H.drawKey (Session.phaseSeed H st π) π.me (dig st.sid) 6 0) <;>
        by_cases h : st.plan.count.val = 0 <;> simp [h]
  · simp [Session.phaseKeys, Coin.cell, h]
theorem claim : Claim := ⟨hashes, coins⟩
end Refine.Seed.Cells
