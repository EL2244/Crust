import Graupel.Proof.BindSlot
import Graupel.Proof.NoiseMoveDown
import Graupel.Proof.NoiseMovePlain
import Graupel.Proof.NoiseMoveSbar
import Graupel.Proof.NoiseMoveSwitch
import Graupel.Proof.RangeWitBase
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Commitments
import Shared.Circuit.Base1Graupel
open Common
noncomputable section
namespace Graupel.Proof.Noise.Moves
open Classical Finset Graupel.Proof.Rows

theorem steps_of (hR : Noise.Ring) (hL : Rules) : Steps := by
  obtain ⟨-, autos, -, spread, -⟩ := hR
  obtain ⟨known, seeded, added, scaled, covered, product, imaged, -, folded, down, absorbed, keyed⟩ := hL
  exact fun
    | .seed b => seed_sound seeded b | .sbar i => sbar_sound spread known i
    | .sum t k0 => sum_sound known added scaled t k0 | .image x n => image_sound autos imaged keyed x n
    | .product t n => product_sound known added product keyed t n | .extend x => extend_sound x
    | .down x e l d => down_sound down x e l d | .raise x k => raise_sound scaled x k | .widen x k => widen_sound x k
    | .fold x => fold_sound folded x | .absorb x a => absorb_sound absorbed x a | .cover x => cover_sound covered x
theorem clear_congr {t : Step} {w : Fin 3 → Parts} {s : Pair} {vs vs' : ℕ → RingSk} {v : RingSk}
    (same : ∀ j ∈ t.inputs, vs' j = vs j) (c : t.Clear w s vs v) : t.Clear w s vs' v := by
  cases t with
  | seed | sbar => exact c
  | sum t k0 => exact c.trans (congrArg (·.sum + k0) (List.map_congr_left fun j hj => by
      rw [same j.1 (List.mem_map_of_mem hj)]))
  | product t n => exact c.trans (congrArg List.sum (List.map_congr_left fun j hj => by
      rw [same j.1 (List.mem_append_left _ (List.mem_map_of_mem hj)), same j.2 (List.mem_append_right _ (List.mem_map_of_mem hj))]))
  | _ => simp only [Step.Clear] at c ⊢; rwa [same _ (List.mem_singleton_self _)]
theorem carried_of_steps (steps : Steps) : Carried := fun G h P ws B run => by
  have upto (n : ℕ) : ∃ vs : ℕ → RingSk, ∀ i : Fin P.length, i.val < n → P[i].Clear h.w h.s vs (vs i) ∧ (ws i).Good h (vs i) := by
    induction n with
    | zero => exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨vs, hv⟩ := ih
      by_cases hn : n < P.length
      · obtain ⟨early, r⟩ := run ⟨n, hn⟩
        obtain ⟨v, g, c⟩ := steps _ G h ws vs _ B (fun j hj => (hv ⟨j, (early j hj).trans hn⟩ (early j hj)).2) r
        refine ⟨Function.update vs n v, fun i hi => ?_⟩
        have same (j : ℕ) (hj : j ∈ P[i].inputs) : Function.update vs n v j = vs j :=
          Function.update_of_ne (by have := (run i).1 j hj; omega) ..
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
        · rw [Function.update_of_ne lt.ne]
          exact ⟨clear_congr same (hv i lt).1, (hv i lt).2⟩
        · rw [Function.update_self]
          exact ⟨clear_congr same c, g⟩
      · exact ⟨vs, fun i _ => hv i (by omega)⟩
  obtain ⟨vs, hv⟩ := upto P.length
  exact ⟨vs, fun i => (hv i i.2).1, fun i hi => (hv ⟨i, hi⟩ hi).2⟩
theorem carried_of (hR : Noise.Ring) (hL : Rules) : Carried := carried_of_steps (steps_of hR hL)
end Graupel.Proof.Noise.Moves
