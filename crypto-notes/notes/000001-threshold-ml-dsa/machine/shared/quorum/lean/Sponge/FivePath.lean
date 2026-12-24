import Sponge.Path
import Sponge.FivePathA
import Sponge.FiveBytes
/-! The sponge walks along its path, and what the simulator reads. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog Classical
open E2E (Y bytesOf unifT)
open Orc (under)

theorem sponge_walk (π : St → St) (d M j) (i : Fin 64) :
    sponge π (d, M, j) i = walk π zero (path (d, M, (64 * j + i) / rate d M)) (.ofNat 200 ((64 * j + i) % rate d M)) := by
  show _ = walk π zero (blocks _ _ _ ++ _) _
  rw [walk_append, walk_blocks, walk_zeros, sponge_eq]; rfl

theorem rate_le (d : Dom) (M : Bytes) : 64 ≤ rate d M ∧ rate d M ≤ 168 ∧ rate d M % 8 = 0 := by have := rate_cases d M; omega
/-- What the simulator reads. -/
theorem block_gives (O : XQ → Y) (d M i) :
    Gives O (block (d, M, i)) ((List.range (rate d M)).map fun k => (byteAt O (d, M, rate d M * i + k)).val) := by
  have g := (gives_asks O (fun j => (d, M, j)) (List.range' (rate d M * i / 64) 4)).map fun ys =>
    ((ys.flatMap bytesOf).drop (rate d M * i % 64)).take (rate d M)
  have r := rate_le d M
  suffices e : ((((List.range' (rate d M * i / 64) 4).map fun j => O (d, M, j)).flatMap bytesOf).drop (rate d M * i % 64)).take (rate d M) =
      (List.range (rate d M)).map fun k => (byteAt O (d, M, rate d M * i + k)).val by rw [← e]; exact g
  refine List.ext_getElem? fun k => ?_
  rw [List.getElem?_take, List.getElem?_map]
  split
  · rename_i hk
    rw [List.getElem?_drop, chunks_at (fun j => O (d, M, j)) _ _ _ (by omega), List.getElem?_range hk]
    generalize rate d M * i = a
    show _ = some (O (d, M, (a + k) / 64) (.ofNat 64 ((a + k) % 64))).val
    rw [show a / 64 + (a % 64 + k) / 64 = (a + k) / 64 by omega, show (a % 64 + k) % 64 = (a + k) % 64 by omega]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem block_budget (q : XQ) : (block q).Budget (fun _ => 1) 4 := by
  obtain ⟨d, M, i⟩ := q
  exact Orc.budget_map (Orc.budget_mapM (k := 1) (f := fun j => (Prog.ask (d, M, j) .ret : Orc Y))
    (fun _ => ⟨Nat.le_refl _, fun _ => trivial⟩) (List.range' (rate d M * i / 64) 4)) _
theorem step_budget (next : Rule) (s : Sim) (p : PQ) : (s.step5 next p).Budget (fun _ => 1) 4 := by
  obtain ⟨_ | _, x⟩ := p <;> simp only [Sim.step5] <;> split
  · trivial
  · exact fun _ _ => trivial
  · trivial
  · intro u _
    split
    · trivial
    · refine Orc.budget_map ?_ _
      cases parse _ with
      | none => trivial
      | some q => exact block_budget q
end Threshold.Sponge.Five
