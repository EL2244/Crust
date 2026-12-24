import Refine.Serac.Proof.TablesTrue.Kit
/-! # The scripts and the tables against the model -/
noncomputable section
namespace Refine.Serac.Proof
open _root_.MoulinCores.Circuits OnBits

theorem drawsTrue_holds : DrawsTrue := by
  intro C B P S Good v u L c c' g fair y
  refine ⟨fun s out hl e => ?_, fun k hk hl => ⟨fun out e => coin_ok L hk hl e g, fun e shown β E out hs hβ hE h => ?_⟩⟩
  · simpa using draw_ok (m := 31) (t := 60) (a := 0) (y := y) L (by omega) rfl tablesDraw_holds.1.2.1 tablesDraw_holds.1.2.2 hl
      (fun i _ => by simp [y]) (by simp) (by simp) e g
  · have read {α : Type} {w : α → Bit} {l : List α} {f : ℕ → Bit} (h : l.map w = (List.range 41).map f) (i a) (e : l[i]? = some a) : w a = f i := by
      have lt : i < 41 := by simpa using (List.getElem?_eq_some_iff.1 e).1.trans_eq (by simpa using congrArg List.length h)
      simpa [e, lt] using congrArg (·[i]?) h
    exact cells_ok L (read hs) (x := pad fun i : Fin 41 => (β.map v)[i.val]!) (fun i w e => by
      rw [pad, dif_pos (hβ ▸ (List.getElem?_eq_some_iff.1 e).1)]; exact (map_at e).symm) (read hE) h g

end Refine.Serac.Proof
