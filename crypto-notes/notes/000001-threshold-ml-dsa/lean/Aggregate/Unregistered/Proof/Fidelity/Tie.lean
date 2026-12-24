import Aggregate.Circuit.Proof.Fidelity.Run
import Aggregate.Circuit.Proof.Fidelity.Tie
import Aggregate.Unregistered.Statement.Fidelity.Tie

namespace Aggregate.Iop.Fidelity.Tie.Any

open Aggregate.Iop.Fields Aggregate.Iop.Placement

theorem lays_pins : LaysStmt := ⟨by decide, fun _ _ _ => rfl⟩

theorem tie_sound : TieStmt := by
  intro byte bytes P s h
  unfold tie at h
  split at h
  · rename_i ly L hl hr
    have mem : (byte, ly) ∈ lays := by
      obtain ⟨l₁, l₂, e, _⟩ := List.lookup_eq_some_iff.1 hl
      rw [e]; simp
    refine ⟨L, hr, ?_, fun p hp hb gm st => ?_⟩
    · rw [lays_pins.2 0 (mats L) []] at mem
      obtain ⟨p, hp, e⟩ := List.mem_map.1 mem
      exact ⟨p, hp, congrArg Prod.fst e⟩
    · have mem' : (byte, layOf (p.sys gm (mats L) st)) ∈ lays := by
        rw [lays_pins.2 gm (mats L) st]; exact List.mem_map.2 ⟨p, hp, by rw [hb]⟩
      have e : ly = layOf (p.sys gm (mats L) st) :=
        congrArg Prod.snd (List.inj_on_of_nodup_map lays_pins.1 mem mem' rfl)
      have := check_sound Q valQ emb (p.sys gm (mats L) st) L P s emb_add emb_mul
        (fun _ => emb_of4 _ _ _ _) rfl rfl (e ▸ h)
      exact ⟨this.1, this.2.1⟩
  · cases h

theorem tied : TiedStmt := by
  intro byte bytes L P s h hr p hp hb gm st W S h1 hW
  obtain ⟨L', hr', _, t⟩ := tie_sound byte bytes P s h
  obtain rfl : L' = L := Option.some.inj (hr'.symm.trans hr)
  exact meets_limbs S _ (placement P s) W s rfl h1 (t p hp hb gm st).1 (t p hp hb gm st).2 hW

end Aggregate.Iop.Fidelity.Tie.Any
