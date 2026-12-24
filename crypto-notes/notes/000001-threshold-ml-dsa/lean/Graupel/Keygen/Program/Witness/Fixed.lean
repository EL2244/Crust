import Graupel.Keygen.Program.Witness.FixedSpec
import Graupel.Keygen.Program.Witness.Relays
import Graupel.Keygen.Program.Witness.Undealt
/-! # A relayed session passes with true rows on the fixed matrices -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open Classical Finset Common MoulinUnaided.EngineWire MoulinUnaided.EngineWire.Played MoulinUnaided.Engine.Witness.Small
open Moulin.Engine (nth)
variable {G : Setup} {L : Limits}

/-- If the fixed matrices are zero, a task that cites seed number 0 runs on them. -/
theorem desk_zero {P no k} (h : no % (L.tries + 1) = 0) : (Fixed.desk (G := G) L 0).matrices L 0 ⟨.batch P L.first no k⟩ = some 0 := by
  simp only [Desk.matrices, Fixed.desk, h, if_true, Option.map_some]
  exact congrArg some (funext fun j => by unfold nth; split_ifs <;> simp)
attribute [local irreducible] layout session in
theorem relayedFixed : RelayedFixed := fun T N C R n Γ Φ h hn => ⟨by
  let K := rest noted T N C R
  have ht : (⟨.batch univ 0 0 4⟩ : Moulin.Engine.Task (setup T N C R)).Ok := ⟨nofun, on_zero.ge, by simpa using h.2.1, by decide⟩
  obtain ⟨a, _, e, ⟨_, r⟩, w, d, ⟨rfl, exact⟩, out, task, shares, rfl, p⟩ := passes (n := 14)
    (W := ⟨Φ, rules T N C R n, ⟨0, 0⟩, lone _, fun y => Φ.F default y.2, fun _ => True⟩)
    (F := K.face) (w₀ := ⟨.init, Fixed.desk ⟨0, 0⟩ 0, ⟨[], [], 0⟩, .init _, fun _ _ => none⟩)
    ⟨⟨rfl, nofun, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, nofun, nofun, rfl, ⟨nofun, nofun, fun _ => rfl, nofun⟩, fun _ _ => .inl fun _ => rfl, nofun⟩
    (setup_ok h) ht rfl ((Nat.zero_add _).trans_le (crowd_length.trans_le ((card_le_univ _).trans ((Fintype.card_fin _).trans_le hn))))
    (desk_zero (L := ⟨0, 0⟩) rfl) (fits ..) (plain (empty_subset _)) (fun _ _ _ _ _ => trivial)
    (ends_exact (setup_ok h) ht (fits ..) (plain (empty_subset _)) (gives_outputs _)) (fun _ => ()) ()
  obtain ⟨k, enter, last⟩ := won h rfl rfl exact out task shares
  exact wins (K.after layout) (Fixed.start _) rfl enter last (by
    rw [relay, serve_map]
    exact p.map _), asks Φ n _⟩
end Graupel.Keygen.Program.Witness
