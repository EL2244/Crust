import Rime.Reasons.Witness.Honest.RunStatement
import Rime.Reasons.Witness.Honest.Stops
import Rime.Witness.Record
open Rime.Model Rime.Recorded
namespace Rime.Reasons.Witness
open Common
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff)
/-- An honest run names no party, for primitives that may fail. -/
theorem stopsInRun : StopsInRun := by
  intro ρ hρ W hC c g x p S ctx msg salt t w lab inj len o ho keys a e
  obtain ⟨y, c₀, c₁⟩ := path_bind_iff.1 (path_filled (path_iff.2 ho))
  obtain ⟨r, c₂, c₃⟩ := path_bind_iff.1 c₁
  have q : (y.1, r.1) = o.1 := c₃
  rw [← q] at keys e
  have h := HonestRun.stops_at ρ hρ W hC (filled g o.2) ⟨c, works_filled a⟩ x p S ctx msg salt t w lab inj len
    ⟨y.1, y.2, r.2, path_iff.1 c₀, keys, by rw [← show r.1 = _ from e]; exact path_iff.1 c₂⟩
  exact ⟨h.1, h.2.1⟩
end Rime.Reasons.Witness
