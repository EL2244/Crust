import Sylvanite.Proof.Impl.Pw.Web
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Proof.Math.Passwords.WebLin
/-! Errors, desks and strings, read back. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Sylvanite.Pw.Web HardenPlay Ind

theorem errV_errC {e : Why} (h : ∀ s, e = some (.limited s) → s < 2 ^ 64) : errV (errC e) = e := by
  rcases e with _ | e
  · rfl
  cases e
  case limited s => exact congrArg (some ∘ Err.limited) (u64_val (h s rfl))
  all_goals rfl

theorem desk_start {d : Desk} (h : okDesk d) (g : Final.Bytes → Option Buf) :
    desk d.faults ⟨(d.ledger.map (·.map u64), []), ⟨u64 d.rate.burst, u64 d.rate.every⟩, u64 d.now⟩ ⟨d.get, d.swap, g, false⟩ =
      { d with records := fun a => (g a).map bV, written := [], stored := false } := by
  have : (d.ledger.map (·.map u64)).map (·.map (·.val)) = d.ledger := by
    rw [List.map_map]
    refine (List.map_congr_left ?_).trans (List.map_id _)
    rintro (_ | x) e
    exacts [rfl, congrArg some (u64_val (h.2.2.2 x e))]
  simp only [desk, rateV, u64_val h.1, u64_val h.2.1, u64_val h.2.2.1, this, List.map_nil]

theorem small_buf {b : Final.Bytes} (h : b.length < 2 ^ 20) : Small (buf b).val := (length_buf (lt32 h)).trans_lt h

end Sylvanite.Impl.Pw.WebPlay
