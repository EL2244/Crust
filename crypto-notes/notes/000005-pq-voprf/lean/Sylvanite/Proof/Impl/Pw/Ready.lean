import Sylvanite.Proof.Impl.Pw.Limit
import Sylvanite.Gen.Pw.Ready
/-! ready.rs of code/pw. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Limit
variable {T : Type} {J : limit.Ledger T} (S : LedgerSpec J)

/-- It answers as `reserve` would, and takes nothing. -/
theorem ready_spec (l) (i : Usize) : ready.ready J l i ⦃ r l' =>
    resV id r = some ((reserve (rateV l.rate) l.now.val (S.view l.ledger) i.val).map fun _ => ()) ∧
      S.Now l l' (S.view l.ledger) ⦄ := by
  unfold ready.ready reserve
  obtain ⟨⟨_, t⟩, e1, x, rfl, g1, g2⟩ := WP.spec_imp_exists (S.read l.ledger i)
  obtain ⟨c, e2, g3⟩ := WP.spec_imp_exists
    (charge_spec (Array.make 2#usize [l.rate, l.rate]) (Array.make 2#usize [x, x]) 1#u64 l.now)
  obtain ⟨⟨_, t'⟩, e3, rfl, g4⟩ := WP.spec_imp_exists (S.write t i x)
  have g3 : resV (fun a : Array U64 2#usize => (a.val[0]!.val, a.val[1]!.val)) c =
      some (charge (rateV l.rate, rateV l.rate) (S.view l.ledger i.val, S.view l.ledger i.val) 1 l.now.val) := by
    rw [← g1]; exact g3
  simp only [e1, bind_tc_ok, uncurry_apply_pair, branch_ok, e2, e3]
  rcases c with new | er
  · simp only [resV_ok, Option.some.injEq] at g3
    rw [← g3]
    simp only [branch_ok, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨rfl, rfl, rfl, by simp [g4, g2, g1]⟩
  · obtain ⟨e, g6, g7⟩ := resV_err_eq g3
    simp only [branch_err, residual_err, bind_tc_ok, WP.spec_ok, WP.uncurry'_pair, g7]
    exact ⟨by simp [resV, g6], rfl, rfl, by simp [g4, g2, g1]⟩

end Sylvanite.Impl.Pw
