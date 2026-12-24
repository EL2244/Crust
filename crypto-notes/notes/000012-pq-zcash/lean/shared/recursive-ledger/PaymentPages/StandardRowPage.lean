import PaymentPages.PageTests
import WalletProgram.StandardAnchorDepth
/-! The standard row meets QuadSetup, Tie and PgOk: stdEight dials, the recursive design's relation (ideal relation relC), r = tmax = 16, d = 4, alg 1, cc off, on any KEM; any history dials, lane hash and header rules. -/
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe
variable (Ka : PS W4) (pin : W4)
def rowB : Branch W4 := { par := .stdEight, au := .recSig, r := 16, tmax := 16, cc := false, shares := false, memo := [(vsDf Ka, true)], pin, nst := 32, cap := 4095 }
variable (nt : UInt64) (pk : W4) (Kp : List U → W4) (d m R : Nat) (N : Prim) (a : Nat) (f : List (Lane.Out Nat)) (S0 : Setup)
/-- S0 gives what page does not read: limits, signer, headers, fees -/
@[reducible] def setB : Setup := { S0 with
  net := N, o := opsQuadK nt pk pk Kp, T := ⟨[rowB Ka pin], ps1 Ka, 8⟩, b0 := rowB Ka pin, rowFrom := [], Hs := hQuad .stdEight false true d m R
  ev := fun n => (hQuad .stdEight false true d m R, (S0.ev n).2), c := cfNet N a f, RX := relC (opsQuadK nt pk pk Kp) }
theorem okB : Table.ok ⟨[rowB Ka pin], ps1 Ka, 8⟩ = true := by
  simp [Table.ok, Branch.ok, tabOk, Table.dev, Branch.row, Table.tab, DefaultFormat.all, rowB, vsDf, Vs.s, psB]; decide
theorem quadSetupB : QuadSetup (setB Ka pin nt pk Kp d m R N a f S0) (fun _ => false) nt pk pk Kp fun _ => ⟨.stdEight, d, m, R, 16, none⟩ :=
  ⟨rfl, rfl, ⟨⟨stdEight_ok, (by decide : 32 - 12 ≤ 24)⟩, fun _ => ⟨stdEight_ok, (by decide : 16 < 2 ^ 64)⟩⟩, fun _ => ⟨rfl, rfl, (by decide : 16 < 2 ^ 32), rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩
theorem tieB : Tie _ (quadSetupB Ka pin nt pk Kp d m R N a f S0).fam fun _ => false := QuadSetup.tie _
theorem pgB (Kb : PD W4) : PgOk (setB Ka pin nt pk Kp d m R N a f S0) :=
  pgOk_of (Ka := Ka) (Kb := Kb) (H := N.H) (kinds := fun _ => 1) (okB Ka pin) (.head _) rfl .nil nofun rfl (fun _ u => by cases mem_singleton.1 (show _ ∈ [vsDf Ka] from u); exact .head _)
    ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ rfl
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.tieB
#print axioms LedgerRules.HushGames.OnceLinks.pgB
