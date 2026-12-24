import Model.S2.Final
import Model.S2.SpSem
import Model.S2.SpCode
import Model.S2.SpStore
import Model.S2.SpCountT
import Model.TT.Main
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Q E2E.RO E2E.QM

theorem sem (K : Kem1) : StmtSem K := sem_of (code K) (store K)
theorem borne1 (K : Kem1) : Borne1 K := borne1_of (hops K) (sem K)
attribute [local irreducible] rplay qsucc kemQ BelowT gameT in
/-- Forgery in the game in which each session is borne, with both oracles in superposition. -/
theorem forgeT {K : Kem1} (R : Reg' K) (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ)
    {qH q qR qM qA : Nat} (hn : cap.blk ≤ 2 ^ 62) (hc : c.np ≤ 2 ^ 120) (h1 : qH ≤ 2 ^ 255) (h2 : qM ≤ 2 ^ 82) {A : Adv2 R (Key × Bytes × Bytes)}
    (hA : Within2 A qH q qR qM qA) (hF : ∀ E, (A E).Budget (fun _ => 0) 1 0 q) :
    BelowT R cap c (141 / 100) (1 / 2 ^ 258) γ qH q qR qM qA (qsucc (Borne U) cd U cap c false A (rforged (RSigned U)))
      (kemQ (Borne U) cd U cap c false A (rforged (RSigned U)) gap δ γ qA)
      fun g g₂ => hardQ (forgerQ (wide U cap) cap Fig.a1025 false (simE cd U cap c g g₂ false A) (forged (Signed (wide U cap)))) :=
  have f := SK.onlyH_forged (K := K) (RSigned U)
  have hB : Within2 (fun E => stop2 RCmd.isHear (A E)) qH q qR qM qA := fun E => ⟨stop2_bud _ (hA E).1, stop2_bud _ (hA E).2.1,
    stop2_bud _ (hA E).2.2.1, stop2_bud _ (hA E).2.2.2.1, stop2_bud _ (hA E).2.2.2.2⟩
  belowT_of (hops K) _ cd U cap c false gap A f G hA _ (SK.T.onlyH_orCut f) hB (cuts_game U cap c false A f) fun g =>
    (borne1 K R cd U cap c qH q qR qM qA hn hc h1 h2 A hA hF g).mono fun _ _ x =>
      Rat.le_trans (from_cutG (hops K) cd U cap c hc (fun E => stops2_stop (A E)) f hB g) (Rat.add_le_add_right.2 x)

end E2E.S2.Sp
