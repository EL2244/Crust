import Model.SG.HopT
import Model.S2.SpareS
/-! The same with both oracles in superposition. -/
namespace E2E.S2.Sp.ByRun
open E2E.SG
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.RO E2E.QM E2E.PG
variable {K : Kem1} {R : Reg' K} {α β : Type}

attribute [local irreducible] rplay qsucc kemQ idealVal totalS tabs in
theorem belowT_of (hp : Hops K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) {cap' : Caps} (c : Caps2) (named gap : Bool) (A : Adv2 R α)
    {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) {δ γ : Rat} (G : K.toKem.Good δ γ) {qH q qR qM qA : Nat}
    (hA : Within2 A qH q qR qM qA) (A' : Adv2 R β) {fin' : Env → β → RWorld K → BP K Bool} (hf' : OnlyH fin')
    (hA' : Within2 A' qH q qR qM qA) (hc : ∀ E h, CutsQ (gameT pr U cap c named A fin E h) (gameT pr U cap c named A' fin' E h))
    {κ a : Rat} {F : (Call K → Big) → (IX K → Big) → Rat}
    (h : ∀ g, Ev fun zs₂ => rplay U cap c.np named pr (A'.on g).den fin' (@boxGSys K ⟨g⟩ cd c.nk c.cm true false) ≤
      QT.keyPart cap' κ a (spare₂ zs₂ (F g)) q qH qM + (256 * qM : Nat) / 2 ^ 256) :
    BelowT R cap' c κ a γ qH q qR qM qA (qsucc pr cd U cap c named A fin) (kemQ pr cd U cap c named A fin gap δ γ qA) F :=
  (to_idealS hp pr cd U cap c named gap A hf G hA A' hf' hA' hc).mono fun zs _ x =>
    (Ev.supp h (tabs (univ Big) R.y0' zs)).mono fun _ _ y e₁ e₂ e₃ h₁ h₂ h₃ =>
      Rat.le_trans (x e₁ e₂ e₃ h₁ h₂ h₃) (total_monoS c h₁ h₂ h₃
        (Rat.le_trans (spare_sub zs _ (div_nonneg' (nn _) (Rat.pow_nonneg (by decide))))
          (spare_supp R zs cap' κ a qH qM fun g hg => sub_le' (hp.link R pr cd U cap c named β A' fin' g) (y g hg))) ..)
attribute [local irreducible] rplay qsucc kemQ BelowT gameT in
/-- Forgery in the game in which each session is borne, with both oracles in superposition. -/
theorem forgeT {K : Kem1} (R : Reg' K) (gap : Bool) (cd : Codec) (U : Setup) (cap cap' : Caps) (m : Nat)
    (hm : 0 < m ∧ Stays U m) (e : cap' = { cap with kg := cap.kg / m }) (c : Caps2) {δ γ : Rat} (G : K.toKem.Good δ γ)
    {qH q qR qM qA : Nat} (hn : cap'.blk ≤ 2 ^ 62) (hc : c.np ≤ 2 ^ 120) (h1 : qH ≤ 2 ^ 255) (h2 : qM ≤ 2 ^ 82) {A : Adv2 R (Key × Bytes × Bytes)}
    (hA : Within2 A qH q qR qM qA) (hF : ∀ E, (A E).Budget (fun _ => 0) 1 0 q) :
    BelowT R cap' c (141 / 100) (1 / 2 ^ 258) γ qH q qR qM qA (qsucc (Borne U) cd U cap c false A (rforged (Spent U cap.kg)))
      (kemQ (Borne U) cd U cap c false A (rforged (Spent U cap.kg)) gap δ γ qA)
      fun g g₂ => hardQ (forgerQ (wide U cap') cap' Fig.a1025 false (simE cd U cap' c g g₂ false A) (forged (Signed (wide U cap')))) :=
  have f := SK.onlyH_forged (K := K) (Spent U cap.kg)
  have hB : Within2 (fun E => stop2 RCmd.isHear (A E)) qH q qR qM qA := fun E => ⟨stop2_bud _ (hA E).1, stop2_bud _ (hA E).2.1,
    stop2_bud _ (hA E).2.2.1, stop2_bud _ (hA E).2.2.2.1, stop2_bud _ (hA E).2.2.2.2⟩
  belowT_of (hops K) _ cd U cap c false gap A f G hA _ (SK.T.onlyH_orCut f) hB (cuts_game U cap c false A f) fun g =>
    (borne1 K R cd U cap' c qH q qR qM qA hn hc h1 h2 A hA hF g).mono fun _ _ x =>
      Rat.le_trans (from_cutG (hops K) cd U cap c hc (fun E => stops2_stop (A E)) f hB g) (Rat.add_le_add_right.2
        (Rat.le_trans (@SG.T.fewer K ⟨g⟩ cd U cap cap' _ _ _ m false _ hc hm e) x))

end E2E.S2.Sp.ByRun
