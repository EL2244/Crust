import Model.S2.SpFinal
import Model.S2.SharpJ
import Model.S2.CutB
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.RO E2E.QM E2E.PG
variable {K : Kem1} {R : Reg' K} {α β : Type}

/-- The bound holds for all lists zs and zs₂ of points that are large enough, so the mean of F is the success of a solver with
two random oracles g and g₂ of its own. -/
def BelowT (R : Reg' K) (cap : Caps) (c : Caps2) (κ a γ : Rat) (qH q qR qM qA : Nat) (x kem : Rat)
    (F : (Call K → Big) → (IX K → Big) → Rat) : Prop :=
  Ev fun zs => Ev fun zs₂ => ∀ e₁ e₂ e₃ : Rat, 0 < e₁ → 0 < e₂ → 0 < e₃ →
    x ≤ totalS c γ e₁ e₂ e₃ kem (QT.keyPart cap κ a (spare R zs fun g => spare₂ zs₂ (F g)) q qH qM) q qR qM qA

theorem spare_sub (zs : List (Call K)) (V : (Call K → Big) → Rat) {e : Rat} (he : 0 ≤ e) : spare R zs V - e ≤ spare R zs fun g => V g - e := by
  have a : spare R zs V = (tabs (univ Big) R.y0' zs).E fun g => (V g - e) + e := E_congr _ fun g => by grind
  have b := E_le_const (tabs (univ Big) R.y0' zs) (f := fun _ => e) he fun _ _ => Rat.le_refl
  rw [a, E_add]; unfold spare; grind
theorem sub_le' {a b c e : Rat} (h : a ≤ b) (k : b ≤ c + e) : a - e ≤ c := by grind
attribute [local irreducible] rplay qsucc kemQ idealVal totalS tabs in
theorem belowT_of (hp : Hops K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named gap : Bool) (A : Adv2 R α)
    {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) {δ γ : Rat} (G : K.toKem.Good δ γ) {qH q qR qM qA : Nat}
    (hA : Within2 A qH q qR qM qA) (A' : Adv2 R β) {fin' : Env → β → RWorld K → BP K Bool} (hf' : OnlyH fin')
    (hA' : Within2 A' qH q qR qM qA) (hc : ∀ E h, CutsQ (gameT pr U cap c named A fin E h) (gameT pr U cap c named A' fin' E h))
    {κ a : Rat} {F : (Call K → Big) → (IX K → Big) → Rat}
    (h : ∀ g, Ev fun zs₂ => rplay U cap c.np named pr (A'.on g).den fin' (@boxGSys K ⟨g⟩ cd c.nk c.cm true false) ≤
      QT.keyPart cap κ a (spare₂ zs₂ (F g)) q qH qM + (256 * qM : Nat) / 2 ^ 256) :
    BelowT R cap c κ a γ qH q qR qM qA (qsucc pr cd U cap c named A fin) (kemQ pr cd U cap c named A fin gap δ γ qA) F :=
  (to_idealS hp pr cd U cap c named gap A hf G hA A' hf' hA' hc).mono fun zs _ x =>
    (Ev.supp h (tabs (univ Big) R.y0' zs)).mono fun _ _ y e₁ e₂ e₃ h₁ h₂ h₃ =>
      Rat.le_trans (x e₁ e₂ e₃ h₁ h₂ h₃) (total_monoS c h₁ h₂ h₃
        (Rat.le_trans (spare_sub zs _ (div_nonneg' (nn _) (Rat.pow_nonneg (by decide))))
          (spare_supp R zs cap κ a qH qM fun g hg => sub_le' (hp.link R pr cd U cap c named β A' fin' g) (y g hg))) ..)
theorem few_run {n : Nat} (cd U cap c g g₂ named E) {T : QP2 R (RCmd K) (RAns K) α} (h : T.Budget (fun _ => 0) 1 0 n) (z) :
    (S2.Sp.runE cd U cap c g g₂ named E T z).Budget (fun _ => 0) 1 n := by
  induction T generalizing n z with
  | ret x => trivial
  | coin d k ih => exact fun x hx => ih x (h x hx) z
  | meas I k ih => exact fun o => ih o (h o) z
  | qry' u k ih => exact fun _ => ih h.2 z
  | qry u k ih => exact ⟨h.1, ih h.2 z⟩
  | ask q k ih =>
    rw [S2.Sp.runE]
    exact QP.Budget.mono (n := 0 + n) (QP.Budget.bind (QP.Budget.ofProg (budget_zero _)) fun r => ih r.1 (h.2 r.1) r.2) (by omega)
/-- From the game in which each session is borne to the solvers, for one table g. -/
def Borne1 (K : Kem1) : Prop := ∀ (R : Reg' K) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (qH q qR qM qA : Nat),
  cap.blk ≤ 2 ^ 62 → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 255 → qM ≤ 2 ^ 82 → ∀ (A : Adv2 R _), Within2 A qH q qR qM qA → (∀ E, (A E).Budget (fun _ => 0) 1 0 q) → ∀ g, Ev fun zs₂ =>
    rplay U cap c.np false (Borne U) (A.on g).den (rforged (RSigned U)) (@boxFSys K ⟨g⟩ cd c.nk c.cm) ≤
      QT.keyPart cap (141 / 100) (1 / 2 ^ 258) (spare₂ zs₂ fun g₂ =>
        hardQ (forgerQ (wide U cap) cap Fig.a1025 false (simE cd U cap c g g₂ false A) (forged (Signed (wide U cap))))) q qH qM
attribute [local irreducible] rplay play in
theorem borne1_of (hp : Hops K) (hs : StmtSem K) : Borne1 K := by
  intro R cd U cap c qH q qR qM qA hn hc h1 h2 A hA hF g
  have f := QT.ideal.2 R.toReg (wide U cap) cap q (qH + 600 * qM) (2 ^ 18 * qM) hn (by omega) (by omega)
  refine (play_sem hs cd U (wide U cap) cap c g false A (fun a _ => a) fun _ => forged (Signed (wide U cap))).mono fun zs _ x => ?_
  exact Rat.le_trans ((hp.above ⟨g⟩ cd U cap c.np c.nk c.cm false hc).1 _)
    (Rat.le_trans (le_of_eq' ((hp.sim R cd U cap c g false _ A _).trans x)) (spare₂_bound zs cap _ _ qH qM fun g₂ =>
      f.1 false _ (run_within cd U cap c g g₂ false hA _) fun E => (few_run cd U cap c g g₂ false E (hF E) _).map _))

end E2E.S2.Sp
