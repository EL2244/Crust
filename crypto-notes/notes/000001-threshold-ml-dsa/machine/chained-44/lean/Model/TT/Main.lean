import Model.S2.SpFinal
import Model.S2.SharpJ
namespace E2E.S2.Sp
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.RO E2E.RO.Open E2E.QM E2E.PG
variable {K : Kem1} {R : Reg' K} {α β : Type}

/-- As BelowS. It holds for all lists zs and zs₂ of points that are large enough, so the mean of F is the success of a solver with
two random oracles g and g₂ of its own. -/
def BelowT (R : Reg' K) (cap : Caps) (c : Caps2) (κ a γ : Rat) (qH q qR qM qA : Nat) (x kem : Rat)
    (F : (Call K → Big) → (IX K → Big) → Rat) : Prop :=
  Ev fun zs => Ev fun zs₂ => ∀ e₁ e₂ e₃ : Rat, 0 < e₁ → 0 < e₂ → 0 < e₃ →
    x ≤ totalS c γ e₁ e₂ e₃ kem (QT.keyPart cap κ a (spare R zs fun g => spare₂ zs₂ (F g)) qH qM) q qR qM qA
def ThreeT (K : Kem1) (pr : Setup → RWorld K → Prop) (ok : {R : Reg' K} → {α : Type} → Adv2 R α → Prop)
    (v : {R : HReg} → QForger R → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  ∀ (R : Reg' K) (gap : Bool) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (δ γ : Rat), K.toKem.Good δ γ →
  ∀ qH q qR qM qA : Nat, cap.blk ≤ N → c.np ≤ 2 ^ 120 → qH ≤ 2 ^ 169 → qM ≤ 2 ^ 82 →
    (∀ named (A : Adv2 R _) exc, exc = RSigned U ∨ exc = RLevel1 U ∨ (exc = RLevel4 U ∧ named = true) → ok A → Within2 A qH q qR qM qA →
      BelowT R cap c κ a γ qH q qR qM qA (qsucc (pr U) cd U cap c named A (rforged exc))
        (kemQ (pr U) cd U cap c named A (rforged exc) gap δ γ qA)
        fun g g₂ => v (forgerQ (wide U cap) cap H false (simE cd U cap c g g₂ named A) (forged (Signed (wide U cap))))) ∧
    (∀ A : Adv2 R _, ok A → Within2 A qH q qR qM qA →
      BelowT R cap c κ a γ qH q qR qM qA (qsucc (pr U) cd U cap c false A rguessed) (kemQ (pr U) cd U cap c false A rguessed gap δ γ qA)
        fun g g₂ => v (forgerQ (wide U cap) cap H false (simSE cd U cap c g g₂ A) guessed)) ∧
    ∀ named (A : Adv2 R _), ok A → Within2 A qH q qR qM qA →
      BelowT R cap c κ a γ qH q qR qM qA (qsucc (pr U) cd U cap c named A rkeyed) (kemQ (pr U) cd U cap c named A rkeyed gap δ γ qA)
        fun g g₂ => v (forgerQ (wide U cap) cap H false (keyToForgeQ (simE cd U cap c g g₂ named A)) (forged (Signed (wide U cap))))
def ClaimsT (K : Kem1) (v : {R : HReg} → QForger R → Rat) (H : AnaL) (N : Nat) (κ a : Rat) : Prop :=
  (∀ m : Prem, ThreeT K m.holds (fun _ => True) v H N κ a) ∧ ThreeT K (fun _ _ => True) NoHit2 v H N κ a
def AtT (K : Kem1) (H : AnaL) (N : Nat) (κ a : Rat) : Prop := ClaimsT K succKLq H N κ a ∧ ClaimsT K hardQ H N κ a
def FinalT (K : Kem1) : Prop := AtT K Fig.a1025 (2 ^ 62) (137 / 100) (1 / 2 ^ 130)

attribute [local irreducible] rplay qsucc kemQ idealVal totalS tabs in
theorem belowT_of (hp : Hops K) (pr : RWorld K → Prop) (cd : Codec) (U : Setup) (cap : Caps) (c : Caps2) (named gap : Bool) (A : Adv2 R α)
    {fin : Env → α → RWorld K → BP K Bool} (hf : OnlyH fin) {δ γ : Rat} (G : K.toKem.Good δ γ) {qH q qR qM qA : Nat}
    (hA : Within2 A qH q qR qM qA) {κ a : Rat} {F : (Call K → Big) → (IX K → Big) → Rat}
    (h : ∀ g, Ev fun zs₂ => rplay U cap c.np named pr (A.on g).den fin (@boxGSys K ⟨g⟩ cd c.nk c.cm true false) ≤
      QT.keyPart cap κ a (spare₂ zs₂ (F g)) qH qM) :
    BelowT R cap c κ a γ qH q qR qM qA (qsucc pr cd U cap c named A fin) (kemQ pr cd U cap c named A fin gap δ γ qA) F :=
  (to_idealS hp pr cd U cap c named gap A hf G hA).mono fun zs _ x =>
    (Ev.supp h (tabs (univ Big) R.y0' zs)).mono fun _ _ y e₁ e₂ e₃ h₁ h₂ h₃ =>
      Rat.le_trans (x e₁ e₂ e₃ h₁ h₂ h₃) (total_monoS c h₁ h₂ h₃
        (spare_supp R zs cap κ a qH qM fun g hg => Rat.le_trans (hp.link R pr cd U cap c named α A fin g) (y g hg)) ..)

attribute [local irreducible] rplay play qsucc kemQ BelowT in
theorem threeT_of (hp : Hops K) (hs : StmtSem K) {pr : Setup → RWorld K → Prop} {ok : {R : Reg' K} → {α : Type} → Adv2 R α → Prop}
    (hg : ∀ (R : Reg' K) cd U cap (c : Caps2) named {α : Type} (A : Adv2 R α) g fin, ok A →
      rplay U cap c.np named (pr U) (A.on g).den fin (@boxGSys K ⟨g⟩ cd c.nk c.cm true false) ≤
        rplay U cap c.np named (Borne U) (A.on g).den fin (@boxGSys K ⟨g⟩ cd c.nk c.cm true false))
    {v : {R : HReg} → QForger R → Rat} {H : AnaL} {N : Nat} {κ a : Rat} (F : QM.Five v H N κ a) : ThreeT K pr ok v H N κ a := by
  intro R gap cd U cap c δ γ G qH q qR qM qA hn hp' h1 h2
  have f := F R.toReg (wide U cap) cap (qH + 600 * qM) (2 ^ 18 * qM) hn (by omega) (by omega)
  have S := hp.sim R cd U cap c
  have Rf := fun g named => (hp.above ⟨g⟩).2.2.2.1 cd U cap c.np c.nk c.cm named hp'
  refine ⟨fun named A exc he o hA => belowT_of hp _ cd U cap c named gap A (SK.onlyH_forged exc) G hA fun g =>
      (play_sem hs cd U (wide U cap) cap c g named A (fun a _ => a) fun _ => forged (Signed (wide U cap))).mono fun zs _ x => ?_,
    fun A o hA => belowT_of hp _ cd U cap c false gap A SK.onlyH_guessed G hA fun g =>
      (play_sem hs cd U (wide U cap) cap c g false A (fun a σ => TR.place cap σ a) fun _ => guessed).mono fun zs _ x => ?_,
    fun named A o hA => belowT_of hp _ cd U cap c named gap A SK.onlyH_keyed G hA fun g =>
      (play_sem hs cd U (wide U cap) cap c g named A (fun a _ => a) fun E o s =>
        .ret (decide ((∃ n, Born s n o.1) ∧ Short o.2 ∧ tOf (E.xa o.1.ρ) o.2 = o.1.t ∧ o.1.Hinted))).mono fun zs _ x => ?_⟩
  · refine Rat.le_trans (hg R cd U cap c named A g _ o) (Rat.le_trans ?_ (Rat.le_trans ((Rf g named).1 _)
      (Rat.le_trans (le_of_eq' (((S g).1 named _ A _).trans x)) (spare₂_bound zs cap κ a qH qM fun g₂ =>
        (f.1 false _ (run_within cd U cap c g g₂ named hA _)).1))))
    have L := (hp.above ⟨g⟩).2.1 cd U cap c.np c.nk c.cm (Borne U) (A.on g).den
    rcases he with e | e | ⟨e, e'⟩ <;> subst e
    · exact Rat.le_refl
    · exact L.1 named
    · subst e'; exact L.2
  · exact Rat.le_trans (hg R cd U cap c false A g _ o) (Rat.le_trans ((hp.above ⟨g⟩).2.2.2.2 cd U cap c.np c.nk c.cm _ hp').1
      (Rat.le_trans (le_of_eq' (((S g).2.1 A _).trans x)) (spare₂_bound zs cap κ a qH qM fun g₂ =>
        f.2.1 _ (run_within cd U cap c g g₂ false hA _))))
  · exact Rat.le_trans (hg R cd U cap c named A g _ o) (Rat.le_trans ((Rf g named).2.1 _)
      (Rat.le_trans (le_of_eq' (((S g).1 named _ A _).trans x)) (spare₂_bound zs cap κ a qH qM fun g₂ =>
        f.2.2 _ (run_within cd U cap c g g₂ named hA _))))
theorem claimsT_of (hp : Hops K) (hs : StmtSem K) {v : {R : HReg} → QForger R → Rat} {H : AnaL} {N : Nat} {κ a : Rat} (F : QM.Five v H N κ a) :
    ClaimsT K v H N κ a :=
  ⟨fun m => threeT_of hp hs (fun _ cd U cap c named α A g fin _ => by
      have x := (hp.above ⟨g⟩).1 cd U cap c.np c.nk c.cm named α (A.on g).den fin
      cases m
      · exact x.1
      · exact Rat.le_trans (x.2 _) x.1
      · exact Rat.le_refl) F,
   threeT_of hp hs (fun R cd U cap c named α A g fin o =>
      (hp.above ⟨g⟩).2.2.1 cd U cap c.np c.nk c.cm named α _ fin ((hp.sim R cd U cap c g).2.2.2.2 α A o)) F⟩
theorem finalT_of (hp : Hops K) (hs : StmtSem K) : FinalT K :=
  ⟨claimsT_of hp hs QT.ideal.1, claimsT_of hp hs QT.ideal.2⟩

end E2E.S2.Sp
