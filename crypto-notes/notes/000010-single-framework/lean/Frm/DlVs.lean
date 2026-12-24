import Frm.DlLayers
import Frm.DlStd
import Frm.DlMacInst
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss Frm.Sum Frm.Dl
open Comp (Res Simu Le Realizes E_out iid_mass natInv_nonneg)
set_option linter.unusedSectionVars false

section drawn
variable {W H B A C A' C' : Type}
def famStep (σ : W → Simu A' C' A C) (s : (ω : W) × (σ ω).τ) (q : A') : Prog A C (C' × ((ω : W) × (σ ω).τ)) :=
  ((σ s.1).step s.2 q).map fun r => (r.1, ⟨s.1, r.2⟩)
/-- The simulator that draws ω from d at its first call and then runs σ ω. -/
def drawn (d : Dist W) (σ : W → Simu A' C' A C) : Simu A' C' A C :=
  ⟨Option ((ω : W) × (σ ω).τ), none, drawStep (famStep σ) (d.map fun ω => ⟨ω, (σ ω).t0⟩)⟩
theorem out_on (σ : Simu A' C' A C) (I : Res H B A C) {γ : Type} (T : Prog (H ⊕ A') (B ⊕ C') γ) (g : γ → Rat) :
    (T.out (σ.on I).sys).E g = I.init.E fun s => (T.run (simSys σ.step I.hon I.adv) (σ.t0, s)).E fun r => g r.1 := by
  have e : (σ.on I).sys.step = simSys σ.step I.hon I.adv := by funext s q; cases q <;> rfl
  rw [E_out, e]; exact E_map _ _ _
theorem mix_drawn {δ : Rat} (hδ : 0 ≤ δ) (d : Dist W) {R : W → Res H B A' C'} {σ : W → Simu A' C' A C} {I : Res H B A C}
    (h : ∀ ω, Realizes δ (R ω) (σ ω) I) : Realizes δ (mix d R) (drawn d σ) I := fun γ T g hg => by
  rw [out_mix, out_on]
  refine Rat.le_trans (E_mono d fun ω => h ω γ T g hg) ?_
  rw [E_add]
  refine Rat.le_trans (Rat.add_le_add_left.2 (d.E_le_const hδ fun _ _ => Rat.le_refl)) (Rat.add_le_add_right.2 ?_)
  simp only [out_on]
  rw [E_comm]
  refine E_mono _ fun s => Rat.le_trans (le_of_eq' ?_) (before_draw (famStep σ) _ I.hon I.adv T s g fun x => (hg x).1)
  rw [E_map]
  exact E_congr _ fun ω => (Prog.run_map (st := simSys (σ ω).step I.hon I.adv) (st' := simSys (famStep σ) I.hon I.adv)
    (fun x => (⟨ω, x.1⟩, x.2)) (fun x q G => by cases q <;> simp only [simSys, two, wrap, famStep, E_map, E_run_map]) T
    ((σ ω).t0, s) fun r => g r.1).symm
end drawn

variable {Pt K Pb L X O A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat}
/-- **The MPC layer with keys drawn once**: keys α by Ω, β by D, the MPC layer R α β for sums below, and tags. -/
noncomputable def engineB (B : BoxPar Pt X O) (n : Nat) (Ω : Dist (Al Pt K)) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Res (GH Pt (Req Pt L X O) (Au Pt lam X) (Au Pt lam O)) (BB Pb (Au Pt lam O)) A C) :
    Res (BH Pt L X O) (BB Pb O) (VQ Pt L X O lam ⊕ (A ⊕ Unit)) (VA K X lam ⊕ (C ⊕ List (Pt × Req Pt L X O))) :=
  mix Ω fun α => mix D fun β => (parties B n α β).on ((R α β).par (tags B.cor (Req Pt L X O)))
/-- The keys of corrupt receivers are independent of the others. -/
def Splits (cor : Pt → Bool) (Ω : Dist (Al Pt K)) : Prop := ∀ G, Ω.E G = Ω.E fun a0 => Ω.E fun a => G (keyOf cor a0 a)
theorem engineB_le (B : BoxPar Pt X O) (n : Nat) {Ω : Dist (Al Pt K)} (h : Splits B.cor Ω) (D : Dist (Be Pt X lam))
    (R : Al Pt K → Be Pt X lam → Res _ (BB Pb (Au Pt lam O)) A C) :
    Le 0 (engineB (L := L) B n Ω D R) (mix Ω fun a0 => engine B n a0 Ω D R) := fun _ T g _ => by
  simp only [engineB, engine, out_mix, Rat.add_zero]
  exact le_of_eq' (h fun α => D.E fun β => (T.out ((parties B n α β).on ((R α β).par (tags B.cor (Req Pt L X O)))).sys).E g)
/-- **On any MPC layer for sums** over the source with MAC values. The simulator draws the keys of corrupt receivers. -/
theorem vsumB_of (B : BoxPar Pt X O) (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) {Ω : Dist (Al Pt K)} {ε : Rat}
    (hG : Sound' O Ω lam ε) (hε : 0 ≤ ε) (hs : Splits B.cor Ω) {D : Dist (Be Pt X lam)} (hD : Flat' K D N) (n : Nat)
    (Z : Src Pt Pb X A C) {δ : Rat} (hδ : 0 ≤ δ) {R : Al Pt K → Be Pt X lam → Res _ _ A' C'} {τ}
    (h : ∀ α β, Realizes δ (R α β) τ ((gbox (lowB K lam B) (lowQ B)).on (macSrc α β Z))) :
    Realizes (δ + n * ε) (engineB (L := L) B n Ω D R)
      (drawn Ω fun a0 => ((τ.left _ _).right _ _).comp (sim B.cor n a0 D A C)) ((Ad.vbox B).on Z) :=
  Comp.Le.zero_trans (engineB_le B n hs D R) (mix_drawn (Rat.add_nonneg hδ (Rat.mul_nonneg Rat.natCast_nonneg hε)) Ω
    fun a0 => vsum_of B hL hN hG hε hD n a0 Z hδ h)

/-- Independent uniform keys split. -/
theorem alLaw_splits (cor : Pt → Bool) (all : List Pt) {uK : List K} (hK : uK ≠ []) : Splits cor (alLaw all uK lam) := fun G => by
  simp only [alLaw, E_map]
  rw [prodF_split (fun _ => iid_mass (mass_unif hK) lam) _ cor]
  refine E_congr _ fun a => E_congr _ fun b => congrArg G (funext fun j => ?_)
  cases h : cor j <;> simp only [keyOf, h, if_true, if_false, Bool.false_eq_true]

/-- The source with MAC values has records that are created by calls of the adversary (Born) if the source has. -/
noncomputable def macBorn (α : Al Pt K) (β : Be Pt X lam) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :
    Born (macSrc α β Y).init (macSrc α β Y).hon (macSrc α β Y).adv where
  entry s g := (Z.entry s g).map fun x => (x.1, auth α β g x.2)
  val s g := (Z.val s g).map (auth α β g)
  Live := Z.Live
  born := Z.born
  Ok := Z.Ok
  ok0 := Z.ok0
  okS := Z.okS
  start := Z.start
  read s i g o := by
    obtain ⟨x, e, hx⟩ := Z.read s i g o
    refine ⟨x.map fun x => (x.1, auth α β g x.2), ?_, fun z ez => ?_⟩
    · show (Y.hon s (i, g)).map (fun r => (r.1.map fun x => (x.1, auth α β g x.2), r.2)) = _
      rw [e]; exact map_pure' _ _
    · obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 ez
      exact ⟨by simp only [(hx y rfl).1, Option.map_some], (hx y rfl).2⟩
  keep s a r g z h e := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Z.keep _ a r g y h hy, Option.map_some]
  live := Z.live
  link s g z e := by obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e; simp only [Z.link _ g y hy, Option.map_some]
  stay s a r g z h e := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    simp only [Z.stay _ a r g y h hy, Option.map_some]
  fixed s a r g h e := by simpa only [Option.isSome_map] using Z.fixed _ a r g h e

section field
variable {F : Type} [Field F] [Mod F X] [Mod F O]
/-- What the dealer draws from: all parties, all field elements, all values with MAC values, all tables β for N records, and all
opened values with MAC values, each listed once. -/
structure Lists (Pt F X O : Type) (lam N : Nat) where
  pts : List Pt
  fld : List F
  aux : List (Au Pt lam X)
  bet : List (Fin N → Pt → Fin lam → X)
  out : List (Au Pt lam O)
  full : (pts.Nodup ∧ ∀ x, x ∈ pts) ∧ (fld.Nodup ∧ ∀ x, x ∈ fld) ∧ (aux.Nodup ∧ ∀ x, x ∈ aux) ∧ (bet.Nodup ∧ ∀ x, x ∈ bet) ∧
    out.Nodup ∧ ∀ x, x ∈ out
/-- The MPC layer below: uniform Shamir sharings of values and MAC values, and pieces under pads over all of W. -/
noncomputable def belowO (L : Type) (f : Nat) (pt inv : Pt → F) (B : BoxPar Pt X O) (U : Lists Pt F X O lam N)
    {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (α : Al Pt F) (β : Be Pt X lam) :=
  padEngineAll (L := Req Pt L X O) (sham f pt inv []) (coOf (sham f pt inv [])) (lowB F lam B) (lowQ B) (unif U.out)
    (ordinary f pt inv B.cor U.aux (macBorn α β Z))
noncomputable def simBelow (L : Type) (f : Nat) (pt inv : Pt → F) (bad : List Pt) (cor : Pt → Bool) (U : Lists Pt F X O lam N)
    (born : A → C → Option Nat) :=
  (padShift (L := Req Pt L X O) F cor _ _ _ _).comp (((((simO F f cor U.aux born).left _ _).left _ _).right _ _).comp
    (padSim (sham f pt inv bad) (coOf (sham f pt inv [])) cor (unif U.out) A C))
/-- **Verified sums on the ordinary dealer**: uniform keys and β, the layer below, and tags. -/
noncomputable def ordinaryVs (f : Nat) (pt inv : Pt → F) (B : BoxPar Pt X O) (n : Nat) (U : Lists Pt F X O lam N)
    {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :=
  engineB (L := L) B n (alLaw U.pts U.fld lam) (beLaw (K := F) U.bet) (belowO L f pt inv B U Z)
noncomputable def simVs (L : Type) (f : Nat) (pt inv : Pt → F) (bad : List Pt) (cor : Pt → Bool) (n : Nat) (U : Lists Pt F X O lam N)
    (born : A → C → Option Nat) :=
  drawn (alLaw U.pts U.fld lam) fun a0 => (((simBelow L f pt inv bad cor U born).left _ _).right _ _).comp
    (sim (L := L) cor n a0 (beLaw (K := F) U.bet) A C)
theorem belowO_realizes {f : Nat} {pt inv : Pt → F} {bad : List Pt} (B : BoxPar Pt X O) (h : Few f pt inv bad B.cor)
    (hQ : ∀ W, B.Q W → Big (f + 1) W) (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) (α β) :
    Realizes 0 (belowO L f pt inv B U Z α β) (simBelow L f pt inv bad B.cor U Z.born)
      ((gbox (lowB F lam B) (lowQ B)).on (macSrc α β Y)) :=
  sums_ordinary U.full.2.2.1.1 U.full.2.2.1.2 (macBorn α β Z) (lowB F lam B) (lowQ B) h
    (fun _ x => x.elim) (fun _ _ x => x) (fun _ ⟨r, e, q⟩ => by subst e; exact ⟨rfl, hQ _ q⟩)
    (flat_unif U.out U.full.2.2.2.2.1 U.full.2.2.2.2.2)
/-- **The ordinary dealer, pads, tags and one MAC key for each receiver realize verified sums** among f + 1 parties, of whom f may be
corrupt, with error n |F|^(-lam) for n deliveries. -/
theorem vsum_ordinary {f : Nat} {pt inv : Pt → F} {bad : List Pt} (B : BoxPar Pt X O) (h : Few f pt inv bad B.cor)
    (hQ : ∀ W, B.Q W → Big (f + 1) W) (hL : Linear F B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) (n : Nat)
    (U : Lists Pt F X O lam N) {Y : Src Pt Pb X A C} (Z : Born Y.init Y.hon Y.adv) :
    Realizes (n * ((U.fld.length : Rat)⁻¹) ^ lam) (ordinaryVs (L := L) f pt inv B n U Z) (simVs L f pt inv bad B.cor n U Z.born)
      ((Ad.vbox B).on Y) :=
  (vsumB_of B hL hN (sound_unif free_field U.full.1.1 U.full.1.2 U.full.2.1.1) (Rat.pow_nonneg (natInv_nonneg _))
    (alLaw_splits B.cor _ (List.ne_nil_of_mem (U.full.2.1.2 0))) (flat_be U.full.2.2.2.1.1 U.full.2.2.2.1.2) n Y Rat.le_refl
    (belowO_realizes B h hQ U Z)).mono (le_of_eq' (Rat.zero_add _))
end field

section two
open Frm.Sig
variable {F Y In HX HY : Type} [Field F] [Mod F X] [Mod F Y] (G : Sigma F X Y In HX HY) (P : Pol Pt) (m n : Nat) (uY : List HY)
  (f : Nat) (pt inv : Pt → F) (Q : List Pt → Prop) (U : Lists Pt F X (Y × X) lam (m + 1))
/-- m nonces and the key, all shared by the ordinary dealer; n deliveries. -/
noncomputable def twoOrdinary := Ad.W.scheme (late G) P uY (ordinaryVs f pt inv (capBox F P.cor Q (m + 1)) n U
  (stdBorn G.gen (G.alg (Pt := Pt)).pub (fun _ => unif G.uX) mkSlot m))
noncomputable def twoSimO (bad : List Pt) := (((((simVs _ f pt inv bad P.cor n U
  (stdBorn G.gen (G.alg (Pt := Pt)).pub (fun _ => unif G.uX) mkSlot m).born).left HX HY).right _ _).comp
    (Ad.W.simRun (late G) P (capBox F P.cor Q (m + 1)) _ _)).comp (Std.simStd (late G) P mkSlot some m (simLate (K := F))))
variable {uY f pt inv Q}
/-- **Two-round Schnorr on the ordinary dealer** (and each homomorphic sigma protocol over a finite field): sets of f + 1 parties, at
most f corrupt parties. Forgery is at most EUF-CMA success plus n |F|^(-lam). -/
theorem schnorr_ordinary (hY : uY ≠ []) {bad : List Pt} (h : Few f pt inv bad P.cor) (hQ : ∀ W, Q W → Big (f + 1) W) (T) :
    forge P true G.vf (twoOrdinary G P m n uY f pt inv Q U) T ≤
      cma G.alg G.vf uY (Ev.toCma ((twoSimO G P m n f pt inv Q U bad).absorb T)) + (n * ((U.fld.length : Rat)⁻¹) ^ lam + 0) :=
  late_vsum G P (capBox F P.cor Q (m + 1)) rfl (fun _ _ h => h.1.reads) rfl m hY
    (vsum_ordinary (capBox F P.cor Q (m + 1)) h hQ (fun _ _ h => h.1) (fun _ _ h => h.2) n U _) T
end two
end Frm.Mac.Vs
