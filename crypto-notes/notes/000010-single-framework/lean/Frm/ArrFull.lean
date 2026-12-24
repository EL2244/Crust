import Frm.ArrRule
import Frm.ArrRunEchoMain
import Frm.ArrRunSumMore
import Frm.LateFair
import Frm.LssServeInst
import Frm.GatServeTop
import Frm.DlMacServe
import Frm.DlArr
namespace Frm.Arr
open Skel Skel.Dist Comp Lean.Grind Frm.Lss
variable {K Pb In Sl X O HX HY A C A' C' : Type} [CommRing K] [Mod K X] [Mod K O]

/-- A system with its simulator, the calls that keep the rules of the dealing, the number of MAC deliveries in each call, and
a network that lets the corrupt parties follow the protocol. -/
structure Full (H B A C N D : Type) extends Pack H B A C where
  ok : A' → Prop
  cost : A' → Nat
  net : Simu N D A' C'
def Full.Live {H B N D : Type} (p : Full H B A C N D) (n : Nat) : Prop := Comp.Live p.R any anyA p.ok p.cost n
def Full.Serves {H B N D : Type} (p : Full H B A C N D) (I : Res H B N D) : Prop := Realizes 0 I p.net p.R
abbrev Layer (a : Arr) (Pb In Sl X O A C : Type) := Full (BH (Fin a.N) (Lab Sl In) X O) (BB Pb O) (BN (Fin a.N) (Lab Sl In) X O ⊕ A)
  (BD (Fin a.N) (Lab Sl In) X O ⊕ C) ((Req (Fin a.N) (Lab Sl In) X O × List (Fin a.N)) ⊕ A) (O ⊕ C)
abbrev System (a : Arr) (Pb In Sl O HX HY A C : Type) := Full (SH (Fin a.N) In HX) (SB Pb HY) (IA (Fin a.N) In Sl HX A)
  (IC (Fin a.N) Pb In O HY C) (Call (Fin a.N) Pb In Sl O ⊕ (A ⊕ HX)) (List O ⊕ (C ⊕ HY))
/-- How the network reads the shares of corrupt parties and calls the source. -/
abbrev Peek (a : Arr) (X A C A' C' : Type) := Simu ((Nat × Fin a.N) ⊕ A) (Option (Fin a.N → X) ⊕ C) A' C'

variable (a : Arr) (w : World a) (E : Env a K X O) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY) (uY : List HY) (S : Src (Fin a.N) Pb X A C)
def cap : Option Nat := match a.eng with | .macs _ q => some q | _ => none
/-- Each conditional request of the session has its masks in a record of the slot that belongs to the set W. -/
def Masks {a : Arr} {pad : Dist O} (G : Gate a K In Sl X O pad) (Γ : Prg (Fin a.N) Pb In Sl X O HX HY)
    (q : Call (Fin a.N) Pb In Sl O) : Prop := ∀ cl φ, cl.length < q.d → let x := Sum.req Γ G.kind q.a q.W q.m cl φ
  x.gate = true → G.at' x ∈ Γ.G q.a ∧ (∀ v, G.V.fit (G.at' x) (Sum.errs K x v)) ∧ q.W = G.set (G.at' x)
/-- **The sessions of a configuration**: an allowed set W, named by the slot or among its holders, all of W or a quorum V of it,
approvals of the honest members, true claimed values, and the cap on MAC deliveries. -/
def rule (G : a.form = .gated → Gate a K In Sl X O E.pad) : Rule (Fin a.N) Pb In Sl O where
  may q l := 0 < q.d ∧ Big a q.W ∧ (∀ h, Masks (G h) Γ q) ∧ match a.form with
    | .late => (∃ H, Γ.W q.a q.p = some H ∧ Among a H q.W) ∧ q.V = q.W ∧ ∀ i ∈ q.W, cor a w i = false → Approved l i q.W q.m
    | .quorum v => (∃ H, Γ.W q.a q.p = some H ∧ Among a H q.W) ∧ Quo.atLeast v q.W q.V ∧
        ∀ i ∈ q.V, cor a w i = false → (i, q.m, none) ∈ l
    | _ => Γ.W q.a q.p = some q.W ∧ q.V = q.W ∧ ∀ i ∈ q.W, cor a w i = false → Approved l i q.W q.m
  ends q vs := ∀ h, Said (G h).kind q vs
  cap := cap a

noncomputable def formF (p : Layer a Pb In Sl X O A C) : System a Pb In Sl O HX HY A C := match a.form with
  | .late => ⟨⟨_, _, Late.scheme Γ (pol a w) (late a w) uY p.R,
        Late.simOn Γ (pol a w) (late a w) (par a w K (Big a)) (p.σ.comp (Late.toQ _ _ X O A C))⟩,
      Sum.elim any (Sum.elim (Sum.elim any p.ok) any), Sum.elim free (Sum.elim (Sum.elim free p.cost) free),
      (Late.net Γ (cor a w) A C).comp (((p.net.right _ _).left _ _).right _ _)⟩
  | _ => ⟨⟨_, _, scheme Γ (pol a w) uY p.R, ((p.σ.left HX HY).right _ _).comp (simRun Γ (pol a w) (par a w K (Big a)) A C)⟩,
      Sum.elim any (Sum.elim p.ok any), Sum.elim free (Sum.elim p.cost free),
      (Echo.net Γ (cor a w) A C).comp ((p.net.left _ _).right _ _)⟩
noncomputable def gatedF (G : Gate a K In Sl X O E.pad) (Y : Src (Fin a.N) Pb (Fin a.N → X × G.M) A' C')
    (τ : Simu A' C' (DN (Fin a.N) (X × G.M) ⊕ A) (Option (Fin a.N → X × G.M) ⊕ C)) (ok : A' → Prop) (κ : Peek a (X × G.M) A C A' C') : System a Pb In Sl O HX HY A C :=
  letI := G.mod
  ⟨gatedOn a w E Γ uY G Y τ, Sum.elim any (Sum.elim (Sum.elim any (Sum.elim any (Sum.elim ok any))) any), free,
    (sumNet Γ G.kind (cor a w) A C).comp (((((Sum.lower G.V G.at' A C).comp ((Sum.quadAdder K (cor a w)
      (Sum.locP (sh a w E) (Sum.coM (sh a w E))) (fun _ => .ret 0) A C).right _ _)).comp (((κ.left _ _).right _ _).right _ _)).left _ _).right _ _)⟩
variable (Y : Src (Fin a.N) Pb (Fin a.N → X) A' C') (τ : Simu A' C' (Lss.DN (Fin a.N) X ⊕ A) (Option (Fin a.N → X) ⊕ C))
  (ok : A' → Prop) (κ : Peek a X A C A' C')
noncomputable def openerF : Layer a Pb In Sl X O A C := match a.eng with
  | .macs lam n => ⟨⟨_, _, Mac.engine (sh a w E) (par a w K (Big a)) lam n (Mac.dealt (sh a w E) (cor a w) 0 (E.keys lam) E.coins S),
        Mac.dealerSim (sh a w E) (cor a w) lam n E.coins A C⟩, any, Sum.elim Mac.one free,
      Mac.relay (sh a w E) (cor a w) (Mac.fromView (sh a w E) (.inl ())) fun x => inR (call x)⟩
  | _ => ⟨⟨_, _, Lss.engine (sh a w E) (par a w K (Big a)) Y, ((τ.left _ _).right _ _).comp (Lss.sim (sh a w E) (cor a w) A C)⟩,
      Sum.elim any (Sum.elim ok any), free,
      (relay (sh a w E) (cor a w) (fun i r _ e => (i, r, e)) A C).comp ((κ.left _ _).right _ _)⟩
/-- The system build, with its rules and its network. -/
noncomputable def full (G : a.form = .gated → Gate a K In Sl X O E.pad) : System a Pb In Sl O HX HY A C :=
  if h : a.form = .gated then gatedF a w E Γ uY (G h) (shMasks a w E S (G h)) (Simu.id _ _) (Sum.elim DN.Reads any) (reading _ _ _ A C)
  else match a.form with
  | .quorum v => ⟨⟨_, _, Late.scheme Γ (pol a w) (quo a w v) uY (Quo.engine (sh a w E) (par a w K (Big a)) (Quo.atLeast v) Y),
        Late.simOn Γ (pol a w) (quo a w v) (par a w K (Big a))
          (((τ.left _ _).right _ _).comp (Quo.sim (sh a w E) (cor a w) (Quo.atLeast v) A C))⟩,
      Sum.elim any (Sum.elim (Sum.elim any (Sum.elim any (Sum.elim ok any))) any), free,
      (Late.net Γ (cor a w) A C).comp (((((relay (sh a w E) (cor a w) (fun i r V e => (i, r, V, e)) A C).comp
        ((κ.left _ _).right _ _)).right _ _).left _ _).right _ _)⟩
  | .sum => ⟨⟨_, _, Sum.schemeS Γ Sum.first (pol a w) uY
          (Sum.padEngineAll (sh a w E) (Sum.coOf (sh a w E)) (par a w K fun _ => False) (Plain a) E.pad Y),
        Sum.simAll Γ Sum.first (pol a w) (par a w K fun _ => False) (Plain a) (.pure Γ.o0)
          ((((τ.left _ _).left _ _).right _ _).comp
            ((Sum.padShift K (cor a w) _ _ _ _).comp (Sum.padSim (sh a w E) (Sum.coOf (sh a w E)) (cor a w) E.pad A C)))⟩,
      Sum.elim any (Sum.elim (Sum.elim any (Sum.elim (Sum.elim ok any) any)) any), free,
      (sumNet Γ Sum.first (cor a w) A C).comp ((((Sum.padAdder K (sh a w E) (Sum.coOf (sh a w E)) (cor a w) (fun _ => .ret 0) A C).comp
        (((κ.left _ _).left _ _).right _ _)).left _ _).right _ _)⟩
  | _ => formF a w Γ uY (K := K) (openerF a w E S Y τ ok κ)
theorem formF_pack (p : Layer a Pb In Sl X O A C) :
    (formF a w Γ uY (K := K) p).toPack = formOn a w Γ uY (par a w K (Big a)) p.toPack := by
  unfold formF formOn; split <;> simp only [*]
theorem full_pack (G) : (full a w E Γ uY S Y τ ok κ G).toPack = build a w E Γ uY S Y τ G := by
  have : (openerF (In := In) (Sl := Sl) a w E S Y τ ok κ).toPack = opener a w E S Y τ := by
    unfold openerF opener; split <;> simp only [*]
  unfold full build
  rw [← this]
  split
  · rfl
  · cases e : a.form <;> simp only [formF_pack, formOn, e]
variable (Z : Dl.Born S.init S.hon S.adv) (u : List X)
noncomputable def macsF (lam n : Nat) : Layer a Pb In Sl X O A C :=
  let D := Mac.dealLaw (Lss.coins K (unif u) a.deg) (Mac.betaLaw K (List.finRange a.N) (List.finRange a.N) u lam)
  ⟨⟨_, _, Mac.engine (sh a w E) (par a w K (Big a)) lam n (Mac.dealer (sh a w E) (cor a w) (E.keys lam) D Z),
      (((Mac.dealSim (sh a w E) (cor a w) (E.keys lam) D Z.born).left _ _).right _ _).comp
        (Mac.sim (sh a w E) (cor a w) lam n (fun _ => none, none) A C)⟩, any, Sum.elim Mac.one free,
    Mac.relay (sh a w E) (cor a w) (Mac.fromHoldings (sh a w E) (cor a w)) fun x => inR (call x)⟩
/-- The system Dl.onDealer, with its network. -/
noncomputable def fullDealt (G : a.form = .gated → Gate a K In Sl X O E.pad) (uM : ∀ h, List (X × (G h).M)) :
    System a Pb In Sl O HX HY A C :=
  if h : a.form = .gated then
    gatedF a w E Γ uY (G h) (Dl.maskDealer w E S Z (G h) (uM h)) (Dl.maskSim w E S Z (G h) (uM h)) any (Simu.id _ _)
  else match a.eng with
    | .macs lam n => formF a w Γ uY (K := K) (macsF a w E S Z u lam n)
    | _ => full a w E Γ uY S (Dl.dealerG (sh a w E) (cor a w) (Lss.coins K (unif u) a.deg) Z)
        (Dl.simG _ (cor a w) (Lss.coins K (unif u) a.deg) Z.born) any (Simu.id _ _) G
theorem fullDealt_pack (G uM) : (fullDealt a w E Γ uY S Z u G uM).toPack = Dl.onDealer w E S Z Γ uY u G uM := by
  unfold fullDealt Dl.onDealer
  split
  · rfl
  · split
    · next e => simp only [e]; exact formF_pack ..
    · split
      · next k _ _ _ e => exact absurd e (k _ _)
      · exact full_pack ..

end Frm.Arr
