import Model.QM.Defs
import Model.Skel.FSMain
namespace Skel.Q
open Skel Skel.Prog

section closed
variable {X Y α : Type} [DecidableEq X] {R : Reg X Y}
/-- The chance that a closed algorithm (all its classical queries go to the oracle) ends with true, from the table τ. -/
noncomputable def val (uY : List Y) (τ : Table X Y) (G : QP R X Y Bool) : Rat := ((G.den id).run (lazy uY) τ).Pr (·.1)
def ev (h : X → Y) (g : α → Rat) : QP R X Y α → R.V → Rat
  | .ret x, v => R.nrm v * g x
  | .ask x k, v => ev h g (k (h x)) v
  | .coin d k, v => d.E fun b => ev h g (k b) v
  | .meas I k, v => lsum I.l fun o => ev h g (k o) (R.app (I.M o) v)
  | .qry ov k, v => ev h g k (R.orc (over ov h) v)
/-- Uniform tables on the points zs. -/
def tabs (uY : List Y) (y0 : Y) (zs : List X) : Dist (X → Y) := prodF (fun _ => Dist.unif uY) (fun _ => y0) zs
def Cov (zs : List X) : QP R X Y α → Prop
  | .ret _ => True
  | .ask x k => x ∈ zs ∧ ∀ y, Cov zs (k y)
  | .coin d k => ∀ b, d.Supp b → Cov zs (k b)
  | .meas I k => ∀ o ∈ I.l, Cov zs (k o)
  | .qry _ k => Cov zs k
def collP [DecidableEq Y] (o : X × X) : Prog X Y Bool :=
  .ask o.1 fun y => .ask o.2 fun y' => .ret (decide (o.1 ≠ o.2 ∧ y = y'))
end closed

variable {Msg X Y W1 J I O KQ B F σ : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J] {R : Reg X Y}
abbrev FA (R : Reg X Y) (Msg J I O KQ B F : Type) := QP R (AQ Msg X J I O KQ) (Y ⊕ B) F

section
variable (P : Pubs Msg X Y W1 I B F)
def verP (ov : Table X Y) (f : F) : Prog X Y Bool :=
  Pubs.askH ov (P.muPt (P.msg f)) fun μ => Pubs.askH ov (P.chPt μ (P.w1 f)) fun y => .ret (P.ok f y)
def realG (KR : Sys KQ B) (Bk : Block J I O Y B σ) (T : FA R Msg J I O KQ B F) (ls : KR.σ × List (σ × (J → Option Y))) :
    QP R X Y Bool :=
  (T.via (P.realImpl KR.step Bk) (fun _ => []) ([], ls)).bind fun r =>
    if P.msg r.1 ∈ r.2.1 then .ret false else .ofProg (verP P [] r.1)
/-- The adversary inside the wrapper of the classical key-only forger (Pubs.implKO). Its superposition calls see the entries
that the wrapper has programmed. -/
def runK (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (T : FA R Msg J I O KQ B F) (ls : S.σ) : QP R X Y (F × (Pubs.Top Msg X Y × S.σ)) :=
  T.via (P.implKO S) (fun t => t.1.1) (([], []), ls)
def progG (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (T : FA R Msg J I O KQ B F) (ls : S.σ) : QP R X Y Bool :=
  (runK P S T ls).bind fun r => if P.msg r.1 ∈ r.2.1.2 then .ret false else .ofProg (verP P r.2.1.1 r.1)
def koG (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (T : FA R Msg J I O KQ B F) (ls : S.σ) : QP R X Y Bool :=
  (runK P S T ls).bind fun r => .ofProg (verP P [] r.1)
/-- **The key-only forger**, as Pubs.forgerKO. -/
def forgerKO (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (T : FA R Msg J I O KQ B F) : QP R X Y F :=
  .coin S.init fun ls => (runK P S T ls).map Prod.fst
end

def reLoss (η p : Rat) (L t n m : Nat) : Rat := m * (L * η + t * p + (1 + η⁻¹) * p * (4 * (n + (L + 1) * m : Nat)))

structure Full (uY : List Y) : Prop where
  nodup : uY.Nodup
  all : ∀ y, y ∈ uY

def StmtHop1 : Prop := ∀ (Msg X Y W1 J I O KQ B F σ : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]
  (R : Reg X Y) (P : Pubs Msg X Y W1 I B F) (η p : Rat) (L : Nat), 0 < η → 0 ≤ p → Full P.uY → P.uY.filter P.pass ≠ [] →
  (∀ inp b, (P.cands inp b).length ≤ L) → ∀ (KR : Sys KQ B) (Bk : Block J I O Y B σ) (n : Nat),
  (∀ s j inp μ x, (Bk.opn s j inp).Pr (fun w => decide (x ∈ P.pts μ inp w.1)) ≤ p) →
  ∀ (T : FA R Msg J I O KQ B F) (q qS : Nat), T.Budget AQ.isHash 1 q → T.Budget AQ.isOpen 0 qS → ∀ ls,
    val P.uY P.tbl0 (realG P KR Bk T ls) ≤
      val P.uY P.tbl0 (progG P (par (P.liftK KR) (vec (P.inner (P.told Bk)) n)) T ls) + reLoss η p L P.tbl0.length q qS

def StmtColl (cb : Nat → Rat) : Prop := ∀ (X Y : Type) [DecidableEq X] [DecidableEq Y] (R : Reg X Y) (uY : List Y) (r : Rat),
  Full uY → (uY.length : Rat) * (r * r) = 1 → ∀ (T : QP R X Y (X × X)) (q : Nat), T.Budget (fun _ => 1) 1 q →
    val uY [] (T.bind fun o => .ofProg (collP o)) ≤ cb q * (r * r)

def StmtHop3 : Prop := ∀ (Msg X Y W1 J I O KQ B F : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]
  (R : Reg X Y) (P : Pubs Msg X Y W1 I B F) (x0 : X), Full P.uY → P.Enc → P.tbl0 = [(x0, P.tr)] →
  ∀ (S : Sys (Pubs.LQ J I O KQ) (B × Y)) (T : FA R Msg J I O KQ B F) (q qS : Nat), T.Budget AQ.isHash 1 q → T.Budget AQ.isOpen 0 qS →
  ∀ ls, ∃ C : QP R X Y (X × X), C.Budget (fun _ => 1) 1 (q + 2 * qS + 1) ∧
    val P.uY P.tbl0 (progG P S T ls) ≤ val P.uY P.tbl0 (koG P S T ls) + val P.uY P.tbl0 (C.bind fun o => .ofProg (collP o))

def StmtFS : Prop := ∀ (Msg X Y W1 J I O KQ B F σ K Pub : Type) [DecidableEq X] [DecidableEq Y] [DecidableEq Msg] [DecidableEq J]
  [DecidableEq B] (R : Reg X Y) (KD : Dist K) (test good : K → Bool) (pub : K → Pub) (PP : Pub → Pubs Msg X Y W1 I B F)
  (KR : K → Sys KQ B) (KC : K → Sys KQ (B × Y)) (KS : Pub → Sys KQ (B × Y)) (Bk : K → Block J I O Y B σ)
  (CC : K → Sys (DQ J I O) (B × Y)) (SC : Pub → Sys (DQ J I O) (B × Y)) (uK : List KQ) (uC : List (DQ J I O)) (uB : List (B × Y)),
  (∀ q, q ∈ uK) → (∀ q, q ∈ uC) → uB.Nodup → (∀ a, a ∈ uB) → ∀ (b L t₀ n q qS : Nat) (η p pY δA δk δb Rk Rb : Rat),
  0 < η → 0 ≤ p → 0 ≤ δk → 0 ≤ δb → 0 ≤ Rk → 0 ≤ Rb → (∀ x, Full (PP x).uY) → KD.Pr (fun k => !good k) ≤ δA →
  (∀ k, test k = true → good k = true →
    KeyHyp (PP (pub k)) (KR k) (KC k) (KS (pub k)) (Bk k) (CC k) (SC (pub k)) b L t₀ p pY δk δb Rk Rb) →
  ∀ (T : FA R Msg J I O KQ B F), T.Budget AQ.isHash 1 q → T.Budget AQ.isOpen 0 qS →
    let ε := KD.E fun k => if test k then (PP (pub k)).realWin (KR k) (Bk k) n (T.den liftH) else 0
    let εP := KD.E fun k => if test k && good k then (par (KS (pub k)) (vec (SC (pub k)) n)).init.E fun ls =>
      val (PP (pub k)).uY (PP (pub k)).tbl0 (progG (PP (pub k)) (par (KS (pub k)) (vec (SC (pub k)) n)) T ls) else 0
    let δ := δA + (reLoss η p L t₀ q qS + (δk + n * δb))
    δ ≤ ε → (ε - δ) ^ (b + 1) ≤ Rk * Rb ^ n * εP ^ b

end Skel.Q
