import Sylvanite.Proof.Math.Uc.QMixGameCost
import Sylvanite.Proof.Math.Uc.QMixRightInst
import Sylvanite.Proof.Math.Uc.QMixLayerDefs
import Sylvanite.Proof.Math.Uc.QMixFaith
import Sylvanite.Proof.Math.Uc.QMixUnfit
import Sylvanite.Proof.Math.Uc.QMixPass
import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Proof.Math.Quantum.PrfGateDefs
import Sylvanite.Proof.Math.Quantum.PrfVal
import Sylvanite.Proof.Math.Quantum.PhysAlg
import Sylvanite.Proof.Math.Quantum.PrfServer
import Sylvanite.Spec.Math.Quantum.PrfTop
import Sylvanite.Proof.Math.Quantum.PrfExtCost
import Sylvanite.Proof.Math.Quantum.PrfOuter
/-! The calls of the open engine, and of the middle game on it. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Mix
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe

section
variable {Q O Ω C N Leak α β : Type} {R : Q → Type} {RΩ : Ω → Type} {RC : C → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- `A` for a query, `wC` for the calls `C`, nothing for the ideal oracle. -/
abbrev wOpen {M' : Reg (Ω ⊕ (Q ⊕ Point))} (A : ℕ) (wC : C → ℕ) : Op (Wide RΩ R O) M' ⊕ (C ⊕ YQ Q) → ℕ :=
  weight A (Sum.elim wC fun _ => 0)

structure Open.Fees (V : Open R O RΩ RC M Leak) (A : ℕ) (wC : C → ℕ) (Up : V.σ → Prop) (b : ℕ) (p : Prices) :
    Prop where
  first : ∀ s, Paid (wOpen A wC) (Up ·.2) (V.call (.inl (.inr (.key none))) s) b
  wake : ∀ s, Up s → Paid (wOpen A wC) Up (V.wake s) 0
  query : ∀ q s, Up s → Paid (wOpen A wC) Up (V.query q s) p.hash
  hash : ∀ q s, Up s → Paid (wOpen A wC) (Up ·.2) (V.call (.inl (.inl q)) s) p.hash
  call : ∀ q s, Up s → Paid (wOpen A wC) (Up ·.2) (V.call (.inl (.inr q)) s) (p.of q)
  names : ∀ l s, Up s → Paid (wOpen A wC) (Up ·.2) (V.call (.inr (.names l)) s) 0
  note : ∀ pk s, Up s → Paid (wOpen A wC) (Up ·.2) (V.call (.inr (.accepted pk)) s) p.note

variable {V : Open R O RΩ RC M Leak} {A : ℕ} {wC : C → ℕ} {Up : V.σ → Prop} {b : ℕ} {p : Prices}

theorem Open.Fees.comp {Ω' C' : Type} {RΩ' : Ω' → Type} {RC' : C' → Type} [∀ q, Nonempty (RΩ q)]
    [∀ q, Nonempty (RΩ' q)] [Nonempty O] [DecidableEq Ω'] (Ψ : Phys RΩ RΩ' V.reg.left C RC C' RC') {A' wC'}
    (hq : ∀ q s, (Ψ.query q s).Cost (weight A' wC') A') (hc : ∀ x s, (Ψ.call x s).Cost (weight A' wC') (wC x))
    (h : V.Fees (A' + A') wC Up b p) :
    Open.Fees (V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak) A' wC' (Up ·.1) b p := by
  have lift : ∀ {β m} {p : Prog RΩ' Ψ.reg C' RC' β}, p.Cost (weight A' wC') m →
      (Ψ.lift (RP := XR R O) (RG := YR R O) p).Cost (wOpen A' wC') m := fun h =>
    h.subst (by rintro ((_ | _) | _) <;> exact Cost.ask _)
  have st : ∀ x s, True → Paid (wOpen A' wC') (fun _ => True)
      ((Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step x s) (wOpen (A' + A') wC x) := by
    rintro ((I | q) | c | y) s - <;> refine .of ?_
    exacts [(Cost.ask _).map _, ((lift (hq ..)).bind fun _ => (Cost.ask _).map _).map _, lift (hc ..),
      (Cost.ask _).map _]
  have one : ∀ {c n} s, Paid (wOpen (A' + A') wC) Up c n → Paid (wOpen A' wC') (Up ·.1)
      (Comp.sim (Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step c s) n := fun s e =>
    ⟨(e.sim (I := fun _ => True) st trivial).1, e.2.sim_fst _ _⟩
  have two : ∀ x s n, Paid (wOpen (A' + A') wC) (Up ·.2) (V.call x s.1) n → Paid (wOpen A' wC') (Up ·.2.1)
      ((V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak).call x s) n := fun x s n e =>
    (e.sim (I := fun _ => True) st trivial).map fun _ e => e.1
  exact ⟨fun s => two _ _ _ (h.first _), fun s e => one _ (h.wake _ e), fun q s e => one _ (h.query q _ e),
    fun q s e => two _ _ _ (h.hash q _ e), fun q s e => two _ _ _ (h.call q _ e),
    fun q s e => two _ _ _ (h.names q _ e), fun q s e => two _ _ _ (h.note q _ e)⟩

variable [∀ c, Nonempty (RC c)] {bytes : O → Bytes} {blank : O} (o : ℕ)

theorem Open.Fees.priced (h : V.Fees A wC Up b p) : Priced (V.engine bytes blank N)
    (Sum.elim (weight A (Sum.elim wC fun _ => o)) fun _ => 0) 0 Up b p := by
  have em : ∀ x, (emitWide (R := R) (RΩ := RΩ) (RC := RC) (M' := V.reg) bytes blank N x).Cost
      (Sum.elim (Sum.elim (weight A (Sum.elim wC fun _ => o)) fun _ => 0) fun _ => 0) (wOpen A wC x) := by
    rintro ((_ | _) | _ | (_ | _) | _) <;> exact Cost.ask _
  refine ⟨?_, fun _ => le_rfl, fun s => (h.first s).subst em, fun I s e => ((h.wake s e).subst em).bind (m := 0)
    fun _ e => .ofMap (em (.inl (.act _))) fun _ => e, fun q s e => ((h.query q s e).subst em).map fun _ e => e,
    fun q s e => (h.hash q s e).subst em, fun q s e => (h.call q s e).subst em,
    fun q s e => ((h.names q s e).subst em).map fun _ e => e, fun q s e => ((h.note q s e).subst em).map fun _ e => e⟩
  rintro L ((_ | _) | _) <;> exact Cost.ask _

theorem cost_toProg {M' : Reg (Ω ⊕ (Q ⊕ Point))} {w : C → ℕ} {c : (wideWorld R RΩ RC M' bytes blank).M.Prog α} {n}
    (h : c.Cost (Sum.elim (weight A w) fun _ => 0) n) : (toProg c).Cost (weight A (Sum.elim w fun _ => 0)) n :=
  h.subst (by rintro (((_ | _) | _) | _) <;> exact Cost.ask _)

theorem cost_outWide {M' : Reg (Ω ⊕ (Q ⊕ Point))} (nameOf x) : (outWide (R := R) (M' := M') (N := N) (RΩ := RΩ) RC bytes blank
    nameOf x).Cost (Sum.elim (weight A (Sum.elim wC fun _ => o)) fun _ => 0) o := by
  unfold outWide; cases nameOf x
  exacts [.pure _ _, Cost.ask _]
end

namespace Wrap
variable {Q O Q' C Leak : Type} {R : Q → Type} {R' : Q' → Type} {RC : C → Type} {S : Scheme Q R Leak}
  [Fintype O] [Nonempty O] [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R' q)]
  [∀ c, Nonempty (RC c)] {M : Reg Q} (X : Final.QSim R R' M Leak)

/-- The outer queries of a POPRF simulator: `b` for the first key, then `a` for a hash and `c` for a call. -/
structure Tolls (Up : X.σ → Prop) (b a c : ℕ) : Prop where
  first : ∀ s, Paid wOuter (Up ·.2) (X.call (.inr (.key none)) s) b
  wake : ∀ s, Up s → Paid wOuter Up (X.wake s) 0
  query : ∀ q s, Up s → Paid wOuter Up (X.query q s) a
  hash : ∀ q s, Up s → Paid wOuter (Up ·.2) (X.call (.inl q) s) a
  call : ∀ q, Asked q → ∀ s, Up s → Paid wOuter (Up ·.2) (X.call (.inr q) s) c

def prices (A a c n cLoad cBlind cEval cFin d : ℕ) : Prices where
  hash := A * (a + 1)
  key := A * c
  corrupt := A * c
  upkeep := A * c
  accept := A * (cEval * a + c)
  respond := A * (c + cFin * a + n * (2 * c + 1))
  permit := A * c
  verdict := A * c
  load := A * (cLoad * a)
  start := A * (cBlind * a)
  finish := A * (cFin * a + n * (2 * c + 1) + n * c)
  note := d

variable {X} (K : Kit S O) (blank : O) (fgn : List Bytes → Q → Bool) (ld : Bytes → C)

theorem opened_fees {Up b a c} (h : Tolls X Up b a c) {Cl : S.ClientSim} {c₁ c₂ c₃ c₄ c₅ c₆}
    (hc : S.Costs Cl c₁ c₂ c₃ c₄ c₅ c₆) (ha : ∀ pk t r x, (K.again pk t r x).QBound c₄) {A d}
    {wC : (Q ⊕ Q') ⊕ C → ℕ} (h₁ : ∀ q, wC (.inl q) ≤ A) (h₂ : ∀ pk, wC (.inr (ld pk)) ≤ d) :
    (opened RC K X blank fgn ld).Fees A wC (Up ·.2.2.1) (A * b) (prices A a c S.nOut c₂ c₃ c₄ c₅ d) := by
  let w : ((WO RC K X blank).M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ :=
    Sum.elim (Sum.elim (weight A wC) fun _ => 0) fun _ => 0
  have re : ∀ x, (openRegroup RC K X blank x).Cost (wOpen A wC) (w x) := by
    rintro ((((_ | _) | _) | _) | _) <;> exact Cost.ask (R := SumR OpR (SumR (RE R R' RC) (YR R O))) _
  have one : ∀ x n, w x ≤ n → Cost w (ask x : SimProg (WO RC K X blank) _) n := fun x n e => (Cost.ask x).mono e
  have run : ∀ {α n} {c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)} (s : X.σ × Purse O),
      Paid wOuter (Up ·.2) (c s.1) n → Paid w (Up ·.2.1) (openRun RC K X blank c s) (A * n) := fun s e => by
    refine (Paid.sim (I := fun _ => True) ⟨e.1.smul A, e.2⟩ ?_ trivial).map fun _ e => e.1
    rintro ((I | q) | q | p) b - <;> refine .of ?_
    · exact (one _ _ (Nat.zero_le _)).map _
    · exact (one _ _ (mul_one A).ge).map _
    · exact (one _ _ ((h₁ _).trans (mul_one A).ge)).map _
    dsimp only [openOp]; unfold purchase; dsimp only
    repeat' first
      | exact (one _ _ (Nat.zero_le _)).map _
      | exact .pure _ _
      | split
  have wk : ∀ s, Up s.1 → Paid w (Up ·.1) (openWake RC K X blank s) 0 := fun s e =>
    (run (c := fun t => ((), ·) <$> X.wake t) s ((h.wake _ e).map fun _ e => e)).map fun _ e => e
  have cl : ∀ q, Asked q → ∀ s, Up s.1 → Paid w (Up ·.2.1) (openEng RC K X blank (.inr q) s) (A * c) :=
    fun q e s u => run s (h.call q e _ u)
  have lo : ∀ q s, Up s.1 → Paid w (Up ·.2.1) (lowOn (S := S) (openEng RC K X blank) q s)
      (A * wSpend (E := (qrom R M).E) (Q := Q) a c (.inr q)) := fun q s e => by
    cases q <;> dsimp only [lowOn]
    any_goals first | exact cl _ (by trivial) _ e | exact Paid.map (cl _ (by trivial) _ e) fun _ e => by exact e | exact .pure e
    exact Paid.mono (Paid.bind (cl (.permit ..) trivial _ e) fun _ e =>
      Paid.bind (Paid.of (one (.inl (.inr (.inr _))) 0 le_rfl)) fun _ _ =>
      Paid.map (cl (.verdict ..) trivial _ e) fun _ e => by exact e) (by simp only [wSpend]; nlinarith)
  have co : ∀ q s n, Up s.2.1 → (core (M := qrom R M) K q s.1).Cost (wSpend a c) n →
      Paid w (Up ·.2.2.1) (coreOn K (openEng RC K X blank) q s) (A * n) := fun q s n e k => by
    refine Paid.map (Paid.sim (I := (Up ·.1)) (.of ((k.add ((eff_core K q s.1).smul a)).smul A)) ?_ e) fun _ e => e.2
    rintro (((I | q) | q) | q) s e
    · exact Paid.mono (Paid.bind (m := 0) (wk s e) fun _ e =>
        .ofMap (one (.inl (.inl (.inl (.act _)))) _ le_rfl) fun _ => by exact e) (Nat.zero_le _)
    · exact (run (c := fun t => ((), ·) <$> X.query q t) s ((h.query q _ e).map fun _ e => e)).mono
        (by simp [wSpend, wEff])
    · exact run s (h.hash q _ e)
    · exact lo q s e
  have pe : ∀ i t l s, Up s.1 → Paid w (Up ·.1) (permitsOn (openEng RC K X blank) i t l s) (l.length * (A * c)) :=
    fun i t l => by
      induction l with
      | nil => exact fun _ e => .pure e
      | cons n l ih => exact fun _ e => ((cl (.permit ..) trivial _ e).bind fun _ e => ih _ e).mono (by simp [add_mul]; omega)
  refine ⟨fun s => .subst ?_ re, fun s e => .subst ((wk _ e).map fun _ e => e) re,
    fun q s e => .subst (Paid.mono (Paid.bind (wk _ e) fun _ e =>
      Paid.bind (Paid.of (one (.inl (.inl (.inl (.query _)))) A le_rfl)) fun _ _ => Paid.map
      (run (c := fun t => ((), ·) <$> X.query _ t) _ ((h.query _ _ e).map fun _ e => e)) fun _ e => by exact e)
      (by simp [prices, mul_add, add_comm])) re, fun q s e => .subst ?_ re, fun q s e => .subst ?_ re,
    fun l s e => .pure e, fun pk s e => .subst (.ofMap (one _ _ (h₂ pk)) fun _ => e) re⟩
  · refine Paid.map (P := (Up ·.2.2.1)) (Paid.map (P := (Up ·.2.1)) ?_ fun _ e => e) fun _ e => e
    erw [sim_map]
    refine Paid.map (P := (Up ·.2.1)) ?_ fun _ e => e
    erw [sim_ask]
    exact (run _ (h.first _)).map fun _ e => e
  · dsimp only [openCall]; split
    exacts [.ofMap (one _ _ ((h₁ _).trans (by simp [prices, mul_add]))) fun _ => e,
      Paid.mono (Paid.map (run _ (h.hash q _ e)) fun _ e => e) (by simp [prices, mul_add])]
  · refine Paid.map (P := (Up ·.2.2.1)) ?_ fun _ e => e
    cases q
    any_goals exact co _ _ _ e (cost_core hc ha _ _)
    any_goals exact Paid.map (cl _ (by trivial) _ e) fun _ e => by exact e
    refine Paid.mono (Paid.bind (m := S.nOut * (A * c)) (co _ _ _ e (cost_core hc ha _ _)) fun ⟨_, _⟩ e => ?_)
      (le_of_eq (by simp only [prices, Prices.of]; ring))
    dsimp only
    split
    exacts [Paid.mono (Paid.map (pe _ _ _ _ e) fun _ e => e) (Nat.mul_le_mul_right _ (List.length_take_le ..)),
      .pure e]
end Wrap

/-! ### The POPRF simulator on strings -/

namespace QF
open Bridge Nizk Foreign Wrap
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} (β : Bridge Bytes Block (C.seeding (Nz C c k)).Q (C.seeding (Nz C c k)).R)
  {M : Reg Bytes} {V : Inner C c k M} {A : ℕ} {wC : CC C c k → ℕ} {Up : V.σ → Prop} {b : ℕ} {p : Prices}

theorem raised_fees (hw : ∀ z, wC (.inl z) ≤ A) (h : V.Fees (A + A) (Sum.elim (fun _ => A) wC) Up b p) :
    (raised β V).Fees A wC (Up ·.1) b p := by
  let _ : DecidableEq ((C.seeding (Nz C c k)).Q ⊕ Bytes) := fun a b => instDecidableEqSum a b
  refine h.comp _ (fun q s => .sample _ _ _ fun _ => (Cost.ask _).map _) ?_
  rintro (x | x) L
  · exact (Cost.liftR (Cost.subst (w := fun _ => A * 1) (fun z => (Cost.ask _).mono ((hw z).trans (mul_one A).ge))
      (Cost.smul A ((joint β).cl_cost x L)))).mono (mul_one A).le
  · exact (Cost.ask _).map _

theorem raisedAt_fees (T) (hw : ∀ z, wC (.inl z) ≤ A) (h : V.Fees (A + A) (Sum.elim (fun _ => A) wC) Up b p) :
    (raisedAt β T V).Fees A wC (Up ·.1) b p := by
  refine h.comp _ (fun q s => Cost.ask _) ?_
  rintro (x | x) L
  · refine (Cost.liftR (Cost.subst (w := fun _ => A * 1) (fun z => (Cost.ask _).mono ((hw z).trans (mul_one A).ge))
      (Cost.smul A (Cost.subst ?_ ((joint β).link_cost x)))) |>.mono (mul_one A).le).map _
    rintro (z | z)
    exacts [Cost.ask _, .pure _ _]
  · exact (Cost.ask _).map _

variable {S : Scheme Bytes (RB Bytes Block) ℕ} (K : Kit S Digest) {X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ}
  (blank : Digest) {U : X.σ → Prop} {a cc : ℕ} (hX : Tolls X U b a cc) {Cl : S.ClientSim} {c₁ c₂ c₃ c₄ c₅ c₆ : ℕ}
  (hc : S.Costs Cl c₁ c₂ c₃ c₄ c₅ c₆) (ha : ∀ pk t r x, (K.again pk t r x).QBound c₄)
include hX hc ha

theorem engine₀_fees {d} (hd : ∀ pk, wC (.inr (.load pk)) ≤ d) :
    (engine₀ β K X blank).Fees (A + A) (Sum.elim (fun _ => A) wC) (U ·.2.2.1) ((A + A) * b)
      (prices (A + A) a cc S.nOut c₂ c₃ c₄ c₅ d) :=
  opened_fees K blank _ _ hX hc ha (fun _ => Nat.le_add_left ..) fun _ => hd _

variable {α γ : Type} {D : Uc.Dummy S} {cLoad cStart cFin u u' qH qC qU qE qV qL qS qF : ℕ}
  {Z₀ : Env (qrom (RB Bytes Block) M) (fun _ => False) ℕ α} (hD : FrontCosts D cLoad cStart cFin) (hu : 0 < u)
  (hZ : Bound Z₀ qH u' qU qE qV qL qS qF) (hC : Calls Z₀ wCorrupts qC)

variable (S b a cc c₂ c₃ c₄ c₅ cLoad cStart cFin u qH qC qU qE qV qL qS qF) in
/-- The typed queries of the game, with `d` for a load and `o` for an output. -/
def hashes (d o : ℕ) : ℕ :=
  gamePrice (prices 2 a cc S.nOut c₂ c₃ c₄ c₅ d) (2 * b) S.nOut 0 o cLoad cStart cFin u qH qC qU qE qV qL qS qF

end QF

namespace Mix
open Bridge Nizk QF Foreign
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR : Type} {RR : QR → Type} (T : Final.Setting C (Nz C c k)) {α γ : Type}
  [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {M : Reg Bytes} {V : Eng C c k RR M} {blank : Digest} {cv : ℕ}

/-- One for a typed query and `d` for a load. -/
def wLoads (d : ℕ) : EC C c k QR → ℕ
  | .inl _ => 1
  | .inr (.load _) => d
  | _ => 0

theorem cost_compiled (hv : ∀ b, ((C.seeding (Nz C c k)).wValidate T.W b).QBound cv) {p : (Wd V blank).M.Prog α} {n}
    (h : p.Cost (Sum.elim (weight 1 (Sum.elim (wLoads cv) fun _ => 3)) fun _ => 0) n) (τ) :
    (compiled T V blank p τ).Cost (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) n := by
  refine Cost.sim ?_ (cost_toProg h) τ
  have z : ∀ {β n} {p : Comp (Z C c k QR) (RZ C c k QR RR) β}, p.QBound n → Cost
      (weight 1 (Sum.elim (fun _ => 1) fun _ => 0)) (liftR (liftL p) : ΩProg V β) n := fun h =>
    Cost.liftR (Cost.liftL h)
  rintro ((_ | _) | ((_ | _ | b) | n) | _) s
  · exact (Cost.ask _).map _
  · exact (Cost.ask _).map _
  · exact z ((Cost.ask _).map _)
  · exact .pure _ _
  · refine z (Cost.map (Cost.liftL (Cost.subst (w := fun _ => 1) ?_ (Cost.liftR (hv b)))) _)
    rintro (_ | (_ | _ | _) | _) <;> first | exact Cost.ask _ | exact .pure _ _
  · refine z ?_
    dsimp only [one₀]; split
    · exact .pure _ _
    refine Cost.map ((qb_symbol ..).bind (m := 1) fun o => ?_) _
    cases o
    exacts [.pure _ _, (Cost.ask _).map _]
  · exact Cost.liftR ((Cost.ask _).map _)

omit [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] in
theorem unfitJ_cost {ι} {cT} (h : ∀ ck t xs, ((testStart T.W T.Good ck t xs).subst ι).QBound cT) {n} (l)
    (hl : l.length ≤ n) : (unfitJ T.W T.Good ι l).QBound (n * cT) := by
  refine Cost.mono ?_ (Nat.mul_le_mul_right cT hl)
  clear hl
  induction l with
  | nil => exact .pure _ _
  | cons a l ih => exact ((h ..).bind fun _ => ih.map _).mono (by simp [add_mul, add_comm])

omit [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] in
theorem dummy_front {ι} {X : (C.suite (Nz C c k)).cl.Sim} {code : X.Code} {cLoad cStart cFin}
    (hv : ∀ pk r, ((Sch T ι).validate pk r).QBound cLoad) (hs : ∀ sh r, ((Sch T ι).stored sh r).QBound cLoad)
    (h₁ : ∀ k t l, ((Dum T ι code).start k t l).QBound cStart)
    (h₂ : ∀ st r, (((clientSim T.W T.Good).lower ι).finish st r).QBound cFin) :
    FrontCosts (Dum T ι code) cLoad cStart cFin := by
  refine ⟨hv, hs, h₁, fun st r => ⟨(h₂ st r).map _, Ends.mapOf (Ends.subst' ?_ _)⟩⟩
  rcases st with _ | ⟨kid, t, ct, z⟩
  · exact .pure _ nofun
  dsimp only [clientSim]; split
  · exact .pure _ nofun
  refine Ends.mapOf ((Ends.triv _).mono fun ok _ ls e => ?_)
  cases ok <;> simp at e
  subst e; exact (List.length_map ..).le.trans List.length_ofFn.le

end Mix

end Sylvanite.Final.Uc
