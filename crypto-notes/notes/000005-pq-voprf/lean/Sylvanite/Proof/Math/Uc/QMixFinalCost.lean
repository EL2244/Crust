import Sylvanite.Spec.Uc.QMixOwn
import Sylvanite.Proof.Math.Uc.QForeignDefs
import Sylvanite.Spec.Uc.QMixEngine
import Sylvanite.Proof.Math.Uc.QMixWorld
import Sylvanite.Proof.Math.Uc.QPhysCost
import Sylvanite.Proof.Math.Uc.QMixPass
/-! The oracle queries of `Mix.final`. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Foreign Model
open Sylvanite.Comp hiding pure
variable {Q O T N Z Ω C Leak : Type} {R : Q → Type} {RZ : Z → Type} {RΩ : Ω → Type} {RC : C → Type}
  [DecidableEq Q] [DecidableEq T] [DecidableEq N] [DecidableEq Z] [Fintype O] [Nonempty O]
  [∀ q, Nonempty (R q)] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [∀ c, Nonempty (RΩ c)] {M : Reg Q}
attribute [local instance] xrNe

/-- Only names are read outside the table. -/
def wName : Q2 T N Z → ℕ | .inl (.inr _) => 1 | _ => 0

/-- The transformer and the table turn a weight of `b + 1` for a query, `wC` for the calls `C` and 1 for
the others into a count of oracle queries and purchases. -/
theorem cost_down {M' : Reg (Ω ⊕ (Q ⊕ Point))}
    (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) M'.left C RC (Q2 T N Z) (R2 O RZ)) (name : N → Point)
    {b : ℕ} {wC : C → ℕ} (hq : ∀ q s, (Ψ.query q s).Cost (weight 1 wName) b)
    (hc : ∀ x s, (Ψ.call x s).Cost (weight 1 wName) (wC x)) {α n}
    {p : Prog (SumR RΩ (XR R O)) M' (C ⊕ YQ Q) (SumR RC (YR R O)) α}
    (h : p.Cost (weight (b + 1) (Sum.elim wC fun _ => 1)) n) (s L) :
    ((p.sim (Ψ.beside (YQ Q) (YR R O)).step s).sim
      ((own O T R RZ name).phys Ψ.wide .inl fun x => ask (R := YR R O) (.inl x)).step L).Cost wOracle n := by
  have lift : ∀ {β m} {c : Prog (R2 O RZ) Ψ.reg (Q2 T N Z) (R2 O RZ) β}, c.Cost (weight 1 wName) m →
      (Ψ.lift (RP := XR R O) (RG := YR R O) c).Cost (weight 1 (Sum.elim wName fun _ => 1)) m := fun h =>
    h.subst (by rintro ((_ | _) | _) <;> exact Cost.ask _)
  refine Cost.sim (w := weight 1 (Sum.elim wName fun _ => 1)) ?_ (Cost.sim ?_ h _) _
  · rintro ((I | q) | ((t | n) | z) | y) L
    · exact (Cost.ask _).map _
    · exact .sample _ _ _ fun _ => .query (w := wOracle) _ _ 0 fun _ => .pure _ _
    · exact .sample _ _ _ fun _ => .pure _ _
    · exact .query (w := wOracle) _ _ 0 fun _ => .pure _ _
    · exact .sample _ _ _ fun _ => .pure _ _
    · exact (Cost.ask _).map _
  · rintro ((I | q) | c | y) s
    exacts [(Cost.ask _).map _, ((lift (hq ..)).bind fun _ => (Cost.ask _).map _).map _, lift (hc ..),
      (Cost.ask _).map _]

variable {S : Scheme Q R Leak} (D : Dummy S)

/-- A hash query of the front costs `a`, a call `c` and a note `d`. -/
def wFront (a : ℕ) (c : SimQ → ℕ) (d : ℕ) : (Q ⊕ SimQ) ⊕ Note → ℕ :=
  Sum.elim (Sum.elim (fun _ => a) c) fun _ => d

/-- The cost of a call once the keys are made; `cl`, `cs`, `cf` bound the engine's loads, starts and finishes. -/
def frontCost (a : ℕ) (c : SimQ → ℕ) (d cl cs cf cLoad cStart cFin : ℕ) : SimQ → ℕ
  | .key _ => 0
  | .load _ => cLoad * a + (d + cl)
  | .start .. => cStart * a + cs
  | .finish .. => cFin * a + cf
  | q => c q

variable {a d cl cs cf cLoad cStart cFin : ℕ} {c : SimQ → ℕ}

theorem cost_hashed {β n} (P) {p : Comp Q R β} (h : p.QBound n) :
    (Mix.hashed (Leak := Leak) P p).Cost (wFront a c d) (n * a) :=
  (Cost.subst (w := fun _ => a * 1) (fun q => by
    cases P.get q
    exacts [(Cost.ask _).mono (by simp [wFront]), .pure _ _]) (h.smul a)).mono (mul_comm ..).le

theorem cost_front (hv : ∀ pk r, (S.validate pk r).QBound cLoad) (hs : ∀ sh r, (S.stored sh r).QBound cLoad)
    (h₁ : ∀ k t l, (D.start k t l).QBound cStart) (h₂ : ∀ st r, (D.finish st r).QBound cFin)
    (hl : ∀ l, c (.load l) ≤ cl) (hst : ∀ j k t l, c (.start j k t l) ≤ cs) (hf : ∀ j r, c (.finish j r) ≤ cf)
    (made q s) : (Mix.front D made q s).Cost (wFront a c d)
      (q.elim (fun _ => a) (frontCost a c d cl cs cf cLoad cStart cFin)) := by
  have inn : ∀ q, (Mix.inner (R := R) (Leak := Leak) q).Cost (wFront a c d) (c q) := fun q => Cost.ask _
  have ps : ∀ l, (Mix.pass D made l s).Cost (wFront a c d) (d + cl) := fun l =>
    ((inn _).map _).mono ((hl l).trans (Nat.le_add_left ..))
  rcases q with q | q
  · exact ((cost_hashed _ (Cost.ask q)).map _).mono (by simp)
  cases q
  case key => exact .pure _ _
  case load l =>
    cases l <;> dsimp only [Mix.front, frontCost, Sum.elim]
    · refine (cost_hashed _ (hv ..)).bind fun o => ?_
      split
      swap; · exact .pure _ _
      split_ifs <;> first | exact ps _ | exact .pure _ _ | exact ((Cost.ask _).map _).mono (Nat.le_add_right ..)
    · split_ifs <;> first | exact (ps _).mono (Nat.le_add_left ..) | exact .pure _ _ |
        exact ((cost_hashed _ (hs ..)).map _).mono (Nat.le_add_right ..)
  case start =>
    dsimp only [Mix.front, frontCost, Sum.elim]; split
    exacts [.pure _ _, ((inn _).map _).mono ((hst ..).trans (Nat.le_add_left ..)),
      ((cost_hashed _ (h₁ ..)).map _).mono (Nat.le_add_right ..)]
  case finish =>
    dsimp only [Mix.front, frontCost, Sum.elim]; split
    exacts [.pure _ _, ((inn _).map _).mono ((hf ..).trans (Nat.le_add_left ..)),
      ((cost_hashed _ (h₂ ..)).map _).mono (Nat.le_add_right ..)]
  all_goals exact (inn _).map _

theorem cost_boot (u made) : (Mix.boot (R := R) (Leak := Leak) u made).Cost (wFront a c d)
    (if made.isSome then 0 else u * c (.key none) + d) := by
  cases made
  · refine Cost.bind (?_ : Cost _ (Mix.keys u) _) fun _ => (Cost.ask _).map _
    induction u with
    | zero => exact .pure _ _
    | succ u ih => exact (ih.bind fun _ => (Cost.ask _).map _).mono (by simp [wFront, add_mul])
  · exact .pure _ _

/-- The costs of an engine under a weight. -/
structure Open.Costs (V : Open R O RΩ RC M Leak) (w : Op (SumR RΩ (XR R O)) V.reg ⊕ (C ⊕ YQ Q) → ℕ)
    (a : ℕ) (c : SimQ → ℕ) : Prop where
  wake : ∀ s, (V.wake s).Cost w 0
  query : ∀ q s, (V.query q s).Cost w a
  call : ∀ q s, (V.call q s).Cost w (wFront a c 0 q)

theorem Open.Costs.comp {Ω' C' : Type} {RΩ' : Ω' → Type} {RC' : C' → Type} [∀ q, Nonempty (RΩ' q)]
    [DecidableEq Ω'] {V : Open R O RΩ RC M Leak} (Ψ : Phys RΩ RΩ' V.reg.left C RC C' RC') {A b wC wC'}
    (hq : ∀ q s, (Ψ.query q s).Cost (weight A wC') b) (hc : ∀ x s, (Ψ.call x s).Cost (weight A wC') (wC x))
    (h : V.Costs (weight (b + A) (Sum.elim wC fun _ => 1)) a c) :
    Open.Costs (V.comp (Ψ.beside (YQ Q) (YR R O)) : Open R O RΩ' RC' M Leak)
      (weight A (Sum.elim wC' fun _ => 1)) a c := by
  have lift : ∀ {β m} {p : Prog RΩ' Ψ.reg C' RC' β}, p.Cost (weight A wC') m →
      (Ψ.lift (RP := XR R O) (RG := YR R O) p).Cost (weight A (Sum.elim wC' fun _ => 1)) m := fun h =>
    h.subst (by rintro ((_ | _) | _) <;> exact Cost.ask _)
  have st : ∀ x s, ((Ψ.beside (RP := XR R O) (YQ Q) (YR R O)).step x s).Cost
      (weight A (Sum.elim wC' fun _ => 1)) (weight (b + A) (Sum.elim wC fun _ => 1) x) := by
    rintro ((I | q) | c | y) s
    exacts [(Cost.ask _).map _, ((lift (hq ..)).bind fun _ => (Cost.ask _).map _).map _, lift (hc ..),
      (Cost.ask _).map _]
  exact ⟨fun s => Cost.sim st (h.wake _) _, fun q s => Cost.sim st (h.query _ _) _,
    fun q s => (Cost.sim st (h.call _ _) _).map _⟩

/-- As `callCost`, with keys for nothing. -/
def Wrap.openCost (a c n cLoad cBlind cEval cFin : ℕ) : SimQ → ℕ
  | .key _ => 0
  | q => Wrap.callCost a c n cLoad cBlind cEval cFin q

theorem Wrap.opened_costs {Q' : Type} {R' : Q' → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R' q)]
    [DecidableEq Q'] [∀ q, Fintype (R' q)] [∀ c, Nonempty (RC c)] (K : Wrap.Kit S O) (X : Final.QSim R R' M Leak)
    (blank : O) (fgn) (ld : Bytes → C) {a b} (h : Wrap.Spends X a b)
    (hk : ∀ src s, (X.call (.inr (.key src)) s).Cost wLoud 0)
    {Cl : S.ClientSim} {c₁ c₂ c₃ c₄ c₅ c₆} (hc : S.Costs Cl c₁ c₂ c₃ c₄ c₅ c₆)
    (ha : ∀ pk t r x, (K.again pk t r x).QBound c₄) {A} {wC : (Q ⊕ Q') ⊕ C → ℕ} (hA : 1 ≤ A)
    (h₁ : ∀ q, wC (.inl (.inl q)) ≤ A) (h₂ : ∀ q, wC (.inl (.inr q)) = 0) (h₃ : ∀ pk, wC (.inr (ld pk)) = 0) :
    (Wrap.opened RC K X blank fgn ld).Costs (weight A (Sum.elim wC fun _ => 1)) (A * (a + 1))
      (Wrap.openCost (A * a) (A * b) S.nOut c₂ c₃ c₄ c₅) := by
  let w : ((Wrap.WO RC K X blank).M.E ⊕ (Q ⊕ Point)) ⊕ Triple → ℕ :=
    Sum.elim (Sum.elim (weight A wC) fun _ => 1) fun _ => 1
  have re : ∀ {α n} {c : Wrap.SimProg (Wrap.WO RC K X blank) α}, c.Cost w n →
      (c.subst (Wrap.openRegroup RC K X blank)).Cost (weight A (Sum.elim wC fun _ => 1)) n := fun h => h.subst (by
    rintro ((((_ | _) | _) | _) | _) <;> exact Cost.ask (R := SumR OpR (SumR (Wrap.RE R R' RC) (YR R O))) _)
  have one : ∀ x n, w x ≤ n → Cost w (ask x : Wrap.SimProg (Wrap.WO RC K X blank) _) n :=
    fun x n e => (Cost.ask x).mono e
  have run : ∀ {α n} {c : X.σ → Prog (SimR R') X.reg (Q' ⊕ Triple) (SimR R') (α × X.σ)},
      (∀ t, (c t).Cost (weight 1 (Sum.elim (fun _ => 0) fun _ => 1)) n) → ∀ s,
      (Wrap.openRun RC K X blank c s).Cost w (A * n) := fun h s => by
    refine (Cost.sim ?_ ((h _).smul A) _).map _
    rintro ((I | q) | q | p) b
    · exact (one _ _ (Nat.zero_le _)).map _
    · exact (one _ _ (mul_one A).ge).map _
    · exact (one _ _ ((h₂ q).trans_le (Nat.zero_le _))).map _
    dsimp only [Wrap.openOp]; unfold Wrap.purchase; dsimp only
    repeat' first
      | exact (one _ _ (hA.trans (mul_one A).ge)).map _
      | exact .pure _ _
      | split
  have wk := fun s => (run (fun t => (h.wake t).map ((), ·)) s).map Prod.snd
  refine ⟨fun s => re ((wk _).map _), fun q s => re (((wk _).bind fun _ => (one _ A le_rfl).bind fun _ =>
    (run (fun t => (h.query _ t).map _) _).map _).mono (by rw [mul_add]; omega)), fun q s => re ?_⟩
  rcases q with (q | q) | l | pk
  · dsimp only [Wrap.openCall]; split
    exacts [(one _ _ ((h₁ q).trans (by simp [wFront, mul_add]))).map _,
      ((run (h.hash q) _).map _).mono (by simp [wFront, mul_add])]
  · have := Wrap.cost_callOn (w := w) hc ha (fun _ => le_rfl) (fun q => run (h.hash q))
      (fun q e => run (h.call q e)) (eng := Wrap.openEng RC K X blank) q s.2
    cases q
    case key src =>
      refine Cost.map (Cost.map ?_ _) _
      erw [sim_map]
      refine Cost.map ?_ _
      erw [sim_ask]
      exact (run (fun t => (hk src t).mono_weight (by rintro ((_ | _) | _ | _) <;> simp [weight, wLoud])) _).map _
    all_goals exact this.map _
  · exact .pure _ _
  · exact (one _ _ (h₃ pk).le).map _

theorem final_costs (u) {V : Open R O RΩ RC M Leak}
    (Ψ : Phys RΩ (R2 O RZ : Q2 T N Z → Type) V.reg.left C RC (Q2 T N Z) (R2 O RZ)) (name : N → Point)
    {b : ℕ} {wC : C → ℕ} (hq : ∀ q s, (Ψ.query q s).Cost (weight 1 wName) b)
    (hc : ∀ x s, (Ψ.call x s).Cost (weight 1 wName) (wC x))
    (hV : V.Costs (weight (b + 1) (Sum.elim wC fun _ => 1)) a c) (hk : c (.key none) = 0)
    (hv : ∀ pk r, (S.validate pk r).QBound cLoad) (hs : ∀ sh r, (S.stored sh r).QBound cLoad)
    (h₁ : ∀ k t l, (D.start k t l).QBound cStart) (h₂ : ∀ st r, (D.finish st r).QBound cFin)
    (hl : ∀ l, c (.load l) ≤ cl) (hst : ∀ j k t l, c (.start j k t l) ≤ cs) (hf : ∀ j r, c (.finish j r) ≤ cf) :
    (Mix.final D u V Ψ name).Costs a (frontCost a c 0 cl cs cf cLoad cStart cFin) := by
  have bt : ∀ m s, ((Mix.boot u m).sim V.call s).Cost (weight (b + 1) (Sum.elim wC fun _ => 1)) 0 :=
    fun m s => Cost.sim hV.call ((cost_boot u m).mono (by simp [hk])) s
  have fr : ∀ q s t, ((Mix.fronted D u q s).sim V.call t).Cost (weight (b + 1) (Sum.elim wC fun _ => 1))
      (q.elim (fun _ => a) (frontCost a c 0 cl cs cf cLoad cStart cFin)) := fun q s t =>
    Cost.sim hV.call ((((cost_boot u _).mono (by simp [hk] : _ ≤ 0)).bind fun _ =>
      (cost_front D hv hs h₁ h₂ hl hst hf _ q _).map _).mono (zero_add _).le) t
  have cl := fun q (s : ((Mix.Booted D × V.σ) × Ψ.σ) × Log (T ⊕ Z) (RT O T RZ)) =>
    cost_down Ψ name hq hc ((fr q s.1.1.1 s.1.1.2).map fun o => (o.1.1, o.1.2, o.2)) s.1.2 s.2
  refine ⟨fun s => cost_down Ψ name hq hc ((bt ..).bind fun _ => (hV.wake _).map _) _ _,
    fun q s => cost_down Ψ name hq hc (((bt ..).bind fun _ => (hV.query ..).map _).mono (zero_add _).le) _ _,
    fun q s => Cost.map ?_ _, fun q s => Cost.map ?_ _⟩ <;> erw [sim_map]
  exacts [(cl (.inl q) s).map _, (cl (.inr q) s).map _]

end Sylvanite.Final.Uc
