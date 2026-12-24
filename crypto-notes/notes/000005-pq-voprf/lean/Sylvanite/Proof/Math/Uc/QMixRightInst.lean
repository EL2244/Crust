import Sylvanite.Spec.Math.Uc.QMixRightInst
import Sylvanite.Proof.Math.Uc.QMixRight
import Sylvanite.Proof.Math.Uc.QMixPlain
import Sylvanite.Proof.Math.Uc.QMixBook
import Sylvanite.Proof.Math.Uc.QMixFinalCost
import Sylvanite.Proof.Math.Uc.QFPhysCost
import Sylvanite.Spec.Uc.QMixFinal
import Sylvanite.Proof.Math.Uc.QFSuites
import Sylvanite.Proof.Math.Quantum.ZkDefs
import Sylvanite.Spec.Uc.QMixOpen
import Sylvanite.Proof.Math.Uc.QMixPassCopy
import Sylvanite.Proof.Math.Final.LawsLast
/-!
Lemmas for the step from world 1 to the ideal world, for Sylvanite: names of sites, the error of the hop, and
plainness and costs of the engine.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model Function
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe xrFin sumFin sumNe

section
variable {Q O Ω C N Leak : Type} {R : Q → Type} {RΩ : Ω → Type} {RC : C → Type} [DecidableEq Q]
  [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ c, Nonempty (RC c)] {M : Reg Q} {bytes : O → Bytes} {blank : O}

theorem Open.Plain.apart {V : Open R O RΩ RC M Leak} {Nm} (h : V.Plain Nm) (hn : ∀ p i, Nm p → p.1 ≠ .own i)
    {τ} {g g'} (ha : ∀ x, (∀ p, Nm p → x ≠ .inr (.inr p)) → ∀ t : τ, g x t = g' x t) :
    Mix.Apart (V.engine bytes blank N) Nm g g' := by
  have em : ∀ x, (emitWide bytes blank N x).Cost
      (Sum.elim (Mix.wNm (W := wideWorld R RΩ (ROut RC N O) V.reg bytes blank) Nm) fun _ => 0)
      (weight 0 (Sum.elim (fun _ => 0) (wYQ Nm)) x) := by
    rintro ((_ | _) | _ | (_ | _) | _) <;> exact Cost.ask _
  have st : ∀ x s, (wideStep bytes blank N V x s).Cost
      (Sum.elim (Mix.wNm (W := wideWorld R RΩ (ROut RC N O) V.reg bytes blank) Nm) fun _ => 0) 0 := by
    rintro ((I | q) | x) s
    exacts [((h.wake s).subst em).bind (m := 0) fun _ => (em (.inl (.act _))).map _,
      ((h.query q s).subst em).map _, (h.call x s).subst em]
  refine ⟨hn, fun q t e => ha q (fun p hp e' => by subst e'; simp [Mix.wNm, hp] at e) t, ?_, ?_,
    fun n t => (st _ _).map _, fun j r t => (h.labels j r t).subst' _⟩
  · rintro L ((_ | _) | _) <;> exact Cost.ask _
  · rintro ((o | q) | q) t
    exacts [st (.inl o) t, st (.inr (.inl (.inl q))) t, st (.inr (.inl (.inr q))) t]
end

namespace QF
open Bridge Nizk Foreign
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {W : (C.suite (Nz C c k)).Codec}

theorem siteOf_inj (hW : W.Inj) (hp : P.p ≤ 256 ^ num(fpBytes)) : Injective (siteOf W) := by
  rintro ⟨a, δ, t, x⟩ ⟨a', δ', t', x'⟩ e
  simp only [siteOf, Prod.mk.injEq] at e
  obtain ⟨e₁, e₂, e₃, e₄⟩ := e
  have : δ = δ' := by
    unfold labelOf at e₂
    split_ifs at e₂ with h h'
    · rw [h, h']
    · exact Params.encF_injective hp (Option.some.inj e₂)
  rw [Final.kref_inj e₁, this, hW.tag e₃, hW.input e₄]

variable (W) in
/-- The name of a site. -/
noncomputable def nameAt : Mix.Site → Option (Name C) := partialInv (siteOf W)

variable (W) in
def Named (p : Point) : Prop := ∃ n, pointOf W n = p

theorem not_named_spare (p) : ¬ Named W (Wrap.spare p) := by
  rintro ⟨n, e⟩
  have : labelOf n.2.1 = some [] := by simpa [pointOf, siteOf, Wrap.spare] using congrArg (fun p =>
    match p.1 with | .other _ l => l | .own _ => none) e
  unfold labelOf at this
  split_ifs at this
  simpa [Params.encF] using congrArg (·.map List.length) this

theorem not_named_own (i a) : ¬ Named W (.own i, a) := by rintro ⟨n, e⟩; cases e

variable {QR : Type} {RR : QR → Type} [∀ q, Fintype (RR q)] [∀ q, Nonempty (RR q)] {Good : P.PkWit → Prop}
  {pc : Picks C c k} {α : Type}

variable (W Good pc) in
noncomputable def outR (M : Reg (Z C c k QR)) (n : Name C) (s : (renamer (RR := RR) W Good pc M).σ) :
    Comp (Q2 (T C) (Name C) (Z C c k QR)) (R2 Digest (RZ C c k QR RR)) (Option Digest) :=
  match (renamer W Good pc M).key s n.1 with
  | none => .pure none
  | some key => do
    let some _ ← liftR ((foreign W Good pc).point key n) | .pure none
    some <$> ask (R := (R2 Digest (RZ C c k QR RR) : Q2 (T C) (Name C) (Z C c k QR) → Type)) (.inl (.inr n))

theorem two_eq (M : Reg (Z C c k QR)) : two₀ W Good pc (renamer (RR := RR) W Good pc M) =
    twoG (physW (renamer W Good pc M)) (outR W Good pc M) := by
  funext x s
  rcases x with o | x | n
  · rfl
  · rfl
  · simp only [two₀, Foreign.two, twoG, outR]
    rw [show (foreign (RR := RR) W Good pc).colN n = n.1 from rfl]
    cases (renamer W Good pc M).key s n.1 with
    | none => rfl
    | some key =>
      refine (Comp.subst_bind ..).trans (Eq.trans ?_ ((congrArg _ (Comp.subst_bind ..)).trans (map_bind ..)).symm)
      congr 1; funext o; cases o <;> rfl

/-- The error of the hop. -/
noncomputable def hopErr (k : KeyCfg P) (q n nO : ℕ) : ℝ≥0∞ :=
  dRen (loadCalls k) (Fintype.card Digest : ℝ≥0∞)⁻¹ q n nO + dlKey (loadCalls k) q n nO + cmKey (loadCalls k) q n nO

/-- The weights of hash calls, pins, loads and outputs. -/
def wAll (i : Fin 4) (x : CQ₀ C c k QR) : ℕ :=
  match i, x with
  | 0, .inl (.inl _) | 1, .inl (.inr (.pin _)) | 2, .inl (.inr (.load _)) | 3, .inr _ => 1
  | _, _ => 0

theorem hop_plain (h : Hop RR W Good pc) (M : Reg (Z C c k QR)) {q n nO} {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    (G : Ctx₀ RR M α) (hG : ∀ i, G.Cost (weight (![1, 0, 0, 0] i) (wAll i)) (![q, 0, n, nO] i)) :
    rt (Ex (wOne (one₀ W Good) [] G) g) ≤
      rt (Ex (wTwo (physW (renamer W Good pc M)) (outR W Good pc M) G) g) + hopErr k q n nO := by
  have := h M α Unit (.pure ()) (fun _ => []) (fun _ => G) 0 q n nO (.pure _ _) (.pure _ _)
    (fun _ => (hG 1).mono_weight (by rintro ((_ | _) | (_ | _ | _) | _) <;> exact le_rfl))
    (fun _ => (hG 0).mono_weight (by rintro ((_ | _) | (_ | _ | _) | _) <;> exact le_rfl))
    (fun _ => (hG 2).mono_weight (by rintro ((_ | _) | (_ | _ | _) | _) <;> exact le_rfl))
    (fun _ => (hG 3).mono_weight (by rintro ((_ | _) | (_ | _ | _) | _) <;> exact le_rfl)) g hg
  rw [zero_add, w₂, two_eq] at this
  refine this.trans ?_
  grw [rt_add_le, rt_of_sq, rt_of_sq, hopErr, ← add_assoc, ← add_assoc]
  rfl

variable {S : Scheme Bytes (RB Bytes Block) ℕ} {M : Reg Bytes} {D : Uc.Dummy S}
  {V : Open (RB Bytes Block) Digest (RZ C c k QR RR) (RC₀ C c k QR RR) M ℕ} {blank : Digest}

theorem engine_plain (β) (K : Wrap.Kit S Digest) (X) : (engine (C := C) (c := c) (k := k) (M := M) β K X blank).Plain (Named W) :=
  (Wrap.opened_plain K X blank _ _ not_named_spare not_named_own).comp _

/-- The transformer makes 13 queries for a query or a call of H2, and reads no name otherwise. -/
def wTyped : Z C c k QR ⊕ Foreign.FQ Digest Bytes → ℕ := Sum.elim (fun z => 13 * wH2 z) fun _ => 0

theorem renamer_costs (M : Reg (Z C c k QR)) :
    (∀ q s, ((physW (renamer (RR := RR) W Good pc M)).query q s).Cost (weight 1 wName) 13) ∧
    ∀ x s, ((physW (renamer (RR := RR) W Good pc M)).call x s).Cost (weight 1 wName) (wTyped x) := by
  have hl := fun l => Cost.zero ((foreign (RR := RR) W Good pc).load l)
  have := (foreign (RR := RR) W Good pc).phys_call_cost (A := Digest) (M := reg₃ RR M) (dom := dom C c k QR)
    1 wName 3 (cl := 0) fun l => (hl l).mono_weight (by rintro (_ | _) <;> exact le_rfl)
  refine ⟨fun q s => (foreign W Good pc).phys_query_cost 1 wName 3 _ s, ?_⟩
  rintro (z | _ | _) s
  · refine ((this _ s).map _).mono ?_
    unfold part; split <;> first | exact le_rfl | exact Nat.zero_le _
  exacts [this (.inr (.pin _)) s, this (.inr (.load _)) s]

theorem engine_costs (β) (K : Wrap.Kit S Digest) (X : Final.QSim (RB Bytes Block) (R₂' C c k) M ℕ)
    {a b} (h : Wrap.Spends X a b) (hk : ∀ src s, (X.call (.inr (.key src)) s).Cost wLoud 0)
    {Cl : S.ClientSim} {c₁ c₂ c₃ c₄ c₅ c₆} (hc : S.Costs Cl c₁ c₂ c₃ c₄ c₅ c₆)
    (ha : ∀ pk t r x, (K.again pk t r x).QBound c₄) :
    (engine β K X blank).Costs (weight 14 (Sum.elim wTyped fun _ => 1)) (28 * (a + 1))
      (Wrap.openCost (28 * a) (28 * b) S.nOut c₂ c₃ c₄ c₅) := by
  refine Open.Costs.comp (b := 14) (wC := Sum.elim (Sum.elim (fun _ => 13) fun _ => 0) wTyped) _
    (fun q s => .sample _ _ _ fun _ => (Cost.ask _).map _) ?_
    (Wrap.opened_costs K X blank _ _ h hk hc ha (by norm_num) (fun _ => by norm_num) (fun _ => rfl) fun _ => rfl)
  rintro ((b | q) | x) L
  · refine Cost.liftR (Cost.subst (w := fun z => 13 * wH2 z) (fun z => Cost.ask (R := RCC C c k) (.inl z)) ?_)
    exact (((joint β).cl_cost (.inl b) L).smul 13).mono_weight fun z => by
      unfold wH2; split <;> simp
  · refine (Cost.query (w := weight 14 wTyped) (.inr (.inl (outer C c k q).1)) _ 0 fun _ => .pure _ _).mono ?_
    rcases q with q | q
    · by_cases e : QPrf.keyed q
      · simp [outer, e, weight, wTyped, wH2]
      · cases q <;> simp_all [outer, weight, wTyped, wH2, QPrf.keyed]
    · simp [outer, weight, wTyped, wH2]
  · exact (Cost.ask _).map _

end QF
end Sylvanite.Final.Uc
