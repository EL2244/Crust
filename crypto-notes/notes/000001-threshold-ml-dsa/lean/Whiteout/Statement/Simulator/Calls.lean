import Whiteout.Statement.Simulator.Games
import Whiteout.Hints.Calls
import Whiteout.Hints.Invariant
/-! # Each query as a call of the hint machine -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof
variable {τ : Ty}

instance {Ch : Type} [Countable Ch] : Countable (Entry Ch) :=
  Function.Injective.countable (f := fun e : Entry Ch => match e with
    | .none => (none : Option (Option (Option Ch))) | .reserved => some none
    | .settled c => some (some (some c)) | .flat => some (some none))
    (by rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;> simp_all)

instance : Countable (Rsp τ) :=
  Function.Injective.countable (f := fun r : Rsp τ => match r with
    | .bot => (none : Option (τ.Cm ⊕ τ.CT ⊕ τ.Wh ⊕ τ.V)) | .cm x => some (.inl x)
    | .ct x => some (.inr (.inl x)) | .wh x => some (.inr (.inr (.inl x)))
    | .z x => some (.inr (.inr (.inr x))))
    (by rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) h <;> simp_all)

instance : Countable (Qry τ) :=
  Function.Injective.countable (f := fun r : Qry τ => match r with
    | .hcm i w => (.inl (i, w) : (τ.Pa × τ.Wh) ⊕ τ.Pt ⊕ (τ.Pa × τ.Kc) ⊕ (τ.Pa × τ.Ct) ⊕
        (τ.Pa × τ.Ct × (τ.Pa → τ.Wh)) ⊕ (τ.Pa × τ.Ct))
    | .h p => .inr (.inl p) | .s1 i kc => .inr (.inr (.inl (i, kc)))
    | .s2 i c => .inr (.inr (.inr (.inl (i, c))))
    | .s3 i c w => .inr (.inr (.inr (.inr (.inl (i, c, w)))))
    | .ex i c => .inr (.inr (.inr (.inr (.inr (i, c))))))
    (by rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) h <;> simp_all)

instance : Countable (View τ) := by unfold View Pub Hist; infer_instance

instance : Countable (τ.Pa → τ.Ct → Option τ.Z) := by infer_instance

instance : Countable (τ.Pa → τ.Ct → Entry τ.Ch) := by infer_instance

set_option synthInstance.maxSize 1024 in
instance : Countable (Base τ) :=
  Function.Injective.countable (f := fun b : Base τ =>
    (b.view, b.tc, b.fr, b.seen, b.opn, b.led, b.bnd))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

instance : Countable (Ans τ) :=
  Function.Injective.countable (f := fun a : Ans τ => (a.ans, a.con)) (by rintro ⟨⟩ ⟨⟩ h; simp_all)

set_option synthInstance.maxSize 1024 in
instance : Countable (Y4 τ) :=
  Function.Injective.countable
    (f := fun y : Y4 τ => (y.b, y.a, y.df, y.tp, y.opened, y.live, y.cnt, y.rcd))
    (by rintro ⟨⟩ ⟨⟩ h; simp_all)

/-- The coins of a draw: the guessed candidate and the values of the hash at all candidates. -/
abbrev Aux (τ : Ty) := Option (Fin τ.K2) × (Fin τ.K2 → τ.CT)

/-- The record of a stored hint: its challenge, the key vector and the session. -/
abbrev Rec (τ : Ty) := Option τ.Ch × τ.G × τ.Ct

instance : MeasurableSpace (Y4 τ) := ⊤

instance : MeasurableSpace (Tab τ) := ⊤

instance : MeasurableSpace τ.G := ⊤

instance : MeasurableSpace τ.Ct := ⊤

instance : MeasurableSpace (Aux τ) := ⊤

instance : MeasurableSpace (Rec τ) := ⊤

instance : MeasurableSpace τ.Pt := ⊤

instance : MeasurableSingletonClass (Y4 τ) := ⟨fun _ => trivial⟩

instance : MeasurableSingletonClass (Tab τ) := ⟨fun _ => trivial⟩

instance : MeasurableSingletonClass τ.G := ⟨fun _ => trivial⟩

instance : MeasurableSingletonClass τ.Ct := ⟨fun _ => trivial⟩

instance : MeasurableSingletonClass (Aux τ) := ⟨fun _ => trivial⟩

instance : MeasurableSingletonClass (Rec τ) := ⟨fun _ => trivial⟩

/-- A map to distributions on a countable space, as a kernel. -/
noncomputable def pmfK {A B : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (f : A → PMF B) : Kernel A B :=
  ⟨fun a => (f a).toMeasure, measurable_of_countable _⟩

instance {A B : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B] (f : A → PMF B) : IsMarkovKernel (pmfK f) :=
  ⟨fun a => by change IsProbabilityMeasure (f a).toMeasure; infer_instance⟩

/-- The widths: `α` for rounding, `sb` for the nonces, `pi` for the key, `a` for the MLWE secret and `sm` for the rest of the key.
The matrix must smooth at the widths `sL`, with error `ε`. -/
structure Wid (τ : Ty) where
  α : ℝ
  sb : τ.Kc → τ.κ → ℝ
  pi : τ.κ → ℝ
  a : τ.κ → ℝ
  sm : τ.κ → ℝ
  nL : ℕ
  sL : Fin nL → τ.κ → ℝ
  ε : ℝ

variable (P : Par τ) (𝒜 : Adv τ) (L : Led P) (w : Wid τ)

/-- The largest charge of one opening. -/
def Led.β {P : Par τ} (L : Led P) : ℝ := L.wS * L.Bc

/-- The whole budget, with room for the draws of the simulator. -/
noncomputable def Led.B {P : Par τ} (L : Led P) : ℝ := L.B0 + 9 * L.β

/-- The class allows the number of signers. -/
def Par.okCt (ct : τ.Ct) : Prop := P.allowed ct.kc ct.2.1.card

/-- The covariance of the hint of a session. -/
noncomputable def Led.Γ {P : Par τ} (L : Led P) (ct : τ.Ct) : Matrix τ.κ τ.κ ℝ :=
  diagonal fun i => if P.okCt ct then L.s0 i ^ 2 / L.wgt ct else 1

/-- The width of the summed nonce of a session. -/
noncomputable def Wid.sR (ct : τ.Ct) : τ.κ → ℝ :=
  fun i => if P.okCt ct then √(P.he ct : ℝ) * w.sb ct.kc i else w.α + 1

/-- The clock: the information in all hints that count. -/
noncomputable def Led.Tm {P : Par τ} (L : Led P) (y : Y4 τ) : Matrix τ.κ τ.κ ℝ :=
  ∑ ct, (if y.cnt ct then L.wgt ct else 0) • L.gram (y.rcd ct).1

/-- The width of the one noisy copy. -/
noncomputable def Led.sg {P : Par τ} (L : Led P) : τ.κ → ℝ := fun i => L.s0 i / √L.B

/-- The conditions on the widths that hold for every matrix. -/
structure Hyp : Prop where
  sound : L.Sound
  α_ge : 1 ≤ w.α
  sb_pos : ∀ kc i, 0 < w.sb kc i
  Dm_eq : ∀ kc g, 1 ≤ g → (P.Dm kc g).toMeasure = D (fun i => √(g : ℝ) * w.sb kc i) 0
  Dk_eq : P.Dk.toMeasure = D w.pi 0
  room : ∀ ct, P.okCt ct → ∀ i, L.s0 i ^ 2 / L.wgt ct + w.α ^ 2 ≤ P.he ct * w.sb ct.kc i ^ 2
  smooth : ∀ ct, P.okCt ct → P.isSel ct → ∃ l, ∀ i,
    w.sL l i ^ 2 + (1 / 10) * (L.s0 i ^ 2 / L.wgt ct) ≤ P.he ct * w.sb ct.kc i ^ 2
  widths : ∀ i, Rounded.Widths (w.pi i) (L.sg i) (w.a i) (w.sm i)
  sm_ge : ∀ i, w.α ≤ w.sm i

/-- The product of the challenge and the key vector. -/
noncomputable def Par.cGO (r : Rec τ) : τ.G := match r.1 with | none => 0 | some c => P.cG c r.2.1

/-- The session that the next query names. -/
noncomputable def Y4.slot [Nonempty τ.Salt] (y : Y4 τ) : τ.Ct :=
  ((y.addr 𝒜).map Prod.snd).getD
    (((𝒜.out y.b.view).1, P.cls (Classical.arbitrary _), Classical.arbitrary _), ∅,
      fun _ => Classical.arbitrary _)

variable {P L w}

/-- How the hint machine reads its ledger and its stored hints from the state of the game. -/
noncomputable def layout (H : Hyp P L w) : Layout τ.κ τ.κ (X4 τ) τ.Z (Rec τ) τ.G τ.Ct where
  P x := L.B • L.W0 - L.Tm x.1
  hP := fun _ _ => measurable_of_countable _
  item :=
    { C := fun r => (P.CzO r.1).map (Int.cast : ℤ → ℝ)
      Γ := fun r => L.Γ r.2.2
      hC := fun _ _ => measurable_of_countable _
      hΓ := fun _ _ => measurable_of_countable _
      K := ⟨fun p => drawK w.α (w.sR P p.1.2.2) (L.Γ p.1.2.2) p.2,
        measurable_from_prod_countable_right fun r =>
          (drawK w.α (w.sR P r.2.2) (L.Γ r.2.2)).measurable⟩
      markov := ⟨fun p => by
        have := isMarkovKernel_drawK (α := w.α) (by linarith [H.α_ge]) (w.sR P p.1.2.2) (L.Γ p.1.2.2)
        change IsProbabilityMeasure (drawK w.α (w.sR P p.1.2.2) (L.Γ p.1.2.2) p.2)
        infer_instance⟩ }
  π p := P.Abar p.2 - P.cGO p.1
  hπ := measurable_of_countable _
  dflt := (0, 0)
  live j x := x.1.live j
  hlive _ := (Set.to_countable _).measurableSet
  record j x := (((x.1.rcd j).1, x.1.b.view.1.1, j), (x.1.rcd j).2)
  hrecord _ := measurable_of_countable _

variable (L) [Nonempty τ.Salt]

/-- The coins of a draw are uniform, but a flat session fixes its candidate. -/
noncomputable def auxLaw (P : Par τ) (𝒜 : Adv τ) (y : Y4 τ) : PMF (Aux τ) :=
  if P.isSel (y.slot P 𝒜) then unif (Aux τ) else (unif (Fin τ.K2 → τ.CT)).map fun cts =>
    (P.Pick (y.slot P 𝒜) y.b.view.1.1 0 fun j => P.SIB (cts j), cts)

/-- One query of the adversary as one call of the hint machine. -/
noncomputable def call : Call τ.κ (Fin 0) (X4 τ) (Aux τ) τ.Z (Rec τ) τ.G τ.Ct where
  op x := x.1.op P 𝒜
  hop := measurable_of_countable _
  slot x := x.1.slot P 𝒜
  hslot := measurable_of_countable _
  hint :=
    { C := fun _ => 0
      Γ := fun _ => 1
      hC := MeasM.const _
      hΓ := MeasM.const _
      K := (pmfK (plainX P 𝒜)).comap Prod.fst measurable_fst
      markov := inferInstance }
  mu := pmfK fun x => auxLaw P 𝒜 x.1
  markov_mu := inferInstance
  mkRec p := (p.1.1.chal P L.fit (p.1.1.slot P 𝒜) p.2.1 p.2.2, p.1.1.b.view.1.1, p.1.1.slot P 𝒜)
  hmkRec := measurable_of_countable _
  acc := ⟨fun p => match p.1.1.1.addr 𝒜 with
      | some (i, ct) =>
          if ¬ P.isSel ct ∨ p.1.1.1.pick P i ct p.1.2.2 p.2 = p.1.2.1 then 1 else 0
      | none => 0, measurable_of_countable _, fun p => by
        split
        · split_ifs <;> simp
        · simp⟩
  afterOpen := Kernel.deterministic (fun p => match p.1.1.1.addr 𝒜 with
      | some (i, ct) =>
          (p.1.1.1.afterOpen P i ct (p.1.1.1.chal P L.fit ct p.1.2.1 p.1.2.2) p.1.2.2 p.2, p.1.1.2)
      | none => p.1.1) (measurable_of_countable _)
  afterReveal := Kernel.deterministic (fun p => (p.1.1.afterReveal P 𝒜 p.2, p.1.2))
    (measurable_of_countable _)
  afterWithdraw := Kernel.deterministic (fun x => (x.1.afterWithdraw P 𝒜, x.2))
    (measurable_of_countable _)
  markov_open := inferInstance
  markov_reveal := inferInstance
  markov_withdraw := inferInstance

variable {L}

/-- The noisy copy, scaled by its inverse covariance. -/
noncomputable def Led.V0 {P : Par τ} (L : Led P) (h : τ.κ → ℝ) : E τ.κ :=
  mv (L.B • L.W0) (WithLp.toLp 2 h)

/-- The states in which the adversary has forged. -/
def WinX (P : Par τ) (𝒜 : Adv τ) : Set (X4 τ) := {x | Win P 𝒜 x.1.b.view}

/-- A solver that reads a hash: its start from a target, the points that it asks, its step given the values, and its output. -/
structure Solver (τ : Ty) (Y : Type) [MeasurableSpace Y] where
  init : τ.G → Measure Y
  prob : ∀ t, IsProbabilityMeasure (init t)
  ask : Y → Set τ.Pt
  hask : Measurable ask
  upd : (τ.Pt → τ.CT) → Kernel Y Y
  markov : ∀ g, IsMarkovKernel (upd g)
  out : Y → τ.Pt × τ.Z
  hout : Measurable out

/-- The hidden state of the simulator: the stored hints and what is left of the copy. -/
abbrev Hid (τ : Ty) := (τ.Ct → E τ.κ × τ.Z) × E τ.κ

/-- The solver for one matrix with no cap on the draws. -/
noncomputable def B2 (H : Hyp P L w) (sol : τ.G → τ.Sig → τ.Z) : Solver τ (Y4 τ × Hid τ) where
  init t := ((((startX P t).map Prod.fst).toMeasure).prod
    ((Rounded.simLaw L.sg w.a w.sm).map Prod.snd)).map fun p => (p.1, (fun _ => (0, 0), L.V0 p.2))
  prob t := by
    have hsm : ∀ i, 0 < w.sm i := fun i => (H.widths i).sm_pos
    have := Rounded.isMarkov_draw hsm
    have : IsProbabilityMeasure (Rounded.ejLaw w.a w.sm) := by unfold Rounded.ejLaw; infer_instance
    have : IsProbabilityMeasure (Rounded.simLaw L.sg w.a w.sm) :=
      (Measure.isProbabilityMeasure_map_iff (Rounded.measurable_sim L.sg w.a).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure ((Rounded.simLaw L.sg w.a w.sm).map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
    refine (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable ?_)).2 inferInstance
    unfold Led.V0; fun_prop
  ask p := if p.1.op P 𝒜 = 0 then p.1.ask P 𝒜 else ∅
  hask := (measurable_of_countable fun y : Y4 τ => if y.op P 𝒜 = 0 then y.ask P 𝒜 else ∅).comp
    measurable_fst
  upd g := Kernel.piecewise (s := {p : Y4 τ × Hid τ | p.1.op P 𝒜 = 0})
    (measurable_fst (Set.to_countable {y : Y4 τ | y.op P 𝒜 = 0}).measurableSet)
    (pmfK (fun y : Y4 τ => y.plain P 𝒜 g) ∥ₖ Kernel.id)
    ((((call 𝒜 L).sim (layout H)).comap (fun p : Y4 τ × Hid τ => ((p.1, fun _ => none), p.2))
      (by fun_prop)).map fun q => (q.1.1, q.2))
  markov g := by
    have : IsMarkovKernel ((((call 𝒜 L).sim (layout H)).comap
        (fun p : Y4 τ × Hid τ => (((p.1, fun _ => none) : X4 τ), p.2)) (by fun_prop)).map
        fun q => (q.1.1, q.2)) := Kernel.IsMarkovKernel.map _ (by fun_prop)
    infer_instance
  out p := let f := 𝒜.out p.1.b.view; let t := p.1.b.view.1.1; ((f.1, P.w1Of t f.2), sol t f.2)
  hout := (measurable_of_countable fun y : Y4 τ => ((((𝒜.out y.b.view).1,
    P.w1Of y.b.view.1.1 (𝒜.out y.b.view).2), sol y.b.view.1.1 (𝒜.out y.b.view).2) : τ.Pt × τ.Z)).comp
      measurable_fst

end Whiteout.General
