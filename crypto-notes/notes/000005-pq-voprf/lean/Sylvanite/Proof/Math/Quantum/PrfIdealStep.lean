import Sylvanite.Proof.Math.Quantum.PrfMid
import Sylvanite.Proof.Math.Final.OmuCache
import Sylvanite.Proof.Math.Final.LawsSim
/-! One call of a slim adversary in game R4 and in the ideal world. -/
open ENNReal
namespace Sylvanite.Final.QPrf
open Quantum Suite Suite.QPrf Model Function Bridge
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {u : ℕ}
  {X : QExtractor C N u} (V : Par C N u) {M : Reg (TQ C N)} (hX : X.Physical)
  (ks : List (Made C N)) (Z zo : Outs (C.suite N) u) (H : ∀ q, R₂ C N q) {α β : Type}

abbrev KetT (T : Setting C N) (X : QExtractor C N u) (M : Reg (TQ C N)) :=
  Ket (reg₅ T u (X.reg (regV T M))).W

/-- A program before the extractor, in game R4. -/
noncomputable def runL (c : PV T M (OW C N) α) (s : Back X) (ψ : KetT T X M) :=
  (mid T X V ks c s).run (h4 (mixZ ks Z zo) H _) (ψ, ())

/-- The same in the ideal world. -/
noncomputable def runR (b : Book) (cs : List ℕ) (c : P₅ T u (X.reg (regV T M)) α) (ψ : KetT T X M)
    (f : Fn) := runI (tsch T) (reg₅ T u _) H b cs c ψ f (tape T Z)

abbrev SL (T : Setting C N) (X : QExtractor C N u) (M : Reg (TQ C N)) := Tabs T × Back X × KetT T X M
abbrev SR (T : Setting C N) (X : QExtractor C N u) (M : Reg (TQ C N)) :=
  (Book × (State T X × KetT T X M) × Fn) × Table

noncomputable def stepL (x : (Op (TR C N) M ⊕ TQ C N) ⊕ Srv) (s : SL T X M) :
    PMF (SumR (SumR OpR (TR C N)) (Srv.Ans ℕ) x × SL T X M) :=
  (runL V ks Z zo H (pre T V ks (secs u ks) x s.1) s.2.1 s.2.2).map fun o =>
    (o.1.1.1, o.1.1.2, o.1.2, o.2.1)

noncomputable def stepR (x : (Op (TR C N) M ⊕ TQ C N) ⊕ Srv) (s : SR T X M) :
    PMF (SumR (SumR OpR (TR C N)) (Srv.Ans ℕ) x × SR T X M) :=
  compose ((tsch T).idealStepO (prfSim T X V M hX).simulator) (fixFn (tsch T) H) x s

/-- The books agree with the server of game R4. -/
structure Books (b : Book) (cs : List ℕ) (s : St (C.suite N) u) (f : Fn) : Prop where
  cor : CorOk ks cs s
  sub : ∀ i ∈ cs, i ∈ b.corrupt
  keys : u ≤ b.keys
  paid : ∀ g, paid f g ≤ b.cnt g.1 g.2 * P.nMain
  seen : ∀ (j : Fin u) t (ct : (C.suite N).P.Ct),
    (j.1, T.W.tag t, Params.Ct.enc (P := P) ct) ∈ b.seen → (s.seen.lookup ((j, t), ct)).isSome

structure InStep (s : SL T X M) (s' : SR T X M) : Prop where
  hks : s'.1.2.1.1.ks = ks
  hzo : s'.1.2.1.1.zo = zo
  tabs : s'.1.2.1.1.tabs = s.1
  back : s'.1.2.1.1.back = s.2.1
  ket : s'.1.2.1.2 = s.2.2
  htape : s'.2 = tape T Z
  books : Books (T := T) ks s'.1.1 s'.1.2.1.1.cs s.2.1.2.1 s'.1.2.2

variable {V ks Z zo H}

theorem runL_bind (c : PV T M (OW C N) α) (k : α → PV T M (OW C N) β) (s : Back X) (ψ) :
    runL V ks Z zo H (c >>= k) s ψ =
      (runL V ks Z zo H c s ψ).bind fun o => runL V ks Z zo H (k o.1.1) o.1.2 o.2.1 := by
  simp only [runL, mid_bind, run_bind]

theorem runL_map (c : PV T M (OW C N) α) (g : α → β) (s : Back X) (ψ) :
    runL V ks Z zo H (g <$> c) s ψ =
      (runL V ks Z zo H c s ψ).map fun o => ((g o.1.1, o.1.2), o.2) := by
  simp only [runL, mid_map, run_map]

theorem simStep_srv (b : Book) (q : SimQ) (σ : State T X) (ψ : KetT T X M) (f) :
    ((tsch T).simStepO (prfSim T X V M hX).simulator b (.inr q) ((σ, ψ), f)).run
      (fixFn (tsch T) H) (tape T Z) = (runR Z H b σ.cs (simCall T X V q σ) ψ f).map fun o =>
        ((o.1.1.1.1, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) :=
  simStepO_srv _ H b (prfSim T X V M hX) q σ ψ f _

theorem born_compE {W Z W' Z' W'' : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Fintype W'] [DecidableEq W'] [Fintype Z'] [DecidableEq Z'] [Fintype W''] [DecidableEq W'']
    (e : W' ≃ W × Z) (e' : W'' ≃ W' × Z') (I : Instr W) (ψ) :
    (I.onLeft (compE e e')).born ψ = ((I.onLeft e).onLeft e').born ψ := by
  simp only [Instr.born, Instr.onLeft, onLeft_compE]

theorem simStep_hash (b : Book) (x : Op (TR C N) M ⊕ TQ C N) (σ : State T X) (ψ : KetT T X M) (f) :
    ((tsch T).simStepO (prfSim T X V M hX).simulator b (.inl x) ((σ, ψ), f)).run
      (fixFn (tsch T) H) (tape T Z) = (runR Z H b σ.cs (σ.hash V x) ψ f).map fun o =>
        ((o.1.1.1.1, (o.1.1.1.2, o.1.1.2), o.1.2), o.2) := by
  rcases x with (I | q) | q
  · have e := @born_compE _ _ _ (Anc u _) _ _ _ _ _ _ _ _ _ (reg₂ u _).fin (reg₂ u _).dec
      (hX.e (regV T M)) (e₂ u (X.reg (regV T M))) I ψ
    refine (simStepO_act _ H b (prfSim T X V M hX) I σ ψ f _ rfl).trans
      ((congrArg (PMF.map _) e).trans ?_)
    have h : σ.hash V (.inl (.act I)) = (fun j : Fin I.n => (j, σ)) <$> op₅ T (.act (@Instr.onLeft _
        (Anc u (X.reg (regV T M))) _ _ _ _ _ (reg₂ u _).fin (reg₂ u _).dec (e₂ u _)
        (I.onLeft (hX.e (regV T M))))) := by
      unfold State.hash State.run
      rw [mid_act hX]; rfl
    rw [h, runR]
    erw [runI_map, runI_act]
    symm
    refine (congrArg _ (PMF.map_comp _ _ _)).trans ((PMF.map_comp _ _ _).trans ?_)
    rfl
  · refine (simStepO_query _ H b (prfSim T X V M hX) q σ ψ f _).trans ?_
    refine (congrArg (PMF.map _) (runI_map (tsch T) (reg₅ T u _) H b σ.cs
      (σ.hash V (.inl (.query q))) Prod.snd ψ f _)).trans ?_
    exact PMF.map_comp _ _ _
  · exact simStepO_hash _ H b (prfSim T X V M hX) q σ ψ f _

variable {dl cm : ℕ → ℕ → ℝ≥0∞} {Rel} (hS : X.Sound Rel dl cm)

/-- What a program of the simulator leaves, against the same program in game R4. -/
def Same (σ : State T X) (Φ : α × Back X → Fn → Prop) (o : (α × Back X) × KetT T X M × Unit)
    (o' : (((α × State T X) × KetT T X M) × Fn) × Table) : Prop :=
  o'.1.1 = ((o.1.1, { σ with back := o.1.2 }), o.2.1) ∧ o'.2 = tape T Z ∧ Φ o.1 o'.1.2

theorem lift_fine {b cs} (hc : ∀ i ∈ cs, i ∈ b.corrupt) {σ : State T X} (h₁ : σ.ks = ks)
    (h₂ : σ.zo = zo) {c : PV T M (OW C N) α} {f Φ}
    (h : Fine T ks Z zo H b cs (mid T X V ks c σ.back) f Φ) (ψ) :
    Lift (Same (Z := Z) σ Φ) 0 (runL V ks Z zo H c σ.back ψ) (runR Z H b cs (σ.run V c) ψ f) := by
  subst h₁ h₂
  unfold runR State.run
  rw [runI_map]
  refine Lift.map_right ((h.lift hc ψ).mono ?_ le_rfl)
  rintro ⟨a, φ, u⟩ ⟨⟨⟨a', φ'⟩, f'⟩, L⟩ ⟨e, h⟩
  cases e
  exact ⟨rfl, h⟩

include hS in
theorem lift_noP {b cs} {σ : State T X} {f} (hb : Books (T := T) ks b cs σ.back.2.1 f)
    (h₁ : σ.ks = ks) (h₂ : σ.zo = zo) {c : PV T M (OW C N) α} (h : c.Cost (weight 0 wP) 0) (ψ) :
    Lift (Same (Z := Z) σ fun o f' => o.2.2.1 = σ.back.2.1 ∧ f' = f) 0
      (runL V ks Z zo H c σ.back ψ) (runR Z H b cs (σ.run V c) ψ f) :=
  lift_fine hb.sub h₁ h₂ (.map (fine_sim (cost_noP hS h _ _) hb.cor hb.sub)) ψ

end Sylvanite.Final.QPrf
