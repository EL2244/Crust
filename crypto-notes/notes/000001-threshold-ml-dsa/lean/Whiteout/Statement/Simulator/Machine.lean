import Whiteout.Hints.Frame
import Whiteout.Hints.Opening
/-! # The hint machine on one noisy copy of the secret -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
variable {X A Z Rec : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace Rec]
  [MeasurableSingletonClass Rec]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable {J : Type} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- A step that reads its data through a map. -/
noncomputable def Step.comap {H H' Y : Type} [MeasurableSpace H] [MeasurableSpace H']
    [MeasurableSpace Y] (st : Step ι κ H Y) (f : H' → H) (hf : Measurable f) : Step ι κ H' Y where
  C x := st.C (f x)
  Γ x := st.Γ (f x)
  hC := st.hC.comp hf
  hΓ := st.hΓ.comp hf
  K := st.K.comap (fun p : H' × E κ => (f p.1, p.2)) (by fun_prop)
  markov := inferInstance

/-- What all calls share: the inverse covariance `P` that is left, how a hint's matrix, covariance, rounding and commitment
follow from its record, and which slots hold a hint. -/
structure Layout (ι κ X Z Rec G J : Type) [Fintype κ] [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Rec] [MeasurableSpace G] where
  P : X → Matrix ι ι ℝ
  hP : MeasM P
  item : Step ι κ Rec Z
  π : Rec × Z → G
  hπ : Measurable π
  dflt : E κ × Z
  live : J → X → Prop
  hlive : ∀ j, MeasurableSet {x | live j x}
  record : J → X → Rec × G
  hrecord : ∀ j, Measurable (record j)

/-- One call, read from the view: its kind (0 a hint shown at once, 1 an opening, 2 a response, 3 a withdrawal), its slot, its
coins, its test of acceptance, and the new view. -/
structure Call (ι κ' X A Z Rec G J : Type) [Fintype κ'] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Z] [MeasurableSpace Rec] [MeasurableSpace G] [MeasurableSpace J] where
  op : X → Fin 4
  hop : Measurable op
  slot : X → J
  hslot : Measurable slot
  hint : Step ι κ' X X
  mu : Kernel X A
  markov_mu : IsMarkovKernel mu
  mkRec : X × A → Rec
  hmkRec : Measurable mkRec
  acc : Wt (X × A) G
  afterOpen : Kernel ((X × A) × G) X
  afterReveal : Kernel (X × Z) X
  afterWithdraw : Kernel X X
  markov_open : IsMarkovKernel afterOpen
  markov_reveal : IsMarkovKernel afterReveal
  markov_withdraw : IsMarkovKernel afterWithdraw

variable (L : Layout ι κ X Z Rec G J) (c : Call ι κ' X A Z Rec G J)

instance : IsMarkovKernel c.afterOpen := c.markov_open

instance : IsMarkovKernel c.afterReveal := c.markov_reveal

instance : IsMarkovKernel c.afterWithdraw := c.markov_withdraw

/-- The draw and the test of an opening. -/
noncomputable def Call.sel : Sel ι κ X A Z G where
  mu := c.mu
  markov := c.markov_mu
  st := L.item.comap c.mkRec c.hmkRec
  π p := L.π (c.mkRec p.1, p.2)
  hπ := L.hπ.comp ((c.hmkRec.comp measurable_fst).prodMk measurable_snd)
  acc := c.acc

/-- Draws from `D` and applies `g` to the input and the draw. -/
noncomputable def inner {S Y₀ Y : Type} [MeasurableSpace S] [MeasurableSpace Y₀] [MeasurableSpace Y]
    (D : Kernel S Y₀) (g : S × Y₀ → Y) : Kernel S Y := (Kernel.id ×ₖ D).map g

lemma inner_markov {S Y₀ Y : Type} [MeasurableSpace S] [MeasurableSpace Y₀] [MeasurableSpace Y]
    (D : Kernel S Y₀) [IsMarkovKernel D] {g : S × Y₀ → Y} (hg : Measurable g) :
    IsMarkovKernel (inner D g) := Kernel.IsMarkovKernel.map _ hg

/-- The view, the content of one slot, and the rest of the hidden state. -/
abbrev Sm (κ X Z U : Type) := X × ((E κ × Z) × U)

/-- Takes a hint out of the copy. -/
noncomputable def Call.gHintSim (q : Sm κ X Z (E ι) × E κ') : (X × E κ') × ((E κ × Z) × E ι) :=
  ((q.1.1, q.2), (q.1.2.1, q.1.2.2 - aMap (c.hint.C q.1.1) (c.hint.Γ q.1.1) q.2))

lemma Call.measurable_gHintSim : Measurable (c.gHintSim (κ := κ)) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop)
    (Measurable.sub (by fun_prop) (measurable_aMap (c.hint.hC.comp (by fun_prop))
      (c.hint.hΓ.comp (by fun_prop)) measurable_snd)))

/-- A hint that is shown at once, split off the copy. -/
noncomputable def Call.hintSim : Kernel (Sm κ X Z (E ι)) (Sm κ X Z (E ι)) :=
  (c.hint.K ∥ₖ Kernel.id) ∘ₖ inner
    ((c.hint.draw L.P L.hP).comap (fun p : Sm κ X Z (E ι) => (p.1, p.2.2)) (by fun_prop))
    c.gHintSim

/-- Shows the coins and the commitment, stores the hint and takes it out of the copy. -/
noncomputable def Call.gOpenSim (q : Sm κ X Z (E ι) × (A × (E κ × Z))) :
    ((X × A) × G) × ((E κ × Z) × E ι) :=
  ((c.sel L).shown (q.1.1, q.2), (q.2.2, ((c.sel L).dec ((q.1.1, q.1.2.2), q.2)).2))

lemma Call.measurable_gOpenSim : Measurable (c.gOpenSim L) :=
  Measurable.prodMk ((c.sel L).measurable_shown.comp (by fun_prop)) (Measurable.prodMk (by fun_prop)
    (measurable_snd.comp ((c.sel L).measurable_dec.comp (by fun_prop))))

/-- An opening, from an accepted draw. -/
noncomputable def Call.openSim : Kernel (Sm κ X Z (E ι)) (Sm κ X Z (E ι)) :=
  (c.afterOpen ∥ₖ Kernel.id) ∘ₖ inner
    (((c.sel L).openSim L.P L.hP).comap (fun p : Sm κ X Z (E ι) => (p.1, p.2.2)) (by fun_prop))
    (c.gOpenSim L)

/-- Gives the stored response and clears the slot. -/
noncomputable def Call.reveal (U : Type) [MeasurableSpace U] : Kernel (Sm κ X Z U) (Sm κ X Z U) :=
  (c.afterReveal ∥ₖ Kernel.id) ∘ₖ Kernel.deterministic
    (fun p : Sm κ X Z U => ((p.1, p.2.1.2), (L.dflt, p.2.2))) (by fun_prop)

/-- The record of the slot. -/
def Call.rc (x : X) : Rec × G := L.record (c.slot x) x

lemma Call.measurable_rc : Measurable (c.rc L) :=
  measurable_eval_at (w := fun x j => L.record j x) (Measurable.of_eval L.hrecord) c.hslot

/-- Clears the slot and gives the hint back to the copy. -/
noncomputable def Call.gWithdrawSim (p : Sm κ X Z (E ι)) : Sm κ X Z (E ι) :=
  (p.1, (L.dflt, p.2.2 + aMap (L.item.C (c.rc L p.1).1) (L.item.Γ (c.rc L p.1).1) p.2.1.1))

lemma Call.measurable_gWithdrawSim : Measurable (c.gWithdrawSim L) :=
  have h : Measurable fun p : Sm κ X Z (E ι) => (c.rc L p.1).1 :=
    measurable_fst.comp ((c.measurable_rc L).comp measurable_fst)
  Measurable.prodMk measurable_fst (Measurable.prodMk measurable_const
    (Measurable.add (by fun_prop) (measurable_aMap (L.item.hC.comp h) (L.item.hΓ.comp h)
      (by fun_prop))))

/-- A withdrawal. -/
noncomputable def Call.withdrawSim : Kernel (Sm κ X Z (E ι)) (Sm κ X Z (E ι)) :=
  (c.afterWithdraw ∥ₖ Kernel.id) ∘ₖ
    Kernel.deterministic (c.gWithdrawSim L) (c.measurable_gWithdrawSim L)

instance : IsMarkovKernel (c.hintSim L) := by
  have := inner_markov ((c.hint.draw L.P L.hP).comap (fun p : Sm κ X Z (E ι) => (p.1, p.2.2))
    (by fun_prop)) c.measurable_gHintSim
  unfold Call.hintSim; infer_instance

instance : IsMarkovKernel (c.openSim L) := by
  have := inner_markov (((c.sel L).openSim L.P L.hP).comap
    (fun p : Sm κ X Z (E ι) => (p.1, p.2.2)) (by fun_prop)) (c.measurable_gOpenSim L)
  unfold Call.openSim; infer_instance

instance (U : Type) [MeasurableSpace U] : IsMarkovKernel (c.reveal L U) := by
  unfold Call.reveal; infer_instance

instance : IsMarkovKernel (c.withdrawSim L) := by unfold Call.withdrawSim; infer_instance

/-- Picks one of four kernels by the kind of call. -/
noncomputable def select {B Y : Type} [MeasurableSpace B] [MeasurableSpace Y] (op : X → Fin 4)
    (hop : Measurable op) (T : Fin 4 → Kernel (X × B) Y) : Kernel (X × B) Y where
  toFun p := T (op p.1) p
  measurable' := measurable_eval_at (w := fun p i => T i p)
    (Measurable.of_eval fun i => (T i).measurable) (hop.comp measurable_fst)

instance {B Y : Type} [MeasurableSpace B] [MeasurableSpace Y] (op : X → Fin 4)
    (hop : Measurable op) (T : Fin 4 → Kernel (X × B) Y) [∀ i, IsMarkovKernel (T i)] :
    IsMarkovKernel (select op hop T) :=
  ⟨fun p => by change IsProbabilityMeasure (T (op p.1) p); infer_instance⟩

/-- The four kinds of call. -/
noncomputable def Call.simOps : Fin 4 → Kernel (Sm κ X Z (E ι)) (Sm κ X Z (E ι)) :=
  ![c.hintSim L, c.openSim L, c.reveal L (E ι), c.withdrawSim L]

instance (i : Fin 4) : IsMarkovKernel (c.simOps L i) := by
  fin_cases i <;> simp only [Call.simOps] <;> first | infer_instance | (simp; infer_instance)

/-- One call of the simulated hint machine. It does not read the secret. -/
noncomputable def Call.sim : Kernel (X × ((J → E κ × Z) × E ι)) (X × ((J → E κ × Z) × E ι)) :=
  liftSlot c.slot c.hslot (select c.op c.hop (c.simOps L))

instance : IsMarkovKernel (c.sim L) := by unfold Call.sim; infer_instance

end AdaptiveHints.Proof
