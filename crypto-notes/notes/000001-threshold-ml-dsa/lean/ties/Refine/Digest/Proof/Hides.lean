import Aggregate.Proof.Concrete
import Aggregate.Proof.Faithful
import Refine.Digest.Proof.Binds

/-! # The code's scheme hides as the model's does, so the bounds on aggregates hold for it -/

noncomputable section
namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest Common Classical
open Aggregate (moduleDigest)

variable {Addr : Type}

/-- A table of bytes and a table of draws give one another. -/
def tables : (Addr → StreamBytes) ≃ (Addr → Stream) := .piCongrRight fun _ => streamDraws

/-- Two draws have one law if a bijection joins them once each has a further coin that it does not read. -/
theorem bind_padded {α β γ δ ζ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    [Fintype δ] [Nonempty δ] (e : α × γ ≃ β × δ) {f : α → PMF ζ} {g : β → PMF ζ} (h : ∀ z, f z.1 = g (e z).1) :
    (PMF.uniformOfFintype α).bind f = (PMF.uniformOfFintype β).bind g := by
  have a := bind_uniform_pair fun (a : α) (_ : γ) => f a
  have b := bind_uniform_pair fun (b : β) (_ : δ) => g b
  simp only [PMF.bind_const] at a b
  rw [a, b, ← bind_uniform_equiv e]
  exact congrArg _ (funext h)

/-- The code's coins with a spare matrix, against the model's coins with a spare lower block. The spare matrix is
written into the stream, and the matrix that stood there gives the upper block. -/
def swapCoins : ((Fin 2048 → Fin 256) × (Addr → AddressCoins)) × (Addr → KeyMatrix) ≃
    (((Fin 2048 → Fin 256) × (Addr → Matrix (Fin 16) (Fin 2) RP × (Fin 1536 → Fin 256))) × (Addr → Stream)) ×
      (Addr → Matrix (Fin 2) (Fin 2) RP) where
  toFun w := (((w.1.1, fun α => ((exchange (streamDraws (w.1.2 α).1, w.2 α)).2.toRows₁, (w.1.2 α).2)),
    fun α => (exchange (streamDraws (w.1.2 α).1, w.2 α)).1), fun α => (exchange (streamDraws (w.1.2 α).1, w.2 α)).2.toRows₂)
  invFun v := ((v.1.1.1, fun α => (streamDraws.symm (exchange (v.1.2 α, .fromRows (v.1.1.2 α).1 (v.2 α))).1, (v.1.1.2 α).2)),
    fun α => (exchange (v.1.2 α, .fromRows (v.1.1.2 α).1 (v.2 α))).2)
  left_inv w := by
    simp only [Matrix.fromRows_toRows, Prod.mk.eta, exchange_involutive _, Equiv.symm_apply_apply]
  right_inv v := by
    simp only [Equiv.apply_symm_apply, Prod.mk.eta, exchange_involutive _, Matrix.toRows₁_fromRows,
      Matrix.toRows₂_fromRows]

theorem plant_exchange (f : KeyMatrix → KeyMatrix) (x : Stream) (H : KeyMatrix) :
    plant x (f ((matrixOf x).getD 0)) = plant (exchange (x, H)).1 (f (exchange (x, H)).2) := by
  simp only [exchange, plant_plant]
  cases h : matrixOf x with
  | none => rw [plant_none h, plant_none h]
  | some G => rfl

variable [Fintype Addr]

/-- The code's planted table, read as draws, has the law of the model's. -/
theorem world_law : (codeDigest Addr).world.map (fun w => tableOf w.2) = (moduleDigest Addr).world.map Prod.snd := by
  have code : (codeDigest Addr).world = ((PMF.uniformOfFintype (Fin 2048 → Fin 256)).bind fun c =>
      (PMF.uniformOfFintype (Addr → AddressCoins)).bind fun z =>
        PMF.pure (keyOf c, fun α => programmed (keyOf c) false (z α)) :
      PMF (trapdoor.Trapdoor × (Addr → StreamBytes))) := rfl
  have model : (moduleDigest Addr).world = ((world Addr).bind fun w =>
      (PMF.uniformOfFintype (Addr → Stream)).bind fun x => PMF.pure (w.1, fun α => plant (x α) (w.2 α)) :
      PMF (Trapdoor × (Addr → Stream))) := rfl
  rw [code, model, ← codeWorld_eq, codeWorld, PMF.bind_map]
  simp only [Function.comp_def]
  rw [bind_uniform_pair, bind_uniform_pair]
  refine (PMF.map_bind _ _ _).trans (Eq.trans ?_ (PMF.map_bind _ _ _).symm)
  refine bind_padded (swapCoins (Addr := Addr)) fun z => (PMF.pure_map _ _).trans (Eq.trans ?_ (PMF.pure_map _ _).symm)
  refine congrArg _ (funext fun α => ?_)
  have h := (programmed_draws (keyOf_holds z.1.1) false (z.1.2 α)).trans (plant_exchange _ _ (z.2 α))
  simp only [encrypted, mark, Bool.false_eq_true, if_false, add_zero] at h
  simp only [tableOf, swapCoins, Equiv.coe_fn_mk]
  exact h

/-- Two draws whose images agree give each test the same chance. -/
theorem chance_draw {α β γ : Type} {μ : PMF α} {ν : PMF β} {f : α → γ} {g : β → γ} (h : μ.map f = ν.map g)
    (test : γ → Aggregate.Closed Prop) :
    Aggregate.chance (Prog.draw μ fun a => test (f a)) = Aggregate.chance (Prog.draw ν fun b => test (g b)) := by
  have e := congrArg (fun p : PMF γ => p.bind fun c => Env.closed.law (test c)) h
  simp only [PMF.bind_map, Function.comp_def] at e
  rw [Aggregate.chance, Aggregate.chance, Env.Pr, Env.Pr, Aggregate.law_draw_eq, Aggregate.law_draw_eq, e]

theorem hides : Hides Addr := by
  intro test
  have real := chance_draw (world_law (Addr := Addr)) fun T => test fun α => streamDraws.symm (T α)
  have ideal := chance_draw (μ := PMF.uniformOfFintype (Addr → StreamBytes)) (ν := PMF.uniformOfFintype (Addr → Stream))
    (f := tableOf) (g := id) ((uniform_map_equiv tables).trans (PMF.map_id _).symm)
    fun T => test fun α => streamDraws.symm (T α)
  have back (T : Addr → StreamBytes) : test T = test fun α => streamDraws.symm (tableOf T α) :=
    congrArg test (funext fun α => (streamDraws.symm_apply_apply _).symm)
  have model := Aggregate.moduleHides_proof (Addr := Addr) fun T => test fun α => streamDraws.symm (T α)
  refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (Eq.trans ?_ real) (Eq.trans ?_ ideal))) model
  · exact congrArg (fun k => Aggregate.chance (Prog.draw (codeDigest Addr).world k)) (funext fun w => back w.2)
  · exact congrArg (fun k => Aggregate.chance (Prog.draw (PMF.uniformOfFintype (Addr → StreamBytes)) k)) (funext back)

variable (X : Fips204.Xof) (b : Fips204.Bound) (U n : ℕ) (ε : ℕ → ℝ)

open Aggregate Aggregate.Form in
theorem twoLayerBound : TwoLayerBound Addr X b U n ε := by
  intro addr F A hplace hext hA
  have h1 := (Proof.twoLayer A.machine : TwoLayer (mldsa65 X b) Addr (codeDigest Addr) F U A.machine) addr hplace
  have h2 := (Proof.extraction : Aggregate.Extraction (mldsa65 X b) Addr (codeDigest Addr) F U) A n ε hext hA
  dsimp only at h1 ⊢
  refine h1.trans (add_le_add h2 (sum_le_sum fun u _ => ?_))
  gcongr
  all_goals first | exact hides _ | exact le_rfl

open Aggregate Aggregate.Form in
theorem byPositionBound : ByPositionBound Addr X b U n ε := by
  intro F A hext hA
  have h1 := (Proof.byPosition A.machine : ByPosition (mldsa65 X b) Addr (codeDigest Addr) F U A.machine)
  have h2 := (Proof.extraction : Aggregate.Extraction (mldsa65 X b) Addr (codeDigest Addr) F U) A n ε hext hA
  refine h1.trans (add_le_add h2 (sum_le_sum fun α _ => ?_))
  gcongr
  exact hides _

open Aggregate Aggregate.Form in
theorem innerBound : InnerBound Addr X b := by
  refine fun F => ⟨fun hf Z => le_antisymm ?_ ENNReal.toReal_nonneg, fun L Z hf => ?_⟩
  · simpa only [wide_top] using
      (Proof.innerEmpty : InnerEmpty (mldsa65 X b) Addr (codeDigest Addr) F) ⊤ binds hf Z
  · simpa only [wide_top, zero_add] using
      (Proof.meaning : Meaning (mldsa65 X b) Addr (codeDigest Addr) F) L Z ⊤ binds hf

end Refine.Digest
