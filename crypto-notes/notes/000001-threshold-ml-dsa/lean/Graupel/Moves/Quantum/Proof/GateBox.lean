import Graupel.Adaptive.Quantum.Proof.Gates
import Graupel.Moves.Proof.GateBound
import Graupel.Moves.Quantum.Proof.LowerPlan
/-! # The gate with values given at any time, against calls in superposition -/
noncomputable section
namespace Graupel.Falls.Gate.Given
open Classical Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Layer Nothing Gains onBelow)

/-- The caller of the games on hidden keys, as a layer. -/
def layer : Layer Unit Call.Reply Bool Unit (Keyed.Call.Reply (N := Key) (fun _ : Rest => Opener) may) Bool :=
  ⟨Mid, Empty, Nothing, fun e => e.elim, fun _ => pure ((), .start, fun _ => none), fun x m => up (middle x m),
    fun b m => pure (b && !m.1.bad)⟩
theorem run_layer (B : Caller Call.Reply) : layer.run B = caller B := funext fun _ => by
  have all (p : Prog Call Call.Reply Bool) : ∀ m, p.serve layer.host m = up (p.serve middle m) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw d k ih => exact fun m => congrArg _ (funext fun b => ih b m)
    | ask x k ih =>
      intro m
      show up (middle x m) >>= (fun r => (k r.1).serve layer.host r.2) = up (middle x m >>= fun r => (k r.1).serve middle r.2)
      exact (congrArg _ (funext fun r : x.Reply × Mid => ih r.1 r.2)).trans (Common.via_bind ..).symm
  refine Eq.trans ?_ (aside_up layer.ν (caller B ()))
  show aside layer.ν ((B ()).serve layer.host ((.start, fun _ => none) : Mid) >>= fun r => layer.last r.1 r.2) = _
  exact congrArg (aside layer.ν) ((congrArg (· >>= fun r => layer.last r.1 r.2) (all _ _)).trans (Common.via_map ..).symm)
theorem layer_profile : layer.Profile (onBelow Gate.Call.isAsk) asks id := by
  rintro (x | v) s hx
  swap; · cases hx
  cases x <;> try cases hx
  exact ⟨call (Sum.inl (Keyed.Call.ask ..)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem layer_own {B : Caller Call.Reply} {k : ℕ} (h : Law.Calls (onBelow Gate.Call.isSend) (B ()) k) :
    layer.Own (onBelow Gate.Call.isAsk) (onBelow asks) B (56 * k) := by
  have step (y s) (n : ¬ onBelow Gate.Call.isAsk y) : Law.Calls (onBelow asks) (layer.host y s) (56 * (onBelow Gate.Call.isSend y).toNat) := by
    rcases y with x | v
    swap; · trivial
    have c := calls_up (calls_mid x s)
    rwa [show x.isAsk = false from Bool.eq_false_iff.2 n, Bool.toNat_false, zero_add] at c
  have mine (p : Prog Call Call.Reply Bool) : ∀ s k, Law.Calls (onBelow Gate.Call.isSend) p k →
      layer.Mine (onBelow Gate.Call.isAsk) (onBelow asks) p s (56 * k) := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw d f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      intro s k u
      by_cases hx : onBelow Gate.Call.isAsk x = true
      · exact (if_pos hx).mpr fun r => ih r s k (Law.calls_mono (u.2 r) (Nat.sub_le ..))
      · have u1 := u.1
        exact (if_neg hx).mpr (Law.spends_of_calls (step x s hx) (by omega) fun r m l => Pass.mine_mono (ih r.1 r.2 _ (u.2 _)) (by omega))
  exact fun _ => mine _ _ _ h
/-- A key is hidden until its last value is shown, for a caller with gains, also if values are given at any time. -/
theorem _root_.Graupel.Reshare.Moves.Wide.Steady.gateBox : Reshare.Moves.Wide.Steady.GateBox := fun B v k _ a b => by
  have g := (Pass.passes _ _ _ _ _ _ _ _ layer _ _ _ layer_profile).1 ⟨(.start, fun _ => none)⟩ B v _ (layer_own b) a
  rw [run_layer] at g
  have h := keysApart Key Handle Rest (fun _ => Opener) may (fun _ => unif Opener) (caller B) (v.under id (56 * k))
    (fun _ _ _ u v => u.trans v.symm) (by convert g using 2 with x; cases x <;> rfl)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [Gains.under, id, zero_add, one_mul, c] at h
  exact (Real.sqrt_le_sqrt (early_le B)).trans (h.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (late_le B) _)) _))
end Graupel.Falls.Gate.Given
