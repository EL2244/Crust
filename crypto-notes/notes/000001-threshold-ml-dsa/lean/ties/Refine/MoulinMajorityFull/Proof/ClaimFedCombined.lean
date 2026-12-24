import Common.Hops.Proof.ToolsHold
import Refine.MoulinMajorityFull.Proof.ClaimStopsSharp
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Proof.Packed.SizeForms
/-! # The game beside the code, with the verdict of the combined game

The events of level 0 that the state of the steps decides (MoulinMajority.OnBytes.lost) hold neither unequal pair keys nor a
mismatch of names and numbers of stored shares. The combined game adds both in its last step. A verdict on code can
hold through these alone, as when the shares of one run are stored under two names, so the claims read this last step.
It changes no state, point or move, so the count of points and the bound on stops hold as before.
transfer_besideCombined bounds the chance on code by the chance of this game for the relay's attacker, plus stops and
clashes. -/
open Common.Hop MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type}

section
variable {Q' Q'' σ Z Z₀ : Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
def innerOf (host : (x : Q') → σ → Prog (Q'' ⊕ Z) (Two R'' V) (R' x × σ)) (V₀ : Z₀ → Type) :
    (y : Q' ⊕ Z₀) → σ → Prog (Q'' ⊕ Z₀ ⊕ Z) (Two R'' (Two V₀ V)) (Two R' V₀ y × σ)
  | .inl x, s => right (host x s)
  | .inr z, s => .ask (.inr (.inl z)) fun v => .ret (v, s)
end
theorem inner_eq_innerOf {I Q α' I' Q' α'' : Type} {R : Q → Type} {R' : Q' → Type}
    (L : Layer I R α' I' R' α'') {Z₀ : Type} (V₀ : Z₀ → Type) : L.inner V₀ = innerOf L.host V₀ := by
  funext y s; cases y <;> rfl
theorem comp_eta (k : Kit G) (out : End G → D G (Bool × Win))
    (Γ : Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G (End G)))
    (l' : LayerOutput G (End G) → Γ.σ → Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) Bool) (L : Relay G α (End G)) :
    L.comp ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _)) =
      { L.comp ((approvalLayer k out).comp Γ) with
        last := (L.comp ((approvalLayer k out).comp ({ Γ with last := l' } : Game _ _ _))).last } := by
  unfold Layer.comp
  simp only [inner_eq_innerOf]

/-- The last step of the relay above the layer of approvals above the combined game at level 0, on the state of the game
beside the code. -/
def lastCombined (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win)) :
    α → (beside k L out (lost 0)).σ →
      Prog (Empty ⊕ (beside k L out (lost 0)).Z) (Two Nothing (beside k L out (lost 0)).V) Bool :=
  (L.layer.comp ((approvalLayer k out).comp (OnBytes.game k 0))).last
def besideCombined (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win)) :
    Game (Party G → Bytes) (Move.Reply (G := G)) α :=
  { beside k L out (lost 0) with last := lastCombined k L out }
theorem besideCombined_eq (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win)) :
    besideCombined k L out = L.layer.comp ((approvalLayer k out).comp (OnBytes.game k 0)) := by
  have h : L.layer.comp ((approvalLayer k out).comp (OnBytes.game k 0)) =
      { L.layer.comp ((approvalLayer k out).comp (onBytes k (lost 0))) with
        last := (L.layer.comp ((approvalLayer k out).comp (OnBytes.game k 0))).last } :=
    comp_eta k out (onBytes k (lost 0)) (OnBytes.game k 0).last L.layer
  exact h.symm
/-- besideProg at level 0, whose event holds where lastCombined gives true with certainty at the table. -/
def besideProgCombined (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win)) : ProgFed G α :=
  { besideProg k L out (lost 0) with
    won := fun g a t => fixed (tabOf k L out (lost 0) g) (raise (lastCombined k L out a t)) true = 1 }
/-- The fed game of these programs. -/
def besideFedCombined (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win)) : Fed G α :=
  (besideProgCombined k L out).toFed

theorem besideCombined_chance (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win))
    (A : Attacker G α) :
    (besideCombined k L out).chance A = Game.chance ((approvalLayer k out).comp (OnBytes.game k 0)) (L.layer.run A) := by
  rw [besideCombined_eq]
  unfold Game.chance
  rw [Hop.run_comp]

theorem besideFedCombined_chance (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win))
    (hp : L.Passes) (g : Tables) (A : Attacker G α) :
    ((besideFedCombined k L out).play k g A).toOuterMeasure {e | (besideFedCombined k L out).won g e.1 e.2.1} ≤
      fixed (tabOf k L out (lost 0) g) ((besideCombined k L out).play A) true := by
  have hD : ((besideFed k L out (lost 0)).play k g A).map (fun e => (e.1, e.2.1)) =
      (fixed (tabOf k L out (lost 0) g) (raise ((beside k L out (lost 0)).first ()))).bind fun y =>
        lawWith (fun x t => fixed (tabOf k L out (lost 0) g) (raise ((beside k L out (lost 0)).host x t)))
          (A y.1) y.2 := by
    rw [← besideFed_first k L out (lost 0) hp g]
    refine Eq.trans ?_ (PMF.bind_bind _ _ _).symm
    unfold Fed.play
    refine (PMF.map_bind _ _ _).trans ?_
    refine congrArg _ (funext fun s => ?_)
    refine (PMF.map_bind _ _ _).trans (Eq.trans ?_ (map_bind_eq _ _ _).symm)
    refine congrArg _ (funext fun t => ?_)
    rw [PMF.map_comp]
    exact distOn_drop k L out (lost 0) g _ t.1 _ t.2
  have hG : fixed (tabOf k L out (lost 0) g) ((besideCombined k L out).play A) =
      ((fixed (tabOf k L out (lost 0) g) (raise ((beside k L out (lost 0)).first ()))).bind fun y =>
        lawWith (fun x t => fixed (tabOf k L out (lost 0) g) (raise ((beside k L out (lost 0)).host x t)))
          (A y.1) y.2).bind
        fun r => fixed (tabOf k L out (lost 0) g) (raise (lastCombined k L out r.1 r.2)) := by
    show fixed _ (Prog.bind (raise ((beside k L out (lost 0)).first ())) fun y =>
      Prog.bind ((A y.1).serve (fun x s => raise ((beside k L out (lost 0)).host x s)) y.2) fun r =>
        raise (lastCombined k L out r.1 r.2)) = _
    rw [fixed_bindP, PMF.bind_bind]
    refine congrArg _ (funext fun y => ?_)
    rw [fixed_bindP, fixed_serve]
  change ((besideFed k L out (lost 0)).play k g A).toOuterMeasure
    {e | fixed (tabOf k L out (lost 0) g) (raise (lastCombined k L out e.1 e.2.1)) true = 1} ≤ _
  rw [hG, ← hD]
  have hm := PMF.toOuterMeasure_map_apply (fun e : α × (besideFed k L out (lost 0)).σ × Bool => (e.1, e.2.1))
    ((besideFed k L out (lost 0)).play k g A)
    {r : α × (besideFed k L out (lost 0)).σ | fixed (tabOf k L out (lost 0) g) (raise (lastCombined k L out r.1 r.2)) true = 1}
  refine le_of_eq_of_le hm.symm ?_
  exact outer_le_bind (ρ := α × (besideFed k L out (lost 0)).σ) _
    (fun r => fixed (tabOf k L out (lost 0) g) (raise (lastCombined k L out r.1 r.2))) _ fun r hr => hr

def playOne (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win)) (A : Attacker G α) :
    Prog (beside k L out (lost 0)).Z (beside k L out (lost 0)).V Bool :=
  (besideCombined k L out).play A

theorem besideProgCombined_sc (k : Kit G) (L : PlainRelay G α (End G)) (out : End G → D G (Bool × Win))
    (h : (besideProg k L out (lost 0)).SourcedCounted) : (besideProgCombined k L out).SourcedCounted := by
  obtain ⟨src, Inv, hc, hs⟩ := h
  exact ⟨src, Inv, ⟨hc.ora, hc.first, hc.step⟩, ⟨hs.reads, hs.spread⟩⟩

set_option maxHeartbeats 1000000 in
theorem transfer_besideCombined (k : Kit G) (N : ℕ) (P : Program G) (r : Rest) (L : PlainRelay G α (End G))
    (out : End G → D G (Bool × Win)) {win : (g : Tables) → α → World P g → Prop} (hp : L.Passes)
    (hK : ∀ M, Reach k M → Keeps k N P r M (besideFedCombined k L out) win) (hC : (besideProgCombined k L out).SourcedCounted) :
    ∀ (A : Attacker G α) (v : Gains) M, Reach k M → v.Bounds Move.isOra A → Sends Move.isOra A M →
      chance k N P r win A ≤
        Game.chance ((approvalLayer k out).comp (OnBytes.game k 0)) (L.layer.run A) + (stops v M + clashes k) := by
  intro A v M hR hv hM
  refine transfer_of (hK M hR) A hM
    (fun d => fixed (tabOf k L out (lost 0) (Tables.of k r d)) (playOne k L out A) true)
    (measurable_beside k L out (lost 0) r _) (fun d => besideFedCombined_chance k L out hp _ A) _ _
    ENNReal.toReal_nonneg ?_ (add_nonneg (stops_nonneg v M) (clashes_nonneg k))
    (stop_boundSC k (besideProgCombined k L out) hC r A v M hv hM)
  rw [← besideCombined_chance, tools.plays.2]
  change _ = ENNReal.ofReal ((lazy (beside k L out (lost 0)).ν (playOne k L out A) fun _ => none) true).toReal
  rw [lazy_beside k L out (lost 0) r]
  refine (ENNReal.ofReal_toReal ?_).symm
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc ∫⁻ d, fixed (tabOf k L out (lost 0) (Tables.of k r d)) (playOne k L out A) true ∂Drawn.dist
      ≤ ∫⁻ _, 1 ∂Drawn.dist := lintegral_mono fun d => PMF.coe_le_one _ _
    _ = 1 := by simp only [lintegral_const, one_mul, Drawn.dist]; exact measure_univ
end Refine.MoulinMajorityFull
