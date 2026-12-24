import Refine.MoulinMajorityFull.Proof.ClaimFedStep
import Refine.MoulinMajorityFull.Proof.ClaimStopsBound
/-! # The game beside the code as a fed game

The first step feeds the hosts' seeds to the draw of ML-KEM's keys. The step of a move feeds the three fresh values of
the code's call, in order, to the safe's draws of 64 bytes. Each other draw, such as the coins of ML-KEM, keeps its
distribution. Averaged over the seeds and over the three values, the steps are those of the game at that table
(besideFed_first, besideFed_step_dist). -/
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Common (Layer Game)
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

/-- Reads each oracle of the game beside the code at the matching point of the code's tables. -/
def toPoint (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool) :
    (z : (beside k L out last).Z) → Prog Point Point.Ans ((beside k L out last).V z)
  | .inl e => e.elim
  | .inr (.inl e) => e.elim
  | .inr (.inr (.inl (.inl e))) => e.elim
  | .inr (.inr (.inl (.inr (.inl e)))) => e.elim
  | .inr (.inr (.inl (.inr (.inr z)))) => Prog.ask (Sum.inl z : Point) Prog.ret
  | .inr (.inr (.inr (.inl f))) => Prog.ask (Sum.inr f : Point) Prog.ret
  | .inr (.inr (.inr (.inr e))) => e.elim
/-- The move x from the state t, with the values u in the list of the safe. -/
def fedStep (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool)
    (x : Move G) (u : Fin 3 → Sixty) (t : (beside k L out last).σ) :
    Prog (beside k L out last).Z (beside k L out last).V (x.Reply × (besideOn k L out last).σ) :=
  raise ((besideOn k L out last).host x (feedIn k L out last t (List.ofFn u)))
/-- The game beside the code as programs on the points, with the seeds fed at the first step and the three values at each
move. Its event holds where the last step gives true with certainty at the table. -/
def besideProg (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) : ProgFed G α where
  σ := (beside k L out last).σ
  first s := (fun r => r.1.2) <$> (popFeed (Party G → Dig) (raise ((beside k L out last).first ())) [s]).via (toPoint k L out last)
  step x u t := (fun r => (r.1, feedOut k L out last r.2)) <$> (fedStep k L out last x u t).via (toPoint k L out last)
  won g a t := fixed (tabOf k L out last g) (raise ((beside k L out last).last a t)) true = 1
/-- The fed game of these programs. -/
def besideFed (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) : Fed G α := (besideProg k L out last).toFed

theorem fixed_bindP {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V γ) :
    fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind' g p f
theorem fixed_toPoint (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (g : Tables) (p : Prog (beside k L out last).Z (beside k L out last).V γ) :
    fixed g.pt (p.via (toPoint k L out last)) = fixed (tabOf k L out last g) p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg p.bind (funext ih)
  | ask z f ih =>
    refine (fixed_bindP g.pt _ _).trans ?_
    rcases z with e | e | (e | e | z) | f' | e
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact (PMF.pure_bind _ _).trans (ih _)
    · exact (PMF.pure_bind _ _).trans (ih _)
    · exact e.elim
theorem tracedAt_eq {Z : Type} {V : Z → Type} (T : Type) (g : (z : Z) → V z) (p : Prog Z V γ) :
    tracedAt g p = (fedDist T g p []).map fun r => (r.1, r.2.2) := by
  induction p with
  | ret a => simp [tracedAt, fedDist, PMF.pure_map]
  | draw p f ih => rw [tracedAt, fedDist_nil_draw, PMF.map_bind]; exact congrArg p.bind (funext ih)
  | ask z f ih => simp only [tracedAt, fedDist, ih, PMF.map_comp]; rfl
theorem tracedAt_fst {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V γ) :
    (tracedAt g p).map (·.1) = fixed g p := by
  rw [tracedAt_eq Unit, PMF.map_comp]; exact fedDist_nil g p
theorem tabOf_gB (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (g : Tables) : tabOf k L out last g = gB k L out last g := by
  funext z
  rcases z with e | e | ((e | e | z) | f | e)
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · exact e.elim
  · rfl
  · rfl
  · exact e.elim

theorem besideFed_step_dist (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (g : Tables) (x : Move G) (t : (beside k L out last).σ) :
    (PMF.uniformOfFintype (Fin 3 → Sixty)).bind (fun u => ((besideFed k L out last).step g x u t).map fun r => (r.1, r.2.1)) =
      fixed (tabOf k L out last g) (raise ((beside k L out last).host x t)) := by
  have e : ∀ u, ((besideFed k L out last).step g x u t).map (fun r => (r.1, r.2.1)) =
      (fixed (ans1 (gB k L out last g)) ((besideOn k L out last).host x ((lensB k L out last).inj t (List.ofFn u)))).map
        fun r => (r.1, ((lensB k L out last).proj r.2).1) := by
    intro u
    refine (PMF.map_comp _ _ _).trans ?_
    refine ((tracedAt_fst g.pt _)).trans ?_
    refine (fixed_fmap _ _ _).trans ?_
    refine (congrArg (PMF.map _) ((fixed_toPoint k L out last g _).trans (fixed_raise _ _))).trans ?_
    rw [tabOf_gB]
    rfl
  refine (congrArg _ (funext e)).trans ((step_core k L out last g x t).trans ?_)
  rw [fixed_raise, tabOf_gB]
theorem distOn_drop (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (g : Tables) (p : Prog (Move G) Move.Reply γ) :
    ∀ (t : (beside k L out last).σ) (b : Bool) (hist : List Point),
      (distOn ((besideFed k L out last).host g) p (t, b, hist)).map (fun e => (e.1, e.2.1)) =
      lawWith (fun x t => fixed (tabOf k L out last g) (raise ((beside k L out last).host x t))) p t := by
  induction p with
  | ret a => intro t b hist; simp [distOn, lawWith, PMF.pure_map]; rfl
  | draw q f ih =>
    intro t b hist; simp only [distOn, lawWith, PMF.map_bind]; exact congrArg q.bind (funext fun c => ih c t b hist)
  | ask x f ih =>
    intro t b hist
    simp only [distOn, lawWith, PMF.map_bind]
    refine Eq.trans ?_ (congrArg (fun q => PMF.bind q fun r => lawWith (fun x t => fixed (tabOf k L out last g)
      (raise ((beside k L out last).host x t))) (f r.1) r.2) (besideFed_step_dist k L out last g x t))
    show ((PMF.uniformOfFintype (Fin 3 → Sixty)).bind fun u => ((besideFed k L out last).step g x u t).map
      fun r => (r.1, r.2.1, b || decide (Stop g x u hist r.2.2), x.keep hist r.2.2)).bind _ = _
    rw [PMF.bind_bind, PMF.bind_bind]
    refine congrArg _ (funext fun u => ?_)
    rw [map_bind_eq, map_bind_eq]
    refine congrArg _ (funext fun r => ?_)
    exact ih r.1 r.2.1 _ _
def PlainRelay.Passes (L : PlainRelay G α β) : Prop := ∀ pk, ∃ s, L.first pk = .ret (pk, s)
theorem outer_le_bind {ρ : Type} (D : PMF ρ) (K : ρ → PMF Bool) (S : Set ρ) (h : ∀ r ∈ S, K r true = 1) :
    D.toOuterMeasure S ≤ (D.bind K) true := by
  rw [PMF.toOuterMeasure_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ S
  · rw [Set.indicator_of_mem hr, h r hr, mul_one]
  · rw [Set.indicator_of_notMem hr]; exact bot_le
theorem beside_first_form (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (sL : (Party G → Bytes) → L.σ) (hL : ∀ pk, L.first pk = .ret (pk, sL pk)) :
    ∃ F : (Party G → Dig) → (beside k L out last).σ, raise ((beside k L out last).first ()) =
      Prog.draw (PMF.uniformOfFintype (Party G → Dig)) fun x => Prog.ret ((fun h => (k.K.gen (x h)).1), F x) := by
  refine ⟨?F, ?h⟩
  case h =>
    simp only [beside, Layer.comp, PlainRelay.layer, hL]
    rfl
theorem besideFed_first (k : Kit G) (L : PlainRelay G α β) (out : β → Approvals.D G (Bool × Win))
    (last : LayerOutput G β → State G → X Bool) (hp : L.Passes) (g : Tables) :
    (PMF.uniformOfFintype (Party G → Dig)).bind (fun s => ((besideFed k L out last).first g s).map
      fun t => ((fun j => (k.K.gen (s j)).1 : Party G → Bytes), t.1)) =
      fixed (tabOf k L out last g) (raise ((beside k L out last).first ())) := by
  choose sL hL using hp
  obtain ⟨F, hF⟩ := beside_first_form k L out last sL hL
  have e : ∀ s, ((besideFed k L out last).first g s).map (·.1) = PMF.pure (F s) := by
    intro s
    show (tracedAt g.pt ((besideProg k L out last).first s)).map (·.1) = _
    rw [tracedAt_fst]
    show fixed g.pt ((fun r => r.1.2) <$> (popFeed (Party G → Dig) (raise ((beside k L out last).first ())) [s]).via
      (toPoint k L out last)) = _
    rw [hF, popFeed_pop ⟨rfl, HEq.rfl⟩, cast_eq]
    rfl
  have e' : ∀ s, ((besideFed k L out last).first g s).map (fun t => ((fun j => (k.K.gen (s j)).1 : Party G → Bytes), t.1)) =
      PMF.pure ((fun j => (k.K.gen (s j)).1 : Party G → Bytes), F s) := by
    intro s
    rw [show (fun t : (besideFed k L out last).σ × List Point => ((fun j => (k.K.gen (s j)).1 : Party G → Bytes), t.1)) =
      (fun y => ((fun j => (k.K.gen (s j)).1 : Party G → Bytes), y)) ∘ (·.1) from rfl, ← PMF.map_comp, e]
    exact PMF.pure_map _ _
  simp only [e']
  rw [hF]
  rfl
end Refine.MoulinMajorityFull
