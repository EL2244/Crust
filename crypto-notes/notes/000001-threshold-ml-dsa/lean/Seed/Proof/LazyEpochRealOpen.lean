import Seed.Proof.LazyEpochRealSession
import Seed.Proof.LazyEpoch
/-! # The adversary of the phase's game, the rest after the call begin, and the order of draws -/
noncomputable section
namespace Seed.Lz.ER
open Classical Common Function Finset Seed.Keys Seed.KeysSim Seed.EpochReal Seed.EpochReal.World Seed.Session.Real
variable {w : EpochReal.World} {N : ℕ}
attribute [local irreducible] square roundReads

theorem fst_abs {Q σ τ : Type} {A : Q → Type} (abs : σ → τ) {h : (u : w.Inner) → σ → Prog Q A (u.Reply × σ)}
    {h' : (u : w.Inner) → τ → Prog Q A (u.Reply × τ)} (e : ∀ x s, (fun r => (r.1, abs r.2)) <$> h x s = h' x (abs s))
    (𝒜 : w.Adversary) (s : σ) : Prod.fst <$> (World.inner 𝒜).serve h s =
      (fun o => (o.1, o.2.1.2)) <$> 𝒜.serve (behind h') ((none, false), abs s) := by
  have := congrArg (Prod.fst <$> ·) (inner_serve h' 𝒜 (abs s))
  rw [← serve_abs abs e] at this
  simpa only [Functor.map_map] using this
/-- The host of toOpen, with the session's state kept. -/
def openHost (seeds : Bool) (y : w.Seeds) : (u : w.Inner) → Start w × Kept w →
    KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb (u.Reply × Start w × Kept w)
  | .seed x, s => pure ((fun a => (a.1, s.1, a.2)) (xKept (phaseKeys s.1.1) seeds s.1 y.2 x s.2))
  | .begin r v _, s => (·, s) <$> call (KeysOpen.Call.begin (leftKept r s.2) v)
  | .keys x, s => (·, s) <$> call (KeysOpen.Call.play x)
  | .seal x, s => (·, s) <$> call (KeysOpen.Call.seal x)
  | .sign π m c, s => pure (w.key.sign (w.key.keygen (s.1.1 π)).2 m c, s)
  | .secret π, s => pure (s.1.1 π, s)
theorem toOpen_eq (seeds : Bool) (𝒜 : w.Adversary) : toOpen seeds 𝒜 = whole w.Seeds >>= fun y =>
    pure ((none, false), start y, {}, []) >>= fun s => 𝒜.serve (behind (openHost seeds y)) s >>=
      fun o => pure (o.1, o.2.1.2) := by
  unfold toOpen
  refine congrArg (sample _ >>= ·) (funext fun y => ?_)
  rw [pure_bind, bind_pure_comp]
  refine fst_abs (fun xs => (start y, keptOf (phaseKeys y.1) y.2 xs)) (fun u xs => ?_) 𝒜 []
  cases u with
  | seed x => exact congrArg (fun a => Prog.ret (a.1, start y, a.2)) (xKept_eq (phaseKeys y.1) seeds y xs x).symm
  | _ => rfl
def openWeight : w.Inner → ℕ
  | .seed x => cost isRound (64 * square Zp w.V) 4 x | .sign .. => 0 | .secret _ => 0 | _ => 1
theorem own_cost {x : w.SeedCall} (h : Own x) (a b : ℕ) : cost isRound a b x = b := by
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;> first | rfl | cases h
theorem open_local (h1 : 1 ≤ N) (hN : ∀ s, #(w.p.committee s) ≤ N) (seeds : Bool) :
    Local w.seedCells (whole _) (w.reads N) w.opening (toOpen seeds) := by
  refine local_of ⟨_, _, _, _, fun _ => True, toOpen_eq seeds, ⟨((none, false), start (Classical.arbitrary _), {}, []),
    trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, ((k_start.map fun u => (((none : Option w.Run), false), u,
      (({}, []) : Kept w))).mono (by unfold opening; omega)) _ _,
    fun x s _ => (pays_behind (u := openWeight) (fun u t => ?_) (fun s => ?_) s).reads, fun _ => reads_pure _⟩
  · cases u with
    | seed x => exact ((k_xKept (phaseKeys t.1.1) seeds t.1 x t.2).map fun a => (a.1, t.1, a.2)).pays
    | sign => exact pays_pure _
    | secret => exact pays_pure _
    | _ => exact (pays_call le_rfl).map _
  · refine (costs_front (a := 4) (b := 1) (c := 1) (e := 1) (t := True)
      (d := fun | .seed x => cost isRound (64 * square Zp w.V) 4 x | _ => 1) ⟨fun x h => (own_cost h _ _).le,
      fun _ _ _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => le_rfl,
      fun _ _ _ _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ => le_rfl⟩ hN h1 x
      (fun _ => trivial) s).mono ?_
    have := roundReads_eq w.V Zp
    unfold reads
    rcases x with ((_ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ <;>
      simp only [cost, isRound, if_true, Bool.false_eq_true, if_false] <;> omega

theorem rest_local (α v h) : Local w.sealedCells (whole _) (fun _ => 9) 0
    fun 𝒜 : KeysOpen.Adversary w.keys w.Dg w.Sd w.Cn w.Lb α => whole _ >>= fun s => KeysOpen.rest s v 𝒜 h := by
  refine local_of ⟨_, fun _ => pure (h, none), fun s => KeysOpen.restAt s v, fun _ o => pure o.1, fun _ => True,
    fun 𝒜 => congrArg (sample _ >>= ·) (funext fun s => by rw [pure_bind, bind_pure_comp]; rfl), ⟨(h, none), trivial⟩,
    fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _, fun u t _ => ?_, fun _ => reads_pure _⟩
  rcases u with _ | ((_ | _ | _ | _) | (_ | _ | _ | _ | _) | _ | _ | _) | u
  case «seal» => exact (((k_sealAt _ t.1 u).map fun a => (a.1, a.2, t.2)).mono (by omega)) _ _
  case play.act.round =>
    exact reads_const (brief_ite _ (brief_pure _) (Brief.mono (brief_bind (b := 1) (brief_call _) fun _ =>
      brief_ite _ (brief_ask _ _) (brief_pure _)) (by omega)))
  all_goals first | exact reads_pure _ | exact reads_const (brief_ask _ _)

variable {Q : Type} {A : Q → Type}
def plainEquiv (x : w.Fixed) : (sim x).keys.Draws ≃ w.keys.keys.Draws :=
  ⟨plain, fun z => ⟨z.values, z.blind, z.stream, z.weigh, z.flip, z.fresh⟩, fun _ => rfl, fun _ => rfl⟩
theorem whole_pair {D D' β : Type} [Fintype D] [Nonempty D] [Fintype D'] [Nonempty D'] [Fintype (D × D')]
    (f : D × D' → Prog Q A β) : (whole D >>= fun a => whole D' >>= fun b => f (a, b)).Same (whole (D × D') >>= f) := by
  simpa only [both, bind_assoc, pure_bind] using (both_same (Q := Q) (R := A) (D := D) (D' := D')).left f
theorem sessionDraw_same : (w.sessionDraw : Prog Q A _).Same (whole _) := by
  let _ : Fintype (w.keys.Draws w.Lb × (w.Run → w.U → w.Y)) := .ofFinite _
  refine .trans (.right _ fun x => ?_) ((whole_pair pure).trans (.of_eq (bind_pure _)))
  exact (Prog.Same.sample_unif_equiv ((plainEquiv x).prodCongr (.refl _)) fun z =>
    whole _ >>= fun g => pure (x, z, g)).trans (whole_pair fun b => pure (x, b))
theorem keyDraw_same : (w.keyDraw : Prog Q A _).Same (whole _) := by
  let _ : Fintype (w.keys.keys.Draws × (Fin 205 → Zp) × Bool) := .ofFinite _
  let _ : Fintype (w.Fixed × w.keys.keys.Draws × (Fin 205 → Zp) × Bool) := .ofFinite _
  refine .trans (.right _ fun y => ?_) ((whole_pair pure).trans (.of_eq (bind_pure _)))
  refine .trans (.right _ fun x => ?_) (whole_pair fun b => pure (y, b))
  exact Prog.Same.sample_unif_equiv ((plainEquiv x).prodCongr (.refl _)) fun e => pure (y, x, e)
end Seed.Lz.ER
