import Moulin.Proof.Majority.Roster.FirmLiftSide
import Moulin.Proof.Majority.Roster.FirmPlan
import Moulin.Proof.Majority.Roster.Hub
import Moulin.Proof.Majority.Whole.FirmLaw
open Common.Coin Moulin.Engine MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer
noncomputable section
namespace Moulin.Proof.Taken.Firm.Lifting
open Classical Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine (Task Layout M draws)
open Moulin.Engine.Maj (cleaned Relaxed)
open MoulinUnaided.Whole.LatticeCommit (ComKeys Trap)
open MoulinUnaided.Whole.SeedLayer (pulled lower)
open Moulin.Engine.Bridge (lawM_ofLaw)
open Moulin.Proof.Major.Firm (probe maps)
open Moulin.Proof.FirmUp (Book)
open Moulin.Proof.Real.Firm (adds)
open Moulin.Proof.Box (Ora X)
variable {G : MoulinUnaided.Box.Setup} {α α' β ι Y : Type} {last : α → State G → FirmUp.Book → X Bool}
variable {ring : Y → ι → ComKeys (eng G) × Trap (eng G)} {k : M Y} (t : α' → State G → X Bool)

abbrev Low (G : MoulinUnaided.Box.Setup) (ι Y : Type) := lower (MoulinUnaided.Whole.CheckLayer.face G) ι Y
abbrev bare (t : α' → State G → X Bool) (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y) := pulled (MoulinUnaided.Whole.CheckKeys.bound false t) ring k
abbrev full (last : α → State G → FirmUp.Book → X Bool) (ring : Y → ι → ComKeys (eng G) × Trap (eng G)) (k : M Y) :=
  pulled (booked false last) ring k
abbrev cut (z : Y × Post G × FirmUp.Book) : Y × Post G := (z.1, z.2.1)
abbrev put (l : FirmUp.Book) (z : Y × Post G) : Y × Post G × FirmUp.Book := (z.1, z.2, l)
abbrev state (z : Y × Post G) : State G := z.2.2.2.2.w.1
def listed (l : FirmUp.Book) (r : β × (Y × Post G) × Tab Ora.Ans) : β × (Y × Post G × FirmUp.Book) × Tab Ora.Ans := (r.1, put l r.2.1, r.2.2)
theorem law_step {p : X (β × Y × Post G × FirmUp.Book)} {q : X (β × Y × Post G)} {l} (e : p = (fun r => (r.1, put l r.2)) <$> q) (T) :
    distM 0 ((full last ring k).step p T) = (distM 0 ((bare t ring k).step q T)).map (listed l) := by
  refine (lawM_ofLaw _ _).trans (Eq.trans ?_ (congrArg _ (lawM_ofLaw _ _)).symm)
  rw [e]
  exact (congrArg _ (lazyT_map ..)).trans (Major.Firm.maps fun _ => rfl)
theorem twice (p : X (β × Post G)) (y : Y) (l : FirmUp.Book) : (fun r => (r.1, y, r.2)) <$> (fun r => (r.1, r.2, l)) <$> p =
    (fun r => (r.1, put l r.2)) <$> (fun r => (r.1, y, r.2)) <$> p := by rw [Functor.map_map, Functor.map_map]
theorem law_answer (x : MoulinUnaided.Join.Ask G × Option ι) (w : (full last ring k).upper.σ) : distM 0 ((full last ring k).upper.answer x w) =
    (distM 0 ((bare t ring k).upper.answer x (cut w.1, w.2))).map (listed (adds x.1 (state (cut w.1)) w.1.2.2)) :=
  law_step t (twice (naming (fun l => MoulinUnaided.Whole.CheckKeys.host 0 (l.keys id) true padded) only
    (x.1, x.2.map (ring w.1.1 · |>.1)) w.1.2.1) w.1.1 _) _
theorem enter_eq (v e) (z : Y × Post G × FirmUp.Book) :
    (full last ring k).enter v e z = (fun r => (r.1, put z.2.2 r.2)) <$> (bare t ring k).enter v e (cut z) :=
  twice ((MoulinUnaided.Whole.CheckKeys.bound false t).enter (v.1, (ring z.1 v.2).1) e z.2.1) z.1 z.2.2
theorem law_enter (v e) (w : (full last ring k).upper.σ) : distM 0 ((full last ring k).upper.enter v e w) =
    (distM 0 ((bare t ring k).upper.enter v e (cut w.1, w.2))).map (listed w.1.2.2) := law_step t (enter_eq t v e w.1) _
theorem law_init : distM 0 (full last ring k).upper.init = (distM 0 (bare t ring k).upper.init).map (listed []) :=
  law_step t (p := draws k >>= fun y => pure ((y, ()), y, ([], start ⟨(.init, []), fun _ => none, 0⟩), []))
    (q := draws k >>= fun y => pure ((y, ()), y, [], start ⟨(.init, []), fun _ => none, 0⟩))
    (by rw [_root_.map_bind]; rfl) _
theorem same_enter {v e e'} (w : (full last ring k).upper.σ)
    (h : (bare t ring k).upper.enter v e (cut w.1, w.2) = (bare t ring k).upper.enter v e' (cut w.1, w.2)) :
    (full last ring k).upper.enter v e w = (full last ring k).upper.enter v e' w :=
  congrArg ofLaw ((lawM_ofLaw 0 _).symm.trans ((law_enter t v e w).trans
    ((congrArg (fun p => (distM 0 p).map _) h).trans ((law_enter t v e' w).symm.trans (lawM_ofLaw 0 _)))))
theorem law_box (v x) (w : (full last ring k).upper.σ) :
    distM 0 (((Low G ι Y).box v x).serve (full last ring k).upper.answer w) =
    (distM 0 (((Low G ι Y).box v x).serve (bare t ring k).upper.answer (cut w.1, w.2))).map (listed w.1.2.2) := by
  have one (y : MoulinUnaided.Join.Ask G × Option ι) (hy : ¬ (MoulinUnaided.Whole.CheckLayer.face G).outer y.1) {δ : Type} (f : Reply y.1 → δ) :
      distM 0 ((Coin.Prog.ask y (.ret <| f ·)).serve (full last ring k).upper.answer w) =
      (distM 0 ((Coin.Prog.ask y (.ret <| f ·)).serve (bare t ring k).upper.answer (cut w.1, w.2))).map (listed w.1.2.2) := by
    have a {σ : Type} (h : (x : MoulinUnaided.Join.Ask G × Option ι) → σ → M (Reply x.1 × σ)) (s : σ) :
        distM 0 ((Coin.Prog.ask y (.ret <| f ·)).serve h s) = (distM 0 (h y s)).map fun r => (f r.1, r.2) :=
      lawM_map ..
    refine (a _ _).trans ((congrArg _ (law_answer t y w)).trans (Eq.trans ?_ (congrArg _ (a _ _)).symm))
    rcases y with ⟨_ | _ | _, _⟩
    exacts [(hy ⟨_, rfl⟩).elim, Major.Firm.maps fun _ => rfl, Major.Firm.maps fun _ => rfl]
  rcases x with _ | _
  · exact one (.coin .., v.map (·.2)) (by rintro ⟨_, ⟨⟩⟩) _
  · cases v
    · exact (PMF.pure_map (listed w.1.2.2) (none, cut w.1, w.2)).symm
    · exact one (.gate .., some _) (by rintro ⟨_, ⟨⟩⟩) _
theorem lawful {lay : Engine.Task (eng G) → Layout (eng G)} (h : (bare probe ring k).IdealRules lay) : (full last ring k).IdealRules lay := by
  obtain ⟨base, coins, takes, L, hl⟩ := h
  have keep (w : Y × Post G) (n) : state (coins w n) = state w := by
    have e : (pure (decide (state w = state (coins w n))) : X Bool) = pure (decide (state w = state w)) :=
      hl (state w) w n
    exact (of_decide_eq_true ((Common.Prog.ret.inj e).trans (decide_eq_true rfl))).symm
  refine ⟨(base <| cut ·), fun w n => put w.2.2 (coins (cut w) n), fun t w => takes t (cut w), ⟨fun w n => ?_, fun r hr => ?_, fun x w n hx => ?_,
    fun v e w n => ?_, fun v e w => ⟨fun h => ?_, fun h r hr => ?_⟩, fun ρ v w => ?_, fun v a u out w h1 h2 h3 h4 h5 h6 => ?_,
    fun v a u out w ht => ?_, fun v w e e' h1 h2 h3 h4 => ?_⟩, fun b w n => congrArg (last b · w.2.2) (keep (cut w) n)⟩
  · obtain ⟨a, b, c', d⟩ := L.set (cut w.1, w.2) n
    exact ⟨a, fun c'' => congrArg (fun y => (put w.1.2.2 y.1, w.2)) (b c''), congrArg (fun y => (put w.1.2.2 y.1, w.2)) c', d⟩
  · rw [law_init probe] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact L.init r' hr'
  · refine (law_answer probe x _).trans ((congrArg _ (L.outer x (cut w.1, w.2) n hx)).trans
      ((Major.Firm.maps fun r => ?_).trans (congrArg _ (law_answer probe x w)).symm))
    exact congrArg (fun s => (r.1, put (adds x.1 s w.1.2.2) (coins r.2.1 n), r.2.2)) (keep _ n)
  · refine (law_enter probe v e _).trans ((congrArg _ (L.enter v e (cut w.1, w.2) n)).trans
      (Eq.trans ?_ (congrArg _ (law_enter probe v e w)).symm))
    exact Major.Firm.maps fun _ => rfl
  · rw [law_enter probe, (L.fits v e (cut w.1, w.2)).1 h]; exact PMF.pure_map _ _
  · rw [law_enter probe] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (L.fits v e (cut w.1, w.2)).2 h r' hr'
  · refine (law_box probe none (.toss ρ v) w).trans ((congrArg _ (L.toss ρ v (cut w.1, w.2))).trans ?_)
    split_ifs
    · exact PMF.map_comp _ _ _
    · exact PMF.pure_map _ _
  · refine (law_box probe (some v) (.final a u out) w).trans ((congrArg _ (L.gate v a u out (cut w.1, w.2) h1 h2 h3 h4 h5 h6)).trans ?_)
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun u' => (law_enter probe _ _ _).symm))
  · exact (law_box probe (some v) (.final a u out) w).trans ((congrArg _ (L.refuse v a u out (cut w.1, w.2) ht)).trans (PMF.pure_map _ _))
  · exact same_enter probe w (L.honest v (cut w.1, w.2) e e' h1 h2 h3 h4)

abbrev wiped (s : State G) : State G := { s with tosses := [], fair := [] }
def test (b s : State G) : X Bool := probe (wiped b) (wiped s)
theorem adds_wiped (x : MoulinUnaided.Join.Ask G) (s : State G) (l) : adds x s l = adds x (wiped s) l := by
  unfold adds
  split <;> rfl
theorem relaxed {lay : Engine.Task (eng G) → Layout (eng G)} (hu : ∀ l, Unmarked fun b s => last b s l)
    (h : Relaxed (bare test ring k) lay False) : Relaxed (full last ring k) lay False := by
  obtain ⟨clean, takes, L, hl, -⟩ := h
  have keep (w : Y × Post G) : wiped (state (clean w)) = wiped (state w) := by
    have e : (pure (decide (wiped (state w) = wiped (state (clean w)))) : X Bool) = pure (decide (wiped (state w) = wiped (state w))) :=
      hl (state w) w
    exact (of_decide_eq_true ((Common.Prog.ret.inj e).trans (decide_eq_true rfl))).symm
  have up {β : Type} {p : M (β × (full last ring k).upper.σ)} {q : M (β × (bare test ring k).upper.σ)} {l}
      (e : distM 0 p = (distM 0 q).map (listed l)) : cleaned 0 (fun w => (put w.1.2.2 (clean (cut w.1)), w.2)) p =
      (cleaned 0 (fun w => (clean w.1, w.2)) q).map (listed l) := (congrArg _ e).trans (Major.Firm.maps fun _ => rfl)
  refine ⟨fun w => put w.2.2 (clean (cut w)), fun t w => takes t (cut w), ⟨fun w => ?_, fun x w hx => ?_, fun v e w => ?_,
    fun v e w => ⟨fun h => ?_, fun h r hr => ?_⟩, fun v a u out w h1 h2 h3 h4 h5 => ?_, fun v a u out w ht => ?_,
    fun v w e e' h1 h2 h3 h4 => ?_⟩, fun b w => ?_, False.elim⟩
  · obtain ⟨a, b⟩ := L.same (cut w.1, w.2)
    exact ⟨congrArg (fun y => (put w.1.2.2 y.1, w.2)) a, b⟩
  · refine (up (law_answer test x w)).trans (Eq.trans ?_ (up (law_answer test x (put w.1.2.2 (clean (cut w.1)), w.2))).symm)
    exact congrArg₂ (fun l => PMF.map (listed l))
      ((adds_wiped ..).trans ((congrArg (adds x.1 · w.1.2.2) (keep _).symm).trans (adds_wiped ..).symm)) (L.outer x (cut w.1, w.2) hx)
  · exact (up (law_enter test v e w)).trans ((congrArg _ (L.enter v e (cut w.1, w.2))).trans (up (law_enter test v e (put w.1.2.2 (clean (cut w.1)), w.2))).symm)
  · rw [law_enter test, (L.fits v e (cut w.1, w.2)).1 h]; exact PMF.pure_map _ _
  · rw [law_enter test] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (L.fits v e (cut w.1, w.2)).2 h r' hr'
  · refine (up (law_box test (some v) (.final a u out) w)).trans ((congrArg _ (L.gate v a u out (cut w.1, w.2) h1 h2 h3 h4 h5)).trans ?_)
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun u' => (up (law_enter test _ _ _)).symm))
  · exact (up (law_box test (some v) (.final a u out) w)).trans
      ((congrArg _ (L.refuse v a u out (cut w.1, w.2) ht)).trans (PMF.pure_map _ _))
  · exact same_enter test w (L.honest v (cut w.1, w.2) e e' h1 h2 h3 h4)
  · exact (hu w.2.2 b _ [] []).symm.trans ((congrArg (last b · w.2.2) (keep (cut w))).trans (hu w.2.2 b _ [] []))
theorem _root_.Moulin.Proof.Taken.Firm.lifted : Lifted := fun G α last => by
  have c := carried G _ probe
  refine ⟨fun v K K' e z h => congrArg ((fun r : _ × Post G => (r.1, r.2, z.2)) <$> ·) (c.2.1 v K K' e z.1 h), ?_,
    fun ι Y ring k => ⟨fun v z e e' h1 h0 h2 h3 => ?_, fun ok pl => ⟨lawful ((c.2.2.2 ι Y ring k).2 ok pl),
      fun hu => relaxed hu (relaxes.1 G _ ι Y test ring k ok (fun _ _ _ _ => rfl) pl)⟩⟩, fun D ρ pk => lone_stack pk D ρ⟩
  · rintro ⟨⟨x, hx⟩ | _ | _, i⟩ s h <;> try cases h
    cases x <;> try cases h
    exact ⟨.ask (.inr _) fun r => .ret ((r, none), []), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · exact (enter_eq probe v e z).trans
      ((congrArg (_ <$> ·) ((c.2.2.2 ι Y ring k).1 v (cut z) e e' h1 h0 h2 h3)).trans (enter_eq probe v e' z).symm)
end Moulin.Proof.Taken.Firm.Lifting
