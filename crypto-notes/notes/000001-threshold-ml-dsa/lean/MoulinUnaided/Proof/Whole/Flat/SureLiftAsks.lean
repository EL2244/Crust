import MoulinUnaided.Proof.Whole.Committees.KemLiftAsks
import MoulinUnaided.Proof.Whole.Flat.SureLift
open Common.ExpandA Common.Hop Moulin.Proof.Called MoulinUnaided.Layout MoulinUnaided.Whole.Pairwise.KemCode
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Site Hash Ans marks serve_stay read)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (hosts given)
open MoulinUnaided.Whole.DigestLayer.OnKeys (idle)
open Shared.Gauss (Key)
open _root_.Common (Game Layer Gains Sends onBelow)
open Common.Hop (tools)
open Common.ExpandA (With)
open Moulin.Proof.Called (via_via serve_via)
open MoulinUnaided.Whole.Setting (aside_up serve_along hosts_serve)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α β : Type} (l : Places) (k : Kit G) (last : α → State G → Moulin.Proof.FirmUp.Book → X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem asks_run (B) (i) : (toAsks l k last).run B i = hosts k.K (fun z => asks l k last (.inr z)) >>= fun d =>
    .ask (.send (.inr d.pk) nofun) fun _ => (B ((d.pk, ()), d)).via (asks l k last) := by
  refine Eq.trans (congrArg (aside _) ?_) (aside_up (toAsks l k last).ν _)
  simp only [toAsks, Hop.via_bind]
  refine (Law.bind_assoc ..).trans (congrArg (Prog.bind _) (funext fun d => congrArg (Prog.ask _) (funext fun _ => ?_)))
  refine (congrArg (· >>= _) (serve_stay (fun _ => rfl) _)).trans ?_
  rw [bind_map_left]
  exact (bind_pure _).trans (Moulin.Proof.Called.via_via ..).symm
def place : ExpandA.Spot ⊕ (told l k last).Z → Hash ⊕ (told l k last).Z
  | .inl p => .inl (.inr p) | .inr (.inl (.h y)) => .inl (.inl y) | .inr z => .inr z
def back : (z : ExpandA.Spot ⊕ (told l k last).Z) → Two Ans (told l k last).V (place l k last z) → With (told l k last).V z
  | .inl _ => id | .inr (.inl (.h _)) => id | .inr (.inl (.a _)) => id | .inr (.inl (.tie ..)) => id | .inr (.inr _) => id
abbrev moved (y : ExpandA.Spot ⊕ (told l k last).Z) :
    Prog (Hash ⊕ (told l k last).Z) (Two Ans (told l k last).V) (With (told l k last).V y) := back l k last y <$> call (place l k last y)
theorem typed_eq : (fun z => (streamed l k last z).via (moved l k last)) = typed l k last := funext fun z => by
  rcases z with (_ | rho | _) | _ <;> rfl
theorem moved_via {γ : Type} (p : Prog (told l k last).Z (told l k last).V γ) :
    (p.via (streamed l k last)).via (moved l k last) = p.via (typed l k last) := (Moulin.Proof.Called.via_via ..).trans (congrArg p.via (typed_eq l k last))
def served : (x : ExpandA.Ask (Whole l k last)) → (told l k last).σ →
    Prog (Hash ⊕ (told l k last).Z) (Two Ans (told l k last).V) (Asks l k last x × (told l k last).σ)
  | .x p, t => (·, t) <$> call (Sum.inl (Sum.inr p))
  | .send c _, t => (raise ((told l k last).host c t)).via (typed l k last)
theorem site_served (z t) : (asks l k last (.inr z)).serve (served l k last) t = (·, t) <$> Pairwise.KemCode.read (fun y => call (Sum.inl y)) z := by
  rcases z with x | p
  · exact (congrArg (fun p => Prog.bind ((raise p).via (typed l k last)) _) (told_ora l k last _ t)).trans rfl
  · rfl
theorem low_served (c) (u : (code l k last).σ) : (asks l k last (.inl c)).serve (served l k last) (some u.1, u.2) =
    (fun r => (r.1, some r.2.1, r.2.2)) <$> (code l k last).host c u := by
  simp only [asks, code]
  split_ifs with h
  · refine (bind_pure (m := Prog _ _) _).trans ?_
    simp only [served, DigestLayer.OnKeys.host, Option.isSome_some, true_or, if_true, raise_map, Hop.via_map]
    exact Eq.symm ((Law.bind_assoc ..).trans rfl)
  · rfl
theorem given_eq (B) : (Pairwise.OnHosts.KemCode.given k.K (code l k last)).chance B = (broad l k last).chance ((toAsks l k last).run B) := by
  refine (tools.plays.2 ..).trans (Eq.trans ?_ (tools.plays.2 ..).symm)
  refine congrArg (fun p : PMF Bool => (p true).toReal) (Eq.trans ?_ (tools.tables.1 _ _ _ _ _ _ (laws Pairwise.KemCode.law (told l k last).ν)
    (place l k last) (back l k last) _ (fun a b h => ?_) fun z => by rcases z with _ | (_ | _ | _) | _ <;> exact PMF.map_id _))
  swap
  · rcases a with _ | (_ | _ | _) | _ <;> rcases b with _ | (_ | _ | _) | _ <;> first | cases h; rfl | cases h
  refine congrArg (lazy _ · _) ((play_on ..).trans (Eq.symm ?_))
  rw [funext (asks_run l k last B)]
  refine (congrArg (Prog.via (moved l k last)) (play_on ..)).trans ?_
  refine (Hop.via_bind ..).trans ?_
  show Prog.via (moved l k last) (Prog.serve _ _ _ >>= _) = _
  rw [Hop.via_bind, Hop.via_serve]
  refine (congrArg₂ (fun h l => Prog.serve h _ _ >>= l) (funext₂ (g := served l k last) fun x t => ?_)
    (funext fun r => moved_via l k last _)).trans ?_
  · cases x
    exacts [rfl, moved_via l k last _]
  rw [show Prog.serve (served l k last) (_ >>= _) _ = _ from Law.serve_bind .., hosts_serve k.K (site_served l k last · _)]
  refine Eq.trans ?_ (Law.bind_assoc ..).symm
  refine (Law.bind_assoc ..).trans ((Law.bind_assoc ..).trans (congrArg (Prog.bind _) (funext fun d => ?_)))
  show Prog.serve (served l k last) _ (some d.pk, _) >>= _ = Prog.serve _ _ (d.pk, _) >>= _
  rw [Moulin.Proof.Called.serve_via]
  refine (congrArg (· >>= _) (serve_along (fun u : (code l k last).σ => ((some u.1, u.2) : (told l k last).σ)) (fun x u => ?_) _
    (d.pk, _))).trans (bind_map_left ..)
  rcases x with c | z
  · exact low_served l k last c u
  · exact (site_served l k last z _).trans (Eq.symm ((Law.bind_assoc ..).trans rfl))
end MoulinUnaided.Whole.Real.Listed
