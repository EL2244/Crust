import Frm.KeyJoin
import Frm.PubRun
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Lean.Grind
variable {Pt Pb L X O A C : Type} (K : Type) [CommRing K] [Mod K X] [Mod K O]

def highEnt (e : Pt × Req Pt (Req Pt L X O) X O × O) : Pt × Req Pt L X O × O := (e.1, e.2.1.lab, e.2.2 + e.2.1.lab.fn fun _ => 0)
/-- The network that passes each delivery on to the layer for linear maps. -/
def netAff (A C : Type) : Simu (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C)
    (Empty ⊕ (BN Pt (Req Pt L X O) X O ⊕ A)) (Empty ⊕ (BD Pt (Req Pt L X O) X O ⊕ C)) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl .log => (inR (inL (call .log))).map fun a =>
        (.inl (match a with | .log l => .log (l.map (highEnt K)) | .bit b => .bit b), ())
    | .inl (.allow i r) => (inR (inL (call (.allow i (low K r))))).map fun a =>
        (.inl (match a with | .log _ => .bit false | .bit b => .bit b), ())
    | .inr a => (inR (inR (call a))).map fun c => (.inr c, ())

attribute [local irreducible] Dist.bind
/-- **The converse of affine_realizes**: the parties over linear maps deliver all that F_open for affine maps delivers. -/
theorem affine_delivers (cor : Pt → Bool) (Q : List Pt → Prop) (S : Src Pt Pb X A C) :
    Realizes 0 ((box (L := L) (affBox (O := O) K cor Q)).on S) (netAff K A C) ((affine K).on ((box (linBox K cor Q)).on S)) := by
  refine Le.of_map (R := (box (affBox K cor Q)).on S) (fun s => ((), ((), (lowSt (K := K) s.1, s.2)))) ?_ ?_ ?_
  · intro G; simp only [E_map]; rfl
  · rintro ⟨t, s⟩ q G
    refine (E_map _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_)
    cases q with
    | info i g =>
      refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((box_info _ _ _ _ _ _ _).trans ?_))
      refine Eq.trans ?_ (box_info (affBox K cor Q) S.hon t s i g _).symm; rfl
    | opn i r =>
      refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((box_opn _ _ _ _ _ _ _).trans ?_))
      refine Eq.trans ?_ (box_opn (affBox K cor Q) S.hon t s i r _).symm
      by_cases c : cor i = false ∧ i ∈ r.W ∧ Q r.W ∧ Aff K r.G r.fn
      · refine (if_pos c).trans (Eq.trans ?_ (if_pos c).symm)
        refine E_congr _ fun x => ?_
        obtain ⟨⟨_ | _, c'⟩, s'⟩ := x <;> rfl
      · exact (if_neg c).trans (if_neg c).symm
    | get i r =>
      refine (E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans ((box_get _ _ _ _ _ _ _).trans ?_))
      refine Eq.trans ?_ (box_get (affBox K cor Q) S.hon t s i r _).symm
      by_cases c : (i, r) ∈ t.allowed
      · dsimp only; rw [if_pos ((allowed_low t i r).2 c), if_pos c]
        exact congrArg (fun v => G (.val (some v), _)) (sub_add (K := K) _ _)
      · dsimp only; rw [if_neg (fun h => c ((allowed_low t i r).1 h)), if_neg c]; rfl
  · rintro ⟨t, s⟩ q G
    refine (E_wrap _ _ _ _ _ _).trans ?_
    rcases q with (_ | ⟨i, r⟩) | a
    · refine (E_run_map _ _ _ _ _).trans ((Pub.on_inR _ _ _ _ _ _).trans ((adv_net _ S _ _ _).trans ((box_log _ _ _ _ _).trans ?_)))
      refine Eq.trans ?_ ((E_map _ _ _).trans (box_log (affBox K cor Q) S.hon t s _)).symm
      have : (t.log.map (lowEnt K)).map (highEnt K) = t.log := by
        rw [List.map_map]; exact (List.map_congr_left fun e _ => congrArg (fun v => (e.1, e.2.1, v)) (sub_add (K := K) _ _)).trans (List.map_id _)
      exact congrArg (fun l => G (.inl (.log l), _)) this
    · refine (E_run_map _ _ _ _ _).trans ((Pub.on_inR _ _ _ _ _ _).trans ((adv_net _ S _ _ _).trans ((box_allow _ _ _ _ _ _ _).trans ?_)))
      refine Eq.trans ?_ ((E_map _ _ _).trans (box_allow (affBox K cor Q) S.hon t s i r _)).symm
      by_cases d : t.Asked i r ∧ ∀ j ∈ r.W, cor j = false → t.Asked j r
      · exact (if_pos ⟨(asked_low t i r).2 d.1, fun j hj hc => (asked_low t j r).2 (d.2 j hj hc)⟩).trans (Eq.trans rfl (if_pos d).symm)
      · exact (if_neg fun h => d ⟨(asked_low t i r).1 h.1, fun j hj hc => (asked_low t j r).1 (h.2 j hj hc)⟩).trans
          (Eq.trans rfl (if_neg d).symm)
    · refine (E_run_map _ _ _ _ _).trans ((Pub.on_inR _ _ _ _ _ _).trans ((adv_src _ S a _ s _).trans (Eq.symm ((E_map _ _ _).trans ?_))))
      rfl

end Frm.Key
