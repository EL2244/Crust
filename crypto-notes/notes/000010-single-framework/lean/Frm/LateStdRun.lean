import Frm.LateRuns
namespace Frm.Late
open Skel Skel.Prog Skel.Dist Comp
open Frm.Std (SA SSt stdSrc)
variable {Pt Pb X : Type}

/-- Give the key to the holders H, draw record g + 1 for them and hand it out. -/
def setup (mk : List Pt → Pb) (g : Nat) (H : List Pt) : Prog (SA Pt) (Pb ⊕ Bool) (List Pb) :=
  .ask .pub fun a => match a with
    | .inl p => (askAll .give H).bind fun _ => .ask (.new g H) fun _ => (askAll (.hand g) H).map fun _ => [p, mk H]
    | _ => Prog.fail
section
variable {gen : Dist X} {pub : X → Pb} {D : X → Dist X} {mk : List Pt → Pb} {n g : Nat} {H : List Pt}
theorem E_give : ∀ (l : List Pt) (s : SSt Pt X) F, ((askAll .give l).run (Dl.sA gen pub D mk n) s).E F =
    F ((), { s with given := l.reverse ++ s.given })
  | [], _, _ => E_ret _ _ _ _
  | i :: l, s, F => by rw [askAll, E_ask]; simp only [Dl.sA, stdSrc, E_pure]; refine (E_give l _ F).trans ?_; simp
theorem E_hand {x : X} : ∀ (l : List Pt) (s : SSt Pt X) F, s.slot g = some (H, x) → l ⊆ H →
    ((askAll (.hand g) l).run (Dl.sA gen pub D mk n) s).E F = F ((), { s with handed := (l.map (g, ·)).reverse ++ s.handed })
  | [], _, _, _, _ => E_ret _ _ _ _
  | i :: l, s, F, e, h => by
    rw [askAll, E_ask]; simp only [Dl.sA, stdSrc]
    rw [if_pos ⟨_, e, h List.mem_cons_self⟩, E_pure]
    refine (E_hand l { s with handed := (g, i) :: s.handed } F e fun _ m => h (List.mem_cons_of_mem _ m)).trans ?_; simp
theorem E_setup (hg : g < n) (F : List Pb × SSt Pt X → Rat) : ((stdSrc gen pub D mk n).init.bind ((setup mk g H).run (stdSrc gen pub D mk n).adv)).E F =
    gen.E fun k => (D k).E fun x => F ([pub k, mk H], ⟨k, H.reverse, put (fun _ => none) g (some (H, x)), (H.map (g, ·)).reverse⟩) := by
  refine (E_bind _ _ _).trans ((E_map (fun k => ({ k := k } : SSt Pt X)) gen _).trans (E_congr _ fun k => ?_))
  show ((setup mk g H).run (Dl.sA gen pub D mk n) { k := k }).E F = _
  rw [setup, E_ask]
  refine (E_pure _ _).trans ?_
  simp only [E_run_bind, E_give, E_ask]
  simp only [Dl.sA, stdSrc, hg, and_self, if_true, E_map, E_run_map]
  refine E_congr _ fun x => (E_hand (x := x) (gen := gen) (pub := pub) (D := D) (mk := mk) (n := n) H _ _ (put_self (fun _ => none) g _) fun _ m => m).trans ?_
  simp
end

end Frm.Late
