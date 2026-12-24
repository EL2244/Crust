import Frm.RunLiveStd
import Frm.PreDef
namespace Frm.Live
open Skel Skel.Prog Skel.Dist Comp Classical Frm.Std
variable {Pt Pb Pp In X O Out HX HY A' C' Y γ : Type} {δ : Rat}

/-- Read the public key, give the key to V, draw presignature g for the set W and hand it to V. The result is the public key and the
public part of the presignature. -/
def setupPre (V W : List Pt) (g : Nat) : Prog (SA Pt) Y (Y × Y) :=
  .ask .pub fun p => (each (fun i => call (.give i)) V).bind fun _ => (call (.new g W)).bind fun s =>
    (each (fun i => call (.hand g i)) V).map fun _ => (p, s)

variable {Γ : Prg Pt Pb In Nat X O HX HY} {P : Pol Pt} {B : BoxPar Pt X O} {uY : List HY} {m : In} {W V : List Pt}
  {F : Pre.Two X Pb Pp In Out HX HY} {mk : List Pt → Pp → Pb} {n g : Nat}
theorem pre_ready (hG : Γ.G g = [0, g + 1]) (hg : g < n)
    (H : ∀ k (z : Pp × X), Opens Γ P B g m (recs (F.pub k, k) (mk W z.1, z.2)) W V) :
    Ready Γ P B (Pre.preSrc F mk n) (setupPre V W g) g m (F.gen.bind fun k => (F.pre (F.leaf g k)).map (k, ·))
      (fun y => (.pub (F.pub y.1), .part (some y.2.1))) (fun y => recs (F.pub y.1, y.1) (mk W y.2.1, y.2.2)) W V := by
  refine ⟨fun y => ⟨y.1, V.reverse ++ [], put (fun _ => none) g (some (W, y.2)), (V.reverse ++ []).map (g, ·)⟩, fun G => ?_,
    fun y _ => ⟨H y.1 y.2, (· = _), rfl, fun s e i hi j hj => ?_⟩⟩
  · refine (E_bind _ _ _).trans (Eq.trans ?_ ((E_map _ _ G).trans (E_bind F.gen _ _)).symm)
    refine (E_map (fun k => ({ k := k } : Pre.PSt Pt Pp X)) F.gen _).trans (E_congr _ fun k => ?_)
    refine (E_ask _ _ _ _ _).trans ((E_pure _ _).trans ((E_run_bind _ _ _ _ _).trans ?_))
    refine (E_each (st := (Pre.preSrc F mk n).adv) SA.give (fun l => { k := k, given := l }) V (fun _ _ _ => ⟨_, fun _ => E_pure _ _⟩)
      (fun s => (Prog.run _ _ s).E _) V (fun _ => id) []).trans ?_
    refine (E_run_bind _ _ _ _ _).trans ((E_call _ _ _ _).trans ?_)
    simp only [Pre.preSrc, hg, and_self, if_true, E_map]
    refine E_congr _ fun x => (E_run_map _ _ _ _ _).trans ?_
    refine E_each (st := (Pre.preSrc F mk n).adv) (SA.hand g)
      (fun l => ⟨k, V.reverse ++ [], put (fun _ => none) g (some (W, x)), l.map (g, ·)⟩) V (fun _ i q => ⟨.bit true, fun _ => ?_⟩)
      (fun s => G ((.pub (F.pub k), .part (some x.1)), s)) V (fun _ => id) []
    simp only [Pre.preSrc]; rw [if_pos ⟨_, put_self _ _ _, (((H k x).mem i).1 q).1⟩]; exact E_pure _ _
  · subst e; rw [hG] at hj
    refine ⟨mass_pure _, fun r x => ?_⟩
    cases supp_pure x
    refine ⟨?_, rfl⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · simp [hi, recs]
    · cases List.mem_singleton.1 hj; simp [hi, recs, put_self]
/-- **Completeness on the source of presignatures**: each honest member gets the values that one machine opens on the key and a
presignature. -/
theorem pre_complete {R : Res (BH Pt (Lab Nat In) X O) (BB Pb O) A' C'} {ρ} (c : Complete δ B (Pre.preSrc F mk n) R ρ) {d : Nat}
    (hs : Pre.Shape Γ d) (hg : g < n) (H : ∀ k (z : Pp × X), Opens Γ P B g m (recs (F.pub k, k) (mk W z.1, z.2)) W V) {o}
    (ho : o = none ∨ o = some W) (K : _ → _ → Prog HX HY γ) :
    Close δ (F.gen.bind fun k => (F.pre (F.leaf g k)).bind fun z =>
        (((trace Γ g [F.pub k, mk W z.1] m (two k z.2) d []).prog.bind fun l =>
          K (.pub (F.pub k), .part (some z.1)) (delivered Γ V d l)).run (lazy uY) []).map (·.1))
      ((((ρ.left HX HY).right _ _).absorb (honestRun (setupPre V W g) Γ.once V o g m d K)).out (scheme Γ P uY R).sys) := by
  refine (complete c (pre_ready (hs.groups g) hg H) (hs.depth g · m) ho K).congr (fun G => ?_) (Eqv.refl _)
  have e : ∀ k x : Pb × X, (fun j => (recs k x j).2) = two k.2 x.2 := fun k x => funext fun j => by cases j <;> rfl
  simp only [law, E_bind, E_map, hs.groups, e]; rfl

end Frm.Live
