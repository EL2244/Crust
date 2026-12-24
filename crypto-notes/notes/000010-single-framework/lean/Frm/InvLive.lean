import Frm.LssLiveAll
import Frm.InvJoin
import Frm.StdCost
namespace Frm
open Skel.Dist Comp

variable {Pt Pb In Sl X O HX HY A C : Type} (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) {uY : List HY} (hY : uY ≠ [])
  {S : Src Pt Pb X A C}
include hY
/-- **The ideal execution stops only where its source stops.** -/
theorem ideal_live (x0 : X) {okA c n} (l : Live S any anyA okA c n) :
    Live (ideal Γ P x0 uY S) any anyA (Sum.elim any (Sum.elim okA any)) (Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0)) n :=
  (l.par (live_oracle hY n)).on (exec Γ P x0) (fun t q _ => by
    cases q with
    | hash x => exact (Tot.call (ok := any) (sh := anyA) trivial).inR.map fun _ _ => trivial
    | approve a => trivial
    | key i => exact (Tot.left (tot_read1 _ i 0)).map fun _ _ => trivial) fun t q _ => by
    cases q with
    | appr => trivial
    | hold i g => exact (Tot.left (tot_read1 _ i g)).map fun _ _ => trivial
    | bind a m => simp only [exec]; split <;> trivial
    | opn a m =>
      simp only [exec]; split
      · exact (tot_hp _).inR.map fun _ _ => trivial
      · trivial
omit hY

namespace Inv

open Lean.Grind
variable {K : Type} [Field K] {u : List K} (hu : All u)
include hu
theorem mass_all : (unif u).mass = 1 := mass_unif (List.ne_nil_of_mem (hu.mem 0))

end Inv
end Frm
