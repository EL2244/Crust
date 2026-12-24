import Sylvanite.Spec.Math.Passwords.WorldMap
import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Proof.Math.Oracle.Basic
/-! A simulator moved from one ideal world to another. -/
namespace Sylvanite.Final.Uc
open Model _root_.Sylvanite.Comp
variable {Q O Leak α : Type} {R : Q → Type} {M : Model Q R} {W W' : World Q R O} {free : Q → Prop}

variable (C : Carry W W') (X : Simulator M W Leak)

theorem Carry.sim_down (q) (s : X.σ × Fn) : (Uc.sim (C.sim X) q s).subst C.down = Uc.sim X q s := by
  show ((fun o => (o.1.1, o.1.2, o.2)) <$> ((X.step q s.1).subst C.up).sim Uc.access s.2).subst C.down = _
  simp only [Uc.sim, subst_map, sim_subst, subst_sim, C.access]

theorem Carry.fn_down (S : Scheme Q R Leak) (v lim) (q : Call free) (s : X.σ × Fn) :
    (functionality S (C.sim X) v lim q s).subst C.down = functionality S X v lim q s := by
  have rd : ∀ l : List (Index × Bytes), ∀ t, (l.mapM fun p => W.bytes <$> Uc.read (W := W') (p.1, t, p.2)).subst
      C.down = l.mapM fun p => W.bytes <$> Uc.read (W := W) (p.1, t, p.2) := fun l t => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, subst_bind, ih]; simp only [subst_map, C.read]; rfl
  have sd := C.sim_down X
  obtain ⟨t, f⟩ := s
  cases q <;> (try cases ‹Cli _›) <;> dsimp only [functionality]
  all_goals
    repeat' first
      | rfl
      | simp only [subst_bind, subst_map, sd, C.hash, C.read]
      | rw [rd]
      | rw [C.bytes]
      | split
      | (refine congrArg _ (funext fun _ => ?_))

theorem Carry.ideal (S : Scheme Q R Leak) (v lim) (Z : Env M free Leak α) :
    Uc.ideal S (C.sim X) v lim Z = Uc.ideal S X v lim Z := by
  refine (C.run _).trans (congrArg _ ((subst_map ..).trans (congrArg _ ((subst_sim ..).trans ?_))))
  congr 1; funext q s
  rcases q with q | q
  · exact C.sim_down X ..
  · exact C.fn_down X ..

end Sylvanite.Final.Uc
