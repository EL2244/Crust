import OnProgram.Val
import OnProgram.Entry
/-! A private key of another length is refused. -/
namespace MlDsa.OnBinary
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf PCode
variable (O : Oracle)

theorem each_refuses (inp msg priv coins : Vec) (h : priv.size ≠ 4032) :
    (sign.Gives O [inp, msg, priv, coins] fun tr => tr = [.reply [] []]) ∧
    (sign_mu.Gives O [inp, msg, priv, coins] fun tr => tr = [.reply [] []]) ∧
    (quick.Gives O [inp, msg, priv, coins] fun tr => tr = [.reply [] []]) ∧
    quick_mu.Gives O [inp, msg, priv, coins] fun tr => tr = [.reply [] []] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    vc_start
    vc_split
    · vc; rfl
    · omega
theorem marks_refused (M x rnd : Bytes) (hr : rnd.length = 32) (h : x.length ≠ 4032) (quick ext : Bool) :
    marks O (OnProgram.entry (.sign quick ext)) [[], M, x, rnd] = [.reply [] []] := by
  have f : (OnProgram.entry (.sign quick ext)).head.fits 0 ([[], M, x, rnd].map (·.length)) = true := by
    simp only [List.map_cons, List.map_nil, hr]; cases quick <;> cases ext <;> rfl
  obtain ⟨a, b, c, d⟩ := each_refuses O #[] M.toArray x.toArray rnd.toArray h
  cases quick <;> cases ext
  · exact Proc.Gives.marks f a
  · exact Proc.Gives.marks f b
  · exact Proc.Gives.marks f c
  · exact Proc.Gives.marks f d
end MlDsa.OnBinary
