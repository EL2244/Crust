import NistP.GoSmall.Words.ElementsRead
import NistP.GoSmall.Words.ModulusCheck
import NistP.GoSmall.Words.BitsRead
import NistP.GoSmall.Words.ModulusRead
import NistP.GoSmall.Words.Vamd64Read
import NistP.GoSmall.Words.Varm64Read
import NistP.GoSmall.Words.Kernel
import NistP.Edge.QuietFind
import NistP.Edge.QuietSound
/-! # Constant time of the word code, as text -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Time
open NistP.Edge NistP.Edge.Q

/-- A function with the places of its secret integer arguments: all, but for the digit of `pick` and `entry`.  What lies in memory is secret. -/
def entry (u : Sym.Sum) : String × List Nat :=
  (u.name, if u.name.startsWith "pick" || u.name.startsWith "entry" then [] else (u.params.zipIdx.filter (·.1 == .word)).map (·.2))
/-- Not the inversion of public numbers and the inner `update`. -/
def kept (f : String) : Bool := !f.startsWith "inversePublic" && !f.startsWith "modulus.update"
def entries (jobs : List Sym.Job) : List (String × List Nat) := (jobs.map (entry ·.sum)).eraseDups.filter (kept ·.1)

theorem quiet (K : Plan) {P : Program} {jobs : List Sym.Job}
    (h : (K.ok P && K.far == [].map Q.key && K.fixed == [].map Q.key && (entries jobs).all fun e => K.enters P e.1 e.2) = true) (X : Outside) :
    ∀ e ∈ entries jobs, Quiet P X e.1 e.2 [] := quiet_all (fixed := []) nofun h

def plan (P : Program) (jobs : List Sym.Job) : Plan := (find P [] [] (fun _ _ => none) (entries jobs) []).1
def_value E : Plan := plan Elements.lit Elements.jobs
def_value E' : Plan := plan Elements.litArm Elements.jobs
def_value M : Plan := plan Modulus.lit Modulus.jobs
def_value A : Plan := plan Modulus.litArm Modulus.jobs
def_value B : Plan := plan Bits.lit Bits.jobs
def_value V : Plan := plan Vamd64.lit Vamd64.jobs
def_value V' : Plan := plan Varm64.lit Varm64.jobs

/-- STATUS: in the functions on elements, branches, addresses, shift counts, comparisons, divisions and calls depend on the pointers only, and in `pick` on the digit. Compilers are outside. -/
theorem elements : ∀ arm X, ∀ e ∈ entries Elements.jobs, Quiet (Elements.textOn arm) X e.1 e.2 []
  | false => Elements.textOn_false.trans Elements.text_eq ▸ quiet E (by kernel_decide)
  | true => Elements.textOn_true.trans Elements.textArm_eq ▸ quiet E' (by kernel_decide)
/-- STATUS: the functions of modulus.go are quiet in this sense, but for the inversion of public numbers; `update` only within its callers. -/
theorem modulus : ∀ arm X, ∀ e ∈ entries Modulus.jobs, Quiet (Modulus.textOn arm) X e.1 e.2 []
  | false => Modulus.textOn_false.trans Modulus.text_eq ▸ quiet M (by kernel_decide)
  | true => Modulus.textOn_true.trans Modulus.textArm_eq ▸ quiet A (by kernel_decide)
/-- STATUS: digits, leftmost and the conversions of bytes are quiet. -/
theorem bits : ∀ X, ∀ e ∈ entries Bits.jobs, Quiet Bits.text X e.1 e.2 [] := Bits.text_eq ▸ quiet B (by kernel_decide)
/-- STATUS: split, merge and woven of planes and pairs are quiet, and entry but for its digit. -/
theorem amd64 : ∀ X, ∀ e ∈ entries Vamd64.jobs, Quiet Vamd64.text X e.1 e.2 [] := Vamd64.text_eq ▸ quiet V (by kernel_decide)
/-- STATUS: the Go functions of trios are quiet, entry but for its digit. -/
theorem arm64 : ∀ X, ∀ e ∈ entries Varm64.jobs, Quiet Varm64.text X e.1 e.2 [] := Varm64.text_eq ▸ quiet V' (by kernel_decide)

end NistP.GoSmall.Words.Time
