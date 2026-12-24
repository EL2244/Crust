import Sylvanite.Proof.Defs.Tokens.IndTop
import Sylvanite.Proof.Impl.Tokens.MachineView
import Sylvanite.Proof.Math.Tokens.Pub
import Sylvanite.Spec.Tokens.Claims
import Sylvanite.Proof.Math.Tokens.MacQrom
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Bytes.WireOmu
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Proof.Math.Tokens.Wrap
/-! The costs of `call`, `show'`, `relay1` and `top`, and the hashes and calls of `topped`. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model machine Engine Gate Sylvanite.Ind Comp

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak α : Type} {l : Limits} {slack : ℕ} {ok : accept.Config → Prop}
  {code : U8} {k : Kind} {w : (M.E ⊕ Q) ⊕ Timed → ℕ} {a b : ℕ}

section
variable (hw : ∀ q, w (.inr q) ≤ a * q.1.steps + b * q.1.shows)
include hw

theorem cost_call (q : Timed) : (call q : Up M Leak _).Cost w (a * q.1.steps + b * q.1.shows) := (Cost.ask _).mono (hw q)

theorem cost_show (h now x) : (show' h now x : Up M Leak _).Cost w b := by
  cases x <;> first | exact .pure .. | exact ((cost_call hw _).mono (by simp [UQ.steps, UQ.shows])).map _

theorem cost_relay1 (i s h) : (relay1 l slack ok code k i s h : Up M Leak _).Cost w (a + b) := by
  have free (q : Timed) (e : a * q.1.steps + b * q.1.shows = 0) : (call q : Up M Leak _).Cost w 0 := e ▸ cost_call hw q
  cases i <;> simp only [relay1] <;> try exact .pure ..
  · split
    swap; · exact .pure ..
    split
    swap; · exact .pure ..
    refine Cost.bind' (n := 0) (m := b) ?_ (fun _ => Cost.bind' (free _ rfl) (fun r => ?_) (zero_add _).le) (by omega)
    · cases s.obj _ _; exacts [(free _ rfl).map _, .pure ..]
    · cases r; exacts [.pure .., (cost_show hw ..).map _]
  · split
    swap; · exact .pure ..
    split
    · exact .pure ..
    refine Cost.bind ((cost_call hw _).mono (by simp [UQ.steps, UQ.shows])) fun r => ?_
    split; exacts [.pure .., (cost_show hw ..).map _]

theorem cost_top (q s) : (top l slack ok code k q s : Up M Leak _).Cost w ((a + b) * weight q) := by
  rcases q with ⟨n, m, i⟩ | ⟨_, u⟩ | _ | _
  · cases i
    case close => exact .pure ..
    case setup => exact .pure ..
    all_goals exact ((cost_relay1 hw ..).map _).mono (by simp [weight])
  · exact u.elim
  all_goals exact .pure ..
end

variable {A : M.Adv (Obs leakage) (Obs.Ans _) α} {n m : ℕ}

theorem topped_hashes (h : Model.Hashes A n) : Model.Hashes (topped l slack ok code k A : Up M Leak α) n :=
  (Hashes.wrap (w := fun _ => 0) (m := 0) (fun q s => (cost_top (a := 0) (b := 0) (by simp) q s).mono (by simp)) h
    (Calls.zero A) _).map _

theorem topped_steps (h : Calls A weight m) : Calls (topped l slack ok code k A : Up M Leak α) (·.1.steps) m :=
  (Calls.wrap (fun q s => (cost_top (a := 1) (b := 0) (by simp) q s).mono (by simp)) h _).map _

theorem topped_shows (h : Calls A weight m) : Calls (topped l slack ok code k A : Up M Leak α) (·.1.shows) m :=
  (Calls.wrap (fun q s => (cost_top (a := 0) (b := 1) (by simp) q s).mono (by simp)) h _).map _

end Sylvanite.Tok.Ind
