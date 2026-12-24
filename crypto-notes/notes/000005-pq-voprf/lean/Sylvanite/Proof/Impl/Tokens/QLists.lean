import Sylvanite.Spec.Tokens.QLists
import Sylvanite.Proof.Math.Quantum.Beats
import Sylvanite.Proof.Impl.Tokens.Shipped
import Sylvanite.Proof.Impl.Tokens.ClosedServers
/-! The claims of Spec/Tokens/QLists.lean. -/
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Final.Model Final.Scheme Code Served
variable {P : Params} {C : Consts P} {k : Kind} {x : Numbers} {g c : ℕ} {X : Quantum.Reg Tok.Bytes}

section
variable {N : Proofs P C.hashes} {U : Thin C N} {Leak : Type} {r : U.Pair Leak}
  {S : Scheme Tok.Bytes (Bridge.RB Tok.Bytes Block) Leak}

theorem named_cheaper (home) (A : (Qrom X).Adv NQ (NQ.Ans Leak) Unit) :
    Forwards (fun _ => False) (namedForger S k home A) A :=
  fun _ _ _ h => (cost_wrap (k := namedServers S k home) (w' := fun _ => 0) (fun q s => letI := Hashing.oracle q.1
    (cost_servers S _ (a := 0) (b := 0) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) k home q.2 s).mono
      (by cases q.2 <;> exact le_rfl)) h {}).map _

theorem naming_passes (A : (Qrom X).Adv FQ (FQ.Ans Leak) Unit) : Forwards Used (naming A) A := by
  refine fun u _ hu h => (cost_wrap (w' := fun _ => 0) (fun q _ => ?_) h ()).map _
  have a (o now j) : (askHash (M := Qrom X) (Leak := Leak) (contextIn o now j)).Cost (Sum.elim u fun _ => 0) 0 :=
    .query' (n := 0) (fun _ => .pure ..) (hu _ (by
      have : kindOf (contextIn o now j) = 0 := by
        simp [kindOf, contextIn, Hash.wordAt, List.replicate]; decide
      refine ⟨by simp [Spare, this], ?_⟩
      have := o.secret.property
      simp [contextIn, bytesV, be, this])).le
  cases q
  case redeem => exact (a ..).bind (m := 0) fun _ => (a ..).bind (m := 0) fun _ => (Comp.Cost.ask _).map _
  all_goals exact (Comp.Cost.ask _).map _

theorem qlists (l : Laws S c) (m : Sylvanite.Tok.Matches k S) {good} (h : r.Holds x g S good) :
    QLists k x g X r S (S.play good (Qrom X)) := fun home A _ w =>
  h.beats (forger_within w) (named_cheaper home A) fun _ _ _ => (over_le (.qrom X) l m home A).trans
end

theorem qlistsShip {F : Type} [Field F] [Fintype F] [Algebra (ZMod P.q) F] {c : Nizk.ClientCfg P F} {p : Nizk.KeyCfg P}
    {D : Data C (proofs C.hashes c p)} {id} {U : Thin C (proofs C.hashes c p)} {r : U.Pair (Option Bool)}
    (s : OnPlain D id) (h : QLists k x g X r (D.spec.mapLeak noAttempt) (D.qplay noAttempt X)) :
    QListsShip k x g X D id r :=
  ⟨serversShip s fun home B n w => h home B n w, fun _ _ F _ u m hu a => naming_passes _ u m hu
    ((cost_wrap (w' := fun _ => 0) (cost_relay _ (v := fun _ => 0) (by simp) (by simp) (by simp) (by simp) F)
      a []).map _)⟩

end Sylvanite.Impl.Tok
