import Shamir.Protocol.MissDefs
/-! Members that accept every γ hold the same ones. -/
namespace Faest.Shamir.Miss
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
variable {n : Nat} {G : Committee n} {F : Full G} {C : Choice n} {P : Program} {D : Nat}

theorem state_step (F : Full G) (r i) : F.state (r + 1) i = (F.me r i).update (F.op r) (F.inbox r i) := rfl

theorem gamma_succ (F : Full G) (r i) : (F.state (r + 1) i).gamma = match F.op r with
    | .gamma c _ => fun c' => if c' = c then ((G.values i (F.op r) (F.inbox r i)).getD · 0) else (F.state r i).gamma c'
    | _ => (F.state r i).gamma := by
  rw [state_step]
  generalize F.inbox r i = b
  cases F.op r <;> rfl

theorem gamma_eq (hv : ValueStep) (g : F.Good C P D) {i j} (hi : F.Honest i) (hj : F.Honest j) {t}
    (pi : ∀ u c s, u < t → F.op u = .gamma c s → F.passes u i = true) (pj : ∀ u c s, u < t → F.op u = .gamma c s → F.passes u j = true) :
    (F.state t i).gamma = (F.state t j).gamma := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih := ih (fun u c s l => pi u c s (by omega)) fun u c s l => pj u c s (by omega)
    rw [gamma_succ, gamma_succ]
    split
    · next c s e =>
      rw [ih, (hv n G F C P D g).sameValues t i j hi hj (by rw [e]; nofun) (by rw [e]; nofun) (pi t c s (by omega) e) (pj t c s (by omega) e)]
    · exact ih

end Faest.Shamir.Miss
