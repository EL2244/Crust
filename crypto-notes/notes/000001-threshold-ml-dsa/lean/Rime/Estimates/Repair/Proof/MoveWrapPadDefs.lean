import Rime.Estimates.Repair.Proof.MoveWrapTwoLevel
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} [M : Caps]

abbrev PY (G : Setting) : Unit → Type := fun _ => Fin G.width → Key
def mayP (_ : Fin M.messages) (_ : Unit) : Prop := True
abbrev PCall := Keyed.Call Dig (mayP (M := M))
abbrev PReply (G : Setting) := Keyed.Call.Reply (N := Dig) (PY G) mayP
abbrev PCell := Keyed.Cell Dig (Fin M.messages) Unit
abbrev PAns (G : Setting) := Keyed.Cell.Ans (N := Dig) (H := Fin M.messages) (PY G)
def plaw : (c : PCell) → PMF (PAns G c) := Keyed.Cell.law fun _ => unif _
def pEarlyHost : (x : PCall) → Unit → Prog (PCell) (PAns G) (PReply G x × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
abbrev pLateHost := lateHostG (Y := PY G) (N := Dig) mayP
theorem early_pbox : Keyed.early (Y := PY G) mayP (fun _ => unif _) = Hop.box (plaw (G := G)) () (pEarlyHost (G := G)) fun _ => True := by
  unfold Keyed.early; congr; funext x s; cases x <;> rfl
theorem late_pbox : Keyed.late (Y := PY G) mayP (fun _ => unif _) = Hop.box (plaw (G := G)) [] (pLateHost (G := G)) fun _ => True :=
  late_boxG _ _

def pKeys : Relabel (V3 T) (Two (PReply G) (V3 T))
  | .inl (.pad m) => (handle m).elim ⟨.inr (.inl (.pad m)), id⟩ fun h => ⟨.inl (.eval h () trivial), id⟩
  | .inr (.inl (.h (.pad d))) => ⟨.inl (.ask d ()), id⟩
  | z => ⟨.inr z, id⟩
def pEarly : (z : Z3 T) → Prog (Z3 T ⊕ PCell) (Two (V3 T) (PAns G)) (V3 T z)
  | .inl (.pad m) => (handle m).elim (call (Sum.inl (Sum.inl (Spot.pad m)) : Z3 T ⊕ PCell))
      fun h => (call (Sum.inr (.name h : PCell)) : Prog (Z3 T ⊕ PCell) (Two (V3 T) (PAns G)) Dig) >>= fun n =>
        call (Sum.inr (.base n () : PCell))
  | .inr (.inl (.h (.pad d))) => call (Sum.inr (.base d () : PCell))
  | z => call (Sum.inl z)
def canonHandle (m : ℕ) (x : WX G) : Option (Fin M.messages) := if x = canon G then handle m else none
theorem canonHandle_some {m : ℕ} {x : WX G} {h : Fin M.messages} (e : canonHandle m x = some h) : h.val = m ∧ x = canon G := by
  unfold canonHandle at e; split_ifs at e with hx
  · exact ⟨handle_val e, hx⟩
def pTwo : Relabel (V3 T) (Two (V3 T) (PAns G))
  | .inl (.wrap m gid j q ct) => (canonHandle m (gid, j, q, ct)).elim ⟨.inl (.inl (.wrap m gid j q ct)), id⟩
      fun h => ⟨.inr (.name h), id⟩
  | .inr (.inl (.h (.pad d))) => ⟨.inr (.base d ()), id⟩
  | z => ⟨.inl z, id⟩
def pThree : Relabel (V3 T) (Two (V3 T) (PAns G))
  | .inl (.pad m) => (handle m).elim ⟨.inl (.inl (.pad m)), id⟩ fun h => ⟨.inr (.own h ()), id⟩
  | .inr (.inl (.h (.pad d))) => ⟨.inr (.base d ()), id⟩
  | z => ⟨.inl z, id⟩
def pBack : Z3 T ⊕ PCell → Z3 T
  | .inl z => z
  | .inr (.base n _) => .inr (.inl (.h (.pad n)))
  | .inr (.name h) => .inl (.wrap h.val (canon G).1 (canon G).2.1 (canon G).2.2.1 (canon G).2.2.2)
  | .inr (.own h _) => .inl (.pad h.val)
theorem ptwo_back (z : Z3 T) : pBack (pTwo z).1 = z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct =>
      simp only [pTwo]; rcases e : canonHandle m (gid, j, q, ct) with _ | h
      · rfl
      · obtain ⟨h1, h2⟩ := canonHandle_some e
        show Sum.inl (Spot.wrap h.val _ _ _ _) = _; rw [h1, ← h2]
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
theorem pthree_back (z : Z3 T) : pBack (pThree z).1 = z := by
  rcases z with c | (o | c)
  · cases c with
    | pad m =>
      simp only [pThree]; rcases e : handle m with _ | h
      · rfl
      · exact congrArg (fun k => Sum.inl (Spot.pad k)) (handle_val e)
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
theorem ptwo_law (z : Z3 T) : (laws law3 plaw (pTwo z).1).map (pTwo z).2 = law3 z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct => simp only [pTwo]; rcases canonHandle m (gid, j, q, ct) with _ | h <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · cases o with
    | h x => cases x <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · exact PMF.map_id _
theorem pthree_law (z : Z3 T) : (laws law3 plaw (pThree z).1).map (pThree z).2 = law3 z := by
  rcases z with c | (o | c)
  · cases c with
    | pad m => simp only [pThree]; rcases handle m with _ | h <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · cases o with
    | h x => cases x <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · exact PMF.map_id _
theorem early_proute (z : Z3 T) :
    (pKeys.route z).serve (Hop.under (V3 T) pEarlyHost) () = (·, ()) <$> pEarly z := by
  rcases z with c | (o | c)
  · cases c with
    | pad m => simp only [Relabel.route, pKeys, pEarly]; rcases handle m with _ | h <;> rfl
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
theorem late_proute (z : Z3 T) :
    (pKeys.route z).serve (Hop.under (V3 T) pLateHost) [] = (·, []) <$> pThree.route z := by
  rcases z with c | (o | c)
  · cases c with
    | pad m => simp only [Relabel.route, pKeys, pThree]; rcases handle m with _ | h <;> rfl
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
end Rime.Estimates.Repair.Moves.Wrap
