import Common.Hops.Proof.Eval
import Rime.Estimates.Repair.Proof.MoveWrapBase
import Rime.Estimates.Repair.Proof.MoveWrapTool
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} [M : Caps]

abbrev WX (G : Setting) := Dig × ℕ × ℕ × G.W.kem.CT
abbrev WY (G : Setting) : WX G → Type := fun _ => Dig
def mayW (_ : Fin M.messages) (_ : WX G) : Prop := True
abbrev WCall (G : Setting) := Keyed.Call Key (mayW (G := G))
abbrev WReply (G : Setting) := Keyed.Call.Reply (N := Key) (WY G) (mayW (G := G))
abbrev WCell (G : Setting) := Keyed.Cell Key (Fin M.messages) (WX G)
abbrev WAns (G : Setting) := Keyed.Cell.Ans (N := Key) (H := Fin M.messages) (WY G)
def wlaw : (c : WCell G) → PMF (WAns G c) := Keyed.Cell.law fun _ => unif Dig

def wEarlyHost : (x : WCall G) → Unit → Prog (WCell G) (WAns G) (WReply G x × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.name h) fun n => .ask (.base n x) fun y => .ret (y, s)
  | .show h, s => .ask (.name h) fun n => .ret (n, s)
section
variable {N H X : Type} {Y : X → Type} (may : H → X → Prop) [Fintype N] [Nonempty N]
def lateHostG : (x : Keyed.Call N may) → List (H × N) → Prog (Keyed.Cell N H X) (Keyed.Cell.Ans Y) (x.Reply Y may × List (H × N))
  | .ask n x, s => match s.find? fun p => p.2 = n ∧ may p.1 x with
    | some p => .ask (.own p.1 x) fun y => .ret (y, s)
    | none => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show h, s => match s.find? (·.1 = h) with
    | some p => .ret (p.2, s)
    | none => .draw (unif N) fun n => .ret (n, s ++ [(h, n)])
omit M in
theorem late_boxG (ν : (x : X) → PMF (Y x)) : Keyed.late (N := N) may ν = Hop.box (Keyed.Cell.law ν) [] (lateHostG may) fun _ => True := by
  unfold Keyed.late; congr
end
abbrev wLateHost := lateHostG (Y := WY G) (N := Key) (mayW (G := G))
theorem early_box : Keyed.early (mayW (G := G)) (fun _ => unif Dig) = Hop.box wlaw () wEarlyHost fun _ => True := by
  unfold Keyed.early; congr; funext x s; cases x <;> rfl
theorem late_box : Keyed.late (mayW (G := G)) (fun _ => unif Dig) = Hop.box wlaw [] wLateHost fun _ => True :=
  late_boxG _ _

def handle (m : ℕ) : Option (Fin M.messages) := if h : m < M.messages then some ⟨m, h⟩ else none
theorem handle_val {m : ℕ} {h : Fin M.messages} (e : handle m = some h) : h.val = m := by
  unfold handle at e; split_ifs at e; cases e; rfl
theorem handle_lt {m : ℕ} (hm : m < M.messages) : handle m = some ⟨m, hm⟩ := dif_pos hm
def wKeys : Relabel (V3 T) (Two (WReply G) (V3 T))
  | .inl (.wrap m gid j q ct) => (handle m).elim ⟨.inr (.inl (.wrap m gid j q ct)), id⟩
      fun h => ⟨.inl (.eval h (gid, j, q, ct) trivial), id⟩
  | .inr (.inl (.h (.wrap key gid j q ct))) => ⟨.inl (.ask key (gid, j, q, ct)), id⟩
  | z => ⟨.inr z, id⟩
def wEarly : (z : Z3 T) → Prog (Z3 T ⊕ WCell G) (Two (V3 T) (WAns G)) (V3 T z)
  | .inl (.wrap m gid j q ct) => (handle m).elim (call (Sum.inl (Sum.inl (Spot.wrap m gid j q ct)) : Z3 T ⊕ WCell G))
      fun h => (call (Sum.inr (.name h : WCell G)) : Prog (Z3 T ⊕ WCell G) (Two (V3 T) (WAns G)) Key) >>= fun n =>
        call (Sum.inr (.base n (gid, j, q, ct) : WCell G))
  | .inr (.inl (.h (.wrap key gid j q ct))) => call (Sum.inr (.base key (gid, j, q, ct) : WCell G))
  | z => call (Sum.inl z)
def wTwo : Relabel (V3 T) (Two (V3 T) (WAns G))
  | .inl (.key m) => (handle m).elim ⟨.inl (.inl (.key m)), id⟩ fun h => ⟨.inr (.name h), id⟩
  | .inr (.inl (.h (.wrap key gid j q ct))) => ⟨.inr (.base key (gid, j, q, ct)), id⟩
  | z => ⟨.inl z, id⟩
def wThree : Relabel (V3 T) (Two (V3 T) (WAns G))
  | .inl (.wrap m gid j q ct) => (handle m).elim ⟨.inl (.inl (.wrap m gid j q ct)), id⟩
      fun h => ⟨.inr (.own h (gid, j, q, ct)), id⟩
  | .inr (.inl (.h (.wrap key gid j q ct))) => ⟨.inr (.base key (gid, j, q, ct)), id⟩
  | z => ⟨.inl z, id⟩
def wBack : Z3 T ⊕ WCell G → Z3 T
  | .inl z => z
  | .inr (.base n (gid, j, q, ct)) => .inr (.inl (.h (.wrap n gid j q ct)))
  | .inr (.name h) => .inl (.key h.val)
  | .inr (.own h (gid, j, q, ct)) => .inl (.wrap h.val gid j q ct)
theorem two_back (z : Z3 T) : wBack (wTwo z).1 = z := by
  rcases z with c | (o | c)
  · cases c with
    | key m =>
      simp only [wTwo]; rcases e : handle m with _ | h
      · rfl
      · exact congrArg (fun k => Sum.inl (Spot.key k)) (handle_val e)
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
theorem three_back (z : Z3 T) : wBack (wThree z).1 = z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct =>
      simp only [wThree]; rcases e : handle m with _ | h
      · rfl
      · exact congrArg (fun k => Sum.inl (Spot.wrap k gid j q ct)) (handle_val e)
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
theorem two_law (z : Z3 T) : (laws law3 wlaw (wTwo z).1).map (wTwo z).2 = law3 z := by
  rcases z with c | (o | c)
  · cases c with
    | key m => simp only [wTwo]; rcases handle m with _ | h <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · cases o with
    | h x => cases x <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · exact PMF.map_id _
theorem three_law (z : Z3 T) : (laws law3 wlaw (wThree z).1).map (wThree z).2 = law3 z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct => simp only [wThree]; rcases handle m with _ | h <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · cases o with
    | h x => cases x <;> exact PMF.map_id _
    | _ => exact PMF.map_id _
  · exact PMF.map_id _
theorem early_route (z : Z3 T) :
    (wKeys.route z).serve (Hop.under (V3 T) wEarlyHost) () = (·, ()) <$> wEarly z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct => simp only [Relabel.route, wKeys, wEarly]; rcases handle m with _ | h <;> rfl
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
theorem late_route (z : Z3 T) :
    (wKeys.route z).serve (Hop.under (V3 T) wLateHost) [] = (·, []) <$> wThree.route z := by
  rcases z with c | (o | c)
  · cases c with
    | wrap m gid j q ct => simp only [Relabel.route, wKeys, wThree]; rcases handle m with _ | h <;> rfl
    | _ => rfl
  · cases o with
    | h x => cases x <;> rfl
    | _ => rfl
  · rfl
end Rime.Estimates.Repair.Moves
