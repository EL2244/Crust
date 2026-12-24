import Rime.Estimates.Repair.Proof.MoveWrapLow4
import Rime.Estimates.Repair.Proof.MoveWrapOneEarly
import Rime.Estimates.Repair.Proof.MoveWrapPadLate
import Rime.Estimates.Repair.Proof.MoveWrapTwoCanon
open Common.Hop Rime.Estimates.Keygen
noncomputable section
namespace Rime.Estimates.Repair.Moves.Wrap
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Keygen (Asks serve_via serve_still leaves_via via_via via_call serve_bind')
variable {G : Setting} {T : Signer G} [M : Caps] {β : Type}
theorem early_pserve (p : Prog (Z3 T) (V3 T) β) :
    (p.via pKeys.route).serve (Hop.under (V3 T) pEarlyHost) () = (·, ()) <$> p.via pEarly := by
  rw [Keygen.serve_via]; exact Keygen.serve_still early_proute p
theorem ptwo_early_inr (w : Ora T ⊕ Still.Keygen.Cell G) : pTwo.route (Sum.inr w) = pEarly (T := T) (Sum.inr w) := by
  rcases w with o | c
  · cases o with
    | h x => cases x <;> exact id_map _
    | _ => exact id_map _
  · exact id_map _
theorem pfirst_early (c : Win) : (fFirst 3 T c).via pTwo.route = (fFirst 4 T c).via pEarly := by
  rw [fFirst_eq, fFirst_eq, Hop.via_bind, Hop.via_bind, via_second ptwo_early_inr]; rfl
theorem plast_early (c : Win) (a : Forgery G) (st : Over G × Still.State T) :
    (fLast 3 T c a st).via pTwo.route = (fLast 4 T c a st).via pEarly := by
  rw [fLast_eq, fLast_eq]; exact via_second ptwo_early_inr _
theorem pEarly_pad {m : ℕ} (hm : m < M.messages) :
    pEarly (T := T) (Sum.inl (.pad m)) = (call (Sum.inr (.name ⟨m, hm⟩ : PCell)) : Prog (Z3 T ⊕ PCell) (Two (V3 T) (PAns G)) Dig) >>=
      fun n => call (Sum.inr (.base n () : PCell)) := by
  simp only [pEarly, handle_lt hm]; rfl
theorem ptwo_canon {m : ℕ} (hm : m < M.messages) :
    (pTwo (T := T)).route (Sum.inl (.wrap m 0 0 0 (canon G).2.2.2)) = call (Sum.inr (.name ⟨m, hm⟩ : PCell)) := by
  unfold Relabel.route
  rw [show pTwo (T := T) (Sum.inl (.wrap m 0 0 0 (canon G).2.2.2)) = ⟨.inr (.name ⟨m, hm⟩), id⟩ by
    have : ((0 : Dig), (0 : ℕ), (0 : ℕ), (canon G).2.2.2) = canon G := rfl
    simp [pTwo, canonHandle, this, handle_lt hm]]; rfl
theorem side_canon {m : ℕ} (hm : m < M.messages) (t : Still.State T) :
    ((side (.wrap m 0 0 0 (canon G).2.2.2) : Mid T _).serve down t).via pTwo.route =
      (·, t) <$> (call (Sum.inr (.name ⟨m, hm⟩ : PCell)) : Prog (Z3 T ⊕ PCell) (Two (V3 T) (PAns G)) Dig) := by
  rw [side_serve, Hop.via_map, Keygen.via_call, ptwo_canon hm]
theorem ptwo_wrap {m : ℕ} {gid : Dig} {j q : ℕ} {ct : G.W.kem.CT} (hj : j ≠ 0) :
    (pTwo (T := T)).route (Sum.inl (Spot.wrap m gid j q ct)) = call (Sum.inl (Sum.inl (Spot.wrap m gid j q ct))) := by
  unfold Relabel.route
  rw [show pTwo (T := T) (Sum.inl (Spot.wrap m gid j q ct)) = ⟨.inl (.inl (Spot.wrap m gid j q ct)), id⟩ by
    have : (gid, j, q, ct) ≠ canon G := fun h => hj (by simpa [canon] using congrArg (·.2.1) h)
    simp [pTwo, canonHandle, this]]; rfl
theorem down_pearly {y : Still.Call T ⊕ Spot G} (hy : Low4 y) (t : Still.State T) :
    (down y t).via pEarly = ((unpad y).serve down t).via pTwo.route := by
  rcases y with x | c
  · rw [show (unpad (Sum.inl x) : Mid T _) = call (Sum.inl x) from rfl, serve_one]
    exact via_second (fun w => (ptwo_early_inr w).symm) _
  · cases c with
    | key m => exact hy.elim
    | pad m =>
      have hm : m < M.messages := hy
      show pEarly (Sum.inl (Spot.pad m)) >>= (fun v => Prog.ret (v, t)) = _
      rw [pEarly_pad hm, show (unpad (Sum.inr (Spot.pad m)) : Mid T _) = (side (.wrap m 0 0 0 (canon G).2.2.2) : Mid T _) >>= fun d =>
        hash (.pad d) from rfl, serve_bind', Hop.via_bind, side_canon hm]
      rfl
    | wrap m gid j q ct =>
      have hj : j ≠ 0 := hy
      rw [show (unpad (Sum.inr (Spot.wrap m gid j q ct)) : Mid T _) = call (Sum.inr (Spot.wrap m gid j q ct)) from rfl, serve_one]
      show pEarly _ >>= _ = (pTwo (T := T)).route _ >>= _
      rw [ptwo_wrap hj]; rfl
    | _ => rfl
theorem nest_pearly (x : Call T) {s : Over G} (hs : Small s) (t : Still.State T) :
    (Law.nest (mhost 4) down x (s, t)).via pEarly =
      (Law.nest (fun (x : Call T) s => (mhost 4 x s).via unpad) down x (s, t)).via pTwo.route := by
  unfold Law.nest; dsimp only
  rw [Hop.via_map, Hop.via_map, Hop.via_serve, Keygen.serve_via, Hop.via_serve]
  congr 1
  exact serve_congr (fun y t hy => down_pearly hy t) (asks_mhost4 x hs) t
theorem early_pchance (tl : Tools) (c : Win) (A : (Party G → Option G.W.identity.VK) → Prog (Call T) Call.Reply (Forgery G)) :
    (Keyed.early (Y := PY G) mayP (fun _ => unif _)).chance ((pLayer T c).run A) = (flatPad T c).chance A := by
  rw [early_pbox, pLayer, box_layer (J := fun _ _ => True) ((fFirst 4 T c).via pEarly)
    (fun x st => (Law.nest (mhost 4) down x st).via pEarly) (fun a st => (fLast 4 T c a st).via pEarly) ?_ ?_ ?_ A]
  · rw [flatPad, ← on_relabel tl pTwo pBack ptwo_back ptwo_law _ _ _ A, pfirst_early]
    simp only [plast_early]
    refine on_inv (fun st : Over G × Still.State T => Small st.1) ?_ ?_ ?_ A
    · rw [fFirst_eq]; exact leaves_via _ (leaves_bind (leaves_true _) fun _ _ => ⟨Nat.zero_le _, fun o ho => nomatch ho⟩)
    · rintro x ⟨s, t⟩ hs; exact leaves_via _ (nest_small 4 x hs t)
    · rintro x ⟨s, t⟩ hs; exact nest_pearly x hs t
  · rw [early_pserve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
  · intro x s t _; rw [early_pserve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
  · intro a s t _; rw [early_pserve]; exact ⟨(Functor.map_map ..).trans (id_map _), leaves_map _ fun _ => trivial⟩
end Rime.Estimates.Repair.Moves.Wrap
