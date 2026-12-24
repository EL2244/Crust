import LargeTables.Statement.Wire.Game
import Common.Tools.Prog

/-! # The moves after a pass read their family of calls through the hash alone -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly Common.Prog Finset Function Classical
open MoulinTables (Shares)
variable {p : Profile} {R : Rings p} {X X' : Type} {Y : X → Type} {Y' : X' → Type}
  (g : (z : X ⊕ Table R) → With R X' Y' (Two Y Table.Val z)) (hg : ∀ z, g (.inr z) = look z)

theorem via_mapM {Q Q' α β : Type} {A : Q → Type} {A' : Q' → Type} (k : (x : Q) → Prog Q' A' (A x)) (f : α → Prog Q A β) (l : List α) :
    (l.mapM f).via k = l.mapM fun a => (f a).via k := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, via_bind, ih, via_pure]
include hg
theorem via_look (z : Table R) : (look z : With R X Y _).via g = look z := (via_call ..).trans (hg z)
theorem via_macs (C : Finset p.Party) (v j y) : (macs C v j y : With R X Y _).via g = macs C v j y := by
  simp only [macs, via_each, via_ite, via_look g hg, via_pure]
theorem via_chain (v i j) : (chain v i j : With R X Y _).via g = chain v i j := by
  simp only [chain, via_bind, via_mapM, via_look g hg, via_pure]
theorem via_send (C : Finset p.Party) (m : Mine R) (j chals A y l) : (m.send C j chals A y l : With R X Y _).via g = m.send C j chals A y l := by
  have k : (keyed j l : With R X Y _).via g = keyed j l := by
    cases l <;> simp only [keyed, via_map, via_each, via_bind, via_look g hg, via_pure]
  have s : (m.shut C j chals l : With R X Y _).via g = m.shut C j chals l := by
    cases l <;> simp only [Mine.shut, via_each, via_ite, via_bind, via_look g hg, via_macs g hg, via_pure]
  have b : (bodies j l : With R X Y _).via g = bodies j l := by
    cases l <;> simp only [bodies, via_map, via_each, via_ite, via_bind, via_look g hg, via_chain g hg, via_pure]
  simp only [Mine.send, via_bind, via_look g hg, k, s, b, via_pure]
theorem via_holds (π : Proof R) (C : Finset p.Party) (v j y) : (π.holds C v j y : With R X Y _).via g = π.holds C v j y := by
  simp only [Proof.holds, via_bind, via_each, via_ite, via_look g hg, via_pure]
omit hg in
theorem via_booked (W : Desk R) (C : Finset p.Party) (Q : ℕ) (hashed : Bytes → With R X Y Out) (x : Call p) :
    (W.booked C Q hashed x).via g = W.booked C Q (fun z => (hashed z).via g) x := by
  simp only [Desk.booked, via_map, via_serve]
  congr 2; funext c T
  rcases c with z | z
  · exact via_map ..
  · cases z <;> first | rfl | exact via_sample ..
/-- **A move is natural in the family of calls.** -/
theorem via_move (W : Desk R) (C : Finset p.Party) (Q : ℕ) (hashed : Bytes → With R X Y Out) (ν : Shares → PMF Pair) (x : Move R) :
    (W.move C Q hashed ν x).via g = W.move C Q (fun z => (hashed z).via g) ν x := by
  rcases x with z | ⟨j, a⟩ | ⟨j, n, D, c, π⟩ | ⟨j, n, i, k⟩ | x
  · simp only [Desk.move, via_map, via_look g hg]
  · simp only [Desk.move, via_ite, via_bind, via_map, via_sample, via_send g hg, via_pure]
  · simp only [Desk.move]
    cases W.book.next j n D c with
    | none => rfl
    | some o => simp only [Option.elim, via_ite, via_bind, via_map, via_holds g hg, via_send g hg, via_pure]
  · simp only [Desk.move]
    cases W.shown j n i with
    | none => rfl
    | some o => simp only [Option.elim, via_bind, via_look g hg, via_pure]
  · cases x with
    | plus κ l i => exact via_booked g W C Q hashed (.plus κ l i)
    | list j l =>
      simp only [Desk.move, via_bind, via_pure, via_ite, via_map, via_send g hg]
      exact congrArg (· >>= _) (via_booked g W C Q hashed (.list j l))
    | number j n t =>
      simp only [Desk.move, via_bind]
      refine congrArg₂ (· >>= ·) (via_booked g W C Q hashed (.number j n t)) (funext fun r => ?_)
      cases r.1 <;> simp only [Option.elim, via_pure, via_map, via_send g hg]
    | _ => rfl

end LargeTables.Wire
