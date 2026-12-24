import Model.AS.GMain
import Model.AW.Main
import Model.AM.Hop
/-! Budgets, and the hop. -/
namespace E2E.AS.Gu
open MM Fields Classical Skel Skel.Prog E2E.AL E2E.AB
open AW (QS)

theorem bud_first {Q A α β : Type} {c : Q → Nat} {T : Prog Q A α} {f : α → Prog Q A β} : ∀ {n}, Budget c (T.bind f) n → Budget c T n := by
  induction T with
  | ret a => exact fun _ => trivial
  | ask q k ih => exact fun h => ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k ih => exact fun h b hb => ih b (h b hb)
section
variable {c : QS Job → Nat} {u : Nat} (h1 : ∀ x, c (.hash x) = u) (h2 : ∀ m i, c (.corruption m i) = 0)
include h2 in
theorem spare_bud (m : Nat) : ∀ l s, Budget c (spare m l s) 0
  | [], _ => trivial
  | _ :: l, s => ⟨Nat.le_of_eq (h2 ..), fun a => by
    cases a <;> first | exact budget_fail _ _ | exact (spare_bud m l _).mono (Nat.zero_le _)⟩
include h1 in
theorem lift_bud {α : Type} {T : Prog Bytes Y α} : ∀ {n}, Budget (fun _ => u) T n → Budget c (liftS T) n := by
  induction T with
  | ret a => exact fun _ => trivial
  | coin d k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih =>
    intro n h; unfold liftS
    refine And.intro (h1 x ▸ h.1) fun a => ?_
    dsimp only; split
    · exact h1 x ▸ ih _ (h.2 _)
    · exact budget_fail _ _
include h1 h2 in
theorem last_bud (E s t) : Budget c (last E s t) (3 * u) := by
  unfold last; split
  · split
    · refine ((spare_bud h2 ..).bind (m := 3 * u) fun _ => ?_).mono (by omega)
      dsimp only; split
      · exact lift_bud h1 ⟨by dsimp only; omega, fun _ => ⟨by dsimp only; omega, fun _ => ⟨by dsimp only; omega, fun _ => trivial⟩⟩⟩
      · exact budget_fail _ _
    · exact budget_fail _ _
  · exact budget_fail _ _
end
theorem note_bud {c : VQA → Nat} (h : ∀ n p g N, c (.q (.forge n g.k [] []) N) ≤ c (.q (.guess n p g) N)) (t q) : Budget c (note t q) (c q) :=
  ⟨by unfold plainQ; split; exact h ..; exact Nat.le_refl _, fun _ => trivial⟩
theorem hopBH : StmtBH := fun X E j _ T a b ha hb =>
  have d := hopBB X E j _ (T.via note ([], none)) a b (Budget.via (note_bud fun _ _ _ _ => .refl) ha _) (Budget.via (note_bud fun _ _ _ _ => .refl) hb _)
  ⟨(bud_first d.1).bind fun _ => last_bud (u := 1) (fun _ => rfl) (fun _ _ => rfl) .., (bud_first d.2).bind (m := 0) fun _ =>
    last_bud (u := 0) (fun _ => rfl) (fun _ _ => rfl) ..⟩
theorem _root_.E2E.AS.hopGuess : StmtGuess simG := guess_of AD.hopEV hopBG hopBH AW.hopWN AW.two

end E2E.AS.Gu
