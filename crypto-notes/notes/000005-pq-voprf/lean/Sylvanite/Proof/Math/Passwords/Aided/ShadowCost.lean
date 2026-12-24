import Sylvanite.Proof.Math.Passwords.Aided.ShadowDefs
/-! What the simulator `behind` spends. -/
namespace Sylvanite.Pw.Back
open Final Final.Model Final.Uc
open Sylvanite.Comp hiding pure

variable {Leak O : Type} {M : Model Bytes H} {W : World Bytes H O} [IsEmpty W.M.E]
  (S : Scheme Bytes H Leak) {X : Simulator M W Leak} (ver : Bool)
  {w : (W.M.E ⊕ (Bytes ⊕ Point)) ⊕ Triple → ℕ} {x : (M.E ⊕ Bytes) ⊕ Uc.SimQ → ℕ} (h : ∀ q s, (X.step q s).Cost w (x q))

theorem allow_cost (q f) : (allow (W := W) q f).Cost w (w q) := by
  rcases q with (e | q | p) | ⟨i, t, y⟩
  · exact isEmptyElim e
  · exact (Cost.ask _).map _
  · simp only [allow]; split
    exacts [.pure .., (Cost.ask _).map _]
  · simp only [allow]; split
    exacts [(Cost.ask _).map _, .pure ..]

theorem ask_cost' {q n} (b : Back X) (h : (X.step q b.t).Cost w n) : (b.ask q).Cost w n := (h.sim allow_cost _).map _

theorem shut_cost' {j r n} (h : ∀ t, (X.step (.inr (.finish j r)) t).Cost w n) (b : Back X) :
    (b.shut S ver j r).Cost w n := by
  unfold shut; split
  exacts [.pure .., (ask_cost' _ (h _)).map _]

theorem fin_cost {j r n} (h : ∀ t, (X.step (.inr (.finish j r)) t).Cost w n) (h₁ : ∀ p, w (.inl (.inr (.inr p))) ≤ 1)
    (h₂ : ∀ p, w (.inr p) ≤ 1) (b : Back X) : (b.fin S ver j r).Cost w (n + 1) := by
  unfold fin; split
  · exact .pure ..
  refine (shut_cost' S ver h b).bind fun o => ?_
  split
  · exact .pure ..
  rename_i p _
  rcases p with ⟨_ | _, _⟩
  exacts [(((Cost.ask _).mono (h₂ _)).map _).map _, ((Cost.ask _).mono (h₁ _)).map _]

include h
theorem ask_cost (b : Back X) (q) : (b.ask q).Cost w (x q) := ask_cost' b (h ..)

variable {c : Uc.SimQ → ℕ} {m : ℕ} (hc : ∀ q, x (.inr q) ≤ c q)
include hc
theorem start_cost (b : Back X) (k t l) (e : ∀ j, c (.start j k t l) ≤ m) : (b.start S k t l).Cost w m := by
  unfold start; split
  exacts [.pure .., ((ask_cost h b _).mono ((hc _).trans (e _))).map _]

theorem call_cost (e₁ : ∀ j k t l, c (.start j k t l) = m) (e₂ : ∀ l, c (.load l) = m) (e₃ : ∀ j r, c (.finish j r) = m)
    (e₄ : ∀ s, w (.inl (.inr (.inl s))) ≤ m) (q b) : ((behind S X ver).step (.inr q) b).Cost w (c q) := by
  have a (b : Back X) q := (ask_cost h b (.inr q)).mono (hc q)
  cases q
  case load ld =>
    simp only [behind, step]; split
    · exact ((a ..).map _).map _
    rename_i j _
    refine Cost.map (e₂ ld ▸ ?_) _
    cases j
    exacts [((Cost.ask _).mono (e₄ _)).map _, (((a ..).mono (e₂ _).le).map _).map _,
      (start_cost S h hc _ _ _ _ fun _ => (e₁ ..).le).map _]
  case start => exact (start_cost S h hc _ _ _ _ fun _ => ((e₁ ..).trans (e₁ ..).symm).le).map _
  case finish =>
    exact (shut_cost' S ver (fun t => (h _ t).mono ((hc _).trans ((e₃ ..).trans (e₃ ..).symm).le)) _).map _
  case key | accept | respond => exact (a ..).map _
  all_goals exact a ..

omit h hc
theorem steps {a c} (hc : 1 ≤ c) (s : Steps X a c) (f : ∀ j r t, (X.step (.inr (.finish j r)) t).Cost
    (Sum.elim (Sum.elim W.M.cost fun _ => 1) fun _ => 1) (a - 1)) (ha : 1 ≤ a) : Steps (behind S X ver) a c := by
  rintro (((e | _ | _ | _ | _) | q) | q) b
  case inr => exact call_cost S ver s (fun _ => le_rfl) (m := c) (by intros; rfl) (by intros; rfl) (by intros; rfl) (fun _ => hc) q b
  case fin => exact (fin_cost S ver (f _ _) (fun _ => le_rfl) (fun _ => le_rfl) b).mono (by simp; omega)
  case arm | peek | idle => exact .pure ..
  all_goals exact ask_cost s b _

theorem values (v : Values X) : Values (behind S X ver) := by
  rintro (((e | _ | _ | _ | _) | q) | q) b
  case inr => exact call_cost S ver v (c := fun _ => 0) (fun _ => le_rfl) (m := 0) (by intros; rfl) (by intros; rfl) (by intros; rfl) (fun _ => le_rfl) q b
  case fin => exact fin_cost S ver (n := 0) (v (.inr _)) (fun _ => le_rfl) (fun _ => le_rfl) b
  case arm | peek | idle => exact .pure ..
  all_goals exact ask_cost v b _

end Sylvanite.Pw.Back
