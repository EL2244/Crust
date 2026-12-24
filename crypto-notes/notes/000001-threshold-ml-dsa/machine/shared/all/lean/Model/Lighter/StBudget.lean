import Model.Lighter.StLowA
import Model.Skel.FSMain
/-! The calls that the simulation makes. -/
namespace Lighter.Layer
open Skel Skel.Dist Skel.Prog Sig E2E Classical
attribute [local irreducible] unifNat draws prodF sumTo unif
variable {K : Layer} {sb : Ball} {A : Mat}
namespace Bud
variable {c : Call → Nat} {u : Nat}
theorem hashC_b (h : ∀ x, c (.hash x) = u) (x : Bytes) : Budget c (hashC x) u :=
  ⟨Nat.le_of_eq (h x), fun a => by cases a <;> first | trivial | exact budget_fail _ _⟩
theorem askAll_b (h : ∀ x, c (.hash x) = u) : ∀ l : List Bytes, Budget c (askAll l) (u * l.length)
  | [] => trivial
  | x :: l => by
    rw [askAll, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Budget.bind (hashC_b h x) fun _ => SimA.budget_map _ (askAll_b h l)
theorem inTurn_b {α β : Type} {f : α → Prog Call Ans β} {m : Nat} (h : ∀ a, Budget c (f a) m) : ∀ l : List α, Budget c (inTurn f l) (m * l.length)
  | [] => trivial
  | x :: l => by
    rw [inTurn, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Budget.bind (h x) fun _ => SimA.budget_map _ (inTurn_b h l)
theorem fetch_b (hF : K.Full) (h : ∀ x, c (.hash x) = u) (h1 : ∀ i a μ w, c (.opn i a μ w) = 0) (h2 : ∀ i a x, c (.test i a x) = 0)
    (h3 : ∀ i a, c (.release i a) = 0) (y : Y) (i a : Nat) : Budget c (K.fetch sb A y i a) (u * 32) := by
  refine ⟨by rw [h1]; omega, fun r => ?_⟩
  rw [h1, Nat.sub_zero]
  cases r with
  | w w =>
    have := askAll_b h (K.points A (muAt y (32 * i + a)) fun i => w i + 0)
    rw [Low.points_len hF] at this
    refine Budget.bind (m := 0) this fun ys => ?_
    split
    · trivial
    · refine ⟨Nat.le_of_eq (h2 ..), fun r => ?_⟩
      cases r with
      | scalars v v' => exact ⟨by rw [h3]; omega, fun r => by cases r <;> first | trivial | exact budget_fail _ _⟩
      | _ => exact budget_fail _ _
  | _ => exact budget_fail _ _
theorem low_b (hF : K.Full) {T : AdvS} {c' : CallS → Nat} {v n : Nat} (h : ∀ x, c (.hash x) = u) (h1 : ∀ i a μ w, c (.opn i a μ w) = 0)
    (h2 : ∀ i a x, c (.test i a x) = 0) (h3 : ∀ i a, c (.release i a) = 0) (h4 : c .key = 0) (h5 : ∀ V, c (.convert V) = 0)
    (h6 : ∀ r f x z, c (.sample r f x z) = v) (g1 : ∀ x, c' (.base (.hash x)) = u) (g2 : ∀ r f x z, c' (.base (.sample r f x z)) = v + u * 32 * 32)
    (xa : Rho → Mat) (hT : Budget c' (T xa sb) n) : Budget c (K.toLow T xa sb) n := by
  refine ⟨by rw [h4]; omega, fun a => ?_⟩
  rw [h4, Nat.sub_zero]
  cases a with
  | key sd tt m =>
    intro y _
    refine SimA.budget_map _ (Budget.via (fun σ q => ?_) hT _)
    cases q with
    | base q =>
      cases q with
      | hash x =>
        simp only [serveS]
        split
        · trivial
        · rw [g1]; exact SimA.budget_map _ (hashC_b h x)
      | key => trivial
      | convert V =>
        simp only [serveS]
        split
        · exact ⟨by rw [h5]; omega, fun _ => trivial⟩
        · trivial
      | sample r f x z =>
        refine ⟨by rw [h6, g2]; omega, fun a => ?_⟩
        rw [h6, g2, Nat.add_sub_cancel_left]
        cases a with
        | yes => exact SimA.budget_map _ (inTurn_b (fetch_b hF h h1 h2 h3 y _) (List.range 32))
        | _ => trivial
      | _ => exact fun _ _ => trivial
    | _ => exact fun _ _ => trivial
  | _ => exact budget_fail _ _
end Bud
theorem toLow_budget (hF : K.Full) {T : AdvS} {q Q : Nat}
    (hT : ∀ xa sb, Budget CallS.isHash (T xa sb) q ∧ Budget CallS.isSample (T xa sb) Q) :
    ∀ xa sb, Budget Call.isHash (K.toLow T xa sb) (q + 1024 * Q) ∧ Budget Call.isSample (K.toLow T xa sb) Q := fun xa sb =>
  ⟨Bud.low_b hF (c' := fun x => x.isHash + 1024 * x.isSample) (u := 1) (v := 0) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) xa ((hT xa sb).1.add ((hT xa sb).2.scale 1024)),
   Bud.low_b hF (c' := CallS.isSample) (u := 0) (v := 1) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
      rfl (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) xa (hT xa sb).2⟩
end Lighter.Layer
