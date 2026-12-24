import Graupel.Keygen.Joins.Proof.Turns.Fits
import Graupel.Turns.Keys.Main
import Graupel.Turns.Keys.Strong.Main
import Graupel.Turns.Keys.Tokens.Main
/-! # Form 0 and tokens after all rounds of key generation: the bounds -/
noncomputable section
namespace Graupel.Keygen.Joins
open Classical Finset Function Common Common.Threshold
open Links.Trim (leaves_seq leaves_all)
open Turns Turns.Keys Turns.Keys.Strong
namespace Turning
variable {E : Evaluator} {Aux Mark O X Y α : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} {T N : ℕ} {C : Finset Party}
  {c : Joins.Count}
theorem secure {P : Joins.Form E S X Y α} (carries : Links.Joins.Own.Carries) (step : P.Staged T N C c) {b : Player .ideal S X α → ℕ → ℕ → ℝ}
    (le : N ≤ 128 → #C < T → ∀ A qH M, Turns.Keys.Bounded .ideal A qH M → (∀ y, Leaves (fun a => ∃ a', a = P.out a') (A y)) → P.chance C c A ≤ b A qH M) :
    P.Secure T N C c b := fun R J loads Q L n qH q₂ M m q₁ K₀ κ σ _ _ _ party G A Φ sized =>
  carries T N C R J loads α _ _ (fun B qH M w => (step _ B).1.trans (le sized.2.2.1 sized.2.2.2 _ qH M ((step _ B).2 qH M w)
    fun _ => leaves_seq (leaves_all _) fun _ _ => ⟨_, rfl⟩)) Q L n qH q₂ M m q₁ K₀ κ σ party G A Φ sized
theorem calls_le {Q : Type} {R : Q → Type} {o o' : Q → Bool} (h : ∀ x, o' x → o x) {p : Prog Q R α} : ∀ {n}, Law.Calls o p n → Law.Calls o' p n := by
  induction p with
  | ret a => intro _ _; trivial
  | draw _ _ ih => intro n u; exact fun b m => ih b (u b m)
  | ask x k ih =>
    have le : (o' x).toNat ≤ (o x).toNat := by have := h x; revert this; cases o x <;> cases o' x <;> simp
    intro n u
    exact ⟨le.trans u.1, fun r => Law.calls_mono (ih r (u.2 r)) (by omega)⟩
theorem bounded_held {W : OnRequest.Rule S} {A : Player .ideal W.scheme X α} {qH M} (h : Turns.Keys.Bounded .ideal A qH M) : BoundedHeld .ideal W A qH M :=
  fun y => ⟨(h y).1, calls_le (by rintro (((_ | _ | _ | _) | _) | _) h <;> first | rfl | cases h) (h y).2⟩
theorem short {Q H : Type} {R : Q → Type} {n} {p : Prog Q R (H × Bytes × List Sig)} (h : Leaves (fun a => ∃ a', a = first n a') p) :
    Leaves (·.2.2.length ≤ n) p := leaves_seq (f := pure) h (fun _ ⟨_, e⟩ => e ▸ List.length_take_le ..) |> (bind_pure p ▸ ·)
theorem error_eq (c : Joins.Count) (ε : ℝ) : c.ideal.error ε = ε := by cases c <;> rfl
end Turning
open Turning

theorem Crews.unforgeable_of (staged : Crews.Staged) (carries : Links.Joins.Own.Carries) : Crews.Unforgeable :=
  fun c E F Z C blind fit x hx y hy ε h0 hE h1 h2 => by
  obtain ⟨a, b, l⟩ := staged c E F Z C blind fit
  have plain (h3 h4 qH M) := form_zero .ideal c.ideal x hx y hy E F Z C ε qH M h1 h2 h3 h4 h0 hE
  have lists (form n h3 h4 qH M) := strong_zero form .ideal c.ideal x hx y hy E F Z C ε qH M n h1 h2 h3 h4 h0 hE
  rw [error_eq] at plain lists
  exact ⟨secure carries a fun h3 h4 A qH M u _ => (plain h3 (Nat.le_of_lt_succ h4) qH M).1 A u,
    secure carries b fun h3 h4 A qH M u _ => (plain h3 (Nat.le_of_lt_succ h4) qH M).2 A (bounded_held u),
    fun form n => ⟨secure carries (l form n).1 fun h3 h4 A qH M u v => (lists form n h3 (Nat.le_of_lt_succ h4) qH M).1 A u fun i => short (v i),
      secure carries (l form n).2 fun h3 h4 A qH M u v =>
        (lists form n h3 (Nat.le_of_lt_succ h4) qH M).2 A (bounded_held u) fun i => short (v i)⟩⟩
theorem Tokens.unforgeable_of (staged : Tokens.Staged) (carries : Links.Joins.Own.Carries) : Tokens.Unforgeable :=
  fun c E F Z C blind one fit x hx y hy ε h0 hE hZ => by
  obtain ⟨a, l⟩ := staged c E F Z C blind one fit
  refine ⟨secure carries a fun _ h4 A qH M u _ => ?_, fun form n => secure carries (l form n) fun _ h4 A qH M u v => ?_⟩
  · have := Turns.Keys.tokens .ideal c.ideal x hx y hy E F Z C ε A qH M hZ (Nat.le_of_lt_succ h4) h0 hE u
    rw [error_eq] at this
    cases e : Z.approvers
    · simp only [Bool.false_eq_true, if_false, add_zero]; exact this.2 e
    · exact this.1
  · have := strong_tokens form .ideal c.ideal x hx y hy E F Z C ε A qH M n hZ (Nat.le_of_lt_succ h4) h0 hE u fun i => short (v i)
    rw [error_eq] at this
    cases e : Z.approvers
    exacts [this.2 e, this.1]
end Graupel.Keygen.Joins
