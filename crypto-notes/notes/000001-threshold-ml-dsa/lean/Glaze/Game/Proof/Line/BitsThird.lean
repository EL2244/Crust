import Glaze.Game.Proof.Line.ToolsRun
import Glaze.Game.Statement.LineBits
/-! # Fair bits give no third -/
noncomputable section
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open Classical Cost Cost.Val
open Data (code)
open scoped ENNReal
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Each draw reads fair bits. -/
def Fair : Prog Q R α → Prop
  | .ret _ => True | .draw l k => (∃ j f, l = (Common.unif (Fin (2 ^ j))).map f) ∧ ∀ y, Fair (k y) | .ask _ k => ∀ y, Fair (k y)
theorem Fair.bind {f : α → Prog Q R β} (h : ∀ a, Fair (f a)) : ∀ {p : Prog Q R α}, Fair p → Fair (p.bind f)
  | .ret a, _ => h a | .draw _ _, u => ⟨u.1, fun y => bind h (u.2 y)⟩ | .ask _ _, u => fun y => bind h (u y)
theorem Fair.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (H : ∀ x s, Fair (h x s)) : ∀ {p : Prog Q R α}, Fair p → ∀ s, Fair (p.serve h s)
  | .ret _, _, _ => trivial | .draw _ _, u, s => ⟨u.1, fun y => serve H (u.2 y) s⟩
  | .ask x _, u, s => Fair.bind (fun r : R x × σ => serve H (u r.1) r.2) (H x s)
theorem Fair.again {f : Val → Cost.Run (Val × ℕ)} (h : ∀ s, Fair (f s)) : ∀ n s, Fair (Cost.again f n s)
  | 0, _ => trivial
  | n + 1, s => Fair.bind (fun r => Fair.bind (f := fun _ => .ret _) (fun _ => trivial) (by
      split_ifs; exacts [trivial, again h n _])) (h s)
theorem fair_run (c : Cost.Code) : ∀ v, Fair (run bits c v) := by
  induction c with
  | pair f g ih ih' | comp g f ih' ih => exact fun v => .bind (fun _ => .bind (f := fun _ => .ret _) (fun _ => trivial) (ih' _)) (ih _)
  | ite c t e ih ih' ih'' =>
    exact fun v => .bind (fun _ => .bind (f := fun _ => .ret _) (fun _ => trivial) (by split_ifs; exacts [ih'' _, ih' _])) (ih _)
  | loop c ih => exact fun v => .again ih _ _
  | draw j => exact fun v => ⟨⟨_, _, rfl⟩, fun _ => trivial⟩
  | ask | keep j => exact fun v _ => trivial
  | serve e h ih ih' =>
    intro v
    rw [run_serve]
    refine .bind (f := fun _ => .ret _) (fun _ => trivial) (.serve (fun x s => ?_) (ih _) _)
    cases x with
    | inl x => exact .bind (f := fun _ => .ret _) (fun _ => trivial) (ih' _)
    | inr z => exact fun _ => trivial
  | _ => exact fun v => trivial
/-- A whole number over a power of 2. -/
def Dyadic (x : ℝ≥0∞) : Prop := ∃ k n : ℕ, x * 2 ^ n = k
theorem Dyadic.add {x y : ℝ≥0∞} : Dyadic x → Dyadic y → Dyadic (x + y)
  | ⟨k, n, h⟩, ⟨k', n', h'⟩ => ⟨k * 2 ^ n' + k' * 2 ^ n, n + n', by push_cast; rw [← h, ← h']; ring⟩
theorem Fair.mass (g : (x : Q) → R x) (S : α → Prop) : ∀ {p : Prog Q R α}, Fair p → Dyadic (mean (fixed g p) fun a => ind (S a))
  | .ret a, _ => by
    rw [fixed, mean_pure]
    by_cases e : S a
    exacts [⟨1, 0, by simp [ind, e]⟩, ⟨0, 0, by simp [ind, e]⟩]
  | .ask x k, u => mass g S (p := k (g x)) (u _)
  | .draw _ k, ⟨⟨j, f, e⟩, u⟩ => by
    obtain ⟨a, n, h⟩ : Dyadic (∑ x : Fin (2 ^ j), mean (fixed g (k (f x))) fun a => ind (S a)) :=
      Finset.sum_induction _ Dyadic (fun _ _ => .add) ⟨0, 0, by simp⟩ fun x _ => mass g S (u _)
    rw [fixed, mean_bind, e, mean_map, mean_unif, Fintype.card_fin]
    refine ⟨a, j + n, ?_⟩
    rw [pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ENNReal.div_mul_cancel (by simp) (by simp), h]
theorem noThird : NoThird := by
  refine ⟨fun M v x e => ?_, ?_⟩
  · obtain ⟨k, n, h⟩ := (fair_run M v).mass (fun _ => num 0) fun r => r.1 = x
    rw [← mean_map (f := Prod.fst) (g := fun y => ind (y = x)), mean_ind_eq, e] at h
    have : (2 ^ n : ℝ≥0∞) = 3 * k := by rw [← h, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    have d : 3 ∣ 2 ^ n := ⟨k, by exact_mod_cast this⟩
    exact absurd (Nat.prime_three.dvd_of_dvd_pow d) (by norm_num)
  · rw [← mean_ind_eq, mean_map]
    change mean (PMF.bind ((Common.unif (Fin 3)).map fun x => num x.val) _) _ = _
    rw [mean_bind, mean_map, mean_unif]
    simp [fixed, Prog.bind, mean_pure, Fin.sum_univ_three, ind]

end Glaze.Game.Line
