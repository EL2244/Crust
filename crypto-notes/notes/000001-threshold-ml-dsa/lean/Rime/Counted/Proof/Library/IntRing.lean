import Common.Tools.Norm
import Cost.Proof.IntRing
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}

section
theorem square_made (n : ℕ) : Made (wd n + 60) fun c => ∀ a E (x : Fin n → ℤ) w, table (sized a) x w →
    Ev E w (square x) (sized (wd n + (a + a))) c (n * (a * a + 4 * a + 5 * wd n + 50) + 1 + wd n + 9) :=
  ⟨_, fun a E x w p => by
    have : Has _ x w := ⟨p⟩; have : Fixed n := ⟨⟩
    exact Ev.le (by unfold square; infer_instance)
      (by iterate 3 refine Nat.add_le_add_right ?_ _
          exact Nat.mul_le_mul_left n (by simp only [wd_eq]; omega)),
    Sized.out.trans (by simp only [wd_eq, sz]; omega)⟩
instance {x : Fin n → ℤ} [Fixed n] [h : Ev E v x (table (sized a)) c m] : Ev E v (square x) (sized (wd n + (a + a)))
    (.comp (square_made n).code c) (m + (n * (a * a + 4 * a + 5 * wd n + 50) + 1 + wd n + 9) + 1) :=
  h.comp ((square_made n).spec a E x)
instance {x : Vec n ℤ} {i : Fin n} {r} [h : Ev E v (fun k : Fin 256 => x (finProdFinEquiv (i, k))) (table r) c m] :
    Ev E v (part x i) (table r) c m := h
end

end Cost
