import Moulin.Counted.IntPad
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n t : ℕ}

theorem addInt (n : ℕ) : Made (wd n + 200) fun c => ∀ a b E (x y : Fin n → ℤ) u w, table (sized a) x u → table (sized b) y w →
    Ev E (pair u w) (x + y) (table (sized (max a b + 2))) c (n * (12 * (a + b) + 8 * wd n + 170) + wd n + 30) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have : Fixed n := ⟨⟩
    refine (Ev.as (inferInstance : Ev E (pair u w) (fun i => x i + y i) _ _ _) fun _ => id).le ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n
      (show _ ≤ 12 * (a + b) + 8 * wd n + 170 by simp only [wd_eq]; omega)) _) _) _).trans (by omega),
    Sized.out.trans (by simp only [wd_eq, sz]; omega)⟩
instance {x y : Fin n → ℤ} [Fixed n] [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y (table (sized b)) c' m'] :
    Ev E v (x + y) (table (sized (max a b + 2))) (.comp (addInt n).code (.pair c c'))
      (m + m' + 1 + (n * (12 * (a + b) + 8 * wd n + 170) + wd n + 30) + 1) := h.via h' ((addInt n).spec a b E x y)
theorem subInt (n : ℕ) : Made (wd n + 200) fun c => ∀ a b E (x y : Fin n → ℤ) u w, table (sized a) x u → table (sized b) y w →
    Ev E (pair u w) (x - y) (table (sized (max a b + 2))) c (n * (12 * (a + b) + 8 * wd n + 170) + wd n + 30) :=
  ⟨_, fun a b E x y u w p p' => by
    have : Has _ x u := ⟨p⟩; have : Has _ y w := ⟨p'⟩; have : Fixed n := ⟨⟩
    refine (Ev.as (inferInstance : Ev E (pair u w) (fun i => x i - y i) _ _ _) fun _ => id).le ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left n
      (show _ ≤ 12 * (a + b) + 8 * wd n + 170 by simp only [wd_eq]; omega)) _) _) _).trans (by omega),
    Sized.out.trans (by simp only [wd_eq, sz]; omega)⟩
instance {x y : Fin n → ℤ} [Fixed n] [h : Ev E v x (table (sized a)) c m] [h' : Ev E v y (table (sized b)) c' m'] :
    Ev E v (x - y) (table (sized (max a b + 2))) (.comp (subInt n).code (.pair c c'))
      (m + m' + 1 + (n * (12 * (a + b) + 8 * wd n + 170) + wd n + 30) + 1) := h.via h' ((subInt n).spec a b E x y)
instance {x y : ℤ} [h : Ev E v (if x ≤ y then y else x) (sized a) c m] : Ev E v (max x y) (sized a) c m := max_def x y ▸ h
instance {x y : ℤ} [h : Ev E v (if x ≤ y then x else y) (sized a) c m] : Ev E v (min x y) (sized a) c m := min_def x y ▸ h

end Cost
