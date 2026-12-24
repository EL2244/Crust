import Cost.Proof.Bytes
import Cost.Proof.ShapeFold
import Shared.Games.Bridge.Spec
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games Finset
open Cost.Val hiding put
open Cost.Data (code)
open Shared.Games.Groups (le put)
variable {E : Library} {v w : Val} {c c' : Code} {a b k m m' n N : ℕ} {y : Bytes}

instance (priority := 1100) {x : ℕ} [h : Ev E v x (sized a) c m] [h' : Ev E v k (sized b) c' m'] :
    Ev E v (x / 2 ^ k) (sized a) (ap .shr c c') (m + m' + 1 + (a + b) + 1) := h.shr h'
instance (priority := 1200) {x : ℕ} [Fixed k] [h : Ev E v x (sized a) c m] :
    Ev E v (x % 2 ^ k) (sized (k + 1)) (ap .low c (.num k)) (m + wd k + 1 + (a + wd k) + 1) :=
  (h.low (inferInstance : Ev E v (lit k) _ _ _)).as fun _ t => sized_num.2 ⟨t.1, size_lt.2 (Nat.mod_lt _ (by positivity))⟩
instance (priority := 1100) {x : ℕ} [h : Ev E v (x / 2 ^ (8 * k)) (sized a) c m] : Ev E v (x / 256 ^ k) (sized a) c m := pow8 k ▸ h

theorem bitPack_le (b : ℕ) (f : Fin n → ℕ) : bitPack b f = le (n * b / 8) (∑ i, f i * 2 ^ (b * i.val)) := rfl
def stack (b : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i, f i * 2 ^ (b * i.val)
instance evStack {f : Fin n → ℕ} [Fixed n] [Fixed b]
    [h : ∀ i : Held (sized (wd n) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized a) c m] :
    Ev E v (stack b f) (sized (a + b * n + n + 1)) (upTo n (.num 0)
      (ap .add .snd (ap .shl (.comp c .fst) (ap .mul (.num b) (.comp .snd .fst)))))
      (n * (m + 2 * wd b + wd b * wd n + wd n + 3 * a + 3 * (b * n) + n + 14 + 2 * n.size + 17) + 1 + n.size + 10) :=
  let g (j : ℕ) : ℕ := if e : j < n then f ⟨j, e⟩ * 2 ^ (b * j) else 0
  Ev.upTo (x := 0) (fun i s => s = num (∑ j ∈ range i, g j) ∧ ∑ j ∈ range i, g j < 2 ^ (a + b * n + i)) (ev_num 0 1)
    (fun _ u => ⟨u.1, by simp⟩) (fun i e s u => by
      have F : Ev E (pair (pair v (num i)) s) (f ⟨i, e⟩) (sized a) (.comp c .fst) (1 + m + 1) :=
        Ev.comp (e := ()) (r := fun _ t => t = pair v (num i)) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ t => t ▸ h (index ⟨i, e⟩ le_rfl)
      have I : Ev E (pair (pair v (num i)) s) i (sized (wd n)) (.comp .snd .fst) 3 := ⟨_, _, rfl, (index ⟨i, e⟩ le_rfl).ok, le_rfl⟩
      have J := (inferInstance : Ev E (pair (pair v (num i)) s) (lit b * i) _ _ _)
      have l : b * i ≤ b * n := Nat.mul_le_mul_left b e.le
      have T := F.shl J l
      have p := Nat.pow_le_pow_right two_pos (show a + b * n + i ≤ a + b * n + n by omega)
      have S : Ev E (pair (pair v (num i)) s) (∑ j ∈ range i, g j) (sized (a + b * n + n + 1)) .snd 1 :=
        ⟨_, _, rfl, sized_num.2 ⟨u.1, size_lt.2 (u.2.trans_le p)⟩, le_rfl⟩
      obtain ⟨_, _, -, q, -⟩ := T.out
      have q := (lt_pow (sized_num.1 q).2).trans_le (Nat.pow_le_pow_right two_pos (show a + b * n - 1 ≤ a + b * n + i by omega))
      have G := (inferInstance : Ev E (pair (pair v (num i)) s) (∑ j ∈ range i, g j + f ⟨i, e⟩ * 2 ^ (lit b * i)) _ _ _)
      have s1 : ∑ j ∈ range (i + 1), g j = ∑ j ∈ range i, g j + f ⟨i, e⟩ * 2 ^ (lit b * i) := by simp [sum_range_succ, g, e, lit]
      exact (G.as fun _ t => ⟨s1 ▸ t.1, by have := u.2; rw [s1, ← add_assoc, pow_succ]; omega⟩).le (by omega))
    fun s u => sized_num.2 ⟨by rw [u.1, sum_range]; simp [g, stack], size_lt.2 (by
      have := u.2; rw [sum_range] at this; simpa [g, stack] using this)⟩

theorem Ev.packed (h : Ev E v y.reverse (many (sized b) k) c m) : Ev E v y (sized (8 * k + 2))
    (Cost.walk c (.num 1) (ap .add .snd (ap .shl (.comp .snd .fst) (.num 8)))) (m + 2 + k * (b + 16 * k + 39 + k.size + 23) + 16) := by
  have len := h.long
  refine h.walk (x := ([] : Bytes)) (fun d s => s = num (Cost.pack d.reverse)) inferInstance (fun _ u => u.1)
    (fun d z t e u s p g => ?_) fun _ g => sized_pack.2 ⟨by simpa using g, by simpa using len⟩
  have l := done_lt e len
  have X : Ev E (pair (pair v s) u) d.reverse (sized (8 * k + 2)) _ 3 := Ev.soFar (sized_pack.2 ⟨g, by simp; omega⟩)
  have Z : Ev E (pair (pair v s) u) z (sized b) .snd 1 := ⟨_, _, rfl, p, le_rfl⟩
  have Y := (inferInstance : Ev E (pair (pair v s) u) (z :: d.reverse) (sized _) _ _)
  exact (Y.as fun _ q => by rw [q.1, List.reverse_append]; rfl).le (by omega)
end Cost
