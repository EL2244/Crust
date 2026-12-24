import Cost.Proof.BytesFn
import Cost.Proof.Shape
import Shared.Games.Bridge.Spec
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Shared.Games
open Cost.Val hiding put
open Cost.Data (code)
open Shared.Games.Groups (le put)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b d k m m' m'' n N : ℕ} {x y : Bytes}

instance {l : List Bytes} [h : Ev E v l (many (sized b) k) c m] : Ev E v l.flatten (sized (k * b + 2))
    (walk c (.num 1) (.comp (ap .add (ap .low .fst (span .fst)) (ap .shl .snd (span .fst))) (.pair (.comp .snd .fst) .snd)))
    (m + 2 + k * (6 * (k * b + 2) + 2 * b + 4 * wd (k * b + 2) + 34 + k.size + 23) + 16) := by
  obtain ⟨_, _, -, ⟨len, -⟩, -⟩ := h.out
  refine Ev.walk (x := ([] : Bytes)) (fun d s => s = num (pack d.flatten) ∧ 8 * d.flatten.length ≤ d.length * b) h inferInstance
    (fun _ u => ⟨u.1, by simp⟩) (fun d y t e u s p g => ?_) fun _ g => sized_pack.2 ⟨g.1, ?_⟩
  · have l₁ : d.length + 1 ≤ k := by rw [e] at len; simp at len; omega
    have l₂ := Nat.mul_le_mul_right b l₁; have l₃ := (sized_pack.1 p).2
    have X : Ev E (pair (pair v s) u) d.flatten (sized (k * b + 2)) _ 3 :=
      Ev.soFar (sized_pack.2 ⟨g.1, by have := g.2; rw [Nat.succ_mul] at l₂; omega⟩)
    have Y : Ev E (pair (pair v s) u) y (sized b) .snd 1 := ⟨_, _, rfl, p, le_rfl⟩
    have Z := (inferInstance : Ev E (pair (pair v s) u) (d.flatten ++ y) _ _ _)
    exact (Z.as fun _ q => ⟨by rw [q.1, List.flatten_append]; simp [code, pack], by have := g.2; simp [Nat.succ_mul] at this ⊢; omega⟩).le (by omega)
  · have := Nat.mul_le_mul_right b len; have := g.2; omega
instance [h : Ev E v n (upto N) c m] : Ev E v (List.range n) (many (upto N) N)
    (.comp (upToBy .id (.num 0) (.pair (ap .sub (ap .sub (.comp .fst .fst) (.num 1)) (.comp .snd .fst)) .snd)) c)
    (m + (N * (3 * N.size + 17 + 2 * N.size + 17) + 1 + 1 + 9) + 1) := h.comp fun u ⟨e, l⟩ => by
  subst e
  refine Ev.upToBy (m := 3 * N.size + 17) (m' := 1) (m'' := 1) (x := ()) (r := fun _ s => s = num 0) (fun i s => many (upto N) N ((List.range n).drop (n - i)) s)
    ⟨_, _, rfl, ⟨rfl, l⟩, le_rfl⟩ ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ u => by rw [u, List.drop_eq_nil_of_le (by simp)]; exact many_nil.2 rfl)
    (fun i e s u => ?_) fun _ u => by simpa using u
  have s1 := Nat.size_le_size l; have s2 := Nat.size_le_size e.le; have s3 := Nat.size_le_size (Nat.sub_le n 1)
  refine ⟨pair (num (n - 1 - i)) s, 3 + (Nat.size 1 + 1) + 1 + (n.size + Nat.size 1 + 1) + 1 + 3 + 1 + ((n - 1).size + i.size + 1) + 1 +
    1 + 1, rfl, ?_, by simp only [Nat.size_one]; omega⟩
  rw [show n - (i + 1) = n - 1 - i by omega, List.drop_eq_getElem_cons (i := n - 1 - i) (by simp; omega), List.getElem_range,
    show n - 1 - i + 1 = n - i by omega]
  exact (many.cons ⟨rfl, by omega⟩ u).le (by simp; omega)

theorem body_le : ∀ n k : ℕ, body (le n k) = k % 2 ^ (8 * n)
  | 0, k => by simp [le, body, Nat.mod_one]
  | n + 1, k => by
    have : le (n + 1) k = Fin.ofNat 256 k :: le n (k / 256) := by
      simp [le, List.ofFn_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [this, body_cons, body_le n, show 8 * (n + 1) = 8 + 8 * n by ring, pow_add, Nat.mod_mul]; rfl
theorem length_le (n k : ℕ) : (le n k).length = n := by simp [le]
def top (n : ℕ) : Code := .num (2 ^ (8 * n))
instance : Sized (top n) (8 * n + 2) := ⟨by simp [top, Code.size, Nat.size_pow]⟩
theorem ev_top (n : ℕ) : Ev E v (2 ^ (8 * n)) (sized (8 * n + 2)) (top n) (8 * n + 2) := ev_num _ _ (by rw [Nat.size_pow])
instance [Fixed n] [h : Ev E v k (sized a) c m] : Ev E v (le n k) (sized (8 * n + 2))
    (ap .add (ap .low c (.num (8 * n))) (top n)) (m + 2 * a + 2 * wd (8 * n) + 16 * n + 8) := by
  have h1 := h.low (inferInstance : Ev E v (lit (8 * n)) _ _ _); have h2 := ev_top (E := E) (v := v) n
  have h3 := (inferInstance : Ev E v (k % 2 ^ lit (8 * n) + 2 ^ (8 * n)) _ _ _)
  refine (h3.as fun _ t => sized_pack.2 ⟨?_, (congrArg (8 * · + 2) (length_le n k)).le⟩).le (by omega)
  rw [t.1]; exact congrArg num (by rw [pack_eq, body_le, length_le]; rfl)
theorem Ev.beside {s : α} {f : α → β} {r r'} (h : Ev E v s r c m) (h' : ∀ z : Held r, Ev E (pair v z.w) (f z.a) r' c' m') :
    Ev E v (f s) r' (.comp c' (.pair .id c)) (m + m' + 3) :=
  (((⟨_, _, rfl, rfl, le_rfl⟩ : Ev E v () (fun _ t => t = v) .id 1).two h).comp (m' := m')
    fun _ ⟨_, u, e, p, q⟩ => by rw [e, p]; exact h' ⟨s, u, q⟩).le (by omega)

instance (priority := 900) [Fixed k] [h : Ev E v n (upto N) c m] :
    Ev E v (k * n) (upto (k * N)) (ap .mul (.num k) c) (wd k + m + 1 + wd k * wd N + 1) :=
  (inferInstance : Ev E v (lit k) _ _ _).op .mul h fun _ _ g g' => by
    obtain ⟨rfl, g₁⟩ := (sized_num (x := k)).1 g; obtain ⟨rfl, g'⟩ := g'
    exact ⟨⟨rfl, Nat.mul_le_mul_left k g'⟩, Nat.mul_le_mul g₁ (wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size g'))⟩

def puts (xs : List Bytes) : Bytes := (xs.map put).flatten
instance [h : Ev E v (put x) (sized b) c m] : Ev E v (puts [x]) (sized b) c m :=
  h.as fun _ t => (show put x = puts [x] by simp only [puts, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]) ▸ t
instance (priority := 900) {xs} [h : Ev E v (put x ++ puts xs) (sized b) c m] : Ev E v (puts (x :: xs)) (sized b) c m :=
  h.as fun _ => id
end Cost
