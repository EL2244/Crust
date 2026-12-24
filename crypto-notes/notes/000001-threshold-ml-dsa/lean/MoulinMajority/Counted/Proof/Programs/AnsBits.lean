import Moulin.Counted.ControlTight
import MoulinMajority.Counted.Proof.Programs.Rep
import MoulinMajority.Proof.ByteEncode
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open MoulinMajority.Byte (le_length integer_le)
variable {α β : Type} {E : Library} {v u w T : Val} {c c' : Code} {a b m m' x y k n : ℕ}

def cut (x k : ℕ) : ℕ := x % 2 ^ k
def past (x k : ℕ) : ℕ := x / 2 ^ k
theorem size_cut (x k : ℕ) : (cut x k).size ≤ k := Nat.size_le.2 (Nat.mod_lt _ (by positivity))
theorem size_past (x k : ℕ) : (past x k).size ≤ x.size - k := Nat.size_le.2 ((Nat.div_lt_iff_lt_mul (by positivity)).2
  ((Nat.lt_size_self x).trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))))
theorem ev_size (h : Ev E v x (sized a) c m) : x.size + 1 ≤ a := let ⟨_, _, _, p, _⟩ := h.out; (sized_num.1 p).2
instance [h : Ev E v x (sized a) c m] :
    Ev E v (cut x k) (sized (k + 1)) (ap .low c (.num k)) (m + (k.size + 1) + 1 + (a + (k.size + 1)) + 1) :=
  (h.low (ev_at k)).as fun _ p => sized_num.2 ⟨p.1, Nat.succ_le_succ (size_cut x k)⟩
instance [h : Ev E v x (sized a) c m] :
    Ev E v (past x k) (sized (a - 1 - k + 1)) (ap .shr c (.num k)) (m + (k.size + 1) + 1 + (a + (k.size + 1)) + 1) :=
  (h.shr (ev_at k)).as fun _ p => sized_num.2 ⟨p.1, by have := size_past x k; have := ev_size h; omega⟩
instance (priority := 1100) {p : Prop} [h : Ev E v (y - x) (sized a) c m] [h' : Ev E v p (sized b) c' m'] :
    Ev E v (x < y ∧ p) (sized 2) (.ite c c' (.num 0)) (m + max m' 1 + 1) :=
  h.branch (p := x < y) (fun _ q => by rw [(sized_num.1 q).1]; simp; omega) (fun hp => h'.test (by simp [hp]))
    fun hp => ev_false fun e => hp e.1
instance (priority := 960) {x : α} {r} [h : Has r x u] : Var (pair u w) x r .fst 1 := ⟨fun _ => ⟨u, 1, rfl, h.out, le_rfl⟩⟩
instance (priority := 940) {x : α} {r} [h : Var w x r c n] : Var (pair u w) x r (.comp c .snd) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := fun _ z => z = w) ⟨w, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
def same : Cost.Rep Val := fun x w => w = x
instance [h : Ev E v x (sized a) c m] : Ev E v (num x) same c m := h.as fun _ p => p.1
instance [h : Ev E v u same c m] [h' : Ev E v w same c' m'] : Ev E v (pair u w) same (.pair c c') (m + m' + 1) :=
  (h.two h').as fun _ ⟨_, _, e, p, p'⟩ => by rw [e, p, p']; rfl
def cells (b : ℕ) : Cost.Rep Val := fun T w => w = T ∧ ∀ k : Val, ∃ n, T.get k.path = num n ∧ n.size ≤ b
def look (T key : Val) : ℕ := (T.get key.path).nat
class Short (key : Val) (s : outParam ℕ) : Prop where out : key.size ≤ s
theorem look_eq (h : cells b T w) (key : Val) : T.get key.path = num (look T key) ∧ (look T key).size ≤ b := by
  obtain ⟨n, e, p⟩ := h.2 key; unfold look; rw [e]; exact ⟨rfl, p⟩
instance [h : Ev E v T (cells b) c m] [h' : Ev E v u same c' m'] [s : Short u a] :
    Ev E v (look T u) (sized (b + 1)) (ap .get c c') (m + m' + 1 + 2 * a + 1) := h.op .get h' fun t z p p' => by
  obtain rfl : z = u := p'
  have := look_eq p z; have := s.out
  rw [p.1]
  exact ⟨sized_num.2 ⟨(look_eq p z).1, by omega⟩, by simp only [Op.run]; omega⟩
theorem has_num (h : x.size + 1 ≤ a) : Has (sized a) x (num x) := ⟨sized_num.2 ⟨rfl, h⟩⟩

theorem body_eq : ∀ y : Bytes, Cost.body y = integer y
  | [] => rfl
  | b :: y => by have := body_eq y; simp only [Cost.body, integer, List.map_cons, Nat.ofDigits_cons, List.foldr_cons] at *; rw [this]
theorem ofFn_le (n x : ℕ) : List.ofFn (fun i : Fin n => Fin.ofNat 256 (x / 256 ^ i.val)) = le n x := by
  apply List.ext_getElem <;> simp [le]
theorem body_le (h : x < 2 ^ (8 * n)) : Cost.body (le n x) = x := by rw [body_eq, integer_le, pow8, Nat.mod_eq_of_lt h]
theorem size_fn (f : Fin n → Fin 256) : (code f).size = 8 * n + 2 := by
  show (Cost.pack _).size + 1 = _; rw [size_pack, List.length_ofFn]

end MoulinMajority.Counted.Programs.Ans
