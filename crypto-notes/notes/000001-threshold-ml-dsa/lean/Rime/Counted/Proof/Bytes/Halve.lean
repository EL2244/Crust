import Quantum.Proof.BuiltOwn
import Rime.Counted.Proof.Library.Programs.AlgTab
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
open Cost
noncomputable section
namespace Rime.Counted.Strings
open Classical Cost.Val
open Cost.Data (code)
variable {E : Library} {v u : Val} {c : Code} {b B w W k m N : ℕ} {l : List ℕ}

def under (w : ℕ) : _root_.Cost.Rep ℕ := fun n u => u = num n ∧ n < 2 ^ w
theorem under.sized {n : ℕ} (h : under w n u) (e : w ≤ W) : _root_.Cost.sized (W + 1) n u :=
  sized_num.2 ⟨h.1, size_lt.2 (h.2.trans_le (Nat.pow_le_pow_right two_pos e))⟩
abbrev turnCode (c : Code) : Code := walk c (.num 0) (.pair .snd (.comp .snd .fst))
theorem ev_const (h : w ≤ W) : Ev E v w (sized (W.size + 1)) (.num w) (W.size + 1) := ev_num _ _ (Nat.succ_le_succ (Nat.size_le_size h))

def fieldsOf (b k N : ℕ) : List ℕ := (List.range k).map fun i => N / 2 ^ (b * i) % 2 ^ b
theorem fields_halves (b k N : ℕ) : fieldsOf b (2 * k) N = fieldsOf b k (N % 2 ^ (b * k)) ++ fieldsOf b k (N / 2 ^ (b * k)) := by
  rw [fieldsOf, two_mul, List.range_add, List.map_append, List.map_map]
  congr 1 <;> refine List.map_congr_left fun i hi => ?_
  · obtain ⟨d, e⟩ : ∃ d, b * k = b * i + (b + d) := ⟨b * k - b * i - b, by
      have := Nat.mul_le_mul_left b (List.mem_range.1 hi); rw [Nat.mul_succ] at this; omega⟩
    rw [e, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
  · simp only [Function.comp]; rw [Nat.div_div_eq_div_mul, ← pow_add, mul_add]
def halveCode (w : ℕ) : Code := turnCode (walk .id (.num 0) (.pair (ap .shr .snd (.num w)) (.pair (ap .low .snd (.num w)) (.comp .snd .fst))))
def halveSteps (W k : ℕ) : ℕ := k * (4 * W + 4 * W.size + 17 + k.size + 23) + 2 * k * (5 + (2 * k).size + 23) + 35
theorem halve_ev (h : many (under (2 * w)) k l u) (e : w ≤ W) :
    Ev E u (l.flatMap fun x => [x % 2 ^ w, x / 2 ^ w]) (many (under w) (2 * k)) (halveCode w) (halveSteps W k) := by
  have A : Ev E u (l.flatMap fun x => [x % 2 ^ w, x / 2 ^ w]).reverse (many (under w) (2 * k)) _ _ :=
    (ev_id h).walk (m'' := 4 * W + 4 * W.size + 17) (fun d => many (under w) (2 * d.length) (d.flatMap fun x => [x % 2 ^ w, x / 2 ^ w]).reverse)
      (evNil (r := under w) (k := 0)) (fun _ => id) (fun d y t _ a s p g => by
        have Y : Ev E (pair (pair u s) a) y (sized (2 * W + 1)) .snd 1 := ev_snd (p.sized (by omega))
        refine (((Y.shr (ev_const e)).two ((Y.low (ev_const e)).two (Ev.soFar (e := ()) (s := fun _ t => t = s) rfl))).as ?_).le (by omega)
        rintro _ ⟨_, _, rfl, g₁, _, _, rfl, g₂, rfl⟩
        simpa [Nat.mul_succ] using many.cons (r := under w) ⟨g₁.1, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact p.2)⟩
          (many.cons ⟨g₂.1, Nat.mod_lt _ (by positivity)⟩ g))
      fun _ g => g.le (by have := h.1; have := g.1; omega)
  simpa [halveCode] using (inferInstance : Ev E u (l.flatMap fun x => [x % 2 ^ w, x / 2 ^ w]).reverse.reverse _ _ _).le (by unfold halveSteps; omega)
def chopCode (b : ℕ) : ℕ → Code | 0 => .id | J + 1 => .comp (chopCode b J) (halveCode (b * 2 ^ J))
def chopSteps (B : ℕ) : ℕ → ℕ → ℕ | 0, _ => 1 | J + 1, k => halveSteps (B * 2 ^ J) k + chopSteps B J (2 * k) + 1
def chopSize (B : ℕ) : ℕ → ℕ | 0 => 1 | J + 1 => chopSize B J + 2 * (B * 2 ^ J).size + 110
theorem chop_size (e : b ≤ B) : ∀ J, (chopCode b J).size ≤ chopSize B J
  | 0 => le_rfl
  | J + 1 => by
    have := chop_size e J; have := Nat.size_le_size (Nat.mul_le_mul_right (2 ^ J) e)
    simp only [chopCode, chopSize, halveCode, Code.size, Nat.size_zero, Nat.size_one]; omega
theorem chop_many (e : b ≤ B) : ∀ J {k l u}, many (under (b * 2 ^ J)) k l u →
    Ev E u (l.flatMap (fieldsOf b (2 ^ J))) (many (under b) (2 ^ J * k)) (chopCode b J) (chopSteps B J k)
  | 0, k, l, u, h => (ev_id h).as fun _ g => by
    have : ∀ {l : List ℕ} {k u}, many (under (b * 2 ^ 0)) k l u → l.flatMap (fieldsOf b (2 ^ 0)) = l := by
      intro l; induction l with
      | nil => exact fun _ => rfl
      | cons a l ih =>
        intro k u g; obtain ⟨_, _, -, p, q⟩ := g.split
        rw [List.flatMap_cons, ih q]; simpa [fieldsOf] using Nat.mod_eq_of_lt (by simpa using p.2)
    rw [this g]; simpa using g
  | J + 1, k, l, u, h => by
    have A := halve_ev (E := E) (w := b * 2 ^ J) (by rwa [← mul_assoc, mul_comm 2, mul_assoc, ← pow_succ']) (Nat.mul_le_mul_right _ e)
    refine (A.comp fun _ g => chop_many e J g).as fun _ g => ?_
    rw [List.flatMap_assoc] at g
    rw [pow_succ, mul_assoc, mul_comm _ 2]
    rw [funext (fields_halves b (2 ^ J))]; simpa using g
def cutCode (b J k : ℕ) : Code := turnCode (.comp (.loop past) (.pair (.num (2 ^ J - k)) (turnCode (.comp (chopCode b J) (.pair .id (.num 0))))))
def cutSteps (B J : ℕ) : ℕ := chopSteps B J 1 + 2 ^ J * (3 * J + 67) + 2 * J + 52
theorem cut_size (e : b ≤ B) (J k : ℕ) : (cutCode b J k).size ≤ chopSize B J + J + 110 := by
  have := chop_size e J; have : (2 ^ J - k).size ≤ J + 1 := (Nat.size_le_size (Nat.sub_le ..)).trans Nat.size_pow.le
  simp only [cutCode, Code.size, Nat.size_zero, Nat.size_one]; omega
theorem cut_ev (e : b ≤ B) (J : ℕ) (hk : k ≤ 2 ^ J) (h : N < 2 ^ (b * 2 ^ J)) :
    Ev E (num N) (fieldsOf b k N) (many (under b) k) (cutCode b J k) (cutSteps B J) := by
  have A : Ev E (num N) (fieldsOf b (2 ^ J) N) (many (under b) (2 ^ J)) _ _ := (Ev.comp (e := [N]) (c := .pair .id (.num 0))
    ⟨_, 3, rfl, many.cons (k := 0) ⟨rfl, h⟩ (many_nil.2 rfl), le_rfl⟩ fun _ g => chop_many e J g).as fun _ g => by simpa using g
  have K : Ev E (num N) (2 ^ J - k) (sized (J + 2)) (.num (2 ^ J - k)) (J + 2) :=
    ev_num _ _ (Nat.succ_le_succ ((Nat.size_le_size (Nat.sub_le ..)).trans Nat.size_pow.le))
  refine ((inferInstance : Ev E (num N) ((fieldsOf b (2 ^ J) N).reverse.drop (2 ^ J - k)).reverse _ _ _).as fun _ g => ?_).le ?_
  · have : ((fieldsOf b (2 ^ J) N).reverse.drop (2 ^ J - k)).reverse = fieldsOf b k N := by
      rw [List.drop_reverse, List.reverse_reverse, fieldsOf, ← List.map_take, List.take_range]
      simp only [List.length_map, List.length_range, fieldsOf]; congr 2; omega
    exact (this ▸ g).le (by simp [fieldsOf])
  · rw [cutSteps, Nat.size_pow]; ring_nf; omega

def digits (w k : ℕ) : _root_.Cost.Rep ℕ := fun N u => ∃ l, many (under w) k l u ∧ Nat.ofDigits (2 ^ w) l = N
abbrev pairStep (w : ℕ) : Code := .ite (.comp .fst (.comp .snd .fst)) (.pair (.num 0) (.pair (.num 0) (.pair
  (ap .add (.comp .fst (.comp .snd (.comp .snd .fst))) (ap .shl .snd (.num w))) (.comp .snd (.comp .snd (.comp .snd .fst))))))
  (.pair (.num 1) (.pair .snd (.comp .snd (.comp .snd (.comp .snd .fst)))))
def pairCode (w : ℕ) : Code :=
  turnCode (.comp (.ite .fst .snd (.comp .snd .snd)) (walk .id (.pair (.num 0) (.pair (.num 0) (.num 0))) (pairStep w)))
def pairSteps (W k : ℕ) : ℕ := k * (5 * W + 2 * W.size + 40 + k.size + 23) + (k + 1) / 2 * (5 + k.size + 23) + 50
theorem pair_ev (h : digits w k N u) (e : w ≤ W) : Ev E u N (digits (2 * w) ((k + 1) / 2)) (pairCode w) (pairSteps W k) := by
  obtain ⟨l, h, rfl⟩ := h
  let I (d : List ℕ) (s : Val) := ∃ (o : List ℕ) (t : Val), many (under (2 * w)) o.length o t ∧
    ((s = pair (num 0) (pair (num 0) t) ∧ d.length = 2 * o.length ∧ Nat.ofDigits (2 ^ (2 * w)) o.reverse = Nat.ofDigits (2 ^ w) d) ∨
      ∃ a < 2 ^ w, s = pair (num 1) (pair (num a) t) ∧ d.length = 2 * o.length + 1 ∧
        Nat.ofDigits (2 ^ (2 * w)) (a :: o).reverse = Nat.ofDigits (2 ^ w) d)
  have lt : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right two_pos (by omega)
  have A : Ev E u () (fun _ => I l) _ _ := (ev_id h).walk (m'' := 5 * W + 2 * W.size + 40) (x := ()) (s₀ := fun _ s => I [] s) (c'' := pairStep w) I
    (c' := .pair (.num 0) (.pair (.num 0) (.num 0))) ⟨_, 5, rfl, ⟨[], _, many_nil.2 rfl, .inl ⟨rfl, rfl, rfl⟩⟩, le_rfl⟩ (fun _ => id)
    (fun d y _ _ a s p ⟨o, t, g, q⟩ => by
      obtain ⟨rfl, p⟩ := p
      rcases q with ⟨rfl, q, q'⟩ | ⟨a, la, rfl, q, q'⟩
      · refine ⟨_, _, run_else rfl rfl, ⟨o, t, g, .inr ⟨y, p, rfl, by simp [q], ?_⟩⟩, by simp only [Nat.size_one]; omega⟩
        rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_append, q', q, List.length_reverse, ← pow_mul, ← pow_mul]
        simp [mul_comm, mul_left_comm]
      · have s₁ := Nat.size_le.2 p; have s₂ := Nat.size_le.2 la; have s₃ := Nat.size_le_size e
        have lt : y * 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by rw [two_mul, pow_add, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p
        have s₄ : (y * 2 ^ w).size ≤ 2 * w := Nat.size_le.2 (by omega)
        refine ⟨_, _, run_then (x := num 1) rfl (by simp) rfl, ⟨(a + y * 2 ^ w) :: o, _, many.cons ⟨rfl, by omega⟩ g, .inl ⟨rfl, by simp [q]; omega, ?_⟩⟩,
          by simp only [Val.fst, Val.snd, Val.nat, Nat.size_zero]; omega⟩
        rw [Nat.ofDigits_append, ← q', q]
        simp only [List.reverse_cons, Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_singleton, ← pow_mul]; ring) fun _ => id
  have B : ∃ o : List ℕ, Ev E u o (many (under (2 * w)) ((k + 1) / 2)) (.comp (.ite .fst .snd (.comp .snd .snd))
      (walk .id (.pair (.num 0) (.pair (.num 0) (.num 0))) (pairStep w))) (1 + 5 + k * (5 * W + 2 * W.size + 40 + k.size + 23) + 16 + 5 + 1) ∧
      Nat.ofDigits (2 ^ (2 * w)) o.reverse = Nat.ofDigits (2 ^ w) l := by
    obtain ⟨s, j, h1, ⟨o, t, g, q⟩, h3⟩ := A.out
    have A' : Ev E u () (fun _ t => t = s) _ _ := ⟨s, j, h1, rfl, h3⟩
    have := h.1
    rcases q with ⟨rfl, q, q'⟩ | ⟨a, la, rfl, q, q'⟩
    · exact ⟨o, A'.comp (m' := 5) fun _ e => e ▸ ⟨_, _, run_else rfl rfl, g.le (by omega), le_rfl⟩, q'⟩
    · exact ⟨a :: o, A'.comp (m' := 5) fun _ e => e ▸ ⟨_, _, run_then (x := num 1) rfl (by simp) rfl,
        (many.cons ⟨rfl, by omega⟩ g).le (by simp; omega), by omega⟩, q'⟩
  obtain ⟨o, B, q⟩ := B
  have := Nat.mul_le_mul_left ((k + 1) / 2) (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size (show (k + 1) / 2 ≤ k by omega)) 5) 23)
  exact ((inferInstance : Ev E u o.reverse _ _ _).as fun _ g => ⟨_, g, q⟩).le (by unfold pairSteps; omega)
def joinCode (w : ℕ) : ℕ → Code | 0 => .ite .id .fst (.num 0) | J + 1 => .comp (joinCode (2 * w) J) (pairCode w)
def joinSteps (W k : ℕ) : ℕ → ℕ | 0 => 3 | J + 1 => pairSteps W k + joinSteps (2 * W) ((k + 1) / 2) J + 1
def joinSize (W : ℕ) : ℕ → ℕ | 0 => 4 | J + 1 => joinSize (2 * W) J + W.size + 150
theorem join_size : ∀ J {w W}, w ≤ W → (joinCode w J).size ≤ joinSize W J
  | 0, _, _, _ => le_rfl
  | J + 1, w, W, e => by
    have := join_size J (Nat.mul_le_mul_left 2 e); have := Nat.size_le_size e
    simp only [joinCode, joinSize, pairCode, Code.size, Nat.size_zero, Nat.size_one]; omega
theorem join_ev : ∀ J {w W k u}, w ≤ W → k ≤ 2 ^ J → digits w k N u → Ev E u N (fun n t => t = num n) (joinCode w J) (joinSteps W k J)
  | 0, _, _, _, u, _, hk, ⟨l, h, e⟩ => by
    rcases l with _ | ⟨a, _ | _⟩
    · obtain rfl := many_nil.1 h; exact ⟨_, _, run_else rfl rfl, by rw [← e]; rfl, le_rfl⟩
    · obtain ⟨_, _, rfl, p, -⟩ := h.split; exact ⟨_, _, run_then rfl (by simp) rfl, by rw [← e, Nat.ofDigits_singleton]; exact p.1, le_rfl⟩
    · have := h.1; simp at this hk; omega
  | J + 1, _, _, _, _, e, hk, h => (pair_ev h e).comp fun _ g => join_ev J (Nat.mul_le_mul_left 2 e) (by omega) g
end Rime.Counted.Strings
