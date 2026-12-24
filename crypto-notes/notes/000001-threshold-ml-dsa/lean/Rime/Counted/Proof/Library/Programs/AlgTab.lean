import Cost.Proof.ShapeSet
import Rime.Counted.Proof.Library.Programs.Base
import Rime.Counted.Proof.Library.ShapeStore
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Programs
open Classical Finset Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

class Yes (b : Bool) : Prop where out : b = true
instance : Yes (no_index true) := ⟨rfl⟩
class Le (a b : ℕ) : Prop where out : a ≤ b
instance (priority := 100) : Le a a := ⟨le_rfl⟩
instance (priority := 800) [h : Fact (a ≤ b)] : Le a b := ⟨h.out⟩
instance (priority := 900) [h : Yes (Nat.ble a b)] : Le a b := ⟨Nat.le_of_ble_eq_true h.out⟩
class Bits (N : ℕ) (k : outParam ℕ) : Prop where out : wd N ≤ k
theorem bits_of (h : N + 1 ≤ 2 ^ k) : Bits N (k + 1) := ⟨by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 h)⟩
instance (priority := 600) [h : Le (N + 1) (2 ^ 11)] : Bits N 12 := bits_of h.out
instance (priority := 700) [h : Le (N + 1) (2 ^ 9)] : Bits N 10 := bits_of h.out
instance (priority := 800) [h : Le (N + 1) (2 ^ 6)] : Bits N 7 := bits_of h.out

def laid (n : ℕ) (g : ℕ → Val) : Val := (List.range n).foldl (fun t i => t.put (num i).path (g i)) (num 0)
theorem laid_succ (g : ℕ → Val) : laid (n + 1) g = (laid n g).put (num n).path (g n) := by simp [laid, List.range_succ]
theorem get_laid (g : ℕ → Val) (i : ℕ) : ∀ n, (laid n g).get (num i).path = if i < n then g i else num 0
  | 0 => get_zero _
  | n + 1 => by
    rw [laid_succ, get_put, get_laid g i n]
    by_cases e : i = n
    · simp [e]
    · have : i < n + 1 ↔ i < n := by omega
      simp [e, this]
theorem laid_congr {g g' : ℕ → Val} : ∀ {n}, (∀ i < n, g i = g' i) → laid n g = laid n g'
  | 0, _ => rfl
  | n + 1, h => by rw [laid_succ, laid_succ, laid_congr fun i e => h i (by omega), h n (by omega)]
theorem size_laid {g : ℕ → Val} (hk : wd N ≤ k) : ∀ {n}, n ≤ N → (∀ i < n, (g i).size ≤ s) → (laid n g).size ≤ n * (4 * k + s) + 1
  | 0, _, _ => by simp [laid, Val.size]
  | n + 1, e, h => by
    have := size_laid hk (by omega : n ≤ N) fun i e => h i (by omega)
    have := size_put (g n) (num n).path (laid n g); have := length_path (num n); have := h n (by omega)
    have := Nat.size_le_size (by omega : n ≤ N)
    rw [laid_succ, Nat.succ_mul]; simp only [Val.size, wd_eq] at *; omega
theorem size_laid' {g : ℕ → Val} (hk : wd N ≤ k) (e : n ≤ N) (h : ∀ i < n, (g i).size ≤ s) : (laid n g).size ≤ N * (4 * k + s) + 1 :=
  (size_laid hk e h).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ e))
abbrev fill (d c : Code) : Code := upToBy d (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst)))
theorem ev_fill {f : ℕ → β} {r : _root_.Cost.Rep β} (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (fun f t => ∃ g, t = laid n g ∧ ∀ i < n, r (f i) (g i)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (Ev.upToBy (m := m + 2 * N.size + 11) (m' := 1) (x := ()) (r := fun _ s => s = num 0) (fun i s => ∃ g, s = laid i g ∧ ∀ x < i, r (f x) (g x)) hn
    ⟨_, _, rfl, rfl, le_rfl⟩ (fun _ e => ⟨fun _ => num 0, e, fun _ e => absurd e (Nat.not_lt_zero _)⟩) (fun i e s ⟨g, u, u'⟩ => by
      obtain ⟨w, j, h1, h2, h3⟩ := (h ⟨i, num i, rfl, e.le.trans hn.most⟩ e).out
      have := Nat.size_le_size (e.le.trans hn.most)
      refine ⟨s.put (num i).path w, 1 + (3 + (1 + j + 1) + 1) + 1 + 2 * (i.size + 1) + 1, ?_,
        ⟨Function.update g i w, ?_, fun z hz => ?_⟩, by omega⟩
      · simp only [run]; show ((((run E c (pair v (num i))).bind _).bind _).bind _).bind _ = _
        rw [show run E c (pair v (num i)) = _ from h1]; rfl
      · rw [laid_succ, Function.update_self, u, laid_congr (g' := Function.update g i w) fun x l => (Function.update_of_ne l.ne w g).symm]
      · by_cases e' : z = i
        · subst e'; rw [Function.update_self]; exact h2
        · rw [Function.update_of_ne e']; exact u' z (by omega))
    fun _ u => u).le (by rw [show m + 2 * N.size + 11 + 2 * N.size + 17 = m + 4 * N.size + 28 by omega]; omega)
theorem ev_fin_fits {f : Fin n → β} {r : _root_.Cost.Rep β} [t : Narrow r s] [hk : Bits N k] (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (fits (N * (4 * k + s) + 1) (table r)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_fill (f := id) (r := fun i w => ∀ e : i < n, r (f ⟨i, e⟩) w) hn fun i l =>
    (h ⟨⟨i.a, l⟩, i.w, upto_sized i.ok⟩).as fun _ u _ => u).as fun _ ⟨g, e, u⟩ => ⟨fun i => by
      rw [e]; show r _ ((laid n g).get (num i).path); rw [get_laid, if_pos i.isLt]; exact u i i.isLt i.isLt,
    e ▸ size_laid' hk.out hn.most fun i l => t.out _ _ (u i l l)⟩
instance (priority := 250) evTableFits {f : Fin n → β} {r r' : _root_.Cost.Rep β} {t : Held (sized (wd N) : _root_.Cost.Rep (Fin n)) → _root_.Cost.Rep β}
    [hn : Up E v n N d j] [h : ∀ i : Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) (t i) c m] [e : Const t r']
    [p : _root_.Cost.Sub r' r] [Narrow r s] [Bits N k] [l : Le (N * (4 * k + s) + 1) D] :
    Ev E v (fun i => asIs (f i)) (fits D (table r)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) := by
  obtain rfl := e.out
  exact (ev_fin_fits hn.ev fun i => (h i).as (p.out _)).as fun _ u => ⟨u.1, u.2.trans l.out⟩

end Rime.Counted.Library.Programs
