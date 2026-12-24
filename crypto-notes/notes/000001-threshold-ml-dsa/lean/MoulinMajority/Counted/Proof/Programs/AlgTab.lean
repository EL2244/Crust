import Cost.Proof.ShapeDep
import MoulinMajority.Counted.Proof.Programs.Rep
open Cost Moulin.Engine
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

class Yes (b : Bool) : Prop where out : b = true
instance : Yes (no_index true) := ⟨rfl⟩
class Le (a b : ℕ) : Prop where out : a ≤ b
instance (priority := 100) : Le a a := ⟨le_rfl⟩
instance (priority := 800) [h : Fact (a ≤ b)] : Le a b := ⟨h.out⟩
instance (priority := 900) [h : Yes (Nat.ble a b)] : Le a b := ⟨Nat.le_of_ble_eq_true h.out⟩
instance [h : Le a k] [h' : Le b k] : Le (max a b) k := ⟨max_le h.out h'.out⟩
class Bits (N : ℕ) (k : outParam ℕ) : Prop where out : wd N ≤ k
theorem bits_of (h : N + 1 ≤ 2 ^ k) : Bits N (k + 1) := ⟨by rw [wd_eq]; exact Nat.succ_le_succ (Nat.size_le.2 h)⟩
instance (priority := 100) : Bits N (wd N) := ⟨le_rfl⟩
instance (priority := 200) [h : Le (N + 1) (2 ^ 32)] : Bits N 33 := bits_of h.out
instance (priority := 300) [h : Le (N + 1) (2 ^ 23)] : Bits N 24 := bits_of h.out
instance (priority := 400) [h : Le (N + 1) (2 ^ 17)] : Bits N 18 := bits_of h.out
instance (priority := 500) [h : Le (N + 1) (2 ^ 14)] : Bits N 15 := bits_of h.out
instance (priority := 600) [h : Le (N + 1) (2 ^ 11)] : Bits N 12 := bits_of h.out
instance (priority := 700) [h : Le (N + 1) (2 ^ 9)] : Bits N 10 := bits_of h.out
instance (priority := 800) [h : Le (N + 1) (2 ^ 6)] : Bits N 7 := bits_of h.out
instance (priority := 390) [Data α] [h : Le a b] : _root_.Cost.Sub (sized a : _root_.Cost.Rep α) (sized b) := ⟨fun _ _ => sized_le h.out⟩
instance (priority := 390) [h : Bits N k] [h' : Le k b] : _root_.Cost.Sub (upto N) (sized b) :=
  ⟨fun _ _ u => sized_le (h.out.trans h'.out) (upto_sized u)⟩
instance (priority := 440) {r r' : _root_.Cost.Rep α} [h' : _root_.Cost.Sub r r'] : _root_.Cost.Sub (fits a r) r' := ⟨fun _ _ u => h'.out _ _ u.1⟩
instance {r : _root_.Cost.Rep α} {x : α} [h : Blank r x] [e : Le 1 a] : Blank (fits a r) x := ⟨h.out, e.out⟩
instance [NeZero n] [e : Le 1 a] : Blank (sized a : _root_.Cost.Rep (ZMod n)) 0 := ⟨by simp [code], e.out⟩
instance [e : Le 1 a] : Blank (sized a : _root_.Cost.Rep ℕ) 0 := ⟨rfl, e.out⟩
instance [Zero α] [Zero β] {r : _root_.Cost.Rep α} {r' : _root_.Cost.Rep β} [h : Blank r 0] [h' : Blank r' 0] : Blank (_root_.Cost.both r r') 0 := ⟨h.out, h'.out⟩
instance [Zero β] {_ : Data α} {r : _root_.Cost.Rep β} [h : Blank r 0] : Blank (_root_.Cost.table r : _root_.Cost.Rep (α → β)) 0 :=
  ⟨fun _ => (get_zero _).symm ▸ h.out⟩

theorem call1 {f : α → γ} {r r₁ : _root_.Cost.Rep α} {t : _root_.Cost.Rep γ} {x : α} (H : ∀ z : Held r₁, Ev E z.w (f z.a) t g k)
    (h : Ev E v x r c m) [p : _root_.Cost.Sub r r₁] : Ev E v (f x) t (.comp g c) (m + k + 1) := h.comp fun u e => H ⟨x, u, p.out _ _ e⟩
theorem call2 {f : α → β → γ} {r r₁ : _root_.Cost.Rep α} {r' r₂ : _root_.Cost.Rep β} {t : _root_.Cost.Rep γ} {x : α} {y : β}
    (H : ∀ z : Held (_root_.Cost.both r₁ r₂), Ev E z.w (f z.a.1 z.a.2) t g k) (h : Ev E v x r c m) (h' : Ev E v y r' c' m')
    [p : _root_.Cost.Sub r r₁] [p' : _root_.Cost.Sub r' r₂] : Ev E v (f x y) t (.comp g (.pair c c')) (m + m' + 1 + k + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, x1, y1⟩ => H ⟨(x, y), _, e ▸ ⟨p.out _ _ x1, p'.out _ _ y1⟩⟩

def laid (n : ℕ) (g : ℕ → Val) : Val := (List.range n).foldl (fun t i => t.put (num i).path (g i)) (num 0)
theorem canon_eq [Data β] (f : ℕ → β) : canon n f = laid n fun i => code (f i) := rfl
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
theorem size_canon [Data β] [h : _root_.Cost.Small β s] [hk : Bits n k] (f : ℕ → β) : (canon n f).size ≤ n * (4 * k + s) + 1 :=
  size_laid hk.out le_rfl fun _ _ => h.out _
theorem canon_inj [Data β] [h : Inj β] {f f' : ℕ → β} : canon n f = canon n f' ↔ ∀ i < n, f i = f' i :=
  ⟨fun e i l => h.out (by have := congrArg (·.get (num i).path) e; simpa [canon_eq, get_laid, l] using this),
    fun e => laid_congr fun i l => by rw [e i l]⟩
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
def lower (n : ℕ) (r : _root_.Cost.Rep β) : _root_.Cost.Rep (ℕ → β) := fun f w => ∀ i < n, r (f i) (w.get (code i).path)
instance {r : _root_.Cost.Rep β} : _root_.Cost.Sub (_root_.Cost.table r) (lower n r) := ⟨fun _ _ u i _ => u i⟩
instance {r r' : _root_.Cost.Rep β} [h : _root_.Cost.Sub r r'] [e : Le a b] : _root_.Cost.Sub (lower b r) (lower a r') :=
  ⟨fun _ _ u i l => h.out _ _ (u i (l.trans_le e.out))⟩
theorem ev_lower {f : ℕ → β} {r : _root_.Cost.Rep β} (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (lower n r) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_fill hn h).as fun _ ⟨g, e, u⟩ i l => by rw [e]; show r _ ((laid n g).get (num i).path); rw [get_laid, if_pos l]; exact u i l
theorem ev_lower_fits {f : ℕ → β} {r : _root_.Cost.Rep β} [t : Narrow' r s] [hk : Bits N k] (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (fits (N * (4 * k + s) + 1) (lower n r)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_fill hn h).as fun _ ⟨g, e, u⟩ => ⟨fun i l => by
    rw [e]; show r _ ((laid n g).get (num i).path); rw [get_laid, if_pos l]; exact u i l,
    e ▸ size_laid' hk.out hn.most fun i l => t.out _ _ (u i l)⟩
theorem ev_at {f : ℕ → β} {r : _root_.Cost.Rep β} {x : ℕ} (h : Ev E v f (lower n r) c m) (h' : Ev E v x (sized b) c' m') (e : x < n) :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ hu hu' =>
  ⟨hu'.1 ▸ hu x e, Nat.mul_le_mul_left 2 hu'.2⟩
instance (priority := 398) {f : ℕ → β} {r : _root_.Cost.Rep β} {x : ℕ} [Source v f] [h : Ev E v f (lower n r) c m] [h' : Up E v x N c' m']
    [e : Le (N + 1) n] : Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * wd N + 1) :=
  ev_at h (h'.ev.as fun _ => upto_sized) (Nat.lt_of_le_of_lt h'.ev.most e.out)
theorem ev_table {f : ℕ → β} {r : _root_.Cost.Rep β} (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) (h0 : ∀ i, n ≤ i → r (f i) (num 0)) :
    Ev E v f (_root_.Cost.table r) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_fill hn h).as fun _ ⟨g, e, u⟩ i => by
    rw [e]; show r _ ((laid n g).get (num i).path); rw [get_laid]; split_ifs with l; exacts [u i l, h0 i (not_lt.1 l)]
theorem ev_table_fits {f : ℕ → β} {r : _root_.Cost.Rep β} [t : Narrow' r s] [hk : Bits N k] (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) (h0 : ∀ i, n ≤ i → r (f i) (num 0)) :
    Ev E v f (fits (N * (4 * k + s) + 1) (_root_.Cost.table r)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_fill hn h).as fun _ ⟨g, e, u⟩ => ⟨fun i => by
    rw [e]; show r _ ((laid n g).get (num i).path); rw [get_laid]; split_ifs with l; exacts [u i l, h0 i (not_lt.1 l)],
    e ▸ size_laid' hk.out hn.most fun i l => t.out _ _ (u i l)⟩
theorem ev_fin_fits {f : Fin n → β} {r : _root_.Cost.Rep β} [t : Narrow' r s] [hk : Bits N k] (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v f (fits (N * (4 * k + s) + 1) (_root_.Cost.table r)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) :=
  (ev_fill (f := id) (r := fun i w => ∀ e : i < n, r (f ⟨i, e⟩) w) hn fun i l =>
    (h ⟨⟨i.a, l⟩, i.w, upto_sized i.ok⟩).as fun _ u _ => u).as fun _ ⟨g, e, u⟩ => ⟨fun i => by
      rw [e]; show r _ ((laid n g).get (num i).path); rw [get_laid, if_pos i.isLt]; exact u i i.isLt i.isLt,
    e ▸ size_laid' hk.out hn.most fun i l => t.out _ _ (u i l l)⟩
instance (priority := 250) evTableFits {f : Fin n → β} {r r' : _root_.Cost.Rep β} {t : Held (sized (wd N) : _root_.Cost.Rep (Fin n)) → _root_.Cost.Rep β}
    [hn : Up E v n N d j] [h : ∀ i : Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) (t i) c m] [e : Const t r']
    [p : _root_.Cost.Sub r' r] [Narrow' r s] [Bits N k] [l : Le (N * (4 * k + s) + 1) D] :
    Ev E v (fun i => asIs (f i)) (fits D (_root_.Cost.table r)) (fill d c) (N * (m + 4 * N.size + 28) + j + 10) := by
  obtain rfl := e.out
  exact (ev_fin_fits hn.ev fun i => (h i).as (p.out _)).as fun _ u => ⟨u.1, u.2.trans l.out⟩
instance {f : Fin n → β} [Zero β] {r : _root_.Cost.Rep β} [h : Ev E v f (_root_.Cost.table r) c m] [z : Blank r 0] [hn : Up E v n N d j] :
    Ev E v (nth f) (_root_.Cost.table r) (fill (.comp d .fst) (ap .get (.comp .snd .fst) .snd) |>.comp (.pair .id c))
      (1 + m + 1 + (N * (3 + 1 + 1 + 2 * wd N + 1 + 4 * N.size + 28) + (1 + j + 1) + 10) + 1) :=
  h.keep fun u p => ev_table hn.ev.inRound (fun i l => Ev.op (x := ()) (y := ()) (r := fun _ t => t = u) (r' := fun _ t => t = i.w) .get
    ⟨_, 3, rfl, rfl, le_rfl⟩ ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ _ e e' => by
      subst e; subst e'
      refine ⟨?_, Nat.mul_le_mul_left 2 (upto_sized i.ok).2⟩
      rw [nth, dif_pos l, i.ok.1]; exact p ⟨i.a, l⟩) fun i l => by rw [nth, dif_neg (not_lt.2 l)]; exact z.out

theorem ev_loop {f : ℕ → β} (S : _root_.Cost.Rep β) (hn : Ev E v n (upto N) d j) (h₀ : Ev E v (f 0) S c' m')
    (h : ∀ i : Held (upto N), i.a < n → ∀ u, S (f i.a) u → Ev E (pair (pair v i.w) u) (f (i.a + 1)) S c m) :
    Ev E v (f n) S (upToBy d c' c) (N * (m + 2 * N.size + 17) + m' + j + 9) :=
  Ev.upToBy (fun i => S (f i)) hn h₀ (fun _ => id) (fun i e u p => (h ⟨i, num i, rfl, e.le.trans hn.most⟩ e u p).as fun _ => id) fun _ => id
theorem ev_iter {f : β → β} {x : β} (S : _root_.Cost.Rep β) (hn : Ev E v n (upto N) d j) (h₀ : Ev E v x S c' m')
    (h : ∀ z : Held S, Ev E z.w (f z.a) S c m) :
    Ev E v (f^[n] x) S (upToBy d c' (.comp c .snd)) (N * (1 + m + 1 + 2 * N.size + 17) + m' + j + 9) :=
  ev_loop (f := fun i => f^[i] x) S hn h₀ fun i _ u p => (ev_snd p).comp fun t q =>
    Function.iterate_succ_apply' f i.a x ▸ h ⟨_, t, q⟩
theorem onFin {f : ℕ → β} {r : _root_.Cost.Rep β} (e : n ≤ N) (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m)
    (i : Held (sized (wd N) : _root_.Cost.Rep (Fin n))) : Ev E (pair v i.w) (f i.a) r c m := h ⟨i.a, i.w, i.ok.1, i.a.isLt.le.trans e⟩ i.a.isLt
end MoulinMajority.Counted.Programs
