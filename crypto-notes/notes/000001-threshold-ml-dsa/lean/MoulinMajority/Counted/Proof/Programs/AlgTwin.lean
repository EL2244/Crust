import MoulinMajority.Counted.Proof.Programs.AlgTab
open Common Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

theorem size_fp (x : Fp) : (code x).size ≤ 45 := (Small.out x).trans (by decide +kernel)
theorem size_fq (x : Fq) : (code x).size ≤ 24 := (Small.out x).trans (by decide +kernel)
instance (priority := 1100) : _root_.Cost.Sub (sized a) fp := ⟨fun x _ u => ⟨u.1, u.1 ▸ size_fp x⟩⟩
instance (priority := 1100) : _root_.Cost.Sub (sized a) fq := ⟨fun x _ u => ⟨u.1, u.1 ▸ size_fq x⟩⟩
theorem twin_code (x : Twin) : twin x (code x) := ⟨⟨rfl, size_fp _⟩, rfl, size_fq _⟩
theorem size_twin (x : Twin) : (code x).size ≤ 70 := Nat.succ_le_succ (Nat.add_le_add (size_fp x.1) (size_fq x.2))
instance (priority := 1100) : Encodes twin 70 (.pair .fst .snd) 3 := ⟨fun E z =>
  ⟨_, _, rfl, ⟨by rw [z.ok.1.1, z.ok.2.1]; rfl, Nat.succ_le_succ (Nat.add_le_add z.ok.1.2 z.ok.2.2)⟩, le_rfl⟩⟩
theorem ev_fp {x : Fp} (h : Ev E v x (sized a) c m) : Ev E v x fp c m := h.as (Sub.out _)
theorem ev_fq {x : Fq} (h : Ev E v x (sized a) c m) : Ev E v x fq c m := h.as (Sub.out _)
theorem ev_twin {x : Fp} {y : Fq} (h : Ev E v (x, y) (_root_.Cost.both (sized a) (sized b)) c m) : Ev E v (x, y) twin c m := h.as (Sub.out _)

class Adds [Add β] [Zero β] (r : _root_.Cost.Rep β) (t : outParam (_root_.Cost.Rep β)) (c : outParam Code) (m : outParam ℕ) : Prop where
  (sub : _root_.Cost.Sub r t) (zero : t 0 (num 0)) (add : ∀ E (z : Held (_root_.Cost.both t t)), Ev E z.w (z.a.1 + z.a.2) t c m)
class Muls [Mul β] [One β] (r : _root_.Cost.Rep β) (t : outParam (_root_.Cost.Rep β)) (c₁ : outParam Code) (m₁ : outParam ℕ) (c : outParam Code)
    (m : outParam ℕ) : Prop where
  (sub : _root_.Cost.Sub r t) (one : ∀ E v, Ev E v 1 t c₁ m₁) (mul : ∀ E (z : Held (_root_.Cost.both t t)), Ev E z.w (z.a.1 * z.a.2) t c m)
section
variable {r t : _root_.Cost.Rep β} {f : ℕ → β}
theorem ev_sum [AddCommMonoid β] [A : Adds r t g k] (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v (∑ i ∈ range n, f i) t (upToBy d (.num 0) (.comp g (.pair .snd (.comp c .fst)))) (N * (m + k + 2 * N.size + 22) + j + 10) :=
  have := A.sub
  (ev_loop (f := fun i => ∑ x ∈ range i, f x) (m' := 1) t hn ⟨_, _, rfl, A.zero, le_rfl⟩ fun i e u p =>
    (call2 (f := (· + ·)) (A.add E) (ev_snd p) (h i e).inRound).as fun _ q => by rw [sum_range_succ]; exact q).le
    (by rw [show 1 + (1 + m + 1) + 1 + k + 1 + 2 * N.size + 17 = m + k + 2 * N.size + 22 by omega]; omega)
theorem ev_prod [CommMonoid β] [A : Muls r t c' m' g k] (hn : Ev E v n (upto N) d j)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (f i.a) r c m) :
    Ev E v (∏ i ∈ range n, f i) t (upToBy d c' (.comp g (.pair .snd (.comp c .fst)))) (N * (m + k + 2 * N.size + 22) + m' + j + 9) :=
  have := A.sub
  (ev_loop (f := fun i => ∏ x ∈ range i, f x) t hn (A.one E v) fun i e u p =>
    (call2 (f := (· * ·)) (A.mul E) (ev_snd p) (h i e).inRound).as fun _ q => by rw [prod_range_succ]; exact q).le
    (by rw [show 1 + (1 + m + 1) + 1 + k + 1 + 2 * N.size + 17 = m + k + 2 * N.size + 22 by omega])
instance evSumRange [AddCommMonoid β] {s : Held (upto N) → _root_.Cost.Rep β} [hn : Up E v n N d j]
    [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (s i) c m] [e : Const s r] [A : Adds r t g k] :
    Ev E v (∑ i ∈ range n, f i) t (upToBy d (.num 0) (.comp g (.pair .snd (.comp c .fst)))) (N * (m + k + 2 * N.size + 22) + j + 10) := by
  obtain rfl := e.out; exact ev_sum hn.ev fun i _ => h i
instance (priority := 900) evSumFin [AddCommMonoid β] {f : Fin n → β} {s : Held (sized (wd N) : _root_.Cost.Rep (Fin n)) → _root_.Cost.Rep β} [hn : Up E v n N d j]
    [h : ∀ i : Held (sized (wd N) : _root_.Cost.Rep (Fin n)), Ev E (pair v i.w) (f i.a) (s i) c m] [e : Const s r] [A : Adds r t g k] :
    Ev E v (∑ i, f i) t (upToBy d (.num 0) (.comp g (.pair .snd (.comp c .fst)))) (N * (m + k + 2 * N.size + 22) + j + 10) := by
  obtain rfl := e.out
  exact sum_wide f ▸ ev_sum hn.ev fun i l => (wide_lt (f := f) l).symm ▸ h ⟨⟨i.a, l⟩, i.w, upto_sized i.ok⟩
instance (priority := 900) {f : ℕ → ℕ} [hn : Up E v n N d j] [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∑ i ∈ range n, f i) (sized (wd N + b)) (upToBy d (.num 0) (.comp (.op .add) (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (wd N + b + b) + 1 + 2 * N.size + 17) + 1 + j + 9) :=
  sum_range f ▸ evSumNat (h := onFin hn.ev.most fun i _ => h i)
instance (priority := 900) {f : ℕ → ℤ} [hn : Up E v n N d j] [h : ∀ i : Held (upto N), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∑ i ∈ range n, f i) (sized (wd N + b + 2)) (upToBy d (.pair (.num 0) (.num 0)) (.comp add_made.code (.pair .snd (.comp c .fst))))
      (N * (1 + (1 + m + 1) + 1 + (12 * (wd N + b + 2 + b) + 120) + 1 + 2 * N.size + 17) + 3 + j + 9) :=
  sum_range f ▸ evSumInt (h := onFin hn.ev.most fun i _ => h i)
instance [AddCommMonoid β] [h : Ev E v (∑ i ∈ range n, if a ≤ i then f i else 0) r c m] : Ev E v (∑ i ∈ Ico a n, f i) r c m := by
  rwa [← sum_filter, show filter (a ≤ ·) (range n) = Ico a n by ext; simp [and_comm]] at h
instance [AddCommMonoid β] {ι : Type} {p : ι → Prop} {e : ∀ i, PLift (Decidable (p i))} {S : Finset ι} {f : ι → β}
    [h : Ev E v (∑ i ∈ S, if p i then f i else 0) r c m] : Ev E v (∑ i ∈ @filter _ p (fun i => (e i).down) S, f i) r c m := by
  rw [sum_filter]; convert h
instance evSumList [AddMonoid β] {l : List β} [h : Ev E v l (many r n) c m] [A : Adds r t g k] :
    Ev E v l.sum t (walk c (.num 0) (.comp (.comp g .snd) (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))))
      (m + 1 + n * (9 + (1 + k + 1) + 1 + n.size + 23) + 16) :=
  List.sum_eq_foldl (xs := l) ▸ h.foldl t ⟨_, _, rfl, A.zero, le_rfl⟩ fun z =>
    (ev_snd z.ok).comp fun u p => A.add E ⟨z.a, u, p.1, A.sub.out _ _ p.2⟩
def powStep [Mul β] (s : β × ℕ × β) : β × ℕ × β := (s.1 * s.1, s.2.1 / 2, if s.2.1 % 2 = 1 then s.2.2 * s.1 else s.2.2)
theorem powStep_iter [CommMonoid β] : ∀ (i : ℕ) (s : β × ℕ × β), s.2.1 < 2 ^ i → (powStep^[i] s).2.2 = s.2.2 * s.1 ^ s.2.1
  | 0, s, h => by simp [Nat.lt_one_iff.1 h]
  | i + 1, s, h => by
    rw [Function.iterate_succ_apply, powStep_iter i _ (by simp only [powStep]; omega)]
    conv_rhs => rw [← Nat.div_add_mod s.2.1 2, pow_add, pow_mul, sq]
    simp only [powStep]; split_ifs with e
    · rw [e, pow_one, mul_assoc, mul_comm s.1]
    · rw [show s.2.1 % 2 = 0 by omega, pow_zero, mul_one]
abbrev powRound (g : Code) : Code := .pair (.comp g (.pair .fst .fst)) (.pair (ap .div (.comp .fst .snd) (.num 2))
  (.ite (ap .mod (.comp .fst .snd) (.num 2)) (.comp g (.pair (.comp .snd .snd) .fst)) (.comp .snd .snd)))
instance (priority := 800) evPow [CommMonoid β] {x : β} [h : Ev E v x r c m] [h' : Ev E v n (sized b) d j] [A : Muls r t c' m' g k] :
    Ev E v (x ^ n) t (.comp (.comp .snd .snd) (upToBy (ap .bits d (.num 0)) (.pair c (.pair d c')) (.comp (powRound g) .snd)))
      (b * (2 * k + 8 * b + 60) + m + 2 * j + m' + b + 20) := by
  have hb : n.size < b := h'.bound
  have h1 : Ev E v n.size (upto b) (ap .bits d (.num 0)) (j + 1 + 1 + b + 1) := h'.op .bits (ev_num 0 1) fun _ _ p p' => by
    obtain ⟨rfl, -⟩ := (sized_num (x := n)).1 p; obtain ⟨rfl, -⟩ := (sized_num (x := 0)).1 p'
    exact ⟨⟨rfl, hb.le⟩, by simp [Op.run, Val.nat]; omega⟩
  have h2 : Ev E v x t c m := h.as (A.sub.out _)
  have h3 := A.one E v
  have h4 : Ev E v (x, n, (1 : β)) (_root_.Cost.both t (_root_.Cost.both (sized b) t)) _ _ := inferInstance
  have h5 := ev_iter (f := powStep) _ h1 h4 (m := 2 * k + 6 * b + 40) (c := powRound g) fun z => by
    have a1 : Ev E z.w z.a.1 t .fst 1 := ⟨_, _, rfl, z.ok.1, le_rfl⟩
    have a2 : Ev E z.w z.a.2.1 (sized b) (.comp .fst .snd) 3 := ⟨_, _, rfl, z.ok.2.1, le_rfl⟩
    have a3 : Ev E z.w z.a.2.2 t (.comp .snd .snd) 3 := ⟨_, _, rfl, z.ok.2.2, le_rfl⟩
    have a4 := ev_num (E := E) (v := z.w) 2 3
    have b1 := call2 (f := (· * ·)) (A.mul E) a1 a1
    have b2 : Ev E z.w (z.a.2.1 / 2) (sized b) (ap .div (.comp .fst .snd) (.num 2)) _ := inferInstance
    have b3 : Ev E z.w (z.a.2.1 % 2) (sized b) (ap .mod (.comp .fst .snd) (.num 2)) _ := inferInstance
    have b4 : Ev E z.w (if z.a.2.1 % 2 = 1 then z.a.2.2 * z.a.1 else z.a.2.2) t _ _ := b3.branch (p := z.a.2.1 % 2 = 1)
      (fun _ u => by rw [(sized_num.1 u).1]; simp) (m' := k + 6) (m'' := 3)
      (fun e => by rw [if_pos e]; exact (call2 (f := (· * ·)) (A.mul E) a3 a1).le (by omega)) fun e => by rw [if_neg e]; exact a3
    exact ((b1.two (b2.two b4)).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => by subst e; subst e'; exact ⟨p, p', p''⟩).le (by omega)
  refine (h5.comp (m' := 3) fun u p => ⟨_, _, rfl, ?_, le_rfl⟩).le ?_
  · have := p.2.2; rwa [powStep_iter _ _ (Nat.lt_size_self n), one_mul] at this
  · have := Nat.mul_le_mul_left b (show 1 + (2 * k + 6 * b + 40) + 1 + 2 * b.size + 17 ≤ 2 * k + 8 * b + 60 by
      have : b.size ≤ b := Nat.size_le.2 Nat.lt_two_pow_self
      omega)
    omega
end
end MoulinMajority.Counted.Programs
