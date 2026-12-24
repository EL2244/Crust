import MoulinMajority.Counted.Proof.Programs.AlgField
import MoulinMajority.Counted.Proof.Programs.AlgShort
open Common Cost Moulin
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

class Most (e : ℕ) (k : outParam ℕ) : Prop where out : e ≤ k
instance (priority := 100) : Most a a := ⟨le_rfl⟩
instance [h : Bits N k] : Most (wd N) k := ⟨h.out⟩
instance [h : Most a k] [h' : Most b j] : Most (no_index (a + b)) (k + j) := ⟨Nat.add_le_add h.out h'.out⟩
instance [h : Most a k] [h' : Most b j] : Most (no_index (a * b)) (k * j) := ⟨Nat.mul_le_mul h.out h'.out⟩
instance [h : Most a k] [h' : Most b j] : Most (max a b) (k + (j - k)) := ⟨by have := h.out; have := h'.out; omega⟩
instance (priority := 960) [h : Fact (a ≤ b)] : Le a b := ⟨h.out⟩
instance (priority := 950) [h : Most a k] [h' : Yes (Nat.ble k b)] : Le a b := ⟨h.out.trans (Nat.le_of_ble_eq_true h'.out)⟩

instance (priority := 900) {x : ℕ} {e : x < n} [h : Ev E v x (sized b) c m] : Ev E v (⟨x, e⟩ : Fin n) (sized b) c m := h.fin rfl
section
variable {f f' : ℕ → β} {i : ℕ} {t : _root_.Cost.Rep β}
instance (priority := 900) [SMul α β] {z : α} [h : Ev E v (z • f i) t c m] : Ev E v ((z • f) i) t c m := h
instance [Zero β] {y : β} [h : Ev E v (if i = n then y else 0) t c m] : Ev E v ((Pi.single n y : ℕ → β) i) t c m := by
  rw [Pi.single_apply]; convert h
instance [Zero β] {f : Fin n → β} [Fixed n] [h : Ev E v f (table t) c m] [h' : Ev E v i (sized b) c' m'] [z : Blank t 0] :
    Ev E v (nth f i) t (.ite (ap .sub (.num n) c') (ap .get c c') (.num 0)) (wd n + m' + 1 + (wd n + b) + 1 + max (m + m' + 1 + 2 * b + 1) 1 + 1) :=
  (inferInstance : Ev E v (n - i) (sized (wd n)) (ap .sub (.num n) c') _).branch (p := i < n)
    (fun _ u => by rw [(sized_num.1 u).1]; simp; omega)
    (fun e => h.op .get h' fun _ _ p p' => ⟨by rw [nth, dif_pos e, p'.1]; exact p ⟨i, e⟩, Nat.mul_le_mul_left 2 p'.2⟩)
    fun e => Ev.blank.as fun _ (u : t 0 _) => by rw [nth, dif_neg e]; exact u
instance (priority := 1100) [Zero β] {f : Fin n → β} [h : Ev E v (if e : i < n then f ⟨i, e⟩ else 0) t c m] :
    Ev E v (nth (fun k => asIs (f k)) i) t c m := h
end
class Ends [Zero β] (x : ℕ → β) (n : outParam ℕ) : Prop where out : ∀ i, n ≤ i → x i = 0
section
variable {x y : ℕ → β}
instance [Zero β] {f : Fin n → β} : Ends (nth f) n := ⟨fun _ e => dif_neg (not_lt.2 e)⟩
instance [Zero β] {z : β} : Ends (Pi.single n z : ℕ → β) (n + 1) := ⟨fun _ e => by rw [Pi.single_apply, if_neg (Nat.ne_of_gt e)]⟩
instance [Zero β] [SMulZeroClass α β] {z : α} [h : Ends x n] : Ends (z • x) n := ⟨fun i e => by rw [Pi.smul_apply, h.out i e, smul_zero]⟩
end

abbrev cellsT : _root_.Cost.Rep Vals := table twin
abbrev counts : _root_.Cost.Rep (ℕ × ℕ) := _root_.Cost.both (sized 32) (sized 32)
theorem addC : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both cellsT cellsT)) (i : Index), Ev E (pair z.w i.w) ((z.a.1 + z.a.2) i.a) twin g 730 :=
  ⟨_, fun _ _ _ => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem subC : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both cellsT cellsT)) (i : Index), Ev E (pair z.w i.w) ((z.a.1 - z.a.2) i.a) twin g 750 :=
  ⟨_, fun _ _ _ => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem negC : Made 400 fun g => ∀ E (z : Held cellsT) (i : Index), Ev E (pair z.w i.w) ((-z.a) i.a) twin g 390 :=
  ⟨_, fun _ _ _ => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem smulC : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both twin cellsT)) (i : Index), Ev E (pair z.w i.w) ((z.a.1 • z.a.2) i.a) twin g 8400 :=
  ⟨_, fun _ _ _ => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem eqC : Made 100 fun g => ∀ E (z : Held (_root_.Cost.both cellsT cellsT)) (i : Index), Ev E (pair z.w i.w) (z.a.1 i.a = z.a.2 i.a) (sized 2) g 400 :=
  ⟨_, fun _ _ _ => Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem cutC : Made 200 fun g => ∀ E (z : Held (_root_.Cost.both counts cellsT)) (i : Index), Ev E (pair z.w i.w) (cut z.a.1 z.a.2 i.a) twin g 400 :=
  ⟨_, fun _ _ _ => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem skipC : Made 200 fun g => ∀ E (z : Held (_root_.Cost.both counts cellsT)) (i : Index), Ev E (pair z.w i.w) (skip z.a.1 z.a.2 i.a) twin g 400 :=
  ⟨_, fun _ _ _ => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem catC : Made 300 fun g => ∀ E (z : Held (_root_.Cost.both counts (_root_.Cost.both cellsT cellsT))) (i : Index),
    Ev E (pair z.w i.w) (cat z.a.1 z.a.2.1 z.a.2.2 i.a) twin g 600 :=
  ⟨_, fun _ _ _ => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ofPC : Made 100 fun g => ∀ E (z : Held (table fp)) (i : Index), Ev E (pair z.w i.w) (ofP z.a i.a) twin g 100 :=
  ⟨_, fun _ _ _ => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem ofQC : Made 100 fun g => ∀ E (z : Held (table fq)) (i : Index), Ev E (pair z.w i.w) (ofQ z.a i.a) twin g 100 :=
  ⟨_, fun _ _ _ => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem pickC : Made 100 fun g => ∀ E (z : Held (_root_.Cost.both (_root_.Cost.both counts (sized 32)) twin)),
    Ev E z.w ((if z.a.1.2 < z.a.1.1.1 then z.a.2.1 else 0, if z.a.1.2 < z.a.1.1.2 then z.a.2.2 else 0) : Twin) twin g 300 :=
  ⟨_, fun _ _ => (ev_twin inferInstance).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

section
variable {x y : Vals} {r r' : _root_.Cost.Rep Vals} {p : ℕ × ℕ}
theorem ev_cells (h : Ev E v x r c m) [s : Short r a] : Ev E v x cellsT c m := h.as fun _ u => (s.out _ _ u).1.1
theorem ev_pair {x : α} {y : β} {r r'} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') : Ev E v (x, y) (_root_.Cost.both r r') (.pair c c') (m + m' + 1) :=
  inferInstance
instance [h : Ev E v x r c m] [Short r a] [h' : Ev E v y r' c' m'] [Short r' b] [e : Le (max a b) longer] :
    Ev E v (x + y) (short (max a b)) (pass (max a b) addC.code (.pair c c')) (m + m' + 1 + (max a b * (730 + 128) + 34) + 1) :=
  ev_pass (f := fun z => z.1 + z.2) (addC.spec E) (ev_pair (ev_cells h) (ev_cells h')) e.out fun i l => by
    show x i + y i = 0; rw [h.ends i (by omega), h'.ends i (by omega), add_zero]
instance [h : Ev E v x r c m] [Short r a] [h' : Ev E v y r' c' m'] [Short r' b] [e : Le (max a b) longer] :
    Ev E v (x - y) (short (max a b)) (pass (max a b) subC.code (.pair c c')) (m + m' + 1 + (max a b * (750 + 128) + 34) + 1) :=
  ev_pass (f := fun z => z.1 - z.2) (subC.spec E) (ev_pair (ev_cells h) (ev_cells h')) e.out fun i l => by
    show x i - y i = 0; rw [h.ends i (by omega), h'.ends i (by omega), sub_zero]
instance [h : Ev E v x r c m] [Short r a] [e : Le a longer] :
    Ev E v (-x) (short a) (pass a negC.code c) (m + (a * (390 + 128) + 34) + 1) :=
  ev_pass (f := fun z => -z) (negC.spec E) (ev_cells h) e.out fun i l => by rw [Pi.neg_apply, h.ends i l, neg_zero]
instance {z : Twin} {t} [h : Ev E v z t c m] [q : _root_.Cost.Sub t twin] [h' : Ev E v x r c' m'] [Short r a] [e : Le a longer] :
    Ev E v (z • x) (short a) (pass a smulC.code (.pair c c')) (m + m' + 1 + (a * (8400 + 128) + 34) + 1) :=
  ev_pass (f := fun z => z.1 • z.2) (smulC.spec E) (ev_pair (h.as (q.out _)) (ev_cells h')) e.out fun i l => by
    show z • x i = 0; rw [h'.ends i l, smul_zero]
instance [s : Short r a] [e : Le a longer] : Adds r (short a) (pass a addC.code .id) (1 + (a * (730 + 128) + 34) + 1) :=
  ⟨⟨s.out⟩, Blank.out, fun E z => ev_pass (f := fun z => z.1 + z.2) (addC.spec E) (ev_id (x := z.a) ⟨z.ok.1.1.1, z.ok.2.1.1⟩) e.out
    fun i l => by rw [Pi.add_apply, z.ok.1.2 i l, z.ok.2.2 i l, add_zero]⟩
theorem counts_of (h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m) (e : max a b ≤ longer) : Ev E v p counts c m ∧ p.1 ≤ a ∧ p.2 ≤ b :=
  have k {n N w} (u : upto N n w) (l : N ≤ longer) : sized 32 n w :=
    sized_le (show wd longer ≤ 32 by decide +kernel) (upto_sized ⟨u.1, u.2.trans l⟩)
  ⟨h.as fun _ u => ⟨k u.1 (by omega), k u.2 (by omega)⟩, let ⟨_, _, _, u, _⟩ := h.out; ⟨u.1.2, u.2.2⟩⟩
theorem cut_zero {i : ℕ} (e : p.1 ≤ i) (e' : p.2 ≤ i) : cut p x i = 0 := by simp [cut, not_lt.2 e, not_lt.2 e']
instance [h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m] [e : Le (max a b) longer] [h' : Ev E v x r c' m'] [q : _root_.Cost.Sub r cellsT] :
    Ev E v (cut p x) (short (max a b)) (pass (max a b) cutC.code (.pair c c')) (m + m' + 1 + (max a b * (400 + 128) + 34) + 1) :=
  have ⟨h1, h2, h3⟩ := counts_of h e.out
  ev_pass (f := fun z => cut z.1 z.2) (cutC.spec E) (ev_pair h1 (h'.as (q.out _))) e.out fun i l => cut_zero (p := p) (by omega) (by omega)
abbrev cutCode (N : ℕ) (c c' : Code) : Code := .comp (fill (.num N) (.comp (.pair .fst .snd)
  (.comp pickC.code (.pair (.pair (.comp .snd .fst) .snd) (atCell c'))))) (.pair .id c)
theorem ev_cutBy (h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m) (e : max a b ≤ longer)
    (h' : ∀ i : Held (upto (max a b)), Ev E (pair v i.w) (x i.a) twin c' m') : Ev E v (cut p x) (short (max a b))
      (cutCode (max a b) c c') (1 + m + 1 + (max a b * (5 + (5 + m' + 1) + 1 + 300 + 1 + 128) + 24 + 10) + 1) :=
  have ⟨h1, h2, h3⟩ := counts_of h e
  h1.keep fun u q => ev_short (ev_upto e) e (fun i _ => call2 (f := fun (z : (ℕ × ℕ) × ℕ) (y : Twin) =>
      ((if z.2 < z.1.1 then y.1 else 0, if z.2 < z.1.2 then y.2 else 0) : Twin)) (pickC.spec E)
      (⟨_, 5, rfl, ⟨q, sized_le (show wd longer ≤ 32 by decide +kernel) (upto_sized (i.place e).ok)⟩, le_rfl⟩ :
        Ev E (pair (pair v u) i.w) (p, i.a) (_root_.Cost.both counts (sized 32)) (.pair (.comp .snd .fst) .snd) 5) (h' i).atCell) fun i l => cut_zero (by omega) (by omega)
instance (priority := 900) evCut {t} {s : Held (upto (max a b)) → _root_.Cost.Rep Twin} [h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m] [e : Le (max a b) longer]
    [h' : ∀ i : Held (upto (max a b)), Ev E (pair v i.w) (x i.a) (s i) c' m'] [u : Const s t] [q : _root_.Cost.Sub t twin] :
    Ev E v (cut p x) (short (max a b)) (cutCode (max a b) c c')
      (1 + m + 1 + (max a b * (5 + (5 + m' + 1) + 1 + 300 + 1 + 128) + 24 + 10) + 1) := by
  obtain rfl := u.out; exact ev_cutBy h e.out fun i => (h' i).as (q.out _)
instance {t} [h : Ev E v p t c m] [q : _root_.Cost.Sub t counts] [h' : Ev E v x r c' m'] [Short r a] [e : Le a longer] :
    Ev E v (skip p x) (short a) (pass a skipC.code (.pair c c')) (m + m' + 1 + (a * (400 + 128) + 34) + 1) :=
  ev_pass (f := fun z => skip z.1 z.2) (skipC.spec E) (ev_pair (h.as (q.out _)) (ev_cells h')) e.out fun i l => by
    simp only [skip]; rw [h'.ends _ (by omega), h'.ends _ (by omega)]
instance [h : Ev E v p (_root_.Cost.both (upto a) (upto b)) c m] [h' : Ev E v x r c' m'] [q : _root_.Cost.Sub r cellsT] [h'' : Ev E v y r' c'' m''] [Short r' k]
    [e : Le (max a b + k) longer] : Ev E v (cat p x y) (short (max a b + k)) (pass (max a b + k) catC.code (.pair c (.pair c' c'')))
      (m + (m' + m'' + 1) + 1 + ((max a b + k) * (600 + 128) + 34) + 1) :=
  have ⟨h1, h2, h3⟩ := counts_of h (le_of_add_le_left e.out)
  ev_pass (f := fun z => cat z.1 z.2.1 z.2.2) (catC.spec E) (ev_pair h1 (ev_pair (h'.as (q.out _)) (ev_cells h''))) e.out fun i l => by
    simp only [cat]; rw [if_neg (by omega), if_neg (by omega), h''.ends _ (by omega), h''.ends _ (by omega)]
instance {f : ℕ → Fp} {t} [z : Ends f n] [e : Le n longer] [h : Ev E v f t c m] [q : _root_.Cost.Sub t (table fp)] :
    Ev E v (ofP f) (short n) (pass n ofPC.code c) (m + (n * (100 + 128) + 34) + 1) :=
  ev_pass (f := ofP) (ofPC.spec E) (h.as (q.out _)) e.out fun i l => by rw [ofP, z.out i l]; rfl
instance {f : ℕ → Fq} {t} [z : Ends f n] [e : Le n longer] [h : Ev E v f t c m] [q : _root_.Cost.Sub t (table fq)] :
    Ev E v (ofQ f) (short n) (pass n ofQC.code c) (m + (n * (100 + 128) + 34) + 1) :=
  ev_pass (f := ofQ) (ofQC.spec E) (h.as (q.out _)) e.out fun i l => by rw [ofQ, z.out i l]; rfl
instance (priority := 900) {f : ℕ → Fp} [z : Ends f n] [e : Le n longer] [h : ∀ i : Held (upto n), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (ofP f) (short n) (fill (.num n) (.comp (.pair .fst .snd) (.pair c (.num 0)))) (n * (m + 1 + 1 + 128) + 24 + 10) :=
  ev_short (ev_upto e.out) e.out (fun i _ => ev_pair (ev_fp (h i)) Ev.blank) fun i l => by rw [ofP, z.out i l]; rfl
theorem nthC : Made 100 fun g => ∀ E n (z : Held (table twin : _root_.Cost.Rep (Fin n → Twin))) (i : Index), i.a < n →
    Ev E (pair z.w i.w) (nth z.a i.a) twin g 48 :=
  ⟨.op .get, fun _ _ z i e => ⟨_, _, rfl, by rw [nth, dif_pos e, i.ok.1]; exact z.ok ⟨i.a, e⟩,
    Nat.mul_le_mul_left 2 ((upto_sized i.ok).2.trans (show wd longer ≤ 24 by decide +kernel))⟩, by decide⟩
instance (priority := 1100) {f : Fin n → Twin} {t} [e : Le n longer] [h : Ev E v f (table t) c m] [q : _root_.Cost.Sub t twin] :
    Ev E v (nth f) (short n) (pass n nthC.code c) (m + (n * (48 + 128) + 24 + 10) + 1) :=
  h.comp fun u p => ev_short (ev_upto e.out) e.out (fun i l => nthC.spec E n ⟨f, u, fun k => q.out _ _ (p k)⟩ (i.place e.out) l)
    fun i l => Ends.out i l
theorem ev_eq (h : Ev E v (x, y) (_root_.Cost.both cellsT cellsT) c m) (e : N ≤ longer) (h0 : ∀ i, N ≤ i → x i = y i) : Ev E v (x = y) (sized 2)
    (.comp (upToBy (.num N) (.num 1) (.ite .snd (.comp eqC.code .fst) (.num 0))) c) (m + (N * 500 + 40) + 1) :=
  h.comp fun u p => ((evAllBelow (hn := ⟨ev_upto e⟩) (h := fun i => eqC.spec E ⟨_, u, p⟩ (i.place e))).test
    ⟨fun g => funext fun i => (lt_or_ge i N).elim (g i) (h0 i), fun g i _ => congrFun g i⟩).le (by
      have : N.size ≤ 23 := Nat.size_le.2 (e.trans_lt (by decide))
      have := Nat.mul_le_mul_left N (show 1 + max (1 + 400 + 1) 1 + 1 + 2 * N.size + 17 ≤ 500 by omega)
      omega)
instance [h : Ev E v x r c m] [Short r a] [h' : Ev E v y r' c' m'] [Short r' b] [e : Le (max a b) longer] : Ev E v (x = y) (sized 2)
    (.comp (upToBy (.num (max a b)) (.num 1) (.ite .snd (.comp eqC.code .fst) (.num 0))) (.pair c c')) (m + m' + 1 + (max a b * 500 + 40) + 1) :=
  ev_eq (ev_pair (ev_cells h) (ev_cells h')) e.out fun i l => by rw [h.ends i (by omega), h'.ends i (by omega)]
end
end MoulinMajority.Counted.Programs
