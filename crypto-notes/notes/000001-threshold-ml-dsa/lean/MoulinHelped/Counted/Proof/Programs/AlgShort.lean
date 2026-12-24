import MoulinHelped.Counted.Proof.Programs.AlgTwin
open Common Cost Moulin MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {α β γ : Type} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s D N : ℕ}

class Into (E : Library) (v : Val) (e : α) (r : _root_.Cost.Rep α) (c : outParam Code) (n : outParam ℕ) : Prop where out : Ev E v e r c n
instance {e : α} {r r' : _root_.Cost.Rep α} [h : Ev E v e r' c n] [p : _root_.Cost.Sub r' r] : Into E v e r c n := ⟨h.into'⟩
theorem ev_into {e : α} {r : _root_.Cost.Rep α} [h : Into E v e r c n] : Ev E v e r c n := h.out

def short (n : ℕ) : _root_.Cost.Rep Vals := fun v w => fits (2 ^ 30) (table twin) v w ∧ ∀ i, n ≤ i → v i = 0
abbrev longer : ℕ := 3 * 2 ^ 21
class Short (r : _root_.Cost.Rep Vals) (n : outParam ℕ) : Prop where out : ∀ x w, r x w → short n x w
instance : Short (short n) n := ⟨fun _ _ => id⟩
instance : Short vals long := ⟨fun _ _ => id⟩
theorem short.le {x : Vals} (h : short a x w) (e : a ≤ b) : short b x w := ⟨h.1, fun i l => h.2 i (e.trans l)⟩
theorem short_canon {x : Vals} (hN : n ≤ longer) (h0 : ∀ i, n ≤ i → x i = 0) : short n x (canon n x) :=
  ⟨⟨fun i => by
    show twin _ ((laid n _).get (num i).path); rw [get_laid]; split_ifs with l
    exacts [twin_code _, h0 i (not_lt.1 l) ▸ Blank.out],
    (size_laid' (N := longer) (k := 24) (s := 70) (by decide +kernel) hN fun _ _ => size_twin _).trans (by decide)⟩, h0⟩
theorem exact_vals {x : Vals} (h : exact x w) : vals x w := h.1 ▸ short_canon (by decide) h.2
instance : Narrow' exact (2 ^ 30) := ⟨fun _ _ h => (exact_vals h).1.2⟩
instance : Narrow' vals (2 ^ 30) := ⟨fun _ _ h => h.1.2⟩
instance (priority := 450) [e : Le a b] : _root_.Cost.Sub (short a) (short b) := ⟨fun _ _ h => h.le e.out⟩
instance [e : Le a long] : _root_.Cost.Sub (short a) vals := ⟨fun _ _ h => h.le e.out⟩
instance [e : Le long b] : _root_.Cost.Sub vals (short b) := ⟨fun _ _ h => short.le h e.out⟩
instance : _root_.Cost.Sub (short a) (table twin) := ⟨fun _ _ h => h.1.1⟩
instance : _root_.Cost.Sub vals (table twin) := ⟨fun _ _ h => h.1.1⟩
instance : Join (short a) (short b) (short (max a b)) :=
  ⟨fun _ _ h => h.le (le_max_left ..), fun _ _ h => h.le (le_max_right ..)⟩
instance [e : Le b long] : Join vals (short b) vals := ⟨fun _ _ => id, fun _ _ h => h.le e.out⟩
instance [e : Le b long] : Join (short b) vals vals := ⟨fun _ _ h => h.le e.out, fun _ _ => id⟩
instance : Blank (short n) 0 := ⟨Blank.out, fun _ _ => rfl⟩
instance (priority := 900) : Blank vals 0 := ⟨Blank.out, fun _ _ => rfl⟩
instance : Ev E v (0 : Vals) (short 0) (.num 0) 1 := Ev.blank
section
variable {x y : Vals} {r r' : _root_.Cost.Rep Vals}
instance (priority := 395) [h : Ev E v x (short n) c m] : Ev E v x (table twin) c m := h.as fun _ g => g.1.1
instance (priority := 392) [h : Var v x vals c m] : Ev E v x (table twin) c m := (h.out E).as fun _ g => g.1.1
instance (priority := 390) [h : Ev E v x vals c m] : Ev E v x (table twin) c m := h.as fun _ g => g.1.1
instance (priority := 396) [h : Ev E v x (short n) c m] [e : Le n long] : Ev E v x vals c m := h.as fun _ g => g.le e.out
theorem _root_.Cost.Ev.ends (h : Ev E v x r c m) [s : Short r a] (i : ℕ) (e : a ≤ i) : x i = 0 :=
  let ⟨_, _, _, u, _⟩ := h.out; (s.out _ _ u).2 i e

theorem ev_canon (hn : Ev E v n (upto N) d j) (hN : N ≤ longer)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (x i.a) twin c m) :
    Ev E v x (fun x t => t = canon n x) (fill d (.comp (.pair .fst .snd) c)) (N * (m + 128) + j + 10) :=
  ((ev_fill hn fun i l => (h i l).encoded).as fun _ ⟨_, e, u⟩ => e.trans (laid_congr fun i l => (u i l).1)).le (by
    have : N.size ≤ 23 := Nat.size_le.2 (hN.trans_lt (by decide))
    have := Nat.mul_le_mul_left N (show m + 3 + 1 + 4 * N.size + 28 ≤ m + 128 by omega)
    omega)
theorem ev_short (hn : Ev E v n (upto N) d j) (hN : N ≤ longer)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (x i.a) twin c m) (h0 : ∀ i, n ≤ i → x i = 0) :
    Ev E v x (short N) (fill d (.comp (.pair .fst .snd) c)) (N * (m + 128) + j + 10) :=
  (ev_canon hn hN h).as fun _ e => e ▸ (short_canon (hn.most.trans hN) h0).le hn.most
theorem ev_vals (hn : Ev E v n (upto N) d j) (hN : N ≤ long)
    (h : ∀ i : Held (upto N), i.a < n → Ev E (pair v i.w) (x i.a) twin c m) (h0 : ∀ i, n ≤ i → x i = 0) :
    Ev E v x vals (fill d (.comp (.pair .fst .snd) c)) (N * (m + 128) + j + 10) :=
  (ev_short hn (hN.trans (by decide)) h h0).as fun _ u => u.le hN
theorem ev_upto (hN : N ≤ longer) : Ev E v N (upto N) (.num N) 24 :=
  ⟨_, _, rfl, ⟨rfl, le_rfl⟩, Nat.succ_le_succ (Nat.size_le.2 (hN.trans_lt (by decide)))⟩
abbrev Index := Held (upto longer)
def _root_.Cost.Held.place (i : Held (upto N)) (hN : N ≤ longer) : Index := ⟨i.a, i.w, i.ok.1, i.ok.2.trans hN⟩
abbrev pass (N : ℕ) (g c : Code) : Code := .comp (fill (.num N) (.comp (.pair .fst .snd) g)) c
theorem ev_pass {f : α → Vals} {ρ : _root_.Cost.Rep α} {z : α} (H : ∀ (z : Held ρ) (i : Index), Ev E (pair z.w i.w) (f z.a i.a) twin g k)
    (h : Ev E v z ρ c m) (hN : N ≤ longer) (h0 : ∀ i, N ≤ i → f z i = 0) :
    Ev E v (f z) (short N) (pass N g c) (m + (N * (k + 128) + 34) + 1) :=
  h.comp fun u p => ev_short (ev_upto hN) hN (fun i _ => H ⟨z, u, p⟩ (i.place hN)) h0
theorem read_cell (z : Held (table twin : _root_.Cost.Rep Vals)) (i : Index) : Ev E (pair z.w i.w) (z.a i.a) twin (.op .get) 48 :=
  ⟨_, _, rfl, i.ok.1 ▸ z.ok i.a, Nat.mul_le_mul_left 2 ((upto_sized i.ok).2.trans (show wd longer ≤ 24 by decide +kernel))⟩
theorem long_le : long ≤ longer := by decide
theorem ev_exact (hN : N ≤ longer) (z : Held (short N)) : Ev E z.w z.a (fun x t => t = canon N x)
    (fill (.num N) (.comp (.pair .fst .snd) (.op .get))) (N * (48 + 128) + 24 + 10) :=
  ev_canon (ev_upto hN) hN fun i _ => read_cell ⟨z.a, z.w, z.ok.1.1⟩ (i.place hN)
theorem exact_made : Made 200 fun g => ∀ E (z : Held vals), Ev E z.w z.a exact g (2 ^ 30) :=
  ⟨fill (.num long) (.comp (.pair .fst .snd) (.op .get)), fun _ z => (ev_exact long_le ⟨z.a, z.w, z.ok⟩).mono
    (fun _ e => And.intro e z.ok.2) (by norm_num), by decide +kernel⟩
theorem _root_.Cost.Ev.exact (h : Ev E v x r c m) [_root_.Cost.Sub r vals] : Ev E v x exact (.comp exact_made.code c) (m + 2 ^ 30 + 1) :=
  call1 (f := id) (exact_made.spec E) h
theorem exact_inj {u : Val} (h : exact x u) (h' : exact y w) : u = w ↔ x = y :=
  ⟨fun e => funext fun i => (lt_or_ge i long).elim (canon_inj.1 (h.1.symm.trans (e.trans h'.1)) i) fun l => by rw [h.2 i l, h'.2 i l],
    fun e => by rw [h.1, h'.1, e]⟩

instance {i : ℕ} {t} [h : Ev E v (x i + y i) t c m] : Ev E v ((x + y) i) t c m := h
instance {i : ℕ} {t} [h : Ev E v (x i - y i) t c m] : Ev E v ((x - y) i) t c m := h
instance {i : ℕ} {t} [h : Ev E v (-x i) t c m] : Ev E v ((-x) i) t c m := h
instance {i : ℕ} {t} {z : Twin} [h : Ev E v (z * x i) t c m] : Ev E v ((z • x) i) t c m := h
instance {i : ℕ} : Ev E v ((0 : Vals) i) twin (.num 0) 1 := Ev.blank (x := (0 : Twin))
instance {i : ℕ} {t} {f : ℕ → Fq} [h : Ev E v ((0 : Fp), f i) t c m] : Ev E v (ofQ f i) t c m := h
instance {i : ℕ} {t} {f : ℕ → Fp} [h : Ev E v (f i) t c m] : Ev E v (ofP f i).1 t c m := h
instance {i : ℕ} {t} {f : ℕ → Fq} [h : Ev E v (f i) t c m] : Ev E v (ofQ f i).2 t c m := h
instance {i : ℕ} {t} {p : ℕ × ℕ} [h : Ev E v ((x (p.1 + i)).1, (x (p.2 + i)).2) t c m] : Ev E v (skip p x i) t c m := h
instance {i : ℕ} {t} {p : ℕ × ℕ} [h : Ev E v (x (p.1 + i)).1 t c m] : Ev E v (skip p x i).1 t c m := h
instance {i : ℕ} {t} {p : ℕ × ℕ} [h : Ev E v (x (p.2 + i)).2 t c m] : Ev E v (skip p x i).2 t c m := h
instance {i : ℕ} {t} {p : ℕ × ℕ} [h : Ev E v (if i < p.1 then (x i).1 else (y (i - p.1)).1,
    if i < p.2 then (x i).2 else (y (i - p.2)).2) t c m] : Ev E v (cat p x y i) t c m := h
instance {i : ℕ} {t} {p : ℕ × ℕ} [h : Ev E v (if i < p.1 then (x i).1 else (y (i - p.1)).1) t c m] : Ev E v (cat p x y i).1 t c m := h
instance {i : ℕ} {t} {p : ℕ × ℕ} [h : Ev E v (if i < p.2 then (x i).2 else (y (i - p.2)).2) t c m] : Ev E v (cat p x y i).2 t c m := h
end
end MoulinHelped.Counted.Programs
