import Cost.Proof.Nilas.Base
/-! # The cells of commitments: the routine that reads them, and writes -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Circuit Shape
variable {Q X : Type} {R : Q → Type} {E : Library} {J : Port Q R} [Data X] {k : ℕ} {f : Dig × ℕ × Seed → Option (Dig × X)} {tbl t₀ : Val}

/-- On (the code of (h, i, op), the table): the digest of the opening, and then the pad of that digest. -/
def cellFresh (dig pad : ℕ) (ask' : Code) : Code :=
  .comp (.pair .snd (.comp ask' (.pair (.num pad) (.pair (.comp .fst (.comp .fst .fst)) (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) .snd)))))
    (.pair .id (.comp ask' (.pair (.num dig) .fst)))
/-- The cell, or 0 if the place is 256 or more. -/
def cellLook : Code := .ite (ap .shr (.comp .fst (.comp .snd .fst)) (.num 8)) (.num 0) (ap .get .snd (.pair (.comp .fst .fst)
  (.pair (ap .low (.comp .fst (.comp .snd .fst)) (.num 8)) (.comp .snd (.comp .snd .fst)))))
/-- On (the code of (h, i, op), the table): the written value, or else two private calls. -/
def cellRead (dig pad : ℕ) (ask' : Code) : Code :=
  .comp (.ite .snd (.comp .snd .snd) (.comp (cellFresh dig pad ask') .fst)) (.pair .id cellLook)
theorem size_cellRead (dig pad : ℕ) (ask' : Code) : (cellRead dig pad ask').size ≤ 2 * ask'.size + dig.size + pad.size + 100 := by
  simp only [cellRead, cellFresh, cellLook, Code.size, show Nat.size 8 = 4 by decide, Nat.size_zero]; omega
theorem run_cellLook (E : Library) (a o t : Val) (i : ℕ) : ∃ j ≤ 4 * (pair a (pair (num i) o)).size + 60,
    run E cellLook (pair (pair a (pair (num i) o)) t) = pure (if i < 2 ^ 8 then t.get (pair a (pair (num i) o)).path else num 0, j) := by
  have s : Nat.size 8 = 4 := by decide
  let get : Code := ap .get .snd (.pair (.comp .fst .fst) (.pair (ap .low (.comp .fst (.comp .snd .fst)) (.num 8)) (.comp .snd (.comp .snd .fst))))
  have e : run E cellLook (pair (pair a (pair (num i) o)) t) = (if num (i / 2 ^ 8) = num 0 then run E get (pair (pair a (pair (num i) o)) t)
      else run E (.num 0) (pair (pair a (pair (num i) o)) t)).bind
      fun y => .ret (y.1, 5 + (Nat.size 8 + 1) + 1 + (i.size + Nat.size 8 + 1) + 1 + y.2 + 1) := rfl
  by_cases l : i < 2 ^ 8
  · rw [if_pos (congrArg num (Nat.div_eq_of_lt l))] at e
    have e' : run E get (pair (pair a (pair (num i) o)) t) = pure (t.get (pair a (pair (num (i % 2 ^ 8)) o)).path,
      1 + (3 + (5 + (Nat.size 8 + 1) + 1 + (i.size + Nat.size 8 + 1) + 1 + 5 + 1) + 1) + 1 + 2 * (pair a (pair (num (i % 2 ^ 8)) o)).size + 1) := rfl
    rw [e', Nat.mod_eq_of_lt l] at e
    refine ⟨_, ?_, by rw [if_pos l]; exact e⟩
    simp only [Val.size, s]; omega
  · rw [if_neg fun u => l ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 (num.inj u))] at e
    refine ⟨_, ?_, by rw [if_neg l]; exact e⟩
    simp only [Val.size, s, Nat.size_zero]; omega
theorem cellLook_ev (E : Library) (hc : cells k f tbl) (y : Dig × ℕ × Seed) :
    Ev E (pair (code y) tbl) (f y) asCode cellLook (4 * (code y).size + 60) := by
  obtain ⟨j, l, e⟩ := run_cellLook E (code y.1) (code y.2.2) tbl y.2.1
  refine ⟨_, j, e, ?_, l⟩
  split_ifs with h
  · exact hc.1 y
  · by_cases u : f y = none
    · rw [u]; rfl
    · exact absurd (hc.2.2 _ u) h
/-- What the routine computes, from the two private functions. -/
def cellProg (f : Dig × ℕ × Seed → Option (Dig × X)) (y : Dig × ℕ × Seed) (p : Prog Q R Dig) (p' : Dig → Prog Q R X) : Prog Q R (Dig × X) :=
  (f y).elim (do let dg ← p; let pd ← p' dg; pure (dg, pd)) pure
theorem cellFresh_ex (y : Dig × ℕ × Seed) (t : Val) {ask' : Code} {dig pad n n' : ℕ} {p : Prog Q R Dig} {p' : Dig → Prog Q R X}
    (h : Ex E 0 J (pair (num dig) (code y)) p asCode ask' n) (h' : ∀ dg, Ex E 0 J (pair (num pad) (code (y.1, y.2.1, dg))) (p' dg) asCode ask' n') :
    Ex E 0 J (pair (code y) t) (do let dg ← p; let pd ← p' dg; pure (dg, pd)) asCode (cellFresh dig pad ask') (n + n' + dig.size + pad.size + 32) := by
  refine ⟨Sim.next (h.after (c' := .pair (.num dig) .fst) (k := dig.size + 1 + 1 + 1) rfl) fun dg w m g hw hm => ?_⟩
  obtain rfl : w = code dg := hw
  have a := (h' dg).after (v := pair (pair (code y) t) (code dg)) (c' := .pair (.num pad) (.pair (.comp .fst (.comp .fst .fst))
    (.pair (.comp .fst (.comp .snd (.comp .fst .fst))) .snd))) (k := pad.size + 1 + (5 + (7 + 1 + 1) + 1) + 1) rfl
  exact a.out.maps _ _ |>.mono (by
    rintro _ _ g' ⟨b, z, ⟨u, u'⟩, rfl, rfl⟩
    exact ⟨congrArg (pair (code dg)) u, by simp only; omega⟩)
theorem cellRead_ex (hc : cells k f tbl) (y : Dig × ℕ × Seed) {ask' : Code} {dig pad n n' : ℕ} {p : Prog Q R Dig} {p' : Dig → Prog Q R X}
    (h : Ex E 0 J (pair (num dig) (code y)) p asCode ask' n) (h' : ∀ dg, Ex E 0 J (pair (num pad) (code (y.1, y.2.1, dg))) (p' dg) asCode ask' n') :
    Ex E 0 J (pair (code y) tbl) (cellProg f y p p') asCode (cellRead dig pad ask') (n + n' + dig.size + pad.size + 4 * (code y).size + 110) := by
  obtain ⟨u, j, e, hu, l⟩ := (cellLook_ev E hc y).out
  obtain rfl : u = code (f y) := hu
  have e' : run E (.pair .id cellLook) (pair (code y) tbl) = pure (pair (pair (code y) tbl) (code (f y)), 1 + j + 1) := by
    rw [run]; change Prog.bind (run _ cellLook _) _ = _; rw [e]; rfl
  unfold cellProg
  cases w : f y with
  | none =>
    rw [w] at e'
    exact (Ex.after (ex_zero (k := 1) rfl ((cellFresh_ex y tbl h h').after (c' := .fst) (k := 1) rfl)) e').mono (fun _ _ => id) (by omega)
  | some x =>
    rw [w] at e'
    exact (Ex.after (ex_pos (w := code (some x)) (k := 1) rfl nofun (Ex.pure (h := (⟨_, _, rfl, rfl, le_rfl⟩ :
      Ev E (pair (pair (code y) tbl) (code (some x))) x asCode (.comp .snd .snd) 3)))) e').mono (fun _ _ => id) (by omega)

/-! ## Writes -/
theorem apart_le : ∀ (w v : Val), apart v w ≤ w.size
  | .num n, v => by simp only [apart, Val.size]; split_ifs <;> omega
  | .pair x y, v => by have := apart_le x v.fst; have := apart_le y v.snd; simp only [apart, Val.size]; split_ifs <;> omega
theorem entries_holds {α : Type} [Data α] {t : Shape} (h : ∀ x : α, t.Holds (code x)) : ∀ (l : List α), (entries l.length t).Holds (code l)
  | [] => rfl
  | x :: l => ⟨h x, entries_holds h l⟩
theorem whole_entries (t : Shape) : ∀ n, (entries n t).whole = n * (t.whole + 2) + 1
  | 0 => by simp [entries, Shape.whole, Shape.reads, Shape.text, Val.size]
  | n + 1 => by have := whole_entries t n; simp only [entries, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd] at *; rw [Nat.succ_mul]; omega
/-- The entries of a pad have at most `k` bits. -/
class Entries (X : Type) [Data X] (k : ℕ) : Prop where
  (holds : ∀ x : X, (entries 1536 (bits k)).Holds (code x)) (size : ∀ x : X, (code x).size ≤ 40000) (wide : k ≤ 23)
theorem bits_holds {n : ℕ} (h : n.size ≤ k) : (bits k).Holds (num n) := by
  cases k with
  | zero => exact congrArg num (Nat.size_eq_zero.1 (Nat.le_zero.1 h))
  | succ k => exact h
instance : Entries (Vec 6 Fq) 23 := ⟨fun x => by
  have := entries_holds (t := bits 23) (fun y : Fq => bits_holds (Nat.size_le.2 ((ZMod.val_lt y).trans (by decide)))) (List.ofFn x)
  rwa [List.length_ofFn] at this, vec_size, le_rfl⟩
theorem entries_pad {b : ℕ} (hb : b ≤ 16) : Entries (Pad b) b := ⟨fun x => by
  have := entries_holds (t := bits b) (fun y : ZMod (2 ^ b) => bits_holds (Nat.size_le.2 (ZMod.val_lt y))) (List.ofFn x)
  rwa [List.length_ofFn] at this, fun x => (pad_size hb x).trans (by decide), by omega⟩
theorem padded_whole (hk : k ≤ 23) : (padded k).whole ≤ 50000 := by
  have a := whole_entries (bits k) 1536
  have b : (bits k).whole ≤ 29 := by
    cases k <;> simp only [bits, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero] <;> omega
  have c : (bits 513).whole = 518 := by decide +kernel
  simp only [padded, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_one] at *
  omega
/-- The table after a write. -/
def wrote (tbl : Val) (y : Dig × ℕ × Seed) (x : Dig × X) : Val := tbl.put (code y).path (code (some x))
theorem cells.blank : cells k (fun _ => (none : Option (Dig × X))) (num 0) :=
  ⟨fun _ => get_zero _, fun _ => by rw [get_zero]; exact Nat.zero_le _, fun _ h => absurd rfl h⟩
theorem cells.put [h : Entries X k] (hc : cells k f tbl) {y : Dig × ℕ × Seed} (hy : y.2.1 < 256) (x : Dig × X) :
    cells k (update f y (some x)) (wrote tbl y x) := by
  refine ⟨fun z => ?_, fun key => ?_, fun z hz => ?_⟩
  · rw [wrote, get_put]
    by_cases e : z = y
    · subst e; rw [if_pos rfl, update_self]
    · rw [if_neg fun u => e (code_inj u), update_of_ne e]; exact hc.1 z
  · rw [wrote, get_put]
    split_ifs
    · exact ⟨rfl, Nat.le_of_succ_le_succ (dig_size x.1), h.holds x.2⟩
    · exact hc.2.1 key
  · by_cases e : z = y
    · exact e ▸ hy
    · exact hc.2.2 z (by rwa [update_of_ne e] at hz)
theorem key_size {y : Dig × ℕ × Seed} (hy : y.2.1 < 256) : (code y).size ≤ 911 := by
  have a := dig_size y.1; have b : (code y.2.2).size ≤ 386 := Small.out y.2.2
  have c : y.2.1.size ≤ 8 := Nat.size_le.2 hy
  change (code y.1).size + (y.2.1.size + 1 + (code y.2.2).size + 1) + 1 ≤ _; omega
/-- Since the table was `t₀`, its copy took in at most `n` bits. -/
abbrev Grew (k : ℕ) (t₀ t : Val) (n : ℕ) : Prop := (Shape.table (num 0) (padded k)).Writes keyBits t₀ t n
theorem Grew.refl (k : ℕ) (t : Val) : Grew k t t 0 := ⟨∅, fun _ _ _ => rfl, by simp [apart_self]⟩
theorem Grew.mono {n n' : ℕ} (h : Grew k t₀ tbl n) (e : n ≤ n') : Grew k t₀ tbl n' := let ⟨K, a, b⟩ := h; ⟨K, a, b.trans e⟩
theorem Grew.put [h : Entries X k] {n : ℕ} (hg : Grew k t₀ tbl n) {y : Dig × ℕ × Seed} (hy : y.2.1 < 256) (x : Dig × X) :
    Grew k t₀ (wrote tbl y x) (n + 100000) := by
  obtain ⟨K, h4, h5⟩ := hg
  refine ⟨insert (code y) K, fun key hk e => ?_, ?_⟩
  · rw [wrote, get_put, if_neg fun u : key = code y => hk (u ▸ Finset.mem_insert_self _ _)]
    exact h4 key (fun u => hk (Finset.mem_insert_of_mem u)) e
  · have s : ∑ k' ∈ insert (code y) K, (2 * k'.size + (padded k).whole) ≤
        2 * (code y).size + (padded k).whole + ∑ k' ∈ K, (2 * k'.size + (padded k).whole) := by
      by_cases e : code y ∈ K
      · rw [Finset.insert_eq_of_mem e]; omega
      · rw [Finset.sum_insert e]
    have a := apart_from (code (some x)) (code y).path t₀ tbl
    have b := apart_le (code (some x)) (t₀.get (code y).path)
    have c : (code (some x)).size ≤ 40600 := by
      have := dig_size x.1; have := h.size x.2
      change (Nat.size 1 + 1) + ((code x.1).size + (code x.2).size + 1) + 1 ≤ _; rw [Nat.size_one]; omega
    have := key_size hy; have := length_path (code y); have := padded_whole h.wide
    unfold wrote; omega
/-- The write, from facts for the table, the point and the value. -/
theorem ev_wrote {v : Val} {y : Dig × ℕ × Seed} {x : Dig × X} {c c' c'' : Code} {m m' m'' : ℕ} (hy : y.2.1 < 256)
    (h : Ev E v () (fun _ w => w = tbl) c m) (h' : Ev E v y asCode c' m') (h'' : Ev E v x asCode c'' m'') :
    Ev E v () (fun _ w => w = wrote tbl y x) (ap .put c (.pair c' (.pair (.num 1) c''))) (m + m' + m'' + 1830) := by
  obtain ⟨_, i, e, rfl, l⟩ := h.out; obtain ⟨_, j, e', rfl, l'⟩ := h'.out; obtain ⟨_, k, e'', rfl, l''⟩ := h''.out
  refine ⟨_, i + (j + (Nat.size 1 + 1 + k + 1) + 1) + 1 + 2 * (code y).size + 1, by simp only [run, e, e', e'']; rfl, rfl, ?_⟩
  have := key_size hy; rw [Nat.size_one]; omega
end Cost.Nilas
