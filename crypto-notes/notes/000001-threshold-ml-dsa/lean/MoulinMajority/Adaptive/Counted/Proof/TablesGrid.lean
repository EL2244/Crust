import MoulinMajority.Adaptive.Counted.Proof.TablesBase
/-! # Columns, streams of a pair and tables of streams -/
open Common Cost Moulin Moulin.Proof
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' : Code} {m m' n : ℕ} {t : Task G} {l : List (Party G)} {T : Table G}

/-- The stream of one use, with no cell past its end. -/
abbrev column : Cost.Rep (Fin (2 ^ 21) → Twin) := fits (2 ^ 29) (table twin)
theorem ev_column {f : Fin (2 ^ 21) → Twin} (h : ∀ i : Held (sized (wd (2 ^ 21)) : Cost.Rep (Fin (2 ^ 21))), Ev E (pair v i.w) (f i.a) twin c m) :
    Ev E v f column (fill (.num (2 ^ 21)) (.comp (.pair .fst .snd) c)) (2 ^ 21 * (m + 120) + 34) :=
  (ev_fin_fits (r := sized 70) (ev_upto (by decide)) fun i => (h i).encoded).mono
    (fun _ u => ⟨fun i => (u.1 i).1 ▸ twin_code _, u.2.trans (by decide)⟩) (by have : Nat.size (2 ^ 21) = 22 := (by decide +kernel); omega)
theorem ev_arc {l : List Use} {f : PairStreams} (h : Ev E v l (many (sized 11) n) c m) (e : n ≤ 38)
    (h' : ∀ u ∈ l, Ev E (pair v (code u)) (f u) column c' m') (e' : ∀ u ∉ l, f u = 0) : Ev E v f arc (cellsCode c c') (m + n * (m' + 67) + 17) :=
  (h.walk (x := ()) (s₀ := fun _ s => s = num 0) (m'' := m' + 38)
    (fun d s => s.size ≤ d.length * (2 ^ 29 + 44) + 1 ∧ ∀ x, if x ∈ d then table twin (f x) (s.get (code x).path) else s.get (code x).path = num 0)
    evEnd (fun _ e => by subst e; exact ⟨by simp [Val.size], fun _ => by simp [get_zero]⟩)
    (fun d y _ e u s ⟨g, b⟩ g' => ((Ev.soFar (e := ()) (s := fun _ t => t = s) rfl).op (k := 22) .put
      ((ev_snd (x := ()) (r := fun _ t => t = u) rfl).two (g ▸ h' y (by simp [e])).atCell) fun s' _ e₁ ⟨u', z, e₂, e₃, p⟩ => by
        obtain rfl : s = s' := e₁.symm; obtain rfl : u = u' := e₃.symm; subst e₂ g
        have := size_put z (code y).path s; have := length_path (code y); have := p.2; have := g'.1
        refine ⟨⟨?_, fun x => ?_⟩, ?_⟩
        · simp only [Op.run, Val.fst, Val.snd, List.length_append, List.length_singleton, Nat.succ_mul]; omega
        · simp only [Op.run, Val.fst, Val.snd, get_put, Inj.out.eq_iff]
          by_cases q : x = y
          · subst q; simpa using p.1
          · simpa [q] using g'.2 x
        · simp only [Op.run, Val.fst]; omega).le (by omega))
    fun s g => ⟨fun x => by
      have := g.2 x
      split_ifs at this with q; exacts [this, by show table twin (f x) _; rw [this, e' x q]; exact Blank.out],
      g.1.trans ((Nat.succ_le_succ (Nat.mul_le_mul_right _ (h.long.trans e))).trans (by norm_num))⟩).le (by
    have : n.size ≤ 6 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left n (show m' + 38 + n.size + 23 ≤ m' + 67 by omega); omega)
/-- The streams between the parties of l. -/
abbrev grid (l : List (Party G)) : Cost.Rep (Table G) := cells l (2 ^ 44) (fits (2 ^ 44) (cells l (2 ^ 35) arc))
theorem ev_grid {ρ : Cost.Rep (Party G)} [Cost.Sub ρ seat] (h : Ev E v l (many ρ n) c m) (e : n ≤ 257)
    (h' : ∀ a b : Held ρ, Ev E (pair (pair v a.w) b.w) (T a.a b.a) arc c' m') :
    Ev E v T (grid l) (cellsCode c (cellsCode (.comp c .fst) c')) (m + 17 + n * (m + 581 + n * (m' + 562))) :=
  (evCells h fun a _ => (evCells h.inRound fun b _ => h' a b).as fun _ u =>
    ⟨u, u.2.2.trans ((Nat.succ_le_succ (Nat.mul_le_mul_right _ (h.long.trans e))).trans (by norm_num))⟩).le (by
    have : n.size ≤ 9 := Nat.size_le.2 (by omega)
    have := Nat.mul_le_mul_left n (show m' + 530 + n.size + 23 ≤ m' + 562 by omega)
    have := Nat.mul_le_mul_left n (show 1 + m + 1 + 1 + n * (m' + 530 + n.size + 23) + 16 + 530 + n.size + 23 ≤ m + 581 + n * (m' + 562) by omega)
    omega)
theorem ev_streams (h : Ev E v (seats t) (many seat n) c m) (e : n ≤ 257)
    (h' : ∀ a b : Held (seatIn t), Ev E (pair (pair v a.w) b.w) (T a.a b.a) arc c' m') :
    Ev E v T (streams t) (cellsCode c (cellsCode (.comp c .fst) c')) (m + 17 + n * (m + 581 + n * (m' + 562))) :=
  (ev_grid (h.among fun _ => id) e h').as fun _ u a p => (u.1 a p).1.1
theorem grid.streams (h : grid l T w) (e : ∀ a b, a ∉ l ∨ b ∉ l → T a b = 0) : streams t T w := fun a _ b _ => by
  by_cases p : a ∈ l
  · exact (h.1 a p).1.table (fun b q => e a b (.inr q) ▸ Blank.out) b
  · rw [h.2.1 a p, get_zero, e a b (.inl p)]; exact Blank.out
end MoulinMajority.Adaptive.Code
