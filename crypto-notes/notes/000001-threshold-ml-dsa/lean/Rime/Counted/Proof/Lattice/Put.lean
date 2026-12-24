import Rime.Counted.Proof.Lattice.Use
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Lattice
open Classical Finset Function Common Cost.Val
open Rime
open Rime.Core (Cover Write Kept Try Att State)
open Common (Bytes Mat Vec Fq Out Pair Prog P unif call sample each take w1Encode sampleInBall scale)
open Cost.Data (code)
open Rime.Counted.Library.Tables (Tab Since)
open Rime.Counted.Steering (len hashAt light len_sized)
open Rime.Counted.Steering.In (cellsAt)
variable {Q α : Type} {R : Q → Type} {J : Port Q R} {E : Library} {δ : ENNReal} {v w t a : Val} {c c' : Code} {b m m' n B f g : ℕ} {x : Caps}
  {φ : Fees} {s : Cover} {y : Bytes}

instance exBase {r} {J' : Port Bytes fun _ => Out} [h : _root_.Cost.Ex E δ J' v (call y) r c m] : _root_.Cost.Ex E δ J' v (Core.base none y) r c m := h
def readCode : Code := .comp (.ite .snd (.comp .snd .snd) (.comp .ask (.comp .snd .fst))) (.pair .id (ap .get (.comp .snd .fst) .snd))
instance : Sized readCode 20 := ⟨by decide⟩
theorem read_cell (h : table (maybe out256) s t.snd) (hy : (code y).size ≤ B) :
    _root_.Cost.Ex E δ (hashAt B f g) (pair t (code y)) (Core.read none s y) exact readCode (3 * (code y).size + (f + g * (code y).size) + 18) := ⟨by
  have e := h y
  change Sim _ _ _ _ (Prog.bind (Prog.bind (if t.snd.get (code y).path = num 0 then _ else _) _) _)
  unfold Core.read
  cases g : s y with
  | none =>
    rw [g] at e; rw [if_pos (show t.snd.get (code y).path = num 0 from e)]
    exact .ask ⟨rfl, hy⟩ fun r w hr => .ret ⟨hr, by simp only [hashAt, Val.fst, Val.snd]; omega⟩
  | some o =>
    rw [g] at e
    rw [if_neg fun z => by have := e.1; rw [z] at this; cases this]
    exact .ret ⟨e.2.1, by simp only [Val.snd]; omega⟩⟩

variable (x) in
theorem set_made : Made (typedText + 120) fun c => ∀ E φ [Lends E x φ] m a n (z : Cover × Bytes × Out) w, n < 2 ^ 300 →
    both (cover x m a n) (both (len 832) out256) z w → Ev E w (update z.1 z.2.1 (some z.2.2)) (cover x m a (n + 1 + m)) c (typedSteps + 31230) :=
  ⟨_, fun E φ _ m a n z w l h => (((ev_fst h.1).two ((show Ev E w _ _ (.comp .fst .snd) 3 from ⟨_, _, rfl, h.2.1, le_rfl⟩).two
    ((show Ev E w _ _ (.comp .snd .snd) 3 from ⟨_, _, rfl, h.2.2, le_rfl⟩).two
      ((show Ev E w _ _ (.comp .fst .snd) 3 from ⟨_, _, rfl, h.2.1, le_rfl⟩).comp ((typed_use x).spec E φ _))))).comp
      fun _ ⟨_, _, e, p₁, _, _, e', p₂, _, _, e'', p₃, p₄⟩ => by
        subst e e' e''; rw [p₂.1, p₃.1, p₄.1]; exact set_one l p₁ p₂.2).le (by omega), Sized.out.trans (by omega)⟩
theorem chosen_made : Made 1400 fun c => ∀ E w, Ev E w chosen (table (sized 4)) c 24000 := by
  have one (i) : sized 4 (chosen i) (code (chosen i)) := ⟨rfl, Nat.succ_le_succ (Nat.size_le.2 (chosen i).isLt)⟩
  have s : (code chosen).size ≤ 2 ^ 8 * (4 + 1) + 1 := size_list fun i => (one i).2
  have : Sized (quote (code chosen)) (2 ^ 8 * 5 + 1) := ⟨(size_quote _).trans_le s⟩
  apply Exists.intro; refine ⟨fun E w => ?_, ?_⟩
  · have h : Ev E w chosen (listed (sized 4)) (quote (code chosen)) (2 ^ 8 * 5 + 1) := ⟨_, _, run_quote E w _, ⟨_, code_listed _, one⟩, s⟩
    exact (h.load fun z => ev_id z.ok).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem alike_val (ys : Fin 8 → Bytes) (j) : (alike ys j).val = stack 1 fun i => if ys i = ys j then 1 else 0 := by
  rw [alike, finFunctionFinEquiv_apply, stack]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
instance evAlike {ys j} [h : Ev E v (stack 1 fun i : Fin 8 => if ys i = ys j then 1 else 0) (sized b) c m] : Ev E v (alike ys j) (sized b) c m :=
  h.fin (alike_val ys j)
theorem ev_get {β : Type} [Data α] {f : α → β} {z : α} {r : _root_.Cost.Rep β} (h : Ev E v f (table r) c m) (h' : Ev E v z (sized b) c' m') :
    Ev E v (f z) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p z, Nat.mul_le_mul_left 2 p'.2⟩
def firsts (ys : Fin 8 → Bytes) (os : Fin 8 → Out) (T : Fin (2 ^ 8) → Fin 8) : Fin 8 → Out := fun j => os (T (alike ys j))
theorem firsts_made : Made 1700 fun c => ∀ E (z : (Fin 8 → Bytes) × (Fin 8 → Out)) w, both (table (sized 6658)) (table out256) z w →
    Ev E w (firsts z.1 z.2 chosen) (table out256) c 900000 := by
  apply Exists.intro; refine ⟨fun E z w h => ?_, ?_⟩
  · have : Has _ z w := ⟨h⟩
    exact ((chosen_made.spec E w).keep (y := firsts z.1 z.2 chosen) fun u p => have : Has _ chosen u := ⟨p⟩
      evTable (s := fun _ => out256) (h := fun j => ev_get (f := z.2) inferInstance (ev_get (f := chosen) (r := sized 4) Ev.want Ev.wantCode))).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev Puts := Cover × (Fin 8 → Bytes) × (Fin 8 → Out)
abbrev puts (r : _root_.Cost.Rep Cover) : _root_.Cost.Rep Puts := both r (both (table (len 832)) (table out256))
abbrev placed : Code := .pair .snd (.pair (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))
  (ap .get (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)))
variable (x) in
theorem all_made : Made (typedText + 2000) fun c => ∀ E φ [Lends E x φ] a n (z : Puts) w, n + 8 < 2 ^ 300 → puts (cover x 0 a n) z w →
    Ev E w (z.1.put z.2.1 (some <| z.2.2 ·) fun _ => True) (cover x 0 a (n + 8)) c (8 * typedSteps + 1151000) := by
  apply Exists.intro; refine ⟨fun E φ _ a n z w l h => ?_, ?_⟩
  · rw [put_all]
    refine (Ev.comp (e := (z.1, z.2.1, firsts z.2.1 z.2.2 chosen)) (r := puts (cover x 0 a n))
      (((ev_fst h.1).two ((show Ev E w _ _ (.comp .fst .snd) 3 from ⟨_, _, rfl, h.2.1, le_rfl⟩).two
        ((ev_snd' (r := both (table (sized 6658)) (table out256)) ⟨fun i => len_sized (h.2.1 i), h.2.2⟩).comp (firsts_made.spec E z.2)))).as
        fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => e ▸ e' ▸ ⟨p, p', p''⟩) fun u p =>
      put_loop (n := typedSteps + 31290) (c' := .comp (set_made x).code placed) (fun i => cover x 0 a (n + i)) (fun i j e => by simp only [alike, e]) (ev_fst p.1) fun j s t q => ?_).le (by omega)
    rw [if_pos trivial]
    have : j.val.size ≤ 3 := Nat.size_le.2 j.isLt
    refine (Ev.comp (c := placed) (m := 59) (e := (s, z.2.1 j, firsts z.2.1 z.2.2 chosen j)) ⟨_, _, rfl, ⟨q, p.2.1 j, p.2.2 j⟩, ?_⟩
      fun u => (set_made x).spec E φ 0 a (n + j) _ u (by omega)).le (by omega)
    simp only [Val.fst, Val.snd, Val.size]; omega
  · exact Sized.out.trans (by simp only [show Nat.size 8 = 4 by decide, Nat.size_zero, Nat.size_one]; omega)
def Off (J : Option (Fin 8)) (j : Fin 8) : Prop := J ≠ some j
theorem clear_made : Made 200 fun c => ∀ E x a n (z : Cover × (Fin 8 → Bytes) × Option (Fin 8)) w, n < 2 ^ 300 →
    both (cover x 1 a n) (both (table (len 832)) (sized 8)) z w → Ev E w (z.1.put z.2.1 (fun _ => none) (Off z.2.2)) (cover x 1 a n) c 340000 := by
  refine ⟨upTo 8 .fst (.ite (ap .eq (.comp .snd (.comp .snd (.comp .fst .fst))) (.pair (.num 1) (.comp .snd .fst))) .snd
    (.comp clearCode (.pair .snd (ap .get (.comp .fst (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))))),
    fun E x a n z w l h => ?_, Sized.out.trans (by decide +kernel)⟩
  refine (put_loop (n := 42470) (fun _ => cover x 1 a n) (fun _ _ _ => rfl) (ev_fst h.1) fun j s t q => ?_).le (by omega)
  have : j.val.size ≤ 3 := Nat.size_le.2 j.isLt
  have l' := h.2.2.2
  refine (Ev.branch (p := z.2.2 = some j) (t := z.2.2 = some j) (rt := sized 2) (m := 36) (m' := 1) (m'' := 42430)
    ⟨_, _, rfl, ⟨?_, ?_⟩, ?_⟩ (fun _ => test_zero) (fun p => ?_) fun p => ?_).le (by omega)
  · change num (if w.snd.snd = code (some j) then 1 else 0) = _
    rw [h.2.2.1]
    exact congrArg num (@if_ctx_congr _ _ _ (propDecidable _) (propDecidable _) _ _ _ _ Inj.out.eq_iff (fun _ => rfl) fun _ => rfl)
  · change (num (if w.snd.snd = code (some j) then 1 else 0)).size ≤ 2; split_ifs <;> decide
  · simp only [Val.fst, Val.snd, Val.size, Nat.size_one] at *; omega
  · rw [if_neg fun e => e p]; exact ev_snd q
  · rw [if_pos (show Off z.2.2 j from p)]
    refine (Ev.comp (m := 29) (e := ()) (r := fun _ u => u = pair t (code (z.2.1 j))) ⟨_, _, rfl, congrArg _ (h.2.1 j).1, ?_⟩
      fun _ e => e ▸ clear_one l q ((h.2.1 j).1 ▸ (len_sized (h.2.1 j)).2)).le (by omega)
    simp only [Val.fst, Val.snd, Val.size]; omega
end Rime.Counted.Lattice
