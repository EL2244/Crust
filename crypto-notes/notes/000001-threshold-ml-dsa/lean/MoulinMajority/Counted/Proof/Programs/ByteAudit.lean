import MoulinMajority.Counted.Proof.Programs.ByteDraw
import MoulinMajority.Proof.ByteAudit
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinMajority.Counted.Programs.Byte
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {β : Type} {E : Library} {v w : Val} {c c' d : Code} {a b j k m m' n s x y N W : ℕ}
attribute [local irreducible] dig blk window bytesAt

theorem log2_eq (x : ℕ) : x.log2 = x.size - 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | h
  · simp
  · have h1 := Nat.size_le.2 (Nat.lt_log2_self (n := x)); have h2 := Nat.lt_size.2 (Nat.log2_self_le h.ne'); omega
instance [h : Ev E v x (sized a) c m] : Ev E v x.size (sized (wd a)) (ap .bits c (.num 0)) (m + 1 + 1 + a + 1) := h.bits
instance {r} [h : Ev E v (x.size - 1) r c m] : Ev E v x.log2 r c m := (log2_eq x).symm ▸ h
theorem ev_first {g : ℕ → Option β} {r : _root_.Cost.Rep β} (hn : Ev E v n (upto N) d j) (h : ∀ i : Held (upto N), Ev E (pair v i.w) (g i.a) (maybe r) c m) :
    Ev E v ((List.range n).filterMap g).head? (maybe r) (upToBy d (.num 0) (onSome .snd (.comp c .fst) (.pair (.num 1) .snd)))
      (N * (m + 2 * N.size + 40) + j + 10) :=
  (ev_loop (f := fun i => ((List.range i).filterMap g).head?) (maybe r) hn (m' := 1) evNone (m := m + 23) fun i l u p =>
    ((Ev.caseOption (fun o => o.or (g i.a)) (ev_snd p) (h i).inRound fun y => evSome y.ok).as fun _ q => by
      rw [List.range_succ, List.filterMap_append, List.head?_append]; cases e : g i.a <;> simpa [e] using q).le (by omega)).le
    (by rw [show m + 23 + 2 * N.size + 17 = m + 2 * N.size + 40 by omega]; omega)
attribute [local irreducible] List.range
def marked (m i x : ℕ) : Option (ℕ × ℕ) := if x < m then some (x, i) else none
@[irreducible] def firstKept (s : Stream) (m start : ℕ) : ℕ × ℕ := (s.kept m start).headD 0
theorem firstKept_eq (s : Stream) (start : ℕ) (h : m ≤ 64) : firstKept s m start =
    (((List.range (2 ^ 22 + 1024)).filterMap fun i => marked m i (wordAt s (m.log2 + 1) 1 start i)).head?).getD (0, 0) := by
  have l : m.log2 < 7 := by rw [log2_eq]; have := Nat.size_le.2 (show m < 2 ^ 7 by omega); omega
  have := kept_eq s (m := m) start (by omega)
  rw [show (m.log2 + 8) / 8 = 1 by omega] at this
  unfold firstKept
  generalize List.range (2 ^ 22 + 1024) = L at this ⊢
  generalize s.kept m start = K at this ⊢
  rw [this, List.headD_eq_head?_getD]; rfl
theorem firstKept_lt (s : Stream) (start : ℕ) (h : m ≤ 64) : (firstKept s m start).2 < 2 ^ 22 + 1024 := by
  rw [firstKept_eq s start h]
  have : ∀ i ∈ List.range (2 ^ 22 + 1024), i < 2 ^ 22 + 1024 := fun _ => List.mem_range.1
  generalize List.range (2 ^ 22 + 1024) = L at this ⊢
  cases e : (L.filterMap fun i => marked m i (wordAt s (m.log2 + 1) 1 start i)).head?
  · decide
  · obtain ⟨i, hi, e'⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? e)
    unfold marked at e'; split_ifs at e'; cases e'; exact this i hi
theorem firstKept_made : Made 400 fun g => ∀ E (z : Held (_root_.Cost.both stream (_root_.Cost.both (upto 64) (upto (2 ^ 28))))),
    Ev E z.w (firstKept z.a.1 z.a.2.1 z.a.2.2) (_root_.Cost.both (sized 9) (sized 24)) g (2 ^ 35) := by
  apply Exists.intro; refine ⟨fun E z => ?_, ?_⟩
  · rw [firstKept_eq _ _ z.ok.2.1.2]
    have hn := ev_words E z.w
    generalize 2 ^ 22 + 1024 = n at hn ⊢
    have A : ∀ i : Held (upto 4195328), Ev E (pair z.w i.w) (wordAt z.a.1 (z.a.2.1.log2 + 1) 1 z.a.2.2 i.a) (sized 9) _ _ := fun i => by
      have : Up E (pair z.w i.w) (z.a.2.1.log2 + 1) 8 _ _ := ⟨Ev.upto inferInstance (by
        have := Nat.size_le.2 (show z.a.2.1 < 2 ^ 7 by have := z.ok.2.1.2; omega); rw [log2_eq]; omega)⟩
      unfold wordAt; infer_instance
    have B : ∀ (i : Held (upto 4195328)) (x : Held (sized 9)), Ev E (pair (pair z.w i.w) x.w) (marked z.a.2.1 i.a x.a)
        (maybe (_root_.Cost.both (sized 9) (upto 4195328))) _ _ := fun i x => by unfold marked; infer_instance
    have K := ev_first (g := fun i => marked z.a.2.1 i (wordAt z.a.1 (z.a.2.1.log2 + 1) 1 z.a.2.2 i)) hn fun i => ev_let (A i) (B i)
    exact (Ev.caseOption (·.getD (0, 0)) K (r' := _root_.Cost.both (sized 9) (sized 24)) (c' := .num 0) (m' := 1) ⟨_, _, rfl, ⟨⟨rfl, by decide⟩, rfl, by decide⟩, le_rfl⟩
      fun y => ev_snd ⟨y.ok.1, sized_le (by decide +kernel) (upto_sized y.ok.2)⟩).le (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev Audit := List ℕ × List ℕ × ℕ
def take (y : Audit) (x : ℕ × ℕ) : Audit := (y.2.1.getD x.1 0 :: y.1, y.2.1.take x.1 ++ y.2.1.drop (x.1 + 1), y.2.2 + x.2 + 1)
def auditStep (s : Stream) (y : Audit) : Audit := take y (firstKept s y.2.1.length y.2.2)
theorem audited_iter (s : Stream) : ∀ (k : ℕ) (y : Audit), ((auditStep s)^[k] y).1.toFinset = y.1.toFinset ∪ (audited s k y.2.1 y.2.2).1 ∧
    ((auditStep s)^[k] y).2.2 = (audited s k y.2.1 y.2.2).2
  | 0, y => ⟨(union_empty _).symm, rfl⟩
  | k + 1, y => by
    have := audited_iter s k (auditStep s y)
    rw [Function.iterate_succ_apply, Byte.audited_succ, this.1, this.2, List.eraseIdx_eq_take_drop_succ, auditStep]
    unfold firstKept
    generalize (s.kept y.2.1.length y.2.2).headD 0 = x
    exact ⟨by ext; simp [take], rfl⟩
theorem audit_small (s : Stream) {l : List ℕ} (h : l.length ≤ 64) : ∀ k, ((auditStep s)^[k] ([], l, 0)).1.length = k ∧
    ((auditStep s)^[k] ([], l, 0)).2.1.length ≤ 64 ∧ ((auditStep s)^[k] ([], l, 0)).2.2 ≤ k * (2 ^ 22 + 1024)
  | 0 => ⟨rfl, h, le_rfl⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := audit_small s h k
    rw [Function.iterate_succ_apply']; generalize (auditStep s)^[k] ([], l, 0) = y at *
    have := firstKept_lt s y.2.2 h2
    simp only [auditStep, take, List.length_cons, List.length_append, List.length_take, List.length_drop]; omega
abbrev audit : _root_.Cost.Rep Audit := _root_.Cost.both (many (upto 64) 32) (_root_.Cost.both (many (upto 64) 64) (upto (2 ^ 28)))
theorem audited_sub (s : Stream) : ∀ (K : ℕ) (l : List ℕ) (start : ℕ), (∀ y ∈ l, y < 64) → (audited s K l start).1 ⊆ range 64
  | 0, _, _, _ => empty_subset _
  | K + 1, l, start, h => by
    rw [Byte.audited_succ]
    generalize (s.kept l.length start).headD 0 = x
    refine insert_subset (mem_range.2 ?_) (audited_sub s K _ _ fun y e => h y ((List.eraseIdx_sublist _ _).subset e))
    rw [List.getD_eq_getElem?_getD]; cases e : l[x.1]?
    exacts [by decide, h _ (List.mem_of_getElem? e)]
theorem audited_made : Made 2000 fun g => ∀ E (s : Stream) (K C : ℕ) u w x, stream s u → upto 32 K w → upto 64 C x →
    Ev E (pair u (pair w x)) (audited s K (List.range C) 0) (_root_.Cost.both picked (upto (2 ^ 28))) g (2 ^ 41) := by
  apply Exists.intro; refine ⟨fun E s K C u w x h h' h'' => ?_, ?_⟩
  · have : Has stream s u := ⟨h⟩; have : Has (upto 32) K w := ⟨h'⟩; have : Has (upto 64) C x := ⟨h''⟩
    have hK : K ≤ 32 := h'.2
    have hC : C ≤ 64 := h''.2
    have small := audit_small s (l := List.range C) (by simp; omega)
    have U : Up E (pair u (pair w x)) C 64 (.comp .snd .snd) 3 := ⟨⟨_, _, rfl, h'', le_rfl⟩⟩
    have R : Ev E (pair u (pair w x)) (List.range C) (many (upto 64) 64) _ _ :=
      (inferInstance : Ev E (pair u (pair w x)) (List.range C) _ _ _).as fun _ p =>
        (many_imp p fun x hx _ q => ⟨q.1, by simp at hx; omega⟩).le (by simp; omega)
    have A : Ev E (pair u (pair w x)) (([], List.range C, 0) : Audit) audit (.pair (.num 0) (.pair _ (.num 0))) _ :=
      (evNil.two (R.two (ev_num 0 1))).as fun _ ⟨_, _, e, p, _, _, e', p', p''⟩ => e ▸ e' ▸ ⟨p, p', p''.1, Nat.zero_le _⟩
    have S : ∀ (i : Held (upto 32)) (y : Held audit), Ev E (pair (pair (pair u (pair w x)) i.w) y.w) (auditStep s y.a)
        (_root_.Cost.both (many (upto _) _) (_root_.Cost.both (many (upto _) _) (sized _))) _ _ := fun i y =>
      have F := (inferInstance : Ev E (pair (pair (pair u (pair w x)) i.w) y.w) (s, y.a.2.1.length, y.a.2.2)
        (_root_.Cost.both stream (_root_.Cost.both (upto 64) (upto (2 ^ 28)))) _ _).once (f := fun z => firstKept z.1 z.2.1 z.2.2) (firstKept_made.spec E)
      ev_let (f := take y.a) F fun z => by
        have := (inferInstance : Up E (pair (pair (pair (pair u (pair w x)) i.w) y.w) z.w) (y.a.2.1.getD z.a.1 0) _ _ _).ev
        unfold take; infer_instance
    have L := ev_loop (f := fun i => (auditStep s)^[i] ([], List.range C, 0)) audit
      (⟨_, _, rfl, h', le_rfl⟩ : Ev E (pair u (pair w x)) K (upto 32) (.comp .fst .snd) 3) A fun i l t p =>
      (S i ⟨_, t, p⟩).as fun _ q => by
        obtain ⟨h1, h2, h3⟩ := small (i.a + 1)
        rw [Function.iterate_succ_apply'] at *
        exact ⟨q.1.le (h1.trans_le (by omega)), q.2.1.le h2, q.2.2.1, by have := Nat.mul_le_mul_right (2 ^ 22 + 1024) (show i.a + 1 ≤ 32 by omega); omega⟩
    have P := L.once (f := fun y => ((List.range 64).filter fun j => decide (j ∈ y.1), y.2.2)) fun y => inferInstance
    refine (P.as fun _ p => ?_).le (by decide +kernel)
    obtain ⟨e1, e2⟩ := audited_iter s K ([], List.range C, 0)
    have sub := audited_sub s K (List.range C) 0 fun y e => (List.mem_range.1 e).trans_le hC
    refine ⟨⟨(code_of_many (many_mono (fun _ _ => upto_sized) p.1 p.1.1)).1.trans (congrArg (code (α := List ℕ)) ?_), sub⟩, e2 ▸ p.2⟩
    refine List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _) (sortedLT_sort _).pairwise fun j => ?_
    simp only [List.toFinset_nil, empty_union] at e1
    rw [mem_sort, List.mem_filter, decide_eq_true_eq, ← List.mem_toFinset (l := (_ : Audit).1), e1]
    exact ⟨fun g => g.2, fun g => ⟨List.mem_range.2 (mem_range.1 (sub g)), g⟩⟩
  · exact Sized.out.trans (by decide +kernel)
end MoulinMajority.Counted.Programs.Byte
