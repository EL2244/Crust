import Rime.Counted.Proof.Library.MathBase
import Rime.Counted.Proof.Library.Tables.Grow
import Rime.Counted.Proof.Plan
open Cost Rime.Counted.Library.Tables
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
open Rime.Counted.Library.Tables.Grow (wrote write run_write get_wrote)
variable {E : Library} {v w t a : Val} {c c' : Code} {b m n n' : ℕ} {x : Caps} {f : Cover} {y : Bytes}

def Typed (x : Caps) (y : Bytes) : Prop := x.C.sort y = .f y
def cover (x : Caps) (m : ℕ) (a : Val) (n : ℕ) : _root_.Cost.Rep Cover := fun f w => table (maybe out256) f w.snd ∧ setAt x n f w.fst ∧
  Since (2 ^ 13) a w.fst ∧ ∃ K : Finset Bytes, (∀ y, Typed x y → f y ≠ none → y ∈ K) ∧ w.fst.fst.nat + m * #K ≤ n
theorem tab_count {κ} (h : Library.Tables.Tab κ b n w) (l : w.fst.nat ≤ n') : Library.Tables.Tab κ b n' w :=
  let ⟨⟨i, _, e⟩, g⟩ := h; ⟨⟨i, by rw [e] at l; exact l, e⟩, g⟩
theorem cover_le (h : cover x m a n f w) (l : n ≤ n') : cover x m a n' f w :=
  let ⟨h1, ⟨h2, h3⟩, h4, K, h5, h6⟩ := h; ⟨h1, ⟨h2.mono le_rfl le_rfl l, h3⟩, h4, K, h5, h6.trans l⟩
theorem cover_zero : cover x m (num 0) 0 (fun _ => none) (num 0) :=
  ⟨fun _ => get_zero _, ⟨Tab.empty rfl rfl, fun y => ⟨fun h => absurd rfl h, by
    simp only [Option.map_none, ite_self, Flags, Val.fst, Val.snd, get_zero]; rfl⟩⟩, .refl _ _, ∅, fun _ _ h => absurd rfl h, by simp [Val.fst, Val.nat]⟩
theorem table_put {o : Option Out} {u : Val} (h : table (maybe out256) f w) (ho : maybe out256 o u) :
    table (maybe out256) (update f y o) (w.put (code y).path u) := fun z => by
  rw [get_put, update_apply]
  by_cases e : z = y
  · rw [if_pos e, if_pos (congrArg code e)]; exact ho
  · rw [if_neg e, if_neg fun e' => e (Inj.out e')]; exact h z
theorem setAt_update {o : Option Out} (h : setAt x n f t) (ht : Library.Tables.Tab (2 ^ 13) 2050 n' w) (hy : o ≠ none → y.length = 832)
    (off : ∀ z, z ≠ y → w.snd.get (code z).path = t.snd.get (code z).path)
    (here : Flags (if x.C.sort y = .f y then o.map B.bytes else none) (w.snd.get (code y).path)) : setAt x n' (update f y o) w :=
  ⟨ht, fun z => by
    by_cases e : z = y
    · subst e; rw [update_self]; exact ⟨hy, here⟩
    · rw [update_of_ne e, off z e]; exact h.2 z⟩
theorem off_wrote {u : Val} (z : Bytes) (e : z ≠ y) : (wrote t (code y) u).snd.get (code z).path = t.snd.get (code z).path := by
  rw [get_wrote, if_neg fun e' => e (Inj.out e')]
theorem count_size (h : cover x m a n f w) (l : n < 2 ^ 300) : w.fst.fst.nat.size ≤ 300 := Nat.size_le.2 (h.2.1.1.count.trans_lt l)

theorem ev_wrote {u : Val} {P : Val → Prop} (H : Ev E v () (fun _ z => z = pair t (pair (code y) u)) c m) (l : t.fst.nat.size ≤ 300)
    (s : (code y).size ≤ 6658) (h : P (wrote t (code y) u)) : Ev E v () (fun _ => P) (.comp write c) (m + 13632 + 1) :=
  H.comp fun _ e => e ▸ ⟨_, _, run_write .., h, by omega⟩
def setCode : Code := .pair (.ite (.comp .snd (.comp .snd .snd)) (.comp write (.pair (.comp .fst .fst) (.pair (.comp .fst .snd)
    (ap .add (ap .shl (.comp .fst (.comp .snd .snd)) (.num 1)) (.num 1))))) (.comp .fst .fst))
  (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .fst (.comp .snd .snd)))))
instance : Sized setCode 90 := ⟨by decide +kernel⟩
theorem size_odd (h : n.size ≤ b) : (2 * n + 1).size ≤ b + 1 := Nat.size_le.2 (by have := Nat.size_le.1 h; rw [pow_succ]; omega)
theorem odd_cell {k u z : Val} (h : u.nat.size ≤ 2049) : Ev E (pair w (pair k (pair u z))) ()
    (fun _ s => s = pair w.fst (pair k (num (2 * u.nat + 1)))) (.pair (.comp .fst .fst) (.pair (.comp .fst .snd)
      (ap .add (ap .shl (.comp .fst (.comp .snd .snd)) (.num 1)) (.num 1)))) 4200 := by
  have : (u.nat * 2 ^ 1).size ≤ 2050 := (Nat.size_le_size (by omega)).trans (size_odd h)
  refine ⟨_, _, rfl, ?_, ?_⟩
  · rw [mul_comm 2]; rfl
  · simp only [Val.fst, Val.snd, Val.nat, Nat.size_one] at *; omega
theorem set_one {o : Out} (l : n < 2 ^ 300) (h : cover x m a n f w) (hy : y.length = 832) :
    Ev E (pair w (pair (code y) (pair (code o) (code (Typed x y))))) (update f y (some o)) (cover x m a (n + 1 + m)) setCode 31200 := by
  have s : (code y).size ≤ 6658 := (sized_pack.2 ⟨rfl, by omega⟩).2
  have so : out256 o (code o) := ⟨rfl, Small.out o⟩
  have s' : (code o).nat.size ≤ 2049 := Nat.le_of_succ_le_succ so.2
  have s3 := size_odd s'
  have cs := count_size h l
  obtain ⟨h1, h2, h3, K, h4, h5⟩ := h
  have H2 : Ev E (pair w (pair (code y) (pair (code o) (code (Typed x y))))) () (fun _ u => table (maybe out256) (update f y (some o)) u)
      (ap .put (.comp .snd .fst) (.pair (.comp .fst .snd) (.pair (.num 1) (.comp .fst (.comp .snd .snd))))) 13340 :=
    ⟨_, _, rfl, table_put h1 (u := pair (num 1) (code o)) ⟨rfl, so⟩, by simp only [Val.fst, Val.snd, Nat.size_one]; omega⟩
  have key (z) (hz : Typed x z) (e : update f y (some o) z ≠ none) : z ∈ insert y K := by
    by_cases e' : z = y
    · exact e' ▸ mem_insert_self ..
    · rw [update_of_ne e'] at e; exact mem_insert_of_mem (h4 z hz e)
  have kc := Nat.mul_le_mul_left m (card_insert_le y K)
  refine (((Ev.branch (p := Typed x y) (t := Typed x y) (rt := sized 2) (e := ()) (m := 5) (m' := 17840) (m'' := 3)
    (r := fun _ u => setAt x (n + 1 + m) (update f y (some o)) u ∧ Since (2 ^ 13) a u ∧ u.fst.nat ≤ w.fst.fst.nat + 1)
    ⟨_, _, rfl, ⟨rfl, Small.out _⟩, le_rfl⟩ (fun _ => test_zero) (fun p => ?_) fun p => ?_).two H2).as ?_).le (by omega)
  · refine Ev.le (ev_wrote (m := 4200) (t := w.fst) (y := y) (u := num (2 * (code o).nat + 1))
      (odd_cell s')
      cs s ⟨setAt_update h2 (tab_count (h2.1.wrote (by omega) (Nat.succ_pos _) s3)
        (by change w.fst.fst.nat + 1 ≤ _; omega)) (fun _ => hy) off_wrote ?_, h3.wrote _ (by omega), le_rfl⟩) (by omega)
    rw [get_wrote, if_pos rfl, if_pos (show x.C.sort y = _ from p)]
    exact congrArg (fun z : Val => num (2 * z.nat + 1)) (show code o = code (B.bytes o) from rfl)
  · refine ⟨_, _, rfl, ⟨setAt_update h2 (h2.1.mono le_rfl le_rfl (by omega)) (fun _ => hy) (fun _ _ => rfl) ?_, h3, Nat.le_succ _⟩, le_rfl⟩
    have := (h2.2 y).2
    rw [if_neg (show ¬ x.C.sort y = _ from p)] at this ⊢; exact this
  · rintro _ ⟨u, u', rfl, ⟨p1, p2, p3⟩, p4⟩
    exact ⟨p4, p1, p2, _, key, by change u.fst.nat + _ ≤ _; rw [Nat.mul_succ] at kc; omega⟩
def clearCode : Code := .pair (.ite (ap .low (ap .get (.comp .snd (.comp .fst .fst)) .snd) (.num 1))
    (.comp write (.pair (.comp .fst .fst) (.pair .snd (.num 2)))) (.comp .fst .fst)) (ap .put (.comp .snd .fst) (.pair .snd (.num 0)))
instance : Sized clearCode 70 := ⟨by decide +kernel⟩
theorem clear_one (l : n < 2 ^ 300) (h : cover x 1 a n f w) (s : (code y).size ≤ 6658) :
    Ev E (pair w (code y)) (update f y none) (cover x 1 a n) clearCode 42400 := by
  have cs := count_size h l
  obtain ⟨h1, h2, h3, K, h4, h5⟩ := h
  obtain ⟨i, e, si⟩ := h2.1.2.2.1 (code y)
  have H2 : Ev E (pair w (code y)) () (fun _ u => table (maybe out256) (update f y none) u)
      (ap .put (.comp .snd .fst) (.pair .snd (.num 0))) 13330 :=
    ⟨_, _, rfl, table_put h1 (u := num 0) rfl, by simp only [Val.fst, Val.snd, Nat.size_zero]; omega⟩
  have key (z) (hz : Typed x z) (e : update f y none z ≠ none) : z ∈ K.erase y := by
    by_cases e' : z = y
    · subst e'; rw [update_self] at e; exact absurd rfl e
    · rw [update_of_ne e'] at e; exact mem_erase.2 ⟨e', h4 z hz e⟩
  have fl := (h2.2 y).2
  refine (((Ev.branch (p := i % 2 = 1) (t := ()) (rt := fun _ u => u = num (i % 2)) (e := ()) (m := 15400) (m' := 13650) (m'' := 3)
    (r := fun _ u => setAt x n (update f y none) u ∧ Since (2 ^ 13) a u ∧ u.fst.nat + #(K.erase y) ≤ n)
    ⟨_, _, rfl, by change num ((w.fst.snd.get (code y).path).nat % 2 ^ 1) = _; rw [e]; rfl, by
      have : (w.fst.snd.get (code y).path).nat.size ≤ 2050 := by rw [e]; exact si
      simp only [Val.fst, Val.snd, Val.nat, Nat.size_one] at *; omega⟩
    (fun _ u => by rw [u, Val.num.injEq]; omega) (fun p => ?_) fun p => ?_).two H2).as ?_).le (by omega)
  · have mem : y ∈ K := by
      rw [e] at fl
      split_ifs at fl with q
      · exact h4 y q fun z => by rw [z] at fl; change i % 2 = 0 at fl; omega
      · change i % 2 = 0 at fl; omega
    have := card_erase_add_one mem
    refine Ev.le (ev_wrote (m := 9) (t := w.fst) (y := y) (u := num 2) ⟨_, _, rfl, rfl, by decide +kernel⟩
      cs s ⟨setAt_update h2 (tab_count (h2.1.wrote (by omega) (Nat.succ_pos 1) (by decide +kernel))
        (by change w.fst.fst.nat + 1 ≤ _; omega)) (fun z => absurd rfl z) off_wrote ?_, h3.wrote _ (by omega),
        by change w.fst.fst.nat + 1 + _ ≤ _; omega⟩) (by omega)
    rw [get_wrote, if_pos rfl, Option.map_none, ite_self]; rfl
  · have := card_erase_le (s := K) (a := y)
    refine ⟨_, _, rfl, ⟨setAt_update h2 h2.1 (fun z => absurd rfl z) (fun _ _ => rfl) ?_, h3, by change w.fst.fst.nat + _ ≤ _; omega⟩, le_rfl⟩
    rw [Option.map_none, ite_self]; change (w.fst.snd.get _).nat % 2 = 0; rw [e]; change i % 2 = 0; omega
  · rintro _ ⟨u, u', rfl, ⟨p1, p2, p3⟩, p4⟩
    exact ⟨p4, p1, p2, _, key, by change u.fst.nat + _ ≤ _; omega⟩

variable {ys : Fin 8 → Bytes} {vs : Fin 8 → Option Out} {keep : Fin 8 → Prop}
theorem put_at (same : ∀ i j, ys i = ys j → vs i = vs j) {j} (h : keep j) : f.put ys vs keep (ys j) = vs j := by
  have e : ∃ i, keep i ∧ ys i = ys j := ⟨j, h, rfl⟩
  rw [Cover.put, dif_pos e]; exact same _ _ e.choose_spec.2
theorem put_off (h : ∀ j, keep j → ys j ≠ y) : f.put ys vs keep y = f y := dif_neg fun ⟨j, p, q⟩ => h j p q
theorem put_step (same : ∀ i j, ys i = ys j → vs i = vs j) (j : Fin 8) : f.put ys vs (fun i => keep i ∧ i.val < j + 1) =
    if keep j then update (f.put ys vs fun i => keep i ∧ i.val < j) (ys j) (vs j) else f.put ys vs fun i => keep i ∧ i.val < j := by
  split_ifs with h
  · funext z
    by_cases e : z = ys j
    · rw [e, update_self, put_at same ⟨h, Nat.lt_succ_self _⟩]
    rw [update_of_ne e]
    by_cases q : ∃ i, (keep i ∧ i.val < j) ∧ ys i = z
    · obtain ⟨i, q, rfl⟩ := q
      exact (put_at same ⟨q.1, by omega⟩).trans (put_at same q).symm
    · rw [put_off fun i p r => q ⟨i, p, r⟩, put_off fun i p r => q ⟨i, ⟨p.1, ?_⟩, r⟩]
      have : i ≠ j := fun u => e (by rw [← r, u])
      have := Fin.val_ne_of_ne this; omega
  · congr 1; funext i
    refine propext ⟨fun p => ⟨p.1, ?_⟩, fun p => ⟨p.1, by omega⟩⟩
    have : i ≠ j := fun u => h (u ▸ p.1)
    have := Fin.val_ne_of_ne this; omega
theorem put_loop (R : ℕ → _root_.Cost.Rep Cover) (same : ∀ i j, ys i = ys j → vs i = vs j) (h : Ev E v f (R 0) c m)
    (step : ∀ (j : Fin 8) g s, R j g s → Ev E (pair (pair v (num j)) s) (if keep j then update g (ys j) (vs j) else g) (R (j + 1)) c' n) :
    Ev E v (f.put ys vs keep) (R 8) (upTo 8 c c') (8 * n + m + 214) :=
  (Ev.upTo (fun i s => R i (f.put ys vs fun j => keep j ∧ j.val < i) s) h
    (fun s p => by rwa [show (f.put ys vs fun j => keep j ∧ j.val < 0) = f from funext fun z => put_off fun _ q => by omega])
    (fun i e s p => (step ⟨i, e⟩ _ s p).as fun u q => by rwa [put_step same ⟨i, e⟩])
    fun s p => by simpa only [Fin.is_lt, and_true] using p).le (by rw [show Nat.size 8 = 4 by decide]; omega)
theorem put_one (j : Fin 8) : f.put ys vs (· = j) = update f (ys j) (vs j) := funext fun z => by
  by_cases e : z = ys j
  · have q : ∃ i, i = j ∧ ys i = z := ⟨j, rfl, e.symm⟩
    rw [Cover.put, dif_pos q, q.choose_spec.1, e, update_self]
  · rw [update_of_ne e, put_off fun i p r => e (by rw [← r, p])]
def among (g : Fin 8 → Fin 2) : Fin 8 := if h : ∃ i, g i = 1 then h.choose else 0
@[irreducible] def chosen (k : Fin (2 ^ 8)) : Fin 8 := among (finFunctionFinEquiv.symm k)
@[irreducible] def alike (ys : Fin 8 → Bytes) (j : Fin 8) : Fin (2 ^ 8) := finFunctionFinEquiv fun i => if ys i = ys j then 1 else 0
theorem choose_congr {α : Type} {p q : α → Prop} (e : p = q) (h : ∃ i, p i) (h' : ∃ i, q i) : h.choose = h'.choose := by subst e; rfl
theorem put_all {os : Fin 8 → Out} : f.put ys (some <| os ·) (fun _ => True) =
    f.put ys (fun j => some (os (chosen (alike ys j)))) fun _ => True := funext fun z => by
  unfold Cover.put
  split_ifs with h
  · have e : (fun i => (if ys i = ys h.choose then 1 else 0 : Fin 2) = 1) = fun i => True ∧ ys i = z := funext fun i => by
      rw [h.choose_spec.2]; simp
    have q : ∃ i, (if ys i = ys h.choose then 1 else 0 : Fin 2) = 1 := by rw [e]; exact h
    have : chosen (alike ys h.choose) = h.choose := by
      rw [chosen, alike, Equiv.symm_apply_apply, among, dif_pos q]; exact choose_congr e q h
    simp only [this]
  · rfl
end Rime.Counted.Lattice
