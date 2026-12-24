import MoulinHelped.Counted.Proof.Programs.ByteRep
import MoulinHelped.Counted.Proof.Programs.LateField
open Common Cost Shared.Gauss Moulin MoulinMajority MoulinHelped.MacField
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Late
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c : Code} {m : ℕ}

theorem byTry_far {V : Type} [Zero V] {l : List ℕ} {n k : ℕ} {x : ℕ → ℕ → V} (h : l.length ≤ 32) (e : n ≤ 1536) (u : long ≤ k)
    (z : n = 0 → ∀ τ, x τ k = 0) : byAttempt l n x k = 0 := by
  unfold byAttempt
  rcases Nat.eq_zero_or_pos n with rfl | p
  · cases l[k / 0]?; exacts [rfl, by simpa using z rfl _]
  · rw [List.getElem?_eq_none ((Nat.le_div_iff_mul_le p).2 ((Nat.mul_le_mul h e).trans (le_trans (by decide) u)))]; rfl
def owedThird (n : ℕ) (l : List ℕ) (p : Vals) : Vals := fun k => (0, byAttempt l 8 (fun τ g => (p ((8 + 8 * n) * τ + g)).2) k)
def owedFourth (n : ℕ) (l : List ℕ) (s : ℕ → Vals) (p : Vals) : Vals :=
  fun k => (byAttempt l 4 (fun τ g => (s τ g).1) k, byAttempt l (8 * n) (fun τ g => (p ((8 + 8 * n) * τ + (8 + g))).2) k)
def owedFifth (n : ℕ) (l : List ℕ) (p : Vals) : Vals :=
  fun k => (byAttempt l 1280 (fun τ g => (p (512 + 2788 * τ + (1508 + g))).1) k, byAttempt l 0 (fun τ g => (p ((8 + 8 * n) * τ + g)).2) k)
def unpicked (y : Bytes) (i : ℕ) : Chal := fun e => ((y.getD (256 * i + e) 0).val + 1) % 3 - 1
def owedGaps (r : Row) (y : Bytes) (l : List ℕ) (gv : ℕ → Option Fp) (p : Vals) (τ : ℕ) : Vals := let x := unpicked y (l.idxOf τ)
  MacField.narrow (gapAt r (nth fun j => (x j : Fp)) (nth fun j => (Shared.Gauss.times x (conj x) j : Fp)) ((gv τ).getD 0) τ p (MacField.wide 0).1, 0)
theorem byTry_zero {V : Type} [Zero V] (l : List ℕ) (n k : ℕ) : byAttempt l n (fun _ _ => (0 : V)) k = 0 := by unfold byAttempt; cases l[k / n]? <;> rfl
theorem narrow_snd (s : K) (g : ℕ) : (MacField.narrow (s, 0) g).2 = 0 := by simp [MacField.narrow, nth]
def among (p : ℕ → Prop) : List ℕ := (List.range 32).filter fun τ => decide (p τ)
theorem owes_gv (l : Link G) (x) : l.owes (.testValue x) = owedThird #l.task.signers (among (x · ≠ none)) l.owed := by
  funext k; simp only [Link.owes, owedThird, ofQ, depositOf, skip, byTry_zero, Pi.single_eq_same, among]
theorem owes_acc (l : Link G) (x) : l.owes (.accept x) = owedFourth #l.task.signers (among (x · ≠ none))
    (owedGaps l.task.row l.picks (among (x · ≠ none)) x l.owed) l.owed := by
  funext k
  simp only [Link.owes, owedFourth, owedGaps, gateGap_eq, ofQ, depositOf, skip, Pi.single_eq_same, Pi.add_apply, Prod.fst_add, Prod.snd_add, add_zero,
    narrow_snd, zero_add, Pi.single_eq_of_ne (show Output.macKeys ≠ .part from nofun), among]
  rfl
theorem owes_shut (l : Link G) (x) : l.owes (.release x) = owedFifth #l.task.signers (among (x · ≠ none)) l.owed := by
  funext k; simp only [Link.owes, owedFifth, depositOf, skip, Pi.single_eq_same, zero_add, among]
theorem owedThird_made : Made (2 ^ 11) fun c => ∀ E (n : ℕ) (l : List ℕ) (p : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both tried (_root_.Cost.both vals any)) (n, l, p, ()) w → Ev E w (owedThird n l p) vals c (2 ^ 21) := by
  apply Exists.intro
  refine ⟨fun E n l p w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · unfold owedThird byAttempt
      exact ev_valsTo 256 (fun _ => ev_cell) fun j e => by
        rw [List.getElem?_eq_none (by have := h.2.1.1; dsimp only at this; omega)]; rfl
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem owedFourth_made : Made (2 ^ 12) fun c => ∀ E (n : ℕ) (l : List ℕ) (s : ℕ → Vals) (p : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both tried (_root_.Cost.both (lower 32 cellsT) (_root_.Cost.both vals any))) (n, l, s, p, ()) w → Ev E w (owedFourth n l s p) vals c (2 ^ 35) := by
  apply Exists.intro
  refine ⟨fun E n l s p w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; dsimp only at h0 h1 h2 h3
    apply Ev.le
    · have z (j) (e : long ≤ j) : owedFourth n l s p j = 0 := by
        unfold owedFourth
        rw [byTry_far h.2.1.1 (by decide) e (fun u => by cases u), byTry_far h.2.1.1 (by have : n ≤ 128 := h.1.2; omega) e fun _ τ => by
          rw [show p _ = 0 from h.2.2.2.1.2 _ (by omega)]; rfl]; rfl
      exact ev_valsTo long (fun _ => by unfold owedFourth byAttempt; exact ev_cell) z
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem owedFifth_made : Made (2 ^ 12) fun c => ∀ E (n : ℕ) (l : List ℕ) (p : Vals) w,
    _root_.Cost.both (upto 128) (_root_.Cost.both tried (_root_.Cost.both vals any)) (n, l, p, ()) w → Ev E w (owedFifth n l p) vals c (2 ^ 35) := by
  apply Exists.intro
  refine ⟨fun E n l p w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; dsimp only at h0 h1 h2
    apply Ev.le
    · have z (j) (e : long ≤ j) : owedFifth n l p j = 0 := by
        unfold owedFifth
        rw [byTry_far h.2.1.1 (by decide) e (fun u => by cases u), byTry_far h.2.1.1 (by decide) e fun _ τ => by
          rw [show p _ = 0 from h.2.2.1.2 _ (by omega)]; rfl]; rfl
      exact ev_valsTo long (fun _ => by unfold owedFifth byAttempt; exact ev_cell) z
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem unpicked_made : Made (2 ^ 10) fun c => ∀ E (y : Bytes) (i : ℕ) w,
    _root_.Cost.both (sized (2 ^ 16 + 2)) (_root_.Cost.both (sized 8) any) (y, i, ()) w → Ev E w (unpicked y i) (table (sized 5)) c (2 ^ 27) := by
  apply Exists.intro
  refine ⟨fun E y i w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; dsimp only at h0 h1
    apply Ev.le
    · unfold unpicked
      exact (Tab.out : Ev E w _ (table (sized _)) _ _).as fun _ q e => ⟨(q e).1, (q e).1 ▸ by
        have : (((y.getD (256 * i + e) 0).val : ℤ) + 1) % 3 - 1 ∈ ({-1, 0, 1} : Finset ℤ) := by simp only [mem_insert, mem_singleton]; omega
        simp only [mem_insert, mem_singleton] at this
        beta_reduce
        rcases this with e | e | e <;> rw [e] <;> decide⟩
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem owedGaps_made : Made (2 ^ 16) fun c => ∀ E (r : Row) (y : Bytes) (l : List ℕ) (gv : ℕ → Option Fp) (p : Vals) w,
    _root_.Cost.both row (_root_.Cost.both (sized (2 ^ 16 + 2)) (_root_.Cost.both tried (_root_.Cost.both (table (maybe fp)) (_root_.Cost.both vals any)))) (r, y, l, gv, p, ()) w →
    Ev E w (owedGaps r y l gv p) (lower 32 cellsT) c (2 ^ 36 + 2 ^ 35) := by
  apply Exists.intro
  refine ⟨fun E r y l gv p w h => ?_, ?_⟩
  · have h0 := var 0 h.1; have h1 := var 1 h.2.1; have h2 := var 2 h.2.2.1; have h3 := var 3 h.2.2.2.1; have h4 := var 4 h.2.2.2.2.1; dsimp only at h0 h1 h2 h3 h4
    apply Ev.le
    · apply ev_low32; intro j
      unfold owedGaps; dsimp only
      apply Ev.keep (calls (unpicked_made.spec E y (l.idxOf j.a))); intro u q
      generalize unpicked y (l.idxOf j.a) = x at q
      have : Has _ x u := ⟨q⟩
      apply evHave (calls (square_made.spec E x)); intro _
      apply evHave (calls (lifted_made.spec E x)); intro _
      apply evHave (calls (lifted_made.spec E (Shared.Gauss.times x (conj x)))); intro _
      apply evHave (calls (gapAt_made.spec E r (nth fun j => (x j : Fp)) (nth fun j => (Shared.Gauss.times x (conj x) j : Fp)) ((gv j.a).getD 0) j.a p
        (MacField.wide 0).1)); intro _
      exact ev_into
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
theorem ev_among {p : ℕ → Prop} {d : DecidablePred p} (h : Ev E v ((List.range 32).filter fun τ => @decide (p τ) (d τ)) (many (upto 32) 32) c m) :
    Ev E v (among p) tried c m := h.as fun _ q => by
  rw [show among p = (List.range 32).filter fun τ => @decide (p τ) (d τ) from List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl]
  exact (many_imp q fun τ m _ g => ⟨g.1, Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_mem_filter m))⟩).le q.1
theorem among_made : Made (2 ^ 10) fun c => ∀ E (α : Type) (r : _root_.Cost.Rep α) (x : ℕ → Option α) w, table (maybe r) x w →
    Ev E w (among (x · ≠ none)) tried c (2 ^ 14) := by
  apply Exists.intro
  refine ⟨fun E α r x w h => ?_, ?_⟩
  · have : Has _ x w := ⟨h⟩
    apply Ev.le
    · exact ev_among (p := fun τ => ¬ x τ = none) (d := fun _ => inferInstance) inferInstance
    · decide +kernel
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Counted.Programs.Late
