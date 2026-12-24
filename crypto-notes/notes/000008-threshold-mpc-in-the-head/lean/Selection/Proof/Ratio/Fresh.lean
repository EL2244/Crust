import Selection.Proof.Ratio.Sym
import Selection.Proof.Ratio.Mass
/-! A call that clashes with no earlier call holds with probability at least `2⁻ⁿ`. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {O : Sig} {α β : Type}

theorem holds_cons {E : Cipher κ n} {c Q} : E.Holds (c :: Q) ↔ E.enc c.key c.inp = c.out ∧ E.Holds Q :=
  List.forall_mem_cons
theorem holds_append {E : Cipher κ n} {H Q} : E.Holds (H ++ Q) ↔ E.Holds H ∧ E.Holds Q := List.forall_mem_append

theorem clash_iff {c c' : Call κ n} : c.clash c' ↔ c.key = c'.key ∧ (c.inp = c'.inp ∨ c.out = c'.out) := by
  simp [Call.clash]

noncomputable def wt (Q : List (Call κ n)) : Rat := icm fun E => ind (E.Holds Q)

theorem wt_nonneg (Q : List (Call κ n)) : 0 ≤ wt Q := expect_nonneg _ fun _ => ind_nonneg _

theorem wt_swap {Q : List (Call κ n)} {k x y y'} (hy : ∀ e ∈ Q, e.key = k → e.out ≠ y ∧ e.out ≠ y') :
    wt (⟨k, x, y⟩ :: Q) = wt (⟨k, x, y'⟩ :: Q) := by
  let σ (a : BitVec n) := if a = y then y' else if a = y' then y else a
  have hσ : ∀ a, σ (σ a) = a := fun a => by simp only [σ]; grind
  have := icm_relabel k hσ hσ fun F => ind (F k x = y ∧ ∀ e ∈ Q, F e.key e.inp = e.out)
  simp only [wt, Cipher.Holds, List.forall_mem_cons]
  rw [← this]
  congr 1; funext E
  refine ind_congr (and_congr (by simp only [σ]; grind) (forall_congr' fun e => forall_congr' fun he => ?_))
  have := hy e he
  simp only [σ]; grind

theorem lsum_answer (a : BitVec n) (g : BitVec n → Rat) : lsum Enum.elems (fun y => ind (a = y) * g y) = g a := by
  rw [lsum_pick Enum.nodup, ind_true (Enum.complete a), Rat.one_mul]

theorem wt_fresh {c : Call κ n} {Q} (h : ∀ e ∈ Q, ¬c.clash e) : wt Q ≤ 2 ^ n * wt (c :: Q) := by
  have h1 : wt Q = lsum Enum.elems fun y => wt (⟨c.key, c.inp, y⟩ :: Q) := by
    unfold wt icm
    rw [← expect_lsum]; congr 1; funext E
    simp only [holds_cons, ind_and, lsum_answer]
  have h2 (y) : wt (⟨c.key, c.inp, y⟩ :: Q) ≤ wt (c :: Q) := by
    by_cases hy : ∃ e ∈ Q, e.key = c.key ∧ e.out = y
    · obtain ⟨e, he, hk, rfl⟩ := hy
      refine Rat.le_trans (expect_le_on (all_valid κ n) fun E hE => ?_) (wt_nonneg _)
      rw [ind_false]; exact Rat.le_refl
      intro hh
      have ⟨h3, h4⟩ := holds_cons.1 hh
      have h5 := h4 e he
      refine h e he (clash_iff.2 ⟨hk.symm, .inl ?_⟩)
      rw [← (hE c.key c.inp).1, show E.enc c.key c.inp = e.out from h3, ← h5, hk, (hE _ _).1]
    · rw [wt_swap (y' := c.out) fun e he hk =>
        ⟨fun e' => hy ⟨e, he, hk, e'⟩, fun e' => h e he (clash_iff.2 ⟨hk.symm, .inr e'.symm⟩)⟩]
      exact Rat.le_refl
  have := lsum_le_length_mul (l := Enum.elems) fun y _ => h2 y
  rw [h1]
  have hc : ((Enum.elems : List (BitVec n)).length : Rat) = 2 ^ n := by
    have := card_bitVec n; unfold card at this; rw [this]; simp
  rwa [hc] at this

theorem le_of_eq' {a b : Rat} (h : a = b) : a ≤ b := h ▸ Rat.le_refl

theorem pow_add' (a : Rat) (i j : Nat) : a ^ (i + j) = a ^ i * a ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem two_pow_pos (m : Nat) : (0 : Rat) < 2 ^ m := Rat.pow_pos (by decide)

theorem wt_fresh_list {H Q : List (Call κ n)} (h : clashes H Q = false) :
    wt Q ≤ 2 ^ (n * H.length) * wt (H ++ Q) := by
  induction H with
  | nil => simp
  | cons c H ih =>
    simp only [clashes, Bool.or_eq_false_iff, List.any_eq_false] at h
    have h1 := Rat.mul_le_mul_of_nonneg_left (wt_fresh h.1) (Rat.le_of_lt (two_pow_pos (n * H.length)))
    rw [List.length_cons, Nat.mul_succ, pow_add', Rat.mul_assoc]
    exact Rat.le_trans (ih h.2) h1

theorem holds_call {E : Cipher κ n} (hE : E.Valid) (c : CipherQ κ n) (y) :
    E.enc (c.call y).key (c.call y).inp = (c.call y).out ↔ E.answer c = y := by
  cases c with
  | enc => exact Iff.rfl
  | dec k x => exact ⟨fun (h : E.enc k y = x) => h ▸ (hE _ _).1, fun (h : E.dec k x = y) => h ▸ (hE _ _).2⟩

variable (C : CipherIn O κ n)

def entry (q : O.Q) (a : O.R q) : List (Call κ n) := ((C.asks q).map (·.call (C.block q a))).toList

/-- `logged` from a given log. -/
def loggedFrom (p : Prog O α) (log : List (Call κ n)) : Prog O (α × List (Call κ n)) :=
  p.simulate (fun q log => .query q fun a => .pure (a, entry C q a ++ log)) log

theorem logged_eq (p : Prog O α) : C.logged p = loggedFrom C p [] := rfl

theorem fresh_from (H : α → List (Call κ n)) (g : α → Rat) (hg : ∀ a, 0 ≤ g a) (p : Prog O α) (Q : List (Call κ n)) :
    icm (fun E => ind (E.Holds Q) *
      (withFns (C.fns E) (loggedFrom C p Q)).expect fun r => if clashes (H r.1) r.2 then 0 else g r.1) ≤
    icm (fun E => ind (E.Holds Q) *
      (withFns (C.fns E) p).expect fun a => ind (E.Holds (H a)) * (2 ^ (n * (H a).length) * g a)) := by
  induction p generalizing Q with
  | pure a =>
    simp only [loggedFrom, simulate_pure, withFns_pure, expect_pure]
    split
    · refine expect_mono _ fun E => ?_
      rw [Rat.mul_zero]
      exact Rat.mul_nonneg (ind_nonneg _) (Rat.mul_nonneg (ind_nonneg _)
        (Rat.mul_nonneg (Rat.le_of_lt (two_pow_pos _)) (hg a)))
    · rename_i hc
      have := Rat.mul_le_mul_of_nonneg_left (wt_fresh_list (H := H a) (Q := Q) (by simpa using hc)) (hg a)
      simp only [wt, icm, ← expect_mul_left, holds_append, ind_and] at this
      simp only [icm]
      refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans this (le_of_eq' ?_)) <;> congr 1 <;> funext E <;> grind
  | unif m k ih =>
    simp only [loggedFrom, simulate_unif, withFns_unif, expect_unif, ← avg_mul_left, icm, expect_avg_comm]
    exact avg_mono fun i => ih i Q
  | query q k ih =>
    simp only [loggedFrom, simulate_query, query_bind, pure_bind', withFns_query]
    cases hq : C.asks q with
    | none =>
      have e (E) : C.fns E q = C.fns ⟨fun _ x => x, fun _ x => x⟩ q := C.fns_congr _ _ _ (by simp [hq])
      simp only [e, entry, hq]
      exact ih _ Q
    | some c =>
      let a (y : BitVec n) := C.fns ⟨fun _ _ => y, fun _ _ => y⟩ q
      have split (F : O.R q → Cipher κ n → Rat) : icm (fun E => ind (E.Holds Q) * F (C.fns E q) E) =
          lsum Enum.elems fun y => icm fun E => ind (E.Holds (c.call y :: Q)) * F (a y) E := by
        unfold icm
        rw [← expect_lsum]
        refine expect_congr_on (all_valid κ n) fun E hE => ?_
        simp only [holds_cons, holds_call hE, ind_and, Rat.mul_assoc, lsum_answer]
        rw [C.fns_congr E ⟨fun _ _ => E.answer c, fun _ _ => E.answer c⟩ q (by cases c <;> simp [hq, Cipher.answer])]
      rw [split fun x E => (withFns (C.fns E) (simulate _ (k x) (entry C q x ++ Q))).expect _,
        split fun x E => (withFns (C.fns E) (k x)).expect fun a => ind (E.Holds (H a)) * (2 ^ (n * (H a).length) * g a)]
      refine lsum_mono fun y _ => ?_
      have : entry C q (a y) = [c.call y] := by
        simp only [entry, hq, a, C.block_fns _ _ _ hq]; cases c <;> rfl
      rw [this]
      exact ih _ _

theorem freshCalls : FreshCalls := by
  intro O κ n C α p H g hg
  have := fresh_from C H g hg p []
  simp only [show ∀ E : Cipher κ n, ind (E.Holds []) = 1 from fun E => ind_true (by simp [Cipher.Holds]),
    Rat.one_mul] at this
  refine Rat.le_trans this (le_of_eq' ?_)
  congr 1; funext E; congr 1; funext a
  unfold ind; split <;> simp

end Selection.Ratio
