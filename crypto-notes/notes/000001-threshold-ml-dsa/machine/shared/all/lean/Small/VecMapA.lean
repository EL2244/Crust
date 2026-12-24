import Small.VecEdge
import Small.VecExpr
import Small.LowM
/-! A loop with one store: the run of the program. -/
namespace Small.Vec
open Threshold Threshold.Processor
open Lang Ir
variable {O : Oracle} {dur : Nat → Bool} {ρ : Places} {a i k : Nat} {ix e : Expr}

theorem store_add {m : Array Nat} {a v n k : Nat} : store m a v (n + k) = store (store m a v n) (a + n) (v / 2 ^ (8 * n)) k := by
  induction n generalizing m a v with
  | zero => simp [store]
  | succ n ih =>
    rw [Nat.add_right_comm, store, store, ih, Nat.div_div_eq_div_mul, show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, Nat.add_assoc, Nat.add_comm 1]
theorem store_mod {m : Array Nat} {a v n : Nat} : store m a (v % 2 ^ (8 * n)) n = store m a v n := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [store, store, show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ih]
theorem store_lane {m : Array Nat} {a v l : Nat} {w : W} :
    store m a v (nb w * (l + 1)) = store (store m a v (nb w * l)) (a + nb w * l) (lane w.bits l v) (nb w) := by
  rw [Nat.mul_succ, store_add, lane, bits_nb, store_mod, Nat.mul_assoc]

theorem offsetOf_vars {i : Option Nat} (h : offsetOf i ix = some k) {s s' : Lang.St} (hv : s'.vars = s.vars) : ix.eval s' = ix.eval s := by
  unfold offsetOf at h
  split at h
  all_goals first | cases h | simp only [Expr.eval, Lang.St.var, hv]
theorem eval_agree {s s' : Lang.St} (hv : s'.vars = s.vars) (ho : ∀ b, b ≠ a → s'.arr b = s.arr b) (hs : (s'.arr a).size = (s.arr a).size)
    (hk : rd (s'.arr a) (s.var i + k) = rd (s.arr a) (s.var i + k)) (e : Expr) : onlyAt a i k e = true → e.eval s' = e.eval s := by
  induction e with
  | lit => intro _; rfl
  | var y => intro _; simp only [Expr.eval, Lang.St.var, hv]
  | get b ix _ =>
    intro h
    simp only [onlyAt] at h
    split at h <;> try cases h
    rename_i k' hk'
    obtain ⟨y, hy, ev⟩ := offsetOf_eval hk'
    cases hy
    simp only [Expr.eval, offsetOf_vars hk' hv]
    by_cases hb : b = a
    · subst hb
      cases hq : ix.eval s with
      | none => rfl
      | some q =>
        obtain rfl : k' = k := by simpa using h
        simp only [Option.bind_eq_bind, Option.bind_some, hs, ev s q hq, hk]
    · rw [ho b hb]
  | bin op w x y ihx ihy =>
    intro h
    simp only [onlyAt, Bool.and_eq_true] at h
    simp only [Expr.eval, ihx h.1, ihy h.2]
  | fit w e ih => intro h; simp only [Expr.eval, ih h]
  | _ => intro h; cases h

/-- The states between the rounds. -/
theorem iter_put {c : Nat} (n : Nat) : ∀ {j T t r}, Iter (fun j s => Big O dur (.put a ix e) ρ (s.set i j)) n j T c t r →
    ∃ (S : Nat → Lang.St) (val : Nat → Nat) (u : List (List Nat)), S 0 = T ∧ r = some (S n, c) ∧ t = u.map .leak ∧ u.length = n * 3 ∧
      ∀ l < n, ∃ q, ix.eval (ρ.view ((S l).set i (j + l))) = some q ∧ q < (ρ.at a).len ∧ e.eval (ρ.view ((S l).set i (j + l))) = some (val l) ∧
        S (l + 1) = ((S l).set i (j + l)).change (ρ.at a).a (wr · ((ρ.at a).off + q) (val l)) := by
  induction n with
  | zero => rintro j T _ _ ⟨rfl, rfl⟩; exact ⟨fun _ => T, fun _ => 0, [], rfl, rfl, rfl, rfl, nofun⟩
  | succ n ih =>
    rintro j T t r ⟨_, _, ⟨q, v, _, ⟨h1, rfl⟩, h2, h3, rfl, rfl⟩, t2, h4, rfl⟩
    obtain ⟨S, val, u, e0, rfl, rfl, e1, e2⟩ := ih h4
    refine ⟨fun l => match l with | 0 => T | l + 1 => S l, fun l => match l with | 0 => v | l + 1 => val l, _ :: _ :: _ :: u, rfl, rfl, rfl,
      by simp only [List.length_cons, e1]; omega, fun l hl => ?_⟩
    cases l with
    | zero => exact ⟨q, h1, h3, h2, e0⟩
    | succ l => obtain ⟨q, p⟩ := e2 l (by omega); exact ⟨q, by rwa [Nat.add_assoc, Nat.add_comm 1] at p⟩

/-- The rounds from state number 0 on: S l before round l, which stores val l at lo + l + k. -/
structure Rounds (W : Nat → Prop) (ρ : Places) (a i k : Nat) (e : Expr) (lo n : Nat) (S : Nat → Lang.St) (val : Nat → Nat) : Prop where
  apart : ∀ l ≤ n, Apart W ρ (S l)
  var : ∀ l ≤ n, (S l).vars.size = (S 0).vars.size ∧ ∀ y, y ≠ i → (S l).var y = (S 0).var y
  step : ∀ l < n, lo + l + k < (ρ.at a).len ∧ S (l + 1) = ((S l).set i (lo + l)).change (ρ.at a).a (wr · ((ρ.at a).off + (lo + l + k)) (val l))
  /-- the value is also that of e on the arrays of an earlier state -/
  val : ∀ l0 l, l0 + l < n → e.eval ⟨((S (l0 + l)).set i (lo + (l0 + l))).vars, (ρ.view (S l0)).arrs⟩ = some (val (l0 + l))
theorem rounds_of {W : Nat → Prop} {lo n : Nat} {S : Nat → Lang.St} {val : Nat → Nat} (hW : W a) (h0 : Apart W ρ (S 0)) (hi : i < (S 0).vars.size)
    (hk : offsetOf (some i) ix = some k) (ho : onlyAt a i k e = true)
    (h : ∀ l < n, ∃ q, ix.eval (ρ.view ((S l).set i (lo + l))) = some q ∧ q < (ρ.at a).len ∧ e.eval (ρ.view ((S l).set i (lo + l))) = some (val l) ∧
      S (l + 1) = ((S l).set i (lo + l)).change (ρ.at a).a (wr · ((ρ.at a).off + q) (val l))) : Rounds W ρ a i k e lo n S val := by
  have st : ∀ l ≤ n, Apart W ρ (S l) ∧ (S l).vars.size = (S 0).vars.size ∧ ∀ y, y ≠ i → (S l).var y = (S 0).var y := fun l => by
    induction l with
    | zero => exact fun _ => ⟨h0, rfl, fun _ _ => rfl⟩
    | succ l ih =>
      intro hl
      obtain ⟨q, _, b, _, c⟩ := h l hl
      obtain ⟨p1, p2, p3⟩ := ih (by omega)
      have p4 := p1.kept (Lang.Kept.set (P := fun _ _ => False) _ i (lo + l))
      rw [c]
      exact ⟨p4.kept (p4.put hW b).1, size_wr.trans p2, fun y hy => (rd_wr_ne hy).trans (p3 y hy)⟩
  have at_ : ∀ l ≤ n, (ρ.view ((S l).set i (lo + l))).var i = lo + l := fun l hl => rd_wr_same (by rw [(st l hl).2.1]; exact hi)
  have step : ∀ l < n, lo + l + k < (ρ.at a).len ∧
      S (l + 1) = ((S l).set i (lo + l)).change (ρ.at a).a (wr · ((ρ.at a).off + (lo + l + k)) (val l)) := fun l hl => by
    obtain ⟨q, p, b, _, c⟩ := h l hl
    obtain ⟨y, hy, ev⟩ := offsetOf_eval hk
    cases hy
    have := ev _ q p
    rw [at_ l (by omega)] at this
    exact this ▸ ⟨b, c⟩
  refine ⟨fun l hl => (st l hl).1, fun l hl => (st l hl).2, step, fun l0 l hl => ?_⟩
  have arr : ∀ l, l0 + l ≤ n → (∀ b, b ≠ a → (ρ.view (S l0)).arr b = (ρ.view (S (l0 + l))).arr b) ∧
      ∀ q, lo + (l0 + l) + k ≤ q → rd ((ρ.view (S l0)).arr a) q = rd ((ρ.view (S (l0 + l))).arr a) q := fun l => by
    induction l with
    | zero => exact fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | succ l ih =>
      intro hl
      obtain ⟨p1, p2⟩ := ih (by omega)
      obtain ⟨b, c⟩ := step (l0 + l) (by omega)
      have p4 := (st (l0 + l) (by omega)).1.kept (Lang.Kept.set (P := fun _ _ => False) _ i (lo + (l0 + l)))
      rw [← Nat.add_assoc l0, c, ← (p4.put hW b).2]
      refine ⟨fun b hb => (p1 b hb).trans ?_, fun q hq => (p2 q (by omega)).trans ?_⟩
      · rw [arr_change, if_neg fun e => hb e.1.symm]; rfl
      · rw [arr_change]
        split
        · exact (rd_wr_ne (by omega)).symm
        · rfl
  obtain ⟨_, _, _, ev, _⟩ := h (l0 + l) hl
  rw [← ev]
  obtain ⟨p1, p2⟩ := arr l (by omega)
  refine eval_agree (s := ρ.view ((S (l0 + l)).set i (lo + (l0 + l))))
    (s' := ⟨((S (l0 + l)).set i (lo + (l0 + l))).vars, (ρ.view (S l0)).arrs⟩) rfl p1 ?_ ?_ e ho
  · exact ((st l0 (by omega)).1.size a).trans ((st (l0 + l) (by omega)).1.size a).symm
  · rw [at_ _ (by omega)]; exact p2 _ (Nat.le_refl _)

end Small.Vec
