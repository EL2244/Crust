import Ml87.Glaze.Game.Statement.Forging
import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.Common.Tools.Calls
-- A copy of `Glaze.Game.Proof.Untested.ForgeCalls` at the constants of ML-DSA-87.
/-! # The calls of the two forgers -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Glaze.Game.Run
open Finset hiding image
namespace Count
variable {Γ : Setting} {κ : Duties} {P : Probe Γ} {Q α β : Type} {R : Q → Type} {a b m n : ℕ}

section Options
variable {o : Q → Bool}
theorem seq {p : OptionT (Prog Q R) α} {f : α → OptionT (Prog Q R) β} (h : p.run.Calls o m) (h' : ∀ x, (f x).run.Calls o n) :
    (p >>= f).run.Calls o (m + n) := by rw [run_bind]; exact h.bind fun | none => trivial | some x => h' x
theorem map {p : OptionT (Prog Q R) α} (f : α → β) (h : p.run.Calls o m) : (f <$> p).run.Calls o m := by
  rw [← bind_pure_comp]; exact seq (n := 0) h fun _ => trivial
theorem all {f : Fin n → OptionT (Prog Q R) α} (h : ∀ i, (f i).run.Calls o m) : (each n f).run.Calls o (n * m) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [Nat.succ_mul, add_comm (n * m)]; exact seq (h 0) fun _ => seq (n := 0) (ih fun i => h i.succ) fun _ => trivial
theorem members {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → OptionT (Prog Q R) α} (h : ∀ l, (f l).run.Calls o m) :
    (forMembers S d f).run.Calls o (Γ.ρ.N * m) := all fun l => by split_ifs; exacts [h l, trivial]
theorem get (x : Option α) : (x.getM : OptionT (Prog Q R) α).run.Calls o 0 := by cases x <;> trivial
theorem list {run : β → Prog Q R (Option α)} (h : ∀ x, (run x).Calls o m) (l : List β) : (l.filterMapM run).Calls o (m * l.length) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.filterMapM_cons, List.length_cons, Nat.mul_succ, add_comm]
    exact (h x).bind fun | none => ih | some _ => ih.bind (b := 0) fun _ => trivial
end Options

/-- An oracle call counts at most `a`, a step at most `b`, and a call of the check nothing. -/
structure Weighs (o : Move (κ.scheme Γ) → Bool) (a b : ℕ) : Prop where
  oracle : ∀ y, (o (.oracle y)).toNat ≤ a
  step : ∀ i run x, (o (.step i run x)).toNat ≤ b
  ideal : ∀ l x, o (.ideal l x) = false
variable {o : Move (κ.scheme Γ) → Bool} (w : Weighs o a b)
theorem move {x : Move (κ.scheme Γ)} (h : (o x).toNat ≤ m) (read : x.Reply → Option α) : (Probe.move x read).run.Calls o m :=
  ((Prog.Calls.call x).mono h).map
include w
theorem step (x : In Γ) (read : Said Γ → Option α) : (P.step x read).run.Calls o b := move (x := .step P.i 0 (.inr x)) (w.step ..) _
theorem desk (l) (x : Ask Γ) : (Probe.desk κ l x).run.Calls o 0 := move (x := .ideal l x) (by rw [w.ideal]; rfl) _
theorem oracle (z : Ora Γ) : (Probe.oracle κ z).run.Calls o a := move (x := .oracle (.inr z)) (w.oracle _) _
theorem obey (l) {p : Calls Γ α} (h : p.Calls Sum.isLeft n) : (Rounds.obey (S := κ.scheme Γ) l p).Calls o (n * a) := by
  induction p generalizing n with
  | ret _ => trivial
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih =>
    cases x with
    | inl x =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from h.1)
      have := w.oracle x
      exact ⟨by rw [Nat.succ_mul]; omega, fun y => (ih y (h.2 y)).mono (by rw [Nat.succ_mul]; change n * a ≤ _; omega)⟩
    | inr x =>
      rw [Rounds.obey]
      exact ⟨by rw [w.ideal]; exact Nat.zero_le _, fun | some y => by rw [w.ideal]; exact ih y (h.2 y) | none => trivial⟩
theorem prepare (id) : (P.prepare κ id).run.Calls o (3 * b) :=
  (seq (step w ..) fun _ => seq (members fun _ => seq (desk w ..) fun _ => desk w ..) fun _ => seq (desk w ..) fun _ =>
    seq (step w ..) fun _ => step w ..).mono (by simp only [add_zero, mul_zero]; omega)
theorem hear (row : Γ.ρ ∈ rows) (pub st mu id δ cm t) : (P.hear κ pub st mu id δ cm t).run.Calls o (2 ^ 13 * a + 4 * b) := by
  have hash (x) : (Probe.move (κ := κ) (Γ := Γ) (.oracle (.inl x)) some).run.Calls o a := move (x := .oracle (.inl x)) (w.oracle _) _
  have respond (l n ct c os v) : (operate pub.1 l (.respond id P.S n ct c os) v).Calls Sum.isLeft (Γ.ρ.N * 1 + 0 + 0) := by
    simp only [operate, masks, forMembers]
    refine Prog.Calls.bind (Prog.Calls.bind (Prog.Calls.each fun j => ?_) fun _ => trivial) fun _ => trivial
    split_ifs; exacts [.call_one _, trivial]
  have sizes : ∀ ρ ∈ rows, ρ.N + ρ.N * ρ.K + 129 + ρ.N * ρ.N ≤ 2 ^ 13 := by decide +kernel
  refine Prog.Calls.mono (seq (members fun _ => oracle w _) fun _ => seq (members fun _ => all fun _ => oracle w _) fun _ => seq (step w ..) fun _ =>
    seq (step w ..) fun _ => seq (oracle w _) fun _ =>
    seq (seq (all fun _ => hash _) fun _ => seq (n := 0) (all fun _ => map _ (hash _)) fun _ => trivial) fun _ =>
    seq (get _) fun _ => seq (members fun _ => map _ (desk w ..)) fun _ => seq (step w ..) fun _ => seq (desk w ..) fun _ => seq (get _) fun _ =>
    seq (members fun _ => desk w ..) fun _ => seq (step w ..) fun _ =>
    seq (n := 0) (members fun _ => seq (get _) fun _ => map _ (obey w _ (respond ..))) fun _ => trivial) ?_
  have := Nat.mul_le_mul_right a (sizes _ row)
  nlinarith
theorem forger {pool : PoolCode κ Γ} (h : ∀ pub st mu id, (pool pub st mu id).run.Calls o m) (M' x) :
    (signing (P.finder κ pool) M' x).Calls o (m * P.ids.length + 6 * a + b) := by
  have hash (y) : (call (R := Move.Reply) (.oracle (.inl y))).Calls o a := (Prog.Calls.call _).mono (w.oracle _)
  refine ((Prog.Calls.map (((Prog.Calls.call _).mono (w.step ..)).bind fun _ => (Prog.Calls.digest hash ..).bind fun _ => list (h _ _ _) _)).bind fun _ =>
    ((Prog.Calls.digest hash ..).bind fun _ => (Prog.Calls.challengeOf hash ..).bind (b := 0) fun _ => .pure ..).bind (b := 0) fun _ => .pure ..).mono ?_
  omega
theorem both (row : Γ.ρ ∈ rows) (δ M' x) :
    (signing (P.finder κ (P.ask κ)) M' x).Calls o ((2 ^ 13 * a + 7 * b) * P.ids.length + 6 * a + b) ∧
      (signing (P.finder κ (P.askTwice κ · · · · δ)) M' x).Calls o ((2 ^ 14 * a + 11 * b) * P.ids.length + 6 * a + b) :=
  ⟨forger w (fun _ _ _ _ => (seq (prepare w _) fun _ => hear w row ..).mono (by omega)) ..,
    forger w (fun _ _ _ _ => (seq (prepare w _) fun _ => seq (hear w row ..) fun _ => seq (n := 0) (hear w row ..) fun _ => Prog.Calls.pure ..).mono (by omega)) ..⟩
end Count

theorem forgersCheap : ForgersCheap := fun κ Γ P δ M' x row => by
  have a := Count.both (κ := κ) (P := P) (o := Move.isOracle) (a := 1) (b := 0) ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl⟩ row δ M' x
  have b := Count.both (κ := κ) (P := P) (o := (· matches .step ..)) (a := 0) (b := 1) ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl⟩ row δ M' x
  exact ⟨a.1.law, (b.1.mono (by omega)).law, a.2.law, (b.2.mono (by omega)).law⟩

end Glaze.Game.Untested.Proof
