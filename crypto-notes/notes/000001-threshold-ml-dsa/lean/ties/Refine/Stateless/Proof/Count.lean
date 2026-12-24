import Refine.Stateless.Proof.Sem
import Refine.Stateless.Statement.Game
import Stateless.Main
import Common.Tools.Calls
/-! # Counts of the reduction's asks, and the bounds of the model for the code

A move of steps 7 to 9 makes at most nine asks that check tags, and every other move none. A session for attempts passes in
the model only on a move for one. With these counts, Carried gives Secure from the model's Unique65 and UniqueAll65. -/
noncomputable section
namespace Refine.Stateless.Code
open Common _root_.Stateless _root_.Stateless.Sessions Classical
open nunatak_stateless (Abort)
open Refine.Nunatak (H sigBytes)

variable {α β : Type}

/-! ## Costs of the relay's programs -/

/-- The program makes at most k asks that o marks, from any notes. -/
def Costs (o : Ask → Bool) (prog : Run α) (k : ℕ) : Prop := ∀ N, (prog.run.run N).Calls o k
variable {o : Ask → Bool}
namespace Costs
theorem mono {p : Run α} {a b : ℕ} (h : Costs o p a) (hab : a ≤ b) : Costs o p b := fun N => (h N).mono hab
theorem pure' (a : α) (k : ℕ) : Costs o (pure a) k := fun _ => Prog.Calls.pure _ _
theorem throw' (e : Option Abort) (k : ℕ) : Costs o (throw e : Run α) k := fun _ => Prog.Calls.pure _ _
theorem get' (k : ℕ) : Costs o (get : Run Notes) k := fun _ => Prog.Calls.pure _ _
theorem set' (N' : Notes) (k : ℕ) : Costs o (set N' : Run PUnit) k := fun _ => Prog.Calls.pure _ _
theorem modify' (f : Notes → Notes) (k : ℕ) : Costs o (modify f : Run PUnit) k := fun _ => Prog.Calls.pure _ _
theorem bind {x : Run α} {f : α → Run β} {a b : ℕ} (hx : Costs o x a) (hf : ∀ v, Costs o (f v) b) :
    Costs o (x >>= f) (a + b) := fun N => by
  rw [ex_bind]
  exact (hx N).bind fun r => by
    rcases r with ⟨_ | v, N'⟩
    · exact Prog.Calls.pure _ _
    · exact hf v N'
theorem bind_le {x : Run α} {f : α → Run β} {a b k : ℕ} (hx : Costs o x a) (hf : ∀ v, Costs o (f v) b) (h : a + b ≤ k) :
    Costs o (x >>= f) k := (bind hx hf).mono h
theorem map {x : Run α} {f : α → β} {a : ℕ} (hx : Costs o x a) : Costs o (f <$> x) a := by
  rw [← bind_pure_comp]; simpa using bind hx fun v => pure' (f v) 0
theorem ask' (x : Ask) : Costs o (ask x) (o x).toNat := fun N => by
  show ((fun r => (Except.ok r, N)) <$> call x : Below _).Calls o _
  exact (Prog.Calls.call x).map
theorem need' {e : Option Abort} {x : Run (Option α)} {a : ℕ} (hx : Costs o x a) : Costs o (need e x) a := by
  have h := bind (b := 0) hx fun v => (by cases v with
    | none => exact throw' e 0
    | some y => exact pure' y 0 : Costs o (v.elim (throw e) pure) 0)
  simpa [need] using h
theorem tryCatch' {x : Run α} {f : Option Abort → Run α} {a b : ℕ} (hx : Costs o x a) (hf : ∀ e, Costs o (f e) b) :
    Costs o (tryCatch x f) (a + b) := fun N => by
  show Prog.Calls o ((x.run.run N) >>= _) _
  exact (hx N).bind fun r => by
    rcases r with ⟨_ | v, N'⟩
    · exact hf _ N'
    · exact Prog.Calls.pure _ _
theorem throw_bind {e : Option Abort} {f : α → Run β} (k : ℕ) : Costs o (throw e >>= f) k := fun _ => Prog.Calls.pure _ _
theorem elim' {γ : Type} (x : Option γ) {y : Run α} {f : γ → Run α} {k : ℕ} (hy : Costs o y k)
    (hf : ∀ v, Costs o (f v) k) : Costs o (x.elim y f) k := by cases x <;> [exact hy; exact hf _]
theorem bind_zero {x : Run α} {f : α → Run β} {k : ℕ} (hx : Costs o x 0) (hf : ∀ v, Costs o (f v) k) :
    Costs o (x >>= f) k := (bind hx hf).mono (by simp)
theorem bind_cost {x : Run α} {f : α → Run β} {c k : ℕ} (hx : Costs o x c) (hf : ∀ v, Costs o (f v) (k - c)) (h : c ≤ k) :
    Costs o (x >>= f) k := (bind hx hf).mono (by omega)
theorem ite' {c : Prop} [Decidable c] {x y : Run α} {k : ℕ} (hx : Costs o x k) (hy : Costs o y k) :
    Costs o (if c then x else y) k := by split <;> assumption
theorem forM' {l : List α} {f : α → Run PUnit} (c : α → ℕ) (hf : ∀ a ∈ l, Costs o (f a) (c a)) :
    Costs o (l.forM f) (l.map c).sum := by
  induction l with
  | nil => exact pure' _ _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact bind (hf a (by simp)) fun _ => ih fun b hb => hf b (by simp [hb])
theorem mapM' {l : List α} {f : α → Run β} {k : ℕ} (hf : ∀ a ∈ l, Costs o (f a) k) : Costs o (l.mapM f) (l.length * k) := by
  induction l with
  | nil => exact pure' _ _
  | cons a l ih =>
    rw [List.mapM_cons]
    refine bind_le (hf a (by simp)) (fun _ => bind (ih fun b hb => hf b (by simp [hb])) fun _ => pure' _ 0) ?_
    simp only [List.length_cons]; ring_nf; omega
end Costs

/-! ## The counts of each move -/

/-- The entry is a release. -/
def _root_.Refine.Stateless.Entry.IsFinal (e : Entry) : Bool := e.test matches .final ..
theorem entry_finals (i : Item) (ps : List Poly) (t : Test) (x : Bytes) (rest : Bytes → Reading) (k : ℕ)
    (h : ∀ y, ((rest y).1.filter Entry.IsFinal).length ≤ k) :
    ((entry i ps t x rest).1.filter Entry.IsFinal).length ≤ (if t matches .final .. then 1 else 0) + k := by
  unfold entry
  cases hr : readClaim ps x with
  | none => simp [stop]
  | some v =>
    obtain ⟨cl, x'⟩ := v
    simp only
    rw [List.filter_cons]
    have := h x'
    cases t <;> simp only [Entry.IsFinal, ite_true, ite_false, List.length_cons, Bool.false_eq_true, if_true] <;> omega
theorem entry_none (i : Item) (ps : List Poly) (t : Test) (x : Bytes) (rest : Bytes → Reading)
    (ht : ¬ (t matches .final ..)) (h : ∀ y, ((rest y).1.filter Entry.IsFinal).length = 0) :
    ((entry i ps t x rest).1.filter Entry.IsFinal).length = 0 := by
  have := entry_finals i ps t x rest 0 fun y => (h y).le
  cases t <;> simp_all
theorem read8_finals' (passes : Index → Option Index) (last : Index → Prop) :
    ∀ (l : List Index) (free : Bool) (x : Bytes),
      ((read8 passes last l free x).1.filter Entry.IsFinal).length ≤ 1 ∧
      (free = false → ((read8 passes last l free x).1.filter Entry.IsFinal).length = 0) := by
  intro l
  induction l with
  | nil => intro free x; simp [read8, close]
  | cons ν l ih =>
    intro free x
    cases x with
    | nil => simp [read8, stop]
    | cons kind x =>
      unfold read8
      by_cases h0 : kind = 0
      · rw [if_pos h0]
        by_cases h1 : free = true ∧ passes ν ≠ none
        · rw [if_pos h1]; simp [stop]
        · rw [if_neg h1]
          refine ⟨(ih _ x).1, fun hf => (ih _ x).2 (by simp [hf])⟩
      · rw [if_neg h0]
        split
        · simp [stop]
        · simp [stop]
        · rename_i b x' a _ _
          by_cases hb : Rust.number b ≠ a.val
          · rw [if_pos hb]; simp [stop]
          · rw [if_neg hb]
            by_cases h1 : kind = 1
            · rw [if_pos h1]
              split
              · simp [stop]
              · rename_i p x''
                split
                · exact ⟨(entry_finals _ _ _ _ _ 1 fun y => (ih free y).1).trans (by simp),
                    fun hf => entry_none _ _ _ _ _ (by simp) fun y => (ih free y).2 hf⟩
                · simp [stop]
            · rw [if_neg h1]
              by_cases h2 : kind ≠ 2 ∨ free = false
              · rw [if_pos h2]; simp [stop]
              · rw [if_neg h2]
                have hf : free = true := by cases free <;> simp_all
                by_cases h3 : x'.length < 5467
                · rw [if_pos h3]
                  exact ⟨(entry_finals _ _ _ _ _ 0 fun _ => by simp [stop]).trans (by simp), by simp [hf]⟩
                · rw [if_neg h3]
                  exact ⟨(entry_finals _ _ _ _ _ 0 fun y => by simpa using (ih false (y.drop 1760)).2 rfl).trans (by simp),
                    by simp [hf]⟩
/-- A reading of a message of step 8 holds at most one release. -/
theorem read9_finals (items opened : List Item) (x : Bytes) : ((read9 items opened x).1.filter Entry.IsFinal).length ≤ 1 :=
  (read8_finals' _ _ _ _ _).1

/-! ## The costs of the relay's moves -/

section Moves
variable (a : Rho × Mat) (t : Vec 6 Fq) (J : Party) (n : Named) (Z : Seals)
/-- Bounds on the marks of each kind of ask. -/
structure Marks (o : Ask → Bool) (c1 c7 c8 c9 cA : ℕ) : Prop where
  check : ∀ S W l, (o (.check S W l)).toNat ≤ c1
  six : ∀ S, o (.step6 S) = false
  seven : ∀ S m, (o (.step7 S m)).toNat ≤ c7
  eight : ∀ S m, (o (.step8 S m)).toNat ≤ c8
  nine : ∀ S m m', (o (.step9 S m m')).toNat ≤ c9
  nonces : ∀ S, o (.nonces S) = false
  attempts : ∀ S, (o (.attempts S)).toNat ≤ cA
variable {c1 c7 c8 c9 cA : ℕ} (ho : Marks o c1 c7 c8 c9 cA)
include ho
omit ho in
theorem sum_zipIdx_final (c : ℕ) : ∀ (l : List Entry) (m : ℕ),
    ((l.zipIdx m).map fun x : Entry × ℕ => if x.1.IsFinal then c else 0).sum = (l.filter Entry.IsFinal).length * c := by
  intro l
  induction l with
  | nil => simp
  | cons e l ih =>
    intro m
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.filter_cons]
    split <;> simp_all [Nat.succ_mul, Nat.add_comm]
theorem reports_costs (s : Listing) (e : Party) (fs : List Told) : Costs o (reports a t Z s e fs) 0 := by
  unfold reports; exact Costs.bind (Costs.modify' _ 0) fun _ => Costs.pure' _ 0
omit ho in
theorem takes_costs (s : Listing) (e : Party) (l : List Offered) : Costs o (takes a t J Z s e l) 0 := by
  simp only [takes]
  refine Costs.bind_zero (Costs.get' 0) fun N => ?_
  have last : Costs o (match Z.needed (muAt a t s) s e l with
      | .ok _ => pure () | .error r => throw (some r) : Run Unit) 0 := by
    split
    exacts [Costs.pure' _ 0, Costs.throw' _ 0]
  exact Costs.ite' (Costs.bind_zero (Costs.set' _ 0) fun _ => last) last
theorem judge_costs (p : Passed) (W : Party) (r : Reading) (shown : Claims) (last : List Entry → Run Unit) (c : ℕ)
    (hl : ∀ l, Costs o (last l) c) : Costs o (judge a t J n p W r shown last) (c1 + (r.1.filter Entry.IsFinal).length * c) := by
  simp only [judge]
  refine Costs.bind (Costs.need' ((Costs.ask' _).mono (ho.check _ _ _))) fun k => ?_
  refine (Costs.bind (a := 0) (b := (r.1.filter Entry.IsFinal).length * c) (Costs.get' 0) fun N => ?_).mono (by simp)
  refine (Costs.bind (a := (r.1.filter Entry.IsFinal).length * c) (b := 0) ?_ fun _ => ?_).mono (by simp)
  · rw [← sum_zipIdx_final c r.1 0]
    refine Costs.forM' _ fun x _ => ?_
    have hc : Costs o (if (match x.1.test with | Test.final _ _ => true | _ => false) = true
        then last (List.take (x.2 + 1) r.1) else pure ()) (if x.1.IsFinal then c else 0) := by
      by_cases hf : x.1.IsFinal = true
      · have hf' : (match x.1.test with | Test.final _ _ => true | _ => false) = true := hf
        rw [if_pos hf', if_pos hf]; exact hl _
      · have hf' : ¬ (match x.1.test with | Test.final _ _ => true | _ => false) = true := hf
        rw [if_neg hf', if_neg hf]; exact Costs.pure' _ 0
    split
    · exact Costs.throw_bind _
    · split
      · exact Costs.bind_zero (Costs.elim' _ (Costs.pure' _ 0) fun _ => Costs.throw' _ 0) fun _ => hc
      · exact hc
  · exact Costs.elim' _ (Costs.pure' _ 0) fun _ => Costs.throw' _ 0
theorem heard6_costs (p : Passed) (m6 : Bytes) : Costs o (heard6 a t J n p m6) 0 := by
  unfold heard6
  exact Costs.ite' (Costs.pure' _ 0) (Costs.map (Costs.need' ((Costs.ask' _).mono (by simp [ho.six]))))
theorem seven_costs (p : Passed) (m6 : Bytes) : Costs o (seven a t J n p m6) (c1 + c7) := by
  unfold seven
  refine (Costs.bind (b := c1 + c7) (heard6_costs a t J n ho p m6) fun x => ?_).mono (by simp)
  refine Costs.bind (a := c1) (b := c7) ((judge_costs a t J n ho p _ _ _ _ 0 fun _ => Costs.pure' _ 0).mono (by simp))
    fun _ => ?_
  exact (Costs.bind (b := 0) (Costs.need' ((Costs.ask' _).mono (ho.seven _ _))) fun _ => Costs.pure' _ 0).mono (by simp)
theorem eight_costs (p : Passed) (m7 : Bytes) : Costs o (eight a t J n p m7) (c1 + c7 + c1 + c8) := by
  simp only [eight]
  have rest : ∀ x, Costs o (do
      let sh ← need none (ask (.step6 p.s.model))
      judge a t J n p p.s.model.E₂ (read7 p.s.listed [] x) sh fun _ => pure ()
      pure ((read7 p.s.listed [] x).1, ← need none (ask (.step8 p.s.model (claimsOf (read7 p.s.listed [] x).1))))) (c1 + c8) := by
    intro x
    refine Costs.bind_zero (Costs.need' ((Costs.ask' _).mono (by simp [ho.six]))) fun sh => ?_
    refine Costs.bind_cost (c := c1) ((judge_costs a t J n ho p _ _ _ _ 0 fun _ => Costs.pure' _ 0).mono (by simp))
      (fun _ => ?_) (by omega)
    exact Costs.bind_cost (Costs.need' ((Costs.ask' _).mono (ho.eight _ _))) (fun _ => Costs.pure' _ _) (by omega)
  split
  · exact Costs.bind_zero (Costs.pure' _ 0) fun x => (rest x).mono (by omega)
  · refine Costs.bind_cost (c := c1 + c7) ((Costs.tryCatch' (b := 0) (Costs.map (seven_costs a t J n ho p []))
      fun _ => Costs.throw' _ 0).mono (by simp)) (fun x => (rest x).mono (by omega)) (by omega)
omit ho in
theorem passedAt_costs (k : ℕ) (speaks : Session → Party) : Costs o (passedAt J k speaks) 0 := by
  simp only [passedAt]
  exact Costs.bind_zero (Costs.get' 0) fun _ => Costs.bind_zero (Costs.need' (Costs.pure' _ 0)) fun _ =>
    Costs.ite' (Costs.throw_bind 0) (Costs.pure' _ 0)
/-- The asks that each move makes. -/
def cost (c1 c7 c8 c9 cA : ℕ) : Move → ℕ
  | .nonces _ | .step6 _ => 0
  | .attempts .. => cA
  | .step7 .. => c1 + c7
  | .step8 .. => c1 + c7 + c1 + c8
  | .step9 .. => (c1 + c7) + (c1 + c7 + c1 + c8) + (c1 + c9) + c9
theorem answer_costs (m : Move) : Costs o (answer a t J n Z m) (cost c1 c7 c8 c9 cA m) := by
  cases m with
  | nonces rq =>
    simp only [answer, cost]
    refine Costs.bind_zero (Costs.need' (Costs.pure' _ 0)) fun x => Costs.ite' (Costs.throw_bind 0) ?_
    refine Costs.bind_zero (Costs.need' ((Costs.ask' _).mono (by simp [ho.nonces]))) fun shown => ?_
    refine Costs.bind_zero (Costs.modify' _ 0) fun _ => Costs.bind_zero ?_ fun _ => Costs.pure' _ 0
    exact (Costs.mapM' (k := 0) fun e _ => reports_costs a t Z ho _ e _).mono (by simp)
  | attempts rq₁ rq₂ err =>
    simp only [answer, cost]
    refine Costs.bind_zero (Costs.need' (Costs.pure' _ 0)) fun x => Costs.bind_zero (Costs.need' (Costs.pure' _ 0)) fun y => ?_
    refine Costs.ite' (Costs.throw_bind _) (Costs.ite' (Costs.throw_bind _) ?_)
    refine Costs.ite' (Costs.bind_zero (takes_costs a t J Z _ _ _) fun _ => ?_) ?_ <;>
    refine Costs.ite' (Costs.bind_zero (takes_costs a t J Z _ _ _) fun _ => ?_) ?_ <;>
    exact Costs.bind_cost (Costs.need' ((Costs.ask' _).mono (ho.attempts _)))
      (fun _ => Costs.bind_zero (Costs.modify' _ 0) fun _ => Costs.pure' _ _) (le_refl _)
  | step6 k => simp only [answer, cost]; exact Costs.bind_zero (passedAt_costs _ _ _) fun p => heard6_costs a t J n ho p _
  | step7 k m6 =>
    simp only [answer, cost]
    refine Costs.bind_zero (passedAt_costs _ _ _) fun p => ?_
    refine Costs.bind_cost (seven_costs a t J n ho p _) (fun _ => ?_) (le_refl _)
    exact Costs.bind_zero (reports_costs a t Z ho _ _ _) fun _ => Costs.pure' _ _
  | step8 k m7 =>
    simp only [answer, cost]
    refine Costs.bind_zero (passedAt_costs _ _ _) fun p => ?_
    refine Costs.bind_cost (eight_costs a t J n ho p _) (fun _ => ?_) (le_refl _)
    exact Costs.bind_zero (reports_costs a t Z ho _ _ _) fun _ => Costs.pure' _ _
  | step9 k m6 m8 =>
    simp only [answer, cost]
    refine Costs.bind_zero (passedAt_costs _ _ _) fun p => ?_
    refine Costs.bind_cost (seven_costs a t J n ho p _) (fun y => ?_) (by omega)
    have rest : ∀ x, Costs o (do
        judge a t J n p p.s.model.E₁ (read9 p.s.listed (p.s.listed.filter fun i => ∃ cl ∈ y.2 i, cl.ps = Finset.univ) x)
            y.2 fun l => do
          let _ ← need (some .Verify) (ask (.step9 p.s.model (claimsOf y.1) (finalsOf l)))
          pure ()
        let σ ← need (some .Verify) (ask (.step9 p.s.model (claimsOf y.1)
          (finalsOf (read9 p.s.listed (p.s.listed.filter fun i => ∃ cl ∈ y.2 i, cl.ps = Finset.univ) x).1)))
        pure (← reports a t Z p.s p.s.model.E₁ (((read9 p.s.listed (p.s.listed.filter fun i =>
            ∃ cl ∈ y.2 i, cl.ps = Finset.univ) x).1.filter fun e => e.test matches .resp).map fun e => .high e.i.1),
          (p.s.listed.findSome? σ).map sigBytes)) (c1 + c9 + c9) := by
      intro x
      refine Costs.bind_cost (c := c1 + c9) ((judge_costs a t J n ho p _ _ _ _ c9 fun _ =>
        Costs.bind_cost (Costs.need' ((Costs.ask' _).mono (ho.nine _ _ _))) (fun _ => Costs.pure' _ _) (le_refl _)).mono
          ?_) (fun _ => ?_) (by omega)
      · have := read9_finals p.s.listed (p.s.listed.filter fun i => ∃ cl ∈ y.2 i, cl.ps = Finset.univ) x
        nlinarith
      · refine Costs.bind_cost (Costs.need' ((Costs.ask' _).mono (ho.nine _ _ _))) (fun _ => ?_) (by omega)
        exact Costs.bind_zero (reports_costs a t Z ho _ _ _) fun _ => Costs.pure' _ _
    split
    · exact Costs.bind_zero (Costs.pure' _ 0) fun x => (rest x).mono (by omega)
    · refine Costs.bind_cost (c := c1 + c7 + c1 + c8) ((Costs.tryCatch' (b := 0) (Costs.map (eight_costs a t J n ho p []))
        fun _ => Costs.throw' _ 0).mono (by simp)) (fun x => (rest x).mono (by omega)) (by omega)
theorem relay_calls (alive : Prop) (m : Move) (N : Notes) :
    (relay a t J n Z alive m N).Calls o (cost c1 c7 c8 c9 cA m) := by
  unfold relay; split
  · exact (answer_costs a t J n Z ho m N).map
  · exact Prog.Calls.pure _ _
end Moves

/-! ## The counts, and the bounds for the code -/

theorem marks_checks : Marks Ask.checks 1 1 1 1 0 := ⟨fun _ _ _ => by simp [Ask.checks], fun _ => rfl,
  fun _ _ => by simp [Ask.checks], fun _ _ => by simp [Ask.checks], fun _ _ _ => by simp [Ask.checks], fun _ => rfl,
  fun _ => by simp [Ask.checks]⟩
theorem marks_lists : Marks Ask.isAttempts 0 0 0 0 1 := ⟨fun _ _ _ => by simp [Ask.isAttempts], fun _ => rfl,
  fun _ _ => by simp [Ask.isAttempts], fun _ _ => by simp [Ask.isAttempts], fun _ _ _ => by simp [Ask.isAttempts],
  fun _ => rfl, fun _ => by simp [Ask.isAttempts]⟩
theorem counted : Counted := by
  intro M J A n m
  constructor
  · intro hA x U
    unfold toModel forger through
    refine Prog.Calls.map (Prog.Calls.serve (k := 9) (fun mv N => ?_) (hA _ _) _)
    refine (relay_calls _ _ J _ _ marks_checks _ mv N).mono ?_
    cases mv <;> simp [cost, Move.isStep]
  · intro hA x U
    unfold toModel forger through
    refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun mv N => ?_) (hA _ _) _).mono (by simp))
    refine (relay_calls _ _ J _ _ marks_lists _ mv N).mono ?_
    cases mv <;> simp [cost, Move.isAttempts]
theorem secure_of (h : Carried) : Secure := by
  intro w C M J A N m n L hM hn hL
  have hc := counted M J A n m
  refine ⟨?_, fun hm => ?_⟩
  · have h1 := h w C M J A (· ≤ N) hM
    have e1 : gameOn (fun valid new count => valid ∧ new ∧ (· ≤ N) count) H expand J (toModel J M A) =
        Sessions.game H expand J N (toModel J M A) := rfl
    rw [e1] at h1
    have h2 := sessionsUnique65' H expand J N (9 * n) L (toModel J M A) (hc.1 hn) hL
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    exact le_trans h1 (add_le_add h2 (le_refl _))
  · have e : gameOn (fun valid new count => valid ∧ new ∧ (fun _ : ℕ => True) count) H expand J (toModel J M A) =
        uncapped H expand J (toModel J M A) := by simp only [and_true]; rfl
    have h1 := h w C M J A (fun _ => True) hM
    rw [e] at h1
    have h2 := sessionsUniqueAll65' H expand J m (9 * n) L (toModel J M A) (hc.1 hn) (hc.2 hm) hL
    rw [Nat.cast_mul, Nat.cast_ofNat] at h2
    exact le_trans h1 (add_le_add h2 (le_refl _))

end Refine.Stateless.Code
