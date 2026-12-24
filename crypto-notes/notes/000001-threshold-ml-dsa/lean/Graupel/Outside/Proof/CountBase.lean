import Graupel.Outside.Statement.Claim
import Common.Hops.Proof.Basic
import Common.Tools.Prog
/-! Counts of calls under hosts, and the calls of the shared routines -/
noncomputable section
namespace Graupel.Outside.Counts
open Classical Finset Function Common Common.Threshold Common.Hop
section General
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {c : Q → Bool} {c' : Q' → Bool} {n m : ℕ}
theorem calls_map {p : Prog Q R α} (f : α → β) (h : Law.Calls c p n) : Law.Calls c (f <$> p) n :=
  calls_add (m := 0) h fun _ => trivial
theorem calls_none (p : Prog Q R α) (h : ∀ x, c x = false) (n : ℕ) : Law.Calls c p n := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp [h], fun r => by simpa [h] using ih r⟩
theorem calls_sum {k : ℕ} {f : Fin k → Prog Q R α} {n : Fin k → ℕ} (h : ∀ i, Law.Calls c (f i) (n i)) :
    Law.Calls c (each k f) (∑ i, n i) := by
  induction k with
  | zero => trivial
  | succ k ih => exact calls_le (h 0) (fun _ => calls_add (m := 0) (ih fun i => h i.succ) fun _ => trivial) (by rw [Fin.sum_univ_succ]; omega)
theorem calls_via_zero (p : Prog Q R α) {r : (x : Q) → Prog Q' R' (R x)} (hr : ∀ x, Law.Calls c' (r x) 0) (n : ℕ) :
    Law.Calls c' (p.via r) n :=
  Law.calls_mono (calls_via (c := fun _ => false) (k := 0) (n := 0) (calls_none p (fun _ => rfl) 0) fun x => by simpa using hr x) (Nat.zero_le _)
theorem calls_via_one {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)} (h : Law.Calls c p n)
    (hr : ∀ x, Law.Calls c' (r x) (c x).toNat) : Law.Calls c' (p.via r) n := by
  simpa using calls_via (k := 1) h fun x => by simpa using hr x
/-- Three classes of calls. -/
theorem calls_serve_three {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {c₁ c₂ c₃ : Q → Bool} {k₁ k₂ k₃ m₁ m₂ m₃ : ℕ}
    (hh : ∀ x s, Law.Calls c' (h x s) (k₁ * (c₁ x).toNat + k₂ * (c₂ x).toNat + k₃ * (c₃ x).toNat)) {p : Prog Q R α}
    (h₁ : Law.Calls c₁ p m₁) (h₂ : Law.Calls c₂ p m₂) (h₃ : Law.Calls c₃ p m₃) (s : σ) :
    Law.Calls c' (p.serve h s) (k₁ * m₁ + k₂ * m₂ + k₃ * m₃) := by
  induction p generalizing s m₁ m₂ m₃ with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (h₁ b hb) (h₂ b hb) (h₃ b hb) s
  | ask x f ih =>
    refine calls_le (p := h x s) (hh x s) (fun y => ih y.1 (h₁.2 y.1) (h₂.2 y.1) (h₃.2 y.1) y.2) ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h₂.1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h₃.1
    simp only [Nat.add_sub_cancel_left, Nat.mul_add]; omega
/-- A budget that the host keeps. -/
theorem calls_serve_budget {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {Inv : σ → ℕ → Prop}
    (hh : ∀ x s n, Inv s n → Law.Spends c' (h x s) n fun r m => Inv r.2 m) (p : Prog Q R α) {s : σ} (hs : Inv s n) :
    Law.Calls c' (p.serve h s) n := by
  induction p generalizing s n with
  | ret a => trivial
  | draw q f ih => exact fun b _ => ih b hs
  | ask x f ih => exact Law.calls_bind.2 ((hh x s n hs).imp fun r m i => ih r.1 i)
theorem calls_serve_one {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c' (h x s) (c x).toNat) {p : Prog Q R α} (hp : Law.Calls c p m) (s : σ) :
    Law.Calls c' (p.serve h s) m := by
  induction p generalizing s m with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact calls_le (p := h x s) (hh x s) (fun y => ih y.1 (hp.2 y.1) y.2) (by have := hp.1; omega)
theorem calls_keeps (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} (h : Law.Calls (Sum.elim c fun _ => false) p n) (T) :
    Law.Calls c (p.serve (keeps ν) T) n := by
  refine calls_serve_one (fun x s => ?_) h T
  rcases x with x | z
  · exact calls_map _ (calls_call x le_rfl)
  · simp only [keeps]
    cases s z
    exacts [calls_map _ (calls_sample _), trivial]
/-- A count and a fact on each result give a budget that falls by the count at most. -/
theorem spends_of_both {p : Prog Q R α} {P : α → Prop} {P' : α → ℕ → Prop} {k : ℕ} (h : Law.Calls c p k) (l : Leaves P p)
    (le : k ≤ n) (i : ∀ a m, P a → n - k ≤ m → P' a m) : Law.Spends c p n P' := by
  induction p generalizing k n with
  | ret a => exact i _ _ l (Nat.sub_le ..)
  | draw q f ih => exact fun b hb => ih b (h b hb) (l b) le i
  | ask x f ih =>
    have := h.1
    exact ⟨by omega, fun r => ih r (h.2 r) (l r) (by omega) fun a m u v => i a m u (by omega)⟩
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (r : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (p := r x) (leaves_true _) fun y _ => ih y (h y)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_skip {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_map' {P : β → Prop} {p : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) :=
  leaves_bind h fun _ u => u
end General

/-! ## Oracle calls of the shared routines -/
def onOracle {E : Evaluator} : Call E → Bool | .oracle _ => true | _ => false
variable {E : Evaluator} {β : Type}
theorem calls_openAll (S) {commit : Party → Opener → Graupel.Code E (Digest × β)} (h : ∀ j o, Law.Calls onOracle (commit j o) 1) (L r) :
    Law.Calls onOracle (openAll S commit L r) 128 :=
  calls_map _ (calls_each (n := 1) fun _ => calls_ite (calls_map _ (h _ _)) trivial)
theorem calls_pick (A μ w) : Law.Calls onOracle (pickChallenge (E := E) A μ w) 32 := by
  unfold pickChallenge
  exact calls_le (calls_each (n := 1) fun _ => calls_one _) (fun _ => calls_add (m := 0)
    (calls_each (n := 1) fun _ => calls_map _ (calls_one _)) fun _ => trivial) (by norm_num)
variable {Λ : Form}
open Form
theorem calls_toss (t tid L o) : Law.Calls onOracle (toss (Λ := Λ) t tid L o) 129 :=
  calls_add (m := 1) (calls_openAll _ (fun _ _ => calls_one _) _ _) fun
    | none => trivial
    | some _ => calls_map _ (calls_one _)
theorem calls_picks (A S rid μ x) (taken : ByAttempt β) (o) : Law.Calls onOracle (picks (Λ := Λ) A S rid μ x taken o) 8960 := by
  unfold picks forEach
  refine Law.calls_mono (calls_each (n := 160) fun a => ?_) (by norm_num)
  cases taken a
  · trivial
  · exact calls_map _ (calls_add (m := 32) (calls_openAll _ (fun _ _ => calls_one _) _ _) fun
      | none => trivial
      | some _ => calls_map _ (calls_pick ..))
theorem calls_digest (pk msg) : Law.Calls onOracle (digest (shake (E := E)) pk msg) 2 :=
  calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial
/-- Marks on a light signer's calls. -/
abbrev oracles : Call Λ.E ⊕ Λ.Test → Bool := Sum.elim onOracle fun _ => false
abbrev tests : Call Λ.E ⊕ Λ.Test → Bool := Sum.isRight
variable {α : Type} {n : ℕ}
theorem up_oracles {p : Graupel.Code Λ.E α} (h : Law.Calls onOracle p n) : Law.Calls oracles (up p) n :=
  calls_via_one h fun _ => calls_call _ le_rfl
theorem up_tests (p : Graupel.Code Λ.E α) (n) : Law.Calls tests (up p) n :=
  calls_via_zero p (r := fun c => call (R := Two Call.Ans fun _ => Prop) (Sum.inl c)) (fun _ => calls_call _ le_rfl) n
theorem up_hash (x) : Law.Calls oracles (up (Λ := Λ) (Graupel.hash x)) 0 := up_oracles (calls_call _ le_rfl)
theorem vouched_oracles (s words) : Law.Calls oracles (vouched (Λ := Λ) s words) 0 := by
  refine calls_map _ (Law.calls_mono (calls_each (n := 0) fun e => calls_ite ?_ trivial) (by simp))
  cases words e
  exacts [trivial, calls_call _ le_rfl]
theorem vouched_tests (s words) : Law.Calls tests (vouched (Λ := Λ) s words) #Λ.lists.members := by
  refine calls_map _ (Law.calls_mono (calls_sum (n := fun e => if e ∈ Λ.lists.members then 1 else 0) fun e => ?_) (by simp))
  split_ifs
  · cases words e
    exacts [trivial, calls_one _]
  · trivial
theorem blocksPass_oracles (i t sid y) : Law.Calls oracles (blocksPass (Λ := Λ) i t sid y) 0 :=
  calls_map _ (Law.calls_mono (calls_each (n := 0) fun _ => calls_map _ (vouched_oracles ..)) (by simp))
theorem blocksPass_tests (i t sid y) : Law.Calls tests (blocksPass (Λ := Λ) i t sid y) ((t.extra + 1) * #Λ.lists.members) :=
  calls_map _ (calls_each fun _ => calls_map _ (vouched_tests ..))
theorem ctsPass_oracles (string y) : Law.Calls oracles (ctsPass (Λ := Λ) string y) 0 := by
  refine calls_map _ (Law.calls_mono (calls_each (n := 0) fun a => ?_) (by simp))
  cases string a
  exacts [trivial, vouched_oracles ..]
theorem ctsPass_tests (string y) :
    Law.Calls tests (ctsPass (Λ := Λ) string y) (#{a | (string a).isSome} * #Λ.lists.members) := by
  refine calls_map _ (Law.calls_mono (calls_sum (n := fun a => if (string a).isSome then #Λ.lists.members else 0) fun a => ?_)
    (by rw [← sum_filter]; simp))
  cases string a
  exacts [trivial, vouched_tests ..]
theorem check_oracles (table i v r x y) : Law.Calls oracles (check (Λ := Λ) table i v r x y) 9000 := by
  unfold check
  split
  · refine calls_le (up_hash _) (fun _ => calls_add (m := 129) (up_hash _) fun _ => calls_add (m := 0) (up_oracles (calls_toss ..)) ?_) (by norm_num)
    rintro (_ | coin)
    · trivial
    · exact calls_add (n := 0) (m := 0) (up_hash _) fun _ => calls_add (m := 0) (blocksPass_oracles ..) fun _ => trivial
  · refine calls_ite trivial ?_
    exact calls_le (up_oracles (calls_digest ..)) (fun _ => calls_add (m := 0) (up_oracles (calls_picks ..)) fun _ =>
      calls_add (n := 0) (m := 0) (ctsPass_oracles ..) fun _ => trivial) (by norm_num)
  · refine calls_ite trivial ?_
    exact calls_le (m := 0) (ctsPass_oracles ..) (fun _ => trivial) (by norm_num)
  · trivial
theorem calls_evaluate (γ x) : Law.Calls (fun _ => true) (Λ.evaluate γ x) 20 := by
  have l : Law.Calls (fun _ => true) (load γ.pub) 3 :=
    calls_add (n := 1) (m := 2) (calls_one _) fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun _ =>
      calls_add (m := 0) (calls_one _) fun _ => trivial
  have b (table) : Law.Calls (fun _ => true) (Λ.blocks table x) 16 := calls_map _ (Law.calls_mono
    (calls_each (n := 2) fun _ => calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_one _) (by have := x.t.extra.2; omega))
  have o (table l) : Law.Calls (fun _ => true) (Λ.output table l x.step) 1 := by
    unfold output; split
    exacts [trivial, calls_map _ (calls_one _), trivial]
  exact calls_add (m := 17) l fun _ => calls_add (m := 1) (b _) fun _ => calls_add (m := 0) (o _ _) fun _ => trivial
end Graupel.Outside.Counts
