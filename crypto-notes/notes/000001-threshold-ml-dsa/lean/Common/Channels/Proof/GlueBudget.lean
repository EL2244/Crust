import Common.Channels.Proof.Par
import Common.Channels.Proof.GlueReal
/-! # The calls that the program around the channels makes -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite Prog
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q' → ℕ}
theorem spent_bind_leaves {T : α → Prop} {p : Prog Q' R' α} {f : α → Prog Q' R' β} {m n : ℕ} (hp : p.Spent c m)
    (hl : Leaves T p) (hf : ∀ a, T a → (f a).Spent c n) : (p.bind f).Spent c (m + n) := by
  induction p generalizing m with
  | ret a => exact spent_mono (hf a hl) (Nat.le_add_left _ _)
  | draw d k ih => exact fun b => ih b (hp b) (hl b)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun r => spent_mono (ih r (hp.2 r) (hl r)) (by have := hp.1; omega)⟩
theorem spent_free {p : Prog Q' R' α} {f : α → Prog Q' R' β} {n : ℕ} (hp : p.Spent c 0) (hf : ∀ a, (f a).Spent c n) :
    (p.bind f).Spent c n := Nat.zero_add n ▸ spent_bind hp hf
theorem spent_serve_two {o o' : Q → Bool} {k k' : ℕ} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Spent c (k * (o x).toNat + k' * (o' x).toNat)) {p : Prog Q R α} {m m' : ℕ} (hp : p.Calls o m)
    (hp' : p.Calls o' m') (s : σ) : (p.serve h s).Spent c (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw d f ih => exact fun b => ih b (hp b) (hp' b) s
  | ask x f ih =>
    refine spent_mono (spent_bind (hh x s) fun r => ih r.1 (hp.2 _) (hp'.2 _) r.2) (le_of_eq ?_)
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hp.1; obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le hp'.1
    rw [ha, ha', Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
theorem calls_of_spent {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Spent (fun x => (o x).toNat) n) : p.Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end
variable {τ : Types} [LinearOrder τ.Id] {O α β : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}
  {P : Protocol τ O RO ρ} {c : O ⊕ Core Γ → ℕ} (c0 : ∀ x, c (.inl x) = 0) (bad : τ.Id → Prop)
theorem answer_length (ok : Prop) (e : Γ.Proof) (y t) : (answer ok e y t).2.length ≤ t.length + 1 := by
  cases y <;> simp only [answer] <;> (try split_ifs) <;> simp
theorem inner_length (i ok) (e : Γ.Proof) {p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β} {m : ℕ}
    (hp : p.Calls Sum.isRight m) (t) : Leaves (fun r => r.2.1.length ≤ t.1.length + m) (p.serve (inner bad P i ok e) t) := by
  induction p generalizing m t with
  | ret a => exact Nat.le_add_right _ _
  | draw d f ih => exact fun b => ih b (hp b) t
  | ask x f ih =>
    rcases x with (x | x) | x
    · exact fun r => ih r (hp.2 r) t
    · exact Leaves.bind (P := fun r => r.2.1 = t.1) (Leaves.map _ (Leaves.of_forall (fun _ => rfl) _))
        fun r e => e ▸ ih _ (hp.2 _) _
    · have h1 : 1 ≤ m := hp.1
      have := answer_length ok e x t.1
      exact (ih _ (hp.2 _) _).mono fun r h => by
        have h : r.2.1.length ≤ (answer ok e x t.1).2.length + (m - 1) := h
        omega
include c0
theorem lift_free (p : Prog O RO β) : (lift p : Around O RO Γ β).Spent c 0 := by
  induction p with
  | ret a => trivial
  | draw d f ih => exact ih
  | ask x f ih => exact ⟨(c0 x).le, fun r => by rw [Nat.zero_sub]; exact ih r⟩
theorem inner_free (i ok) (e : Γ.Proof) (p : Prog ((O ⊕ P.Ask) ⊕ Act ρ ρ.V ρ.D) (Two (Two RO P.Ans) (Act.Ans ρ)) β) (t) :
    (p.serve (inner bad P i ok e) t).Spent c 0 := by
  induction p generalizing t with
  | ret a => trivial
  | draw d f ih => exact fun b => ih b t
  | ask x f ih =>
    refine spent_free ?_ fun r => ih _ _
    rcases x with (x | x) | x
    · exact ⟨(c0 x).le, fun _ => trivial⟩
    · exact spent_free (lift_free c0 _) fun _ => trivial
    · trivial
omit c0 in
theorem emits_spent {k : ℕ} (ce : ∀ i n x, c (.inr (.emit i n x)) ≤ k) (i n) (acts : List (Act ρ ρ.V ρ.D)) :
    (acts.mapM fun a => (.ask (.inr (.emit i n a)) .ret : Around O RO Γ Γ.Msg)).Spent c (k * acts.length) := by
  induction acts with
  | nil => trivial
  | cons x xs ih =>
    rw [List.mapM_cons, List.length_cons, Nat.mul_succ, add_comm]
    exact spent_bind (m := k) ⟨ce i n x, fun _ => trivial⟩ fun _ => spent_bind (n := 0) ih fun _ => trivial
theorem around_spent {M : Model P.onBoard} {C : Finset τ.Id} {win : LogGoal P α} {A : Adversary (Real P Γ) α} {n q b : ℕ}
    (B : Budget P Γ A n q b) {h k g : ℕ} (ch : ∀ i e, c (.inr (.hear i e)) ≤ h) (ce : ∀ i n x, c (.inr (.emit i n x)) ≤ k)
    (cg : ∀ a y, c (.inr (.prim a y)) ≤ g * (y matches .G ..).toNat) :
    (around M C win A).Spent c ((h + k * b) * n + g * q) := by
  refine spent_free (lift_free c0 _) fun r => spent_bind (n := 0) (spent_serve_two (fun x s => ?_) (B.steps _) (B.hashes _) _)
    fun _ => lift_free c0 _
  rcases x with x | ⟨i, m, x⟩ | i | ⟨a, x | x⟩
  · exact ⟨(c0 x).trans_le (Nat.zero_le _), fun _ => trivial⟩
  · rw [outer]
    split_ifs
    · intro u
      refine spent_mono (m := h + k * b) ⟨(ch _ _).trans (Nat.le_add_right _ _), fun ok => ?_⟩ (by simp)
      refine spent_mono (m := 0 + k * b) ?_ (by have := ch i (x.elim (fun _ => .none) (·.2)); omega)
      show Spent c (Prog.bind (Prog.serve _ _ _) _) _
      refine spent_bind_leaves (inner_free c0 _ i ok _ _ _) (inner_length _ i ok _ (B.acts _ _ _ _ _) _) fun r l => ?_
      refine spent_mono (m := k * r.2.1.length + 0) (spent_bind (emits_spent ce i m r.2.1) fun _ => trivial) ?_
      exact Nat.mul_le_mul_left k (by simpa using l)
    · trivial
  · trivial
  · rw [outer]
    split_ifs
    · exact spent_free (lift_free c0 _) fun _ => trivial
    · trivial
  · rw [outer]
    split_ifs
    · exact ⟨(cg a x).trans (by cases x <;> simp), fun _ => trivial⟩
    · trivial
omit c0 in
theorem glueBudget (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) :
    GlueBudget M C win A := fun n q b B =>
  ⟨spent_mono (around_spent (fun _ => rfl) B (h := ρ.N) (k := 1) (g := 1) (fun _ _ => le_rfl) (fun _ _ _ => le_rfl)
      fun _ y => by cases y <;> simp [weight]) (le_of_eq (by ring)),
    calls_of_spent (spent_mono (around_spent (fun _ => rfl) B (h := 1) (k := 0) (g := 0) (fun _ _ => le_rfl)
      (fun _ _ _ => le_rfl) fun _ _ => Nat.zero_le _) (le_of_eq (by ring)))⟩
end Common.Channels
