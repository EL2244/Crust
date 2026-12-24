import HelpedWhiteout.Proof.Base
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.PassOwn
import Common.Tools.Calls
import Common.Hops.Proof.LawComp
/-! # Counts of calls through a layer, from counts of its steps -/
noncomputable section
namespace HelpedWhiteout.Pass
open Common Common.Hop Classical Finset Function
variable {I Q α I' Q' α' I'' Q'' α'' Z Z₀ β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
  {o o₁ o₂ : Q → Bool} {c : Q' → Bool} {a d k k₁ k₂ m m₁ m₂ n : ℕ}

/-! ## Hosts and layers -/
theorem calls_elim {x : Option β} {p : Prog Q R α} {f : β → Prog Q R α} (h : Law.Calls o p n) (h' : ∀ b, Law.Calls o (f b) n) :
    Law.Calls o (x.elim p f) n := by cases x; exacts [h, h' _]
theorem weigh_ite {b : Prop} [Decidable b] {p p' : Prog (Q' ⊕ Z) (Two R' V) α} (h : Weigh c k p n) (h' : Weigh c k p' n) :
    Weigh c k (if b then p else p') n := by split_ifs <;> assumption
theorem calls_draw {l : PMF β} {f : β → Prog Q R α} (h : ∀ b, Law.Calls o (f b) n) : Law.Calls o (sample l >>= f) n := fun b _ => h b
theorem calls_unmarked (p : Prog Q R α) : Law.Calls (fun _ => false) p n := (Prog.Calls.none p n).law
theorem calls_serve₂ {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls c (h x s) (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat)) (p : Prog Q R α) :
    ∀ m₁ m₂ s, Law.Calls o₁ p m₁ → Law.Calls o₂ p m₂ → Law.Calls c (p.serve h s) (k₁ * m₁ + k₂ * m₂) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw l f ih => exact fun _ _ s h₁ h₂ b hb => ih b _ _ s (h₁ b hb) (h₂ b hb)
  | ask x f ih =>
    intro m₁ m₂ s h₁ h₂
    refine calls_le (p := h x s) (hh x s) (fun r => ih r.1 _ _ r.2 (h₁.2 r.1) (h₂.2 r.1)) (le_of_eq ?_)
    rw [add_add_add_comm, ← Nat.mul_add, ← Nat.mul_add, Nat.add_sub_cancel' h₁.1, Nat.add_sub_cancel' h₂.1]
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, Law.Calls c (h x s) (k * (o x).toNat))
    {p : Prog Q R α} (hp : Law.Calls o p m) (s : σ) : Law.Calls c (p.serve h s) (k * m) :=
  calls_serve₂ (o₂ := fun _ => false) (k₂ := 0) hh p m 0 s hp (calls_unmarked p)
theorem calls_aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q' ⊕ Z) (Two R' V) α} (h : Law.Calls (onBelow c) p n) :
    Law.Calls c (aside ν p) n := by
  rw [aside, serve_keeps, Law.calls_map, Law.calls_iff]
  exact spends_down ν (Law.calls_iff.1 h) _
theorem calls_up {p : Prog Q' R' α} (h : Law.Calls c p n) :
    Law.Calls (onBelow c) (p.via fun y => (call (Sum.inl y) : Prog (Q' ⊕ Z) (Two R' V) _)) n := by
  simpa using calls_via (k := 1) (c' := onBelow c) h fun y => calls_call _ (one_mul _).ge
theorem calls_right {p : Prog (Q' ⊕ Z) (Two R' V) β} (h : Law.Calls (onBelow c) p n) :
    Law.Calls (onBelow c) (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw l f ih => exact fun b hb => ih b (h b hb)
  | ask y f ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
variable (L : Layer I R α I' R' α') {A : I → Prog Q R α}
/-- The calls below of a run, for two classes of the adversary's calls. -/
theorem calls_run (first : ∀ i, Law.Calls (onBelow c) (L.first i) a)
    (host : ∀ x s, Law.Calls (onBelow c) (L.host x s) (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat))
    (last : ∀ b s, Law.Calls (onBelow c) (L.last b s) d) (h₁ : ∀ i, Law.Calls o₁ (A i) m₁) (h₂ : ∀ i, Law.Calls o₂ (A i) m₂) (i : I') :
    Law.Calls c (L.run A i) (a + (k₁ * m₁ + k₂ * m₂ + d)) :=
  calls_aside _ (calls_add (first i) fun _ => calls_add (calls_serve₂ host _ _ _ _ (h₁ _) (h₂ _)) fun _ => last ..)
/-- The layer's own calls. -/
theorem own_of {c : Q' ⊕ L.Z → Bool} (first : ∀ i, Law.Calls c (L.first i) a) (host : ∀ x s, ¬ o x → Law.Calls c (L.host x s) k)
    (last : ∀ b s, Law.Calls c (L.last b s) d) (h : Sends o A m) (l : a + (k * m + d) ≤ n) : L.Own o c A n :=
  (Hop.Pass.owns _ _ _ _ _ _ _ _ L o c A m h).2.1 (fun _ j => k * j + d) n
    ⟨fun i => Law.spends_of_calls (first i) (by omega) fun _ _ _ => by omega,
    fun x s j hx => Law.spends_of_calls (host x s hx) (by rw [Nat.mul_succ]; omega) fun _ _ e => by rw [Nat.mul_succ] at e; omega,
    fun b s _ => Law.calls_mono (last b s) (Nat.le_add_left ..)⟩
/-- The code of a layer above, served by this layer. -/
theorem calls_inner (host : ∀ x s, Law.Calls (onBelow c) (L.host x s) (o x).toNat) {p : Prog (Q ⊕ Z) (Two R V) β}
    (h : Law.Calls (onBelow o) p n) (s : L.σ) : Law.Calls (onBelow c) (p.serve (L.inner V) s) n := by
  simpa using calls_serve (k := 1) (c := onBelow c) (h := L.inner V) (fun
    | .inl x, s => by rw [one_mul]; exact calls_right (host x s)
    | .inr z, s => ⟨le_rfl, fun _ => trivial⟩) h s

/-! ## The shared parts of the code -/
variable {G : Setting} {w : ℕ} {hash : Bytes → Prog Q R Out} (hh : ∀ y, Law.Calls o (hash y) k)
include hh
theorem calls_recompute (pk msg s) : Law.Calls o (recompute hash pk msg s) (3 * k) :=
  calls_le (calls_add (hh _) fun _ => calls_add (m := 0) (hh _) fun _ => trivial) (fun _ => calls_add (m := 0) (hh _) fun _ => trivial)
    (by omega)
theorem calls_verified (pk) (f : Output w) : Law.Calls o (verified hash pk f) (7 * w * k) :=
  calls_le (calls_each fun _ => calls_add (calls_recompute hh ..) fun _ => calls_add (m := 0) (hh _) fun _ => trivial)
    (fun _ => calls_add (m := 0) (calls_each fun _ => calls_recompute hh ..) fun _ => trivial)
    (by have := Nat.mul_le_mul_right (7 * k) f.few; nlinarith)
theorem calls_challenged {com : Label G → Seed → Prog Q R (Dig × Pad G.b)} (hc : ∀ x sd, Law.Calls o (com x sd) 0) (A S rq sd) :
    Law.Calls o (challenged A hash com S rq sd) (2 * k) :=
  calls_le (calls_row _ fun _ => hc ..) (fun _ => calls_ite (Law.calls_map.2 (calls_add (hh _) fun _ =>
    calls_add (m := 0) (hh _) fun _ => trivial)) trivial) (by omega)
omit hh
variable {cell : (x : Cell G) → Prog Q R x.Ans} (hc : ∀ x, Law.Calls o (cell x) 0)
include hc
theorem calls_handsOut (x S) : Law.Calls o (handsOut cell x S) 0 := Law.calls_map.2 (calls_row (k := 0) _ fun _ => hc _)
theorem calls_handsIn (J S i rq ct) : Law.Calls o (handsIn cell J S i rq ct) 0 :=
  calls_add (m := 0) (calls_row (k := 0) _ fun _ => hc _) fun _ => calls_add (m := 0) (calls_row (k := 0) _ fun _ => hc _) fun _ => trivial
end HelpedWhiteout.Pass
