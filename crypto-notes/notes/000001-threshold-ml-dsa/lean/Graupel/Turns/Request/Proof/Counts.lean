import Graupel.Turns.Request.Statement.Rule
import Common.Hops.Proof.Basic
import Common.Tools.Same
import Quantum.Proof.BaseServe
/-! # Counts of calls under code that passes oracle calls on, and two hosts that move in step -/
noncomputable section
namespace Graupel.OnRequest
open Classical Function Common Common.Threshold
variable {Q Q' α β σ σ' : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## Hosts in step -/
/-- Two hosts give the same answers and keep a relation between their states. -/
def InStep (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (h' : (x : Q) → σ' → Prog Q' R' (R x × σ')) (β : Type)
    (I : σ → σ' → Prop) : Prop := ∀ x s s' (κ : R x × σ → Prog Q' R' β) (κ' : R x × σ' → Prog Q' R' β), I s s' →
  (∀ r t t', I t t' → (κ (r, t)).Same (κ' (r, t'))) → (h x s >>= κ).Same (h' x s' >>= κ')
theorem InStep.serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')} {I}
    (e : InStep h h' β I) (p : Prog Q R α) {s s'} (i : I s s') {φ : α × σ → Prog Q' R' β} {φ' : α × σ' → Prog Q' R' β}
    (u : ∀ a t t', I t t' → (φ (a, t)).Same (φ' (a, t'))) : (p.serve h s >>= φ).Same (p.serve h' s' >>= φ') := by
  induction p using Prog.induction_do generalizing s s' with
  | hp a => exact u a s s' i
  | hs γ l k ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact .right _ fun b => ih b i
  | hc x k ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact e x s s' _ _ i fun r t t' j => ih r j

/-! ## Counts -/
theorem calls_serve {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {k n : ℕ}
    (u : ∀ x s, Law.Calls c' (h x s) (k * (c x).toNat)) {p : Prog Q R α} (v : Law.Calls c p n) (s : σ) :
    Law.Calls c' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (v b hb) s
  | ask x f ih =>
    refine Hop.calls_le (p := h x s) (u x s) (fun y => ih y.1 (v.2 y.1) y.2) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' v.1]
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b) s
  | ask x k ih => exact Hop.leaves_bind (p := h x s) (Hop.leaves_true _) fun r _ => ih r.1 (u r.1) r.2
theorem calls_mapM {ι : Type} {c : Q → Bool} {f : ι → Prog Q R α} {k : ℕ} (h : ∀ i, Law.Calls c (f i) k) (l : List ι) :
    Law.Calls c (l.mapM f) (l.length * k) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Hop.calls_le (h i) (fun _ => Hop.calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
theorem caps_serve {S : Quantum.Regs} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {ok ok'}
    (u : ∀ x s, Law.Calls o' (h x s) (o x).toNat) (hok : ∀ f s, ok f → ok' (Prod.fst <$> f.serve h s))
    {t : Quantum.Tree S Q R α} {q d n} (ht : t.Caps o ok q d n) (s : σ) :
    (t.serve h (fun a _ => pure a) s).Caps o' ok' q d n := by
  induction t generalizing s q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb) s
  | ask x k ih =>
    exact Quantum.caps_after.2 (Law.spends_of_calls (u x s) ht.1 fun r m l =>
      (ih r.1 (ht.2 r.1) r.2).mono (fun _ e => e) le_rfl le_rfl l)
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i) s⟩
  | layer l f k ih => exact ⟨fun x => hok _ s (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2 s⟩
theorem leaves_of_bind {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P (p >>= f)) :
    Leaves (fun a => Leaves P (f a)) p := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
/-- Each result of the second program is a result of the first. -/
def Among (p : Prog Q R α) (p' : Prog Q' R' α) : Prop := ∀ P, Leaves P p → Leaves P p'
theorem among_each {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' α} (h : ∀ i, Among (f i) (f' i)) :
    Among (each n f) (each n f') := by
  induction n with
  | zero => exact fun _ u => u
  | succ n ih =>
    exact fun P u => Hop.leaves_bind (h 0 _ (leaves_of_bind u)) fun a v =>
      Hop.leaves_bind (ih (fun i => h i.succ) _ (leaves_of_bind v)) fun _ w => w
theorem leaves_tree {S : Quantum.Regs} {P : α → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {t : Quantum.Tree S Q R α} {ψ}
    (u : Leaves P (t.shadow ψ)) (s : σ) : Leaves P ((t.serve h (fun a _ => pure a) s).shadow ψ) := by
  induction t generalizing ψ s with
  | ret a => exact u
  | draw p k ih => exact fun b => ih b (u b) s
  | ask x k ih =>
    rw [Quantum.Tree.serve, Quantum.shadow_after]
    exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (u r.1) r.2
  | act m op k ih => exact fun o => ih o (u o) s
  | layer l f k ih =>
    refine Hop.leaves_bind (Hop.leaves_bind (among_each (fun i P v => ?_) _ (leaves_of_bind (leaves_of_bind u))) fun _ v => v)
      fun v w => ih w s
    exact Hop.leaves_bind (leaves_serve v h s) fun _ w => w

variable {τ : Types} {O : Type} {RO : O → Type} {S S' : Scheme τ O RO} {c : Rule.Around S' S α}
/-- The code makes no call before or after the adversary's run, passes oracle calls on, and answers a message with no
oracle call. -/
structure Passes (c : Rule.Around S' S α) : Prop where
  first : ∀ y, ∃ v, c.first y = pure v
  last : c.last = fun a _ => pure a
  oracle : ∀ z s, c.host (.oracle z) s = (·, s) <$> call (Move.oracle z)
  quiet : ∀ x s, x.isOracle = false → Law.Calls Move.isOracle (c.host x s) 0
theorem Passes.calls (h : Passes c) (x s) : Law.Calls Move.isOracle (c.host x s) x.isOracle.toNat := by
  cases x with
  | oracle z => rw [h.oracle]; exact Law.calls_map.2 (Hop.calls_one _)
  | _ => exact h.quiet _ s rfl
theorem Passes.run (h : Passes c) (y) : ∃ v : _ × c.σ, c.first y = pure v ∧
    ∀ A, c.run A y = Prod.fst <$> (A v.1).serve c.host v.2 := by
  obtain ⟨v, e⟩ := h.first y
  exact ⟨v, e, fun A => by rw [Quantum.Code.run, e, h.last]; rfl⟩
theorem Passes.counts (h : Passes c) {k : ℕ} (few : ∀ x s, x.isOracle = false → Law.Calls (!Move.isOracle ·) (c.host x s) k) :
    Counts c k := fun A n P => by
  refine ⟨fun u y => ?_, fun u y => ?_, fun u y => ?_⟩ <;> obtain ⟨v, -, e⟩ := h.run y <;> rw [e]
  · exact Law.calls_map.2 (Law.calls_mono (calls_serve (k := 1) (fun x s => by simpa using h.calls x s) (u _) _) (by omega))
  · refine Law.calls_map.2 (calls_serve (fun x s => ?_) (u _) _)
    cases x with
    | oracle z => rw [h.oracle]; exact Law.calls_map.2 ⟨le_rfl, fun _ => trivial⟩
    | _ => exact (mul_one k).symm ▸ few _ s rfl
  · exact Hop.leaves_bind (leaves_serve (u _) _ _) fun _ a => a
theorem Passes.lifts (h : Passes c) : Lifts c := fun B j q d n u => by
  have pw : Law.Pointwise Move.isOracle Move.isOracle 1 c.host := fun x s hx => by
    cases x with
    | oracle z => exact ⟨call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, h.oracle z s⟩
    | _ => cases hx
  refine ⟨⟨u.1, fun y => ?_⟩, fun y => ?_, fun P l y => ?_⟩
  · obtain ⟨v, e⟩ := h.first y
    simp only [Quantum.Attacker.inside, e, h.last]
    exact caps_serve h.calls (fun f s v => mul_one j ▸ Quantum.plain_served pw v s) (u.2 _) _
  · refine (congrArg (Alike _) (Quantum.shadow_after (c.first y) _ B.start)).mpr ?_
    exact Alike.bind_right _ fun v => Quantum.shadow_serve c.last (u.2 v.1) (fun f w => Quantum.stays_plain pw w) _ _
  · obtain ⟨v, e⟩ := h.first y
    simp only [Quantum.Attacker.shadow, Quantum.Attacker.inside, e, h.last]
    exact leaves_tree _ (l _) _
end Graupel.OnRequest
