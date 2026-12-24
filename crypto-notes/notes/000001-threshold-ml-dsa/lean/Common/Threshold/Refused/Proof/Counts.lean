import Common.Threshold.Refused.Statement
import Common.Hops.Proof.Basic
import Common.Tools.Same
import Quantum.Proof.BaseServe
/-! # The sieve keeps the counts of calls -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Function Common Common.Threshold
section
variable {Q Q' α β σ σ' : Type} {R : Q → Type} {R' : Q' → Type}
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

end

variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (R : Refusal S) (C : Finset τ.Id)
/-- The sieve's answers. -/
def host (x : Move S) (w : Log S) : Prog (Move S) Move.Reply (x.Reply × Log S) := (M.sieve (α := Unit) R ∅).host x w
theorem run_eq (A : Adversary S α) (y) :
    (M.sieve R C).run A y = Prod.fst <$> (A y).serve (host M R) ⟨y.1, C.toList.map .corrupt⟩ := rfl
/-- An answer passes the move on once, or makes no call. -/
theorem host_calls (o : Move S → Bool) (x w) : Law.Calls o (host M R x w) (o x).toNat := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [host, Model.sieve]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · split_ifs
    exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem run_calls (o : Move S → Bool) {A : Adversary S α} {n y} (u : Law.Calls o (A y) n) :
    Law.Calls o ((M.sieve R C).run A y) n := by
  rw [run_eq]
  exact Law.calls_map.2 (one_mul n ▸ calls_serve (k := 1) (fun x s => by simpa using host_calls M R o x s) u _)
/-- An answer is a value, or the move itself with a function of its reply. -/
theorem host_form (x w) : (∃ v, host M R x w = pure v) ∨ ∃ f, host M R x w = f <$> call x := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩ <;> simp only [host, Model.sieve]
  · exact .inr ⟨_, rfl⟩
  · split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  · split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  · exact .inr ⟨_, rfl⟩
theorem run_calls' (o : Move S → Bool) {A : Adversary S α} {n y} (u : (A y).Calls o n) :
    ((M.sieve R C).run A y).Calls o n := by
  rw [run_eq]
  generalize (⟨y.1, C.toList.map .corrupt⟩ : Log S) = w
  generalize A y = p at u
  induction p generalizing w n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b _ (u b)
  | ask x k ih =>
    show (Prod.fst <$> (host M R x w >>= fun r => (k r.1).serve (host M R) r.2)).Calls o n
    rcases host_form M R x w with ⟨v, e⟩ | ⟨f, e⟩ <;> rw [e]
    · exact (ih _ _ (u.2 _)).mono (Nat.sub_le ..)
    · exact ⟨u.1, fun r => ih _ _ (u.2 _)⟩
theorem counts : Counts := fun τ O α RO S M R C => by
  have pw : Law.Pointwise Move.isOracle Move.isOracle 1 (host M R) := fun x s hx => by
    cases x with
    | oracle z => exact ⟨call (Move.oracle z), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
    | _ => cases hx
  refine ⟨fun A y => ⟨fun o _ => run_calls M R C o, fun o _ => run_calls' M R C o, fun P u => ?_⟩, fun B j q d n u => ⟨⟨u.1, fun y => ?_⟩, fun y => ?_, fun P l y => ?_⟩⟩
  · rw [run_eq]
    exact Hop.leaves_bind (leaves_serve u _ _) fun _ a => a
  · exact caps_serve (h := host M R) (host_calls M R _) (fun f s v => mul_one j ▸ Quantum.plain_served pw v s) (u.2 _) _
  · generalize e : M.sieve (α := α) R C = c
    have pw : Law.Pointwise Move.isOracle Move.isOracle 1 c.host := e ▸ pw
    refine (congrArg (Alike _) (Quantum.shadow_after (c.first y) _ B.start)).mpr ?_
    exact Alike.bind_right _ fun v => Quantum.shadow_serve c.last (u.2 v.1) (fun f w => Quantum.stays_plain pw w) _ _
  · exact leaves_tree (host M R) (l _) _
end Common.Threshold.Refused.Proof
