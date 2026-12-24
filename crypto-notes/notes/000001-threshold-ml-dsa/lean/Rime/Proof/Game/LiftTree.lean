import Common.Hops.Game
import Rime.Statement.LiftTrees
import Shared.Games.Base.MeanRime
open Quantum
noncomputable section
namespace Rime.Model.Hosted
open Classical Shared.GamesRime Common Quantum
variable {Q Q' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {S : Regs}

theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (congrArg _ (funext fun r => ih r.1 r.2)).trans (bind_assoc (h x s) _ _).symm
theorem serve_each (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : ∀ (n : ℕ) (f : Fin n → Prog Q R β) (g : Fin n → Prog Q' R' β),
    (∀ i, (f i).serve h s = (·, s) <$> g i) → (each n f).serve h s = (·, s) <$> each n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, e => by
    have ih := serve_each h s n (fun i => f i.succ) (fun i => g i.succ) fun i => e _
    simp only [each, serve_bind, e 0, ih, map_eq_pure_bind, bind_assoc, pure_bind]
    rfl
theorem each_ret : ∀ (n : ℕ) (v : Fin n → β), (each n fun i => (.ret (v i) : Prog Q R β)) = .ret v
  | 0, v => congrArg Prog.ret (Subsingleton.elim _ _)
  | n + 1, v => by
    show (each n fun i => (.ret (v i.succ) : Prog Q R β)) >>= _ = _
    rw [each_ret n fun i => v i.succ]
    exact congrArg Prog.ret (Fin.cons_self_tail v)
theorem every_ret (v : S.X → S.V) : every (fun x => (.ret (v x) : Prog Q R S.V)) = .ret v := by
  unfold every; rw [each_ret _ fun n => v ((Fintype.equivFin S.X).symm n)]
  exact congrArg Prog.ret (funext fun x => by simp)
theorem after_shadow (p : Prog Q R β) (k : β → Quantum.Tree S Q R α) (ψ) : (after p k).shadow ψ = p >>= fun b => (k b).shadow ψ := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem after_caps {o : Q → Bool} {ok} {p : Prog Q R β} {k : β → Quantum.Tree S Q R α} {q d h} (c : Law.Calls o p 0)
    (hk : ∀ b, (k b).Caps o ok q d h) : (after p k).Caps o ok q d h := by
  induction p with
  | ret a => exact hk a
  | draw p f ih => exact fun b hb => ih b (c b hb)
  | ask x f ih =>
    have z : (o x).toNat = 0 := Nat.le_zero.1 c.1
    have c2 := c.2; rw [z] at c2
    exact ⟨z.trans_le (Nat.zero_le _), fun r => by rw [z]; exact ih r (c2 r)⟩

variable (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (fin : α → σ → Prog Q' R' β)
theorem tree_shadow (t : Quantum.Tree S Q R α) : ∀ s ψ, (tree h fin t s).shadow ψ = (t.shadow ψ).serve h s >>= fun r => fin r.1 r.2 := by
  induction t with
  | ret a => exact fun s ψ => (after_shadow ..).trans (bind_pure (fin a s))
  | draw p k ih => exact fun s ψ => congrArg _ (funext fun b => ih b s ψ)
  | ask x k ih =>
    exact fun s ψ => (after_shadow ..).trans
      ((congrArg _ (funext fun r => ih r.1 r.2 ψ)).trans (bind_assoc (h x s) _ _).symm)
  | act m op k ih => exact fun s ψ => congrArg _ (funext fun i => ih i s _)
  | layer l f k ih =>
    intro s ψ
    show _ = (every f >>= fun v => k.shadow (shift l v ψ)).serve h s >>= _
    rw [serve_bind, bind_assoc, tree]
    split_ifs with e
    · have : (every f).serve h s = (·, s) <$> every fun x => Prod.fst <$> (f x).serve h s := by
        unfold every
        rw [map_eq_pure_bind, serve_bind, serve_each h s _ _ (fun n => Prod.fst <$> (f _).serve h s) fun n => e _]
        simp only [map_eq_pure_bind, bind_assoc, pure_bind]
        rfl
      rw [this, map_eq_pure_bind, bind_assoc]
      exact congrArg _ (funext fun v => ih s _)
    · rw [after_shadow]
      refine congrArg _ (funext fun r => ?_)
      show every _ >>= _ = _
      rw [every_ret]; exact ih _ _
theorem tree_caps {o : Q → Bool} {o' : Q' → Bool} {ok ok'}
    (ora : ∀ x s, o x → ∃ z, ∃ m : R' z → R x, o' z ∧ h x s = .ask z fun r => .ret (m r, s))
    (msg : ∀ x s, ¬ o x → Law.Calls o' (h x s) 0) (last : ∀ a s, Law.Calls o' (fin a s) 0)
    (routine : ∀ f s, ok f → Kept h f s ∧ ok' (Prod.fst <$> f.serve h s)) (t : Quantum.Tree S Q R α) :
    ∀ s q d n, t.Caps o ok q d n → (tree h fin t s).Caps o' ok' q d n := by
  induction t with
  | ret a => exact fun s q d n _ => after_caps (last a s) fun _ => trivial
  | draw p k ih => exact fun s q d n c b hb => ih b s q d n (c b hb)
  | ask x k ih =>
    intro s q d n c
    have c2 := c.2
    by_cases e : o x
    · obtain ⟨z, m, e', hz⟩ := ora x s e
      rw [tree, hz]
      have c1 := c.1
      rw [e] at c1 c2
      exact ⟨e'.symm ▸ c1, fun r => e'.symm ▸ ih _ s _ _ _ (c2 _)⟩
    · rw [Bool.not_eq_true] at e
      rw [e] at c2
      exact after_caps (msg x s (by simp [e])) fun r => ih _ _ _ _ _ (c2 _)
  | act m op k ih => exact fun s q d n c => ⟨c.1, fun i => ih i s q d n (c.2 i)⟩
  | layer l f k ih =>
    intro s q d n c
    rw [tree, if_pos fun x => (routine _ s (c.1 x)).1]
    exact ⟨fun x => (routine _ s (c.1 x)).2, c.2.1, c.2.2.1, ih _ _ _ _ c.2.2.2⟩
theorem plain_kept {o : Q → Bool} {o' : Q' → Bool}
    (ora : ∀ x s, o x → ∃ z, ∃ m : R' z → R x, o' z ∧ h x s = .ask z fun r => .ret (m r, s)) (f : Prog Q R γ) (s : σ) :
    ∀ j, Law.Plain o f j → Kept h f s ∧ Law.Plain o' (Prod.fst <$> f.serve h s) j := by
  induction f with
  | ret a => exact fun _ _ => ⟨rfl, trivial⟩
  | draw => exact fun _ c => c.elim
  | ask x k ih =>
    intro j c
    obtain ⟨z, m, e', hz⟩ := ora x s c.1
    have e : (Prog.ask x k).serve h s = .ask z fun r => (k (m r)).serve h s := by rw [Prog.serve, hz]; rfl
    unfold Kept; rw [e]
    exact ⟨congrArg _ (funext fun r => (ih _ _ (c.2.2 _)).1), e', c.2.1, fun r => (ih _ _ (c.2.2 _)).2⟩
theorem pointwise_one {o : Q → Bool} {o' : Q' → Bool}
    (ora : ∀ x s, o x → ∃ z, ∃ m : R' z → R x, o' z ∧ h x s = .ask z fun r => .ret (m r, s)) : Law.Pointwise o o' 1 h :=
  fun x s c => let ⟨z, m, e, hz⟩ := ora x s c; ⟨.ask z fun r => .ret (m r), ⟨e, Nat.one_pos, fun _ => trivial⟩, hz⟩

theorem via_bind (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (f : α → Prog Q R β) :
    (p >>= f).via g = p.via g >>= fun a => (f a).via g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact (congrArg _ (funext ih)).trans (bind_assoc (g x) _ _).symm
theorem via_serve {Q'' : Type} {R'' : Q'' → Type} (g : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R α) :
    ∀ s, (p.serve h s).via g = p.serve (fun x s => (h x s).via g) s := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw p k ih => exact fun s => congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact fun s => (via_bind g (h x s) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem serve_unit (g : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) :
    p.serve (fun x (s : Unit) => (·, s) <$> g x) () = (·, ()) <$> p.via g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show ((·, ()) <$> g x) >>= _ = (·, ()) <$> (g x >>= _)
    rw [map_bind, map_eq_pure_bind, bind_assoc]
    exact congrArg _ (funext ih)
def strip : (c : Q ⊕ Empty) → Prog Q R (Two R Nothing c)
  | .inl x => .ask x .ret | .inr e => e.elim
theorem aside_strip (ν) (p : Prog (Q ⊕ Empty) (Two R Nothing) α) : aside ν p = p.via strip := by
  unfold aside
  generalize (fun _ => none : (z : Empty) → Option (Nothing z)) = T
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    rcases x with x | e
    exacts [congrArg _ (funext ih), e.elim]
theorem calls_via {o : Q → Bool} {o' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)}
    (one : ∀ x, ¬ o x → ∃ z, ∃ m : R' z → R x, ¬ o' z ∧ g x = .ask z fun r => .ret (m r)) {p : Prog Q R α} (c : Law.Calls o p 0) :
    Law.Calls o' (p.via g) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (c b hb)
  | ask x k ih =>
    have e : ¬ o x := fun e => by have := c.1; simp [e] at this
    obtain ⟨z, m, n, hz⟩ := one x e
    rw [Prog.via, hz]
    have c2 := c.2
    rw [Nat.zero_sub] at c2
    exact ⟨by simp [n], fun r => by rw [Nat.zero_sub]; exact ih _ (c2 _)⟩
end Rime.Model.Hosted
