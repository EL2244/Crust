import Quantum.Statement.Unrolled
import Common.Prog
import Common.Oracle
/-! # Unroll, part two: a routine read from the codes of its answers -/
noncomputable section
namespace Quantum.Unrolled
open Classical Common
variable {Q α β σ V : Type} {R : Q → Type} {S : Regs}

theorem law_bind (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R β) (f : β → Prog Q R α) (t : σ) :
    lawWith h (p >>= f) t = (lawWith h p t).bind fun r => lawWith h (f r.1) r.2 := by
  induction p generalizing t with
  | ret a => exact (PMF.pure_bind (a, t) fun r => lawWith h (f r.1) r.2).symm
  | draw p k ih => exact (congrArg p.bind (funext fun b => ih b t)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact (congrArg (h x t).bind (funext fun r => ih r.1 r.2)).trans (PMF.bind_bind _ _ _).symm
theorem law_each (h : (x : Q) → σ → PMF (R x × σ)) (t : σ) : ∀ (n : ℕ) (f : Fin n → Prog Q R β) (v : Fin n → β),
    (∀ i, lawWith h (f i) t = .pure (v i, t)) → lawWith h (each n f) t = .pure (v, t)
  | 0, _, v, _ => congrArg (fun w => PMF.pure (w, t)) (funext fun i => i.elim0)
  | n + 1, f, v, hv => by
    have e := law_each h t n (fun i => f i.succ) (fun i => v i.succ) fun i => hv i.succ
    show lawWith h (f 0 >>= fun a => each n (fun i => f i.succ) >>= fun w => pure (Fin.cons a w : Fin (n + 1) → β)) t = _
    rw [law_bind, hv 0, PMF.pure_bind, law_bind, e, PMF.pure_bind]
    exact congrArg (fun w => PMF.pure (w, t)) (Fin.cons_self_tail v)
/-- A layer whose routines have sure values adds these values. -/
theorem law_layer (h : (x : Q) → σ → PMF (R x × σ)) (t : σ) (l : Finset (Fin S.K)) (f : S.X → Prog Q R S.V)
    (k : Tree S Q R α) (ψ : S.Basis → ℂ) (v : S.X → S.V) (hv : ∀ x, lawWith h (f x) t = .pure (v x, t)) :
    lawWith h ((Tree.layer l f k).shadow ψ) t = lawWith h (k.shadow (shift l v ψ)) t := by
  have e := law_each h t _ (fun n => f ((Fintype.equivFin S.X).symm n)) (fun n => v ((Fintype.equivFin S.X).symm n))
    fun n => hv _
  show lawWith h ((each _ (fun n => f ((Fintype.equivFin S.X).symm n)) >>= fun w =>
    pure fun x => w (Fintype.equivFin S.X x)) >>= fun v => k.shadow (shift l v ψ)) t = _
  rw [law_bind, law_bind, e, PMF.pure_bind]
  show (PMF.pure _).bind _ = _
  simp only [PMF.pure_bind, Equiv.symm_apply_apply]

variable (o : Q → Bool) (enc : (x : Q) → R x → V) (x₀ : Q)
variable {o x₀}
theorem point_marked (h₀ : o x₀) (p : Prog Q R β) : o (point o x₀ p) := by
  cases p with
  | ask x k => by_cases h : o x <;> simp [point, h, h₀]
  | _ => exact h₀
theorem walk_congr (p : Prog Q R β) {w w' : ℕ → V} {m : ℕ} (h : ∀ n < m, w n = w' n) : walk enc p w m = walk enc p w' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [walk, walk, ih fun n hn => h n (Nat.lt_succ_of_lt hn), h m (Nat.lt_succ_self m)]
theorem walk_ret (b : β) (w : ℕ → V) (m : ℕ) : walk enc (.ret b : Prog Q R β) w m = .ret b := by
  induction m with
  | zero => rfl
  | succ m ih => rw [walk, ih]; rfl

/-- u gives the code of the host's present answer at each marked point. -/
def Codes (o : Q → Bool) (h : (x : Q) → σ → PMF (R x × σ)) (t : σ) (u : Q → V) : Prop :=
  ∀ x, o x → ∃ r, h x t = .pure (r, t) ∧ enc x r = u x
theorem exists_codes [Zero V] {h : (x : Q) → σ → PMF (R x × σ)} (hs : Still o h) (t : σ) : ∃ u, Codes enc o h t u :=
  ⟨fun x => if hx : o x then enc x (hs x t hx).choose else 0, fun x hx =>
    ⟨_, (hs x t hx).choose_spec, by simp [hx]⟩⟩
/-- The rest of a routine after m true answers. -/
def along (o : Q → Bool) (x₀ : Q) (u : Q → V) (p : Prog Q R β) : ℕ → Prog Q R β
  | 0 => p
  | m + 1 => onward enc (along o x₀ u p m) (u (point o x₀ (along o x₀ u p m)))
theorem walk_along {u : Q → V} (p : Prog Q R β) {w : ℕ → V} {m : ℕ}
    (h : ∀ n < m, w n = u (point o x₀ (along enc o x₀ u p n))) : walk enc p w m = along enc o x₀ u p m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [walk, along, ih fun n hn => h n (Nat.lt_succ_of_lt hn), h m (Nat.lt_succ_self m)]
variable {enc} {h : (x : Q) → σ → PMF (R x × σ)} {t : σ} {u : Q → V}
theorem law_once (hu : Codes enc o h t u) {x : Q} (hx : o x) :
    lawWith h (.ask x fun r => .ret (enc x r) : Prog Q R V) t = .pure (u x, t) := by
  obtain ⟨r, e, e'⟩ := hu x hx
  simp only [lawWith, e, PMF.pure_bind, e']
theorem onward_true (hi : ∀ x, o x → Function.Injective (enc x)) (hu : Codes enc o h t u) {p : Prog Q R β} {n : ℕ}
    (hp : Law.Plain o p n) : Law.Plain o (onward enc p (u (point o x₀ p))) (n - 1) ∧
      lawWith h (onward enc p (u (point o x₀ p))) t = lawWith h p t := by
  cases p with
  | ret b => exact ⟨trivial, rfl⟩
  | draw p k => exact hp.elim
  | ask x k =>
    obtain ⟨hx, _, hk⟩ := hp
    obtain ⟨r, e, e'⟩ := hu x hx
    have ex : ∃ r, enc x r = u x := ⟨r, e'⟩
    have c : ex.choose = r := hi x hx (ex.choose_spec.trans e'.symm)
    have : onward enc (.ask x k) (u (point o x₀ (.ask x k))) = k r := by
      simp only [point, hx, if_true, onward, ex, dite_true, c]
    rw [this]
    exact ⟨hk r, by simp only [lawWith, e, PMF.pure_bind]⟩
theorem along_true (hi : ∀ x, o x → Function.Injective (enc x)) (hu : Codes enc o h t u) {p : Prog Q R β} {j : ℕ}
    (hp : Law.Plain o p j) (m : ℕ) : Law.Plain o (along enc o x₀ u p m) (j - m) ∧
      lawWith h (along enc o x₀ u p m) t = lawWith h p t := by
  induction m with
  | zero => exact ⟨hp, rfl⟩
  | succ m ih => exact ⟨(onward_true hi hu ih.1).1, (onward_true hi hu ih.1).2.trans ih.2⟩
/-- After j true answers a routine of at most j calls has ended with its value. -/
theorem law_routine [Zero β] (hi : ∀ x, o x → Function.Injective (enc x)) (hu : Codes enc o h t u) {p : Prog Q R β} {j : ℕ}
    (hp : Law.Plain o p j) : lawWith h p t = .pure (out (along enc o x₀ u p j), t) := by
  obtain ⟨a, b⟩ := along_true (x₀ := x₀) hi hu hp j
  rw [← b]
  generalize along enc o x₀ u p j = r at a
  cases r with
  | ret b => rfl
  | draw p k => exact a.elim
  | ask x k => exact absurd a.2.1 (by simp)
end Quantum.Unrolled
