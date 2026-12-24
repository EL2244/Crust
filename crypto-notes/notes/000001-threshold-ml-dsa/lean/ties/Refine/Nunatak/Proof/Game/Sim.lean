import Refine.Nunatak.Proof.Notes
import Refine.Nunatak.Statement.Game
import Common.Tools.Law
import Common.Tools.Calls
/-! # Two runs with the same draws until a bad event, and what the programs of Statement.Wire keep -/
noncomputable section
namespace Refine.Nunatak.Code
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

variable {α β α' β' : Type}
/-- The two programs draw the same values and end related, or the second ends bad. -/
inductive Sim (R : α → β → Prop) (Bad : β → Prop) : world.Prog α → world.Prog β → Prop
  | ret {a b} : R a b → Sim R Bad (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ x, Sim R Bad (k x) (k' x)) → Sim R Bad (.draw p k) (.draw p k')
  | bad {p q} : Leaves Bad q → Sim R Bad p q
theorem leaves_bind {Q : Type} {S : Q → Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q S α} {f : α → Prog Q S β}
    (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {Q : Type} {S : Q → Type} {P P' : α → Prop} {p : Prog Q S α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by simpa using leaves_bind (f := pure) h i
theorem leaves_true {Q : Type} {S : Q → Type} (p : Prog Q S α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {Q : Type} {S : Q → Type} {P : β → Prop} {p : Prog Q S α} {f : α → β} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := by rw [← bind_pure_comp]; exact leaves_bind h fun _ x => x
theorem leaves_serve {Q Q' σ : Type} {S : Q → Type} {S' : Q' → Type} {P : α → Prop} {p : Prog Q S α} (h : Leaves P p)
    (g : (x : Q) → σ → Prog Q' S' (S x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (h r.1) r.2
/-- An invariant of the host holds at the end of a run. -/
theorem leaves_serve_inv {Q Q' σ : Type} {S : Q → Type} {S' : Q' → Type} {I : σ → Prop}
    {g : (x : Q) → σ → Prog Q' S' (S x × σ)} (hg : ∀ x s, I s → Leaves (fun r => I r.2) (g x s)) (p : Prog Q S α) {s : σ}
    (h : I s) : Leaves (fun r => I r.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b h
  | ask x k ih => exact leaves_bind (hg x s h) fun r hr => ih r.1 hr
theorem Sim.bind {R : α → β → Prop} {R' : α' → β' → Prop} {Bad Bad'} {p q} (h : Sim R Bad p q) {f : α → world.Prog α'}
    {g : β → world.Prog β'} (ok : ∀ a b, R a b → Sim R' Bad' (f a) (g b)) (stay : ∀ b, Bad b → Leaves Bad' (g b)) :
    Sim R' Bad' (p >>= f) (q >>= g) := by
  induction h with
  | ret r => exact ok _ _ r
  | draw l _ ih => exact .draw l ih
  | bad b => exact .bad (leaves_bind b stay)
theorem Sim.refl {P : α → Prop} {Bad} {p : world.Prog α} (h : Leaves P p) : Sim (fun a b => a = b ∧ P a) Bad p p := by
  induction p with
  | ret a => exact .ret ⟨rfl, h⟩
  | draw l k ih => exact .draw l fun x => ih x (h x)
  | ask x k ih => exact x.elim
/-- The chance of a true result. -/
def odds (p : world.Prog Prop) : ENNReal := world.env.law p True
theorem odds_ret (E : α → Prop) (a : α) : odds (E <$> (.ret a : world.Prog α)) = PMF.pure (E a) True :=
  congrArg (· True) (law_pure (E a))
theorem odds_draw {γ : Type} (E : α → Prop) (l : PMF γ) (k : γ → world.Prog α) :
    odds (E <$> (.draw l k : world.Prog α)) = ∑' x, l x * odds (E <$> k x) :=
  (congrArg (· True) (Env.law_sample_seq world.env l fun x => E <$> k x)).trans (PMF.bind_apply _ _ _)
theorem odds_of_leaves {p : world.Prog α} {E : α → Prop} (h : Leaves E p) : odds (E <$> p) = 1 := by
  induction p with
  | ret a => rw [odds_ret, eq_true (show E a from h)]; simp
  | draw l k ih => rw [odds_draw]; simp only [fun b => ih b (h b), mul_one, PMF.tsum_coe]
  | ask x k ih => exact x.elim
theorem odds_of_never {p : world.Prog α} {E : α → Prop} (h : Leaves (¬ E ·) p) : odds (E <$> p) = 0 := by
  induction p with
  | ret a => rw [odds_ret, eq_false (show ¬ E a from h)]; simp
  | draw l k ih => rw [odds_draw]; simp only [fun b => ih b (h b), mul_zero, tsum_zero]
  | ask x k ih => exact x.elim
theorem Sim.odds_le {R : α → β → Prop} {Bad} {p q} (h : Sim R Bad p q) {E : α → Prop} {F : β → Prop}
    (i : ∀ a b, R a b → E a → F b) : odds (E <$> p) ≤ odds ((fun b => F b ∨ Bad b) <$> q) := by
  induction h with
  | @ret a b r =>
    rw [odds_ret, odds_ret]
    by_cases e : E a
    · rw [eq_true e, eq_true (Or.inl (i a b r e) : F b ∨ Bad b)]
    · rw [eq_false e]; simp
  | draw l _ ih => rw [odds_draw, odds_draw]; exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x) _
  | bad b => rw [odds_of_leaves (leaves_mono b fun _ => .inr)]; exact PMF.coe_le_one _ _
theorem Sim.pr_le {R : α → β → Prop} {Bad} {p q} (h : Sim R Bad p q) {E : α → Prop} {F : β → Prop}
    (i : ∀ a b, R a b → E a → F b) : world.Pr (E <$> p) ≤ world.Pr (F <$> q) + world.Pr (Bad <$> q) :=
  (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (h.odds_le i)).trans (Env.pr_le_add_of_imp _ q fun _ _ x => x)
theorem pr_zero {p : world.Prog α} {E : α → Prop} (h : Leaves (¬ E ·) p) : world.Pr (E <$> p) = 0 :=
  (congrArg ENNReal.toReal (odds_of_never h)).trans rfl

/-! ## A calculus for all runs of a program of Statement.Wire -/

/-- The signing requests, if they are counted. -/
def marked (cnt : Bool) (x : world.Q ⊕ Protocol.Ask etaMac) : Bool := cnt && Sum.elim (fun _ => false) Ask.isRequest x
variable {cnt : Bool}
/-- On each path the program makes at most n marked asks, and its result meets P with the count that is left. -/
def Spends (cnt : Bool) : Below α → ℕ → (α → ℕ → Prop) → Prop
  | .ret a, n, P => P a n
  | .draw _ k, n, P => ∀ b, Spends cnt (k b) n P
  | .ask x k, n, P => (marked cnt x).toNat ≤ n ∧ ∀ r, Spends cnt (k r) (n - (marked cnt x).toNat) P
theorem Spends.bind {p : Below α} {f : α → Below β} {n P Q} (h : Spends cnt p n P) (hf : ∀ a m, P a m → Spends cnt (f a) m Q) :
    Spends cnt (p >>= f) n Q := by
  induction p generalizing n with
  | ret a => exact hf a n h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Spends.calls {p : Below α} {n P} (h : Spends true p n P) : p.Calls (Sum.elim (fun _ => false) Ask.isRequest) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Spends.leaves {p : Below α} {n} {P : α → Prop} (h : Spends cnt p n fun a _ => P a) : Leaves P p := by
  induction p generalizing n with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h.2 r)
/-- From notes and a count that meet I, the program ends with notes and a count that meet J. -/
def Keeps (cnt : Bool) (I J : Notes → ℕ → Prop) (prog : Run α) : Prop :=
  ∀ N n, I N n → Spends cnt (prog.run.run N) n fun r m => J r.2 m
variable {I J L : Notes → ℕ → Prop}
theorem Keeps.pure (a : α) : Keeps cnt I I (pure a) := fun _ _ h => h
theorem Keeps.throw (e : Abort) : Keeps cnt I I (throw e : Run α) := fun _ _ h => h
theorem Keeps.throw_bind (e : Abort) (f : α → Run β) : Keeps cnt I I (MonadExcept.throw e >>= f) := fun _ _ h => h
theorem Keeps.get : Keeps cnt I I (get : Run Notes) := fun _ _ h => h
theorem Keeps.me (p : Party) : Keeps cnt I I (me p) := fun _ _ h => h
theorem Keeps.index (p : Party) (t : ℕ) : Keeps cnt I I (index p t) := fun _ _ h => h
theorem Keeps.modify {f : Notes → Notes} (h : ∀ N n, I N n → J (f N) n) : Keeps cnt I J (modify f : Run PUnit) := h
theorem Keeps.mono {x : Run α} (h : Keeps cnt I J x) {I' J' : Notes → ℕ → Prop} (a : ∀ N n, I' N n → I N n)
    (b : ∀ N n, J N n → J' N n) : Keeps cnt I' J' x := fun N n i => by
  simpa using (h N n (a N n i)).bind (f := Pure.pure) (Q := fun r m => J' r.2 m) fun r m j => b _ _ j
theorem Keeps.bind' {x : Run α} {f : α → Run β} (h : Keeps cnt I J x) (hf : ∀ a, Keeps cnt J L (f a)) (e : ∀ N n, J N n → L N n) :
    Keeps cnt I L (x >>= f) := fun N n i => by
  rw [ex_bind]
  refine (h N n i).bind fun r m j => ?_
  rcases r with ⟨_ | a, N'⟩
  exacts [e _ _ j, hf a N' m j]
theorem Keeps.bind {x : Run α} {f : α → Run β} (h : Keeps cnt I I x) (hf : ∀ a, Keeps cnt I I (f a)) : Keeps cnt I I (x >>= f) :=
  h.bind' hf fun _ _ => id
/-- A step that reads the notes may use what it read. -/
theorem Keeps.read {f : Notes → Run β} (hf : ∀ N₀, Keeps cnt (fun N n => N = N₀ ∧ I N n) J (f N₀)) : Keeps cnt I J (MonadState.get >>= f) :=
  fun N n i => hf N N n ⟨rfl, i⟩
theorem Keeps.readMe {p : Party} {f : Note → Run β} (hf : ∀ n₀, Keeps cnt (fun N n => N.party p = n₀ ∧ I N n) J (f n₀)) :
    Keeps cnt I J (Wire.me p >>= f) := fun N n i => hf _ N n ⟨rfl, i⟩
theorem Keeps.tryCatch {x : Run α} {f : Abort → Run α} (h : Keeps cnt I I x) (hf : ∀ e, Keeps cnt I I (f e)) :
    Keeps cnt I I (tryCatch x f) := fun N n i => by
  show Spends cnt ((x.run.run N) >>= _) n _
  refine (h N n i).bind fun r m j => ?_
  rcases r with ⟨e | a, N'⟩
  exacts [hf e N' m j, j]
theorem Keeps.ask {x : Protocol.Ask etaMac} (h : x.isRequest = false) : Keeps cnt I I (ask x) := fun N n i =>
  ⟨by simp [marked, h], fun r => show I N (n - (cnt && x.isRequest).toNat) by simpa [h] using i⟩
/-- One unit of the count is set aside. -/
def Aside (cnt : Bool) (I : Notes → ℕ → Prop) (N : Notes) (n : ℕ) : Prop := cnt.toNat ≤ n ∧ I N (n - cnt.toNat)
theorem Keeps.request (x : Protocol.Ask etaMac) (h : x.isRequest = true) : Keeps cnt (Aside cnt I) I (Wire.ask x) :=
  fun N n i => ⟨by simpa [marked, h] using i.1, fun r => show I N (n - (cnt && x.isRequest).toNat) by simpa [h] using i.2⟩
theorem Keeps.mapM {f : α → Run β} (l : List α) (h : ∀ a, Keeps cnt I I (f a)) : Keeps cnt I I (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure _
theorem Keeps.forM {f : α → Run PUnit} (l : List α) (h : ∀ a, Keeps cnt I I (f a)) : Keeps cnt I I (l.forM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => exact (h a).bind fun _ => ih

end Refine.Nunatak.Code
