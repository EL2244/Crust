import LargeTables.Proof.Many.Defs

/-! # Rules for the chance of an event -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}

variable {x : PU F k α} {T : Tab (UV F k)}
theorem val_seq (x : PU F k α) (K : α → PU F k Prop) (T) : val (x >>= K) T = mean (lawWith (ro lawU) x T) fun r => val (K r.1) r.2 :=
  mean_lawWith_seq ..
theorem val_sample (l : PMF α) (K : α → PU F k Prop) (T) : val (sample l >>= K) T = mean l fun a => val (K a) T :=
  mean_lawWith_sample_seq ..
theorem val_mono (x : PU F k α) {K K' : α → PU F k Prop} (T) (h : ∀ r ∈ (lawWith (ro lawU) x T).support, val (K r.1) r.2 ≤ val (K' r.1) r.2) :
    val (x >>= K) T ≤ val (x >>= K') T := by
  rw [val_seq, val_seq]; exact mean_mono _ h
/-- A call whose answer is not read changes nothing. -/
theorem val_extra (z : U F k) (y : PU F k Prop) (T) : val y T = mean (ro lawU z T) fun r => val y r.2 := by
  rcases h : T z with _ | v
  · rw [ro_none _ h, mean_map]; exact ro_early lawU z y T h fun _ _ _ => rfl
  · rw [ro_some _ h, mean_pure]
def Grows (T T' : Tab (UV F k)) : Prop := ∀ z a, T z = some a → T' z = some a
theorem grows_ro (z : U F k) (T) : ∀ r ∈ (ro lawU z T).support, Grows T r.2 ∧ r.2 z = some r.1 := by
  intro r hr
  rcases h : T z with _ | v
  · rw [ro_none _ h, PMF.support_map] at hr
    obtain ⟨v, -, rfl⟩ := hr
    refine ⟨fun y a e => ?_, update_self z (some v) T⟩
    by_cases hy : y = z
    · subst hy; rw [h] at e; cases e
    · exact (update_of_ne hy ..).trans e
  · rw [ro_some _ h, PMF.support_pure] at hr
    cases hr; exact ⟨fun _ _ e => e, h⟩
theorem grows_run (x : PU F k α) (T) : ∀ r ∈ (lawWith (ro lawU) x T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun z s h r hr y a e => (grows_ro z s r hr).1 y a (h y a e)) x fun _ _ e => e
/-- A program with no draw gives the same value again. -/
theorem again (x : PU F k α) (hx : NoDraw x) (T) : ∀ r ∈ (lawWith (ro lawU) x T).support, ∀ T', Grows r.2 T' → lawWith (ro lawU) x T' = .pure (r.1, T') := by
  induction x generalizing T with
  | ret a => intro r hr T' _; cases (mem_lawWith_pure ..).1 hr; rfl
  | draw => exact hx.elim
  | ask z f ih =>
    intro r hr T' g
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have e : T' z = some a.1 := g _ _ (grows_run _ _ r hr _ _ (grows_ro z T a ha).2)
    rw [lawWith, ro_some _ e, PMF.pure_bind]
    exact ih a.1 (hx _) a.2 r hr T' g
theorem noDraw_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (z : Q) → Q') (e : ∀ z, R' (g z) → R z) (x : Prog Q R α) (hx : NoDraw x) :
    NoDraw (x.via fun z => Prog.ask (R := R') (g z) fun a => .ret (e z a)) := by
  induction x with
  | ret a => trivial
  | draw => exact hx.elim
  | ask z f ih => exact fun a => ih _ (hx _)
theorem noDraw_descend {G : Setting} (l : List G.Pub) (r : ℕ) (g : G.Dg) : NoDraw (descend l r g) := by
  induction l generalizing r g with
  | nil => trivial
  | cons e l ih => exact fun a => ih ..
/-- The hash H' among all oracles. -/
def primed (x : F.setting.Code α) : PU F k α := up (onPrime x)
theorem primed_noDraw (x : F.setting.Code α) (hx : NoDraw x) : NoDraw (primed (k := k) x) := by
  rw [primed, up, onPrime, via_via]
  simp only [via_call]
  exact noDraw_via (fun z => .inl (.inl (.inl (.inl (.inl z))))) (R' := UV F k) (fun _ a => a) x hx
@[simp] theorem primed_bind (x : F.setting.Code α) (f : α → F.setting.Code β) : primed (k := k) (x >>= f) = primed x >>= fun a => primed (f a) := by
  simp only [primed, up, onPrime, via_bind]
@[simp] theorem primed_map (x : F.setting.Code α) (f : α → β) : primed (k := k) (f <$> x) = f <$> primed x := by simp only [primed, up, onPrime, via_map]
@[simp] theorem primed_pure (a : α) : primed (F := F) (k := k) (pure a) = pure a := rfl
@[simp] theorem primed_sample (l : PMF α) : primed (F := F) (k := k) (sample l) = sample l := rfl
theorem primed_ite (c : Prop) [Decidable c] (x y : F.setting.Code α) : primed (k := k) (if c then x else y) = if c then primed x else primed y := apply_ite ..

variable {X i}
theorem Below.same {A : Type} (x : PU F k α) {f : α → PU F k (A × F.Homes k × F.setting.Func)} {g : α → PU F k (A × Right F k)}
    (h : ∀ a, Below X i (f a) (g a)) : Below X i (x >>= f) (x >>= g) := fun K K' e T => by
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]; exact val_mono x T fun r _ => h r.1 K K' e r.2
theorem Below.pure {A : Type} {a : A} {l r} (h : Rel X i l r) : Below X i (pure (a, l)) (pure (a, r)) := fun _ _ e T => e a l r h T
theorem Below.map {A : Type} (x : PU F k α) {f : α → A × F.Homes k × F.setting.Func} {g : α → A × Right F k}
    (h : ∀ a, (f a).1 = (g a).1 ∧ Rel X i (f a).2 (g a).2) : Below X i (f <$> x) (g <$> x) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine Below.same x fun a => ?_
  have := Below.pure (a := (f a).1) (h a).2
  rwa [Prod.mk.eta, (h a).1, Prod.mk.eta] at this

end LargeTables.Run.Many
