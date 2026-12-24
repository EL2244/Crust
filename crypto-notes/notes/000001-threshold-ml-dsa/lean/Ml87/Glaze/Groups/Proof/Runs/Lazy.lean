import Ml87.Glaze.Centred.Game.Proof.Honest.PoolOracles
import Ml87.Glaze.Groups.Proof.Runs.Able
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Lazy` for keys on small groups.
/-! # Random oracles as a host: tables that grow, runs that repeat, and points that are drawn again -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open scoped ENNReal
namespace Lazy
variable {Q Z α β σ τ : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {T T' T'' : Tab V} {p : Prog Z V α}

/-! ## Two hosts that agree until a state is bad -/
section Until
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
theorem until_right {Bad : τ → Prop} (step : ∀ x s t, Rel s t → Cpl (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (p : Prog Q R α) {s t} (e : Rel s t) :
    Cpl (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, e⟩)
  | draw l k ih => exact Cpl.draw l fun b _ => ih b e
  | ask x k ih =>
    refine (step x s t e).bind ?_
    rintro ⟨a, s⟩ ⟨_, t⟩ (bad | ⟨⟨⟩, e⟩)
    exacts [Coupled.of_forall _ fun r hr _ => .inl (lawWith_inv stays _ bad r hr), ih a e]
theorem until_left {Bad : σ → Prop} (step : ∀ x s t, Rel s t → Cpl (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) (h x s) (h' x t))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (p : Prog Q R α) {s t} (e : Rel s t) :
    Cpl (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, e⟩)
  | draw l k ih => exact Cpl.draw l fun b _ => ih b e
  | ask x k ih =>
    refine (step x s t e).bind ?_
    rintro ⟨a, s⟩ ⟨_, t⟩ (bad | ⟨⟨⟩, e⟩)
    exacts [Cpl.of_left fun r hr _ => .inl (lawWith_inv stays _ bad r hr), ih a e]
theorem inv_only {ok : Q → Prop} {I : σ → Prop} (keep : ∀ x s, ok x → I s → ∀ r ∈ (h x s).support, I r.2) {p : Prog Q R α} (hp : Only ok p) {s} (hs : I s) :
    ∀ r ∈ (lawWith h p s).support, I r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact hs
  | draw l k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b hb) hs r hr
  | ask x k ih => intro r hr; obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih a.1 (hp.2 _) (keep x s hp.1 hs a ha) r hr
end Until

/-! ## Tables -/
/-- The second table keeps the values of the first. -/
def Below (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
/-- The values lie in the supports. -/
def Sup (ν : (z : Z) → PMF (V z)) (T : Tab V) : Prop := ∀ z v, T z = some v → v ∈ (ν z).support
/-- The functions `g` lie in the supports and agree with the table. -/
def Ends (ν : (z : Z) → PMF (V z)) (T : Tab V) (g : (z : Z) → V z) : Prop := (∀ z, g z ∈ (ν z).support) ∧ ∀ z v, T z = some v → g z = v
/-- The table grew, at points of `P` alone. -/
def Grows (ν : (z : Z) → PMF (V z)) (P : Z → Prop) (T T' : Tab V) : Prop := Below T T' ∧ (Sup ν T → Sup ν T') ∧ ∀ z, ¬ P z → T' z = T z
theorem Below.trans (h : Below T T') (h' : Below T' T'') : Below T T'' := fun z v e => h' z v (h z v e)
theorem Ends.below {g} (h : Ends ν T' g) (b : Below T T') : Ends ν T g := ⟨h.1, fun z v e => h.2 z v (b z v e)⟩
theorem Sup.ends (h : Sup ν T) : ∃ g, Ends ν T g :=
  ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z => by dsimp only; cases e : T z; exacts [(ν z).support_nonempty.some_mem, h z _ e], fun z v e => by simp only [e]; rfl⟩
theorem Grows.refl : Grows ν P T T := ⟨fun _ _ => id, id, fun _ _ => rfl⟩
theorem Grows.trans (h : Grows ν P T T') (h' : Grows ν P T' T'') : Grows ν P T T'' := ⟨h.1.trans h'.1, h'.2.1 ∘ h.2.1, fun z n => (h'.2.2 z n).trans (h.2.2 z n)⟩
theorem ro_step {z} (hz : P z) {r} (hr : r ∈ (ro ν z T).support) : Grows ν P T r.2 ∧ r.2 z = some r.1 := by
  cases e : T z with
  | some v => rw [ro_some _ e] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨.refl, e⟩
  | none =>
    rw [ro_none _ e] at hr
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine ⟨⟨fun y w h => ?_, fun s y w h => ?_, fun y n => by simp [show y ≠ z from fun c => n (c ▸ hz)]⟩, by simp⟩ <;> by_cases c : y = z
    · subst c; cases e.symm.trans h
    · simpa [c] using h
    · subst c; simp only [update_self, Option.some.injEq] at h; exact h ▸ hv
    · exact s y w (by simpa [c] using h)
theorem ro_grows (hp : Only P p) {r} (hr : r ∈ (lawWith (ro ν) p T).support) : Grows ν P T r.2 :=
  inv_only (I := Grows ν P T) (fun _ _ hz h _ hr => h.trans (ro_step hz hr).1) hp .refl r hr
theorem ro_below {r} (hr : r ∈ (lawWith (ro ν) p T).support) : Below T r.2 := (ro_grows (only_all p) hr).1
/-- A result under random oracles is a result under each table that agrees with the last state. -/
theorem ro_fixed {r} (hr : r ∈ (lawWith (ro ν) p T).support) {g : (z : Z) → V z} (hg : ∀ z v, r.2 z = some v → g z = v) : r.1 ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; exact (PMF.mem_support_pure_iff ..).2 rfl
  | draw l k ih => obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact (PMF.mem_support_bind_iff ..).2 ⟨b, hb, ih b hr⟩
  | ask z k ih =>
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [fixed, hg z a.1 (ro_below hr _ _ (ro_step (P := fun _ => True) trivial ha).2)]
    exact ih _ hr
/-- A program with no draw gives the same result again. -/
theorem ro_again (hp : NoDraw p) {r} (hr : r ∈ (lawWith (ro ν) p T).support) (b : Below r.2 T') : lawWith (ro ν) p T' = .pure (r.1, T') := by
  induction p generalizing T with
  | ret a => cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  | draw l k ih => exact hp.elim
  | ask z k ih =>
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [lawWith, ro_some _ (b _ _ (ro_below hr _ _ (ro_step (P := fun _ => True) trivial ha).2)), PMF.pure_bind]
    exact ih _ (hp _) hr

/-! ## Points that are drawn again -/
variable (ν) (o : Z → Prop)
/-- At a point of `o` that holds a value the host draws again, keeps the table and sets a flag. -/
def fresh (z : Z) (s : Tab V × Prop) : PMF (V z × Tab V × Prop) :=
  if o z ∧ s.1 z ≠ none then (ν z).map (·, s.1, True) else (ro ν z s.1).map fun r => (r.1, r.2, s.2)
variable {ν o} {f : Prop}
theorem fresh_law {z} (hz : o z) (s) : (fresh ν o z s).map (·.1) = ν z := by
  rw [fresh]
  split_ifs with c
  · exact (PMF.map_comp ..).trans (PMF.map_id _)
  · rw [ro_none _ (not_not.1 fun n => c ⟨hz, n⟩), PMF.map_comp, PMF.map_comp]; exact PMF.map_id _
theorem fresh_stays (z) (s : Tab V × Prop) (h : s.2) : ∀ r ∈ (fresh ν o z s).support, r.2.2 := fun r hr => by
  rw [fresh] at hr
  split_ifs at hr <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [trivial, h]
theorem fresh_right (p : Prog Z V α) (T f) : Cpl (fun r r' => r'.2.2 ∨ r.1 = r'.1 ∧ r.2 = r'.2.1) (lawWith (ro ν) p T) (lawWith (fresh ν o) p (T, f)) := by
  refine until_right (Rel := fun T (s : Tab V × Prop) => T = s.1) (Bad := (·.2)) ?_ fresh_stays p rfl
  rintro z _ s rfl
  rw [fresh]
  split_ifs
  · exact Cpl.map_right (Coupled.of_forall _ fun _ _ _ => .inl trivial)
  · exact Cpl.map_right ((Cpl.self _).imp fun _ _ e => .inr ⟨by rw [e.1], by rw [e.1]⟩)
theorem fresh_left (p : Prog Z V α) (T f) : Cpl (fun r r' => r.2.2 ∨ r.1 = r'.1 ∧ r.2.1 = r'.2) (lawWith (fresh ν o) p (T, f)) (lawWith (ro ν) p T) := by
  refine until_left (Rel := fun (s : Tab V × Prop) T => s.1 = T) (Bad := (·.2)) ?_ fresh_stays p rfl
  rintro z s _ rfl
  rw [fresh]
  split_ifs
  · exact Cpl.map_left (Coupled.of_forall _ fun _ _ _ => .inl trivial)
  · exact Cpl.map_left ((Cpl.self _).imp fun _ _ e => .inr ⟨by rw [e.1], by rw [e.1]⟩)
theorem fresh_grows (hp : Only P p) {r} (hr : r ∈ (lawWith (fresh ν o) p (T, f)).support) : Grows ν P T r.2.1 := by
  refine inv_only (I := fun s : Tab V × Prop => Grows ν P T s.1) (fun z s hz h r hr => ?_) hp .refl r hr
  rw [fresh] at hr
  split_ifs at hr <;> obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exacts [h, h.trans (ro_step hz m).1]
/-- With no call at a point of `o` the flag stays as it is. -/
theorem fresh_quiet (hp : Only (¬ o ·) p) {r} (hr : r ∈ (lawWith (fresh ν o) p (T, f)).support) : r.2.2 = f := by
  refine inv_only (I := fun s : Tab V × Prop => s.2 = f) (fun z s hz h r hr => ?_) hp rfl r hr
  rw [fresh, if_neg fun c => hz c.1] at hr
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h
end Lazy

end Glaze.Game.Joined.Run
