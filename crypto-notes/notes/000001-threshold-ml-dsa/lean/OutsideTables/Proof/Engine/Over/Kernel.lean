import OutsideTables.Proof.Engine.Over.Plan
import Common.Tools.Calls

/-! # General steps for late draws and for cells that a program does not read -/
noncomputable section
namespace OutsideTables.Run.Kernel
variable [Draws]
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Row Short Dial Fp Nonce Kit prime scaled scaledSum product up widened cross KeyTest gram)
open MoulinCores (coupled_maps coupled_binds coupled_seq)
variable {Q Q' Z α β σ τ ι W : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {x : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_bind h fun _ e => e
theorem leaves_mono {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  rw [← bind_pure x]; exact leaves_bind h i
theorem leaves_true (x : Prog Q R α) : Leaves (fun _ => True) x := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_all {P : α → Prop} (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := leaves_mono (leaves_true x) fun a _ => h a
theorem leaves_and {P P' : α → Prop} {x : Prog Q R α} (h : Leaves P x) (h' : Leaves P' x) : Leaves (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_via {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → Prog Q' R' (R z)) : Leaves P (x.via k) := by
  induction x with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact leaves_bind (leaves_true (k z)) fun b _ => ih b (h b)
theorem leaves_serve {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) :
    Leaves (fun r => P r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih => exact leaves_bind (leaves_true (k z s)) fun b _ => ih b.1 (h b.1) b.2
theorem same_right {P : α → Prop} {x : Prog Q R α} {f f' : α → Prog Q R β} (h : Leaves P x) (e : ∀ a, P a → (f a).Same (f' a)) :
    (x >>= f).Same (x >>= f') := fun σ g s => by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves h s r hr) σ g r.2
/-- If one step from a filled state is the late step followed by the filling, whole runs agree. -/
theorem serve_fill {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} (l : PMF ι) (fill : ι → τ → σ) (Inv : τ → Prop)
    (keeps : ∀ x u, Inv u → Leaves (fun r => Inv r.2) (k' x u))
    (step : ∀ x u, Inv u → (sample l >>= fun c => k x (fill c u)).Same (k' x u >>= fun r => sample l >>= fun c => pure (r.1, fill c r.2)))
    (D : Prog Q R α) : ∀ u, Inv u →
      (sample l >>= fun c => D.serve k (fill c u)).Same (D.serve k' u >>= fun r => sample l >>= fun c => pure (r.1, fill c r.2)) := by
  induction D with
  | ret a => exact fun u _ => .refl _
  | draw m f ih =>
    intro u hu
    exact (Prog.Same.sample_swap l m fun c b => (f b).serve k (fill c u)).trans (Prog.Same.right (sample m) fun b => ih b u hu)
  | ask x f ih =>
    intro u hu
    have e : (sample l >>= fun c => (Prog.ask x f).serve k (fill c u)) =
        (sample l >>= fun c => k x (fill c u)) >>= fun r => (f r.1).serve k r.2 := by rw [bind_assoc]; rfl
    have e' : (Prog.ask x f).serve k' u = k' x u >>= fun r => (f r.1).serve k' r.2 := rfl
    rw [e, e', bind_assoc (k' x u)]
    refine ((step x u hu).left _).trans ?_
    rw [bind_assoc]
    refine same_right (keeps x u hu) fun r hr => ?_
    simp only [bind_assoc, pure_bind]; exact ih r.1 r.2 hr
theorem unif_update [Fintype ι] [Fintype β] [Nonempty β] (a : ι) :
    (unif (ι → β)).bind (fun m => (unif β).map (update m a)) = unif (ι → β) := by
  let e : (ι → β) × β ≃ (ι → β) × β := ⟨fun x => (update x.1 a x.2, x.1 a), fun x => (update x.1 a x.2, x.1 a),
    fun x => by simp, fun x => by simp⟩
  refine ext_mean fun φ => ?_
  have := mean_unif_equiv e fun x => φ x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simpa only [mean_bind, mean_map, mean_const, e, Equiv.coe_fn_mk] using this
theorem same_update [Fintype ι] [Fintype β] [Nonempty β] (a : ι) (f : (ι → β) → Prog Q R α) :
    (sample (unif (ι → β)) >>= f).Same (sample (unif β) >>= fun b => sample (unif (ι → β)) >>= fun m => f (update m a b)) := by
  conv => enter [1]; rw [← unif_update a]
  refine (Prog.Same.sample_bind _ _ _).trans ((Prog.Same.right _ fun m => Prog.Same.sample_map _ _ _).trans ?_)
  exact Prog.Same.sample_swap _ _ fun m b => f (update m a b)

/-! ## Cells -/
variable (ν : (z : Z) → PMF (V z)) (o : Z → Bool)
/-- A program that reads no marked cell runs alike on tables that agree off these cells, and leaves them as they are. -/
theorem apart (x : Prog Z V α) (h : x.Calls o 0) {T T' : Tab V} (e : ∀ z, o z = false → T z = T' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, o z = false → r.2 z = r'.2 z) ∧ ∀ z, o z = true → r'.2 z = T' z) 1 0
      (lawWith (ro ν) x T) (lawWith (ro ν) x T') := by
  induction x generalizing T T' with
  | ret a => exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
  | draw l k ih => exact coupled_binds l fun b _ => ih b (h b) e
  | ask z k ih =>
    have hz : o z = false := by simpa using h.1
    have one : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ y, o y = false → r.2 y = r'.2 y) ∧ ∀ y, o y = true → r'.2 y = T' y) 1 0
        (ro ν z T) (ro ν z T') := by
      rcases c : T z with _ | v
      · rw [ro_none ν c, ro_none ν ((e z hz).symm.trans c)]
        refine coupled_maps _ fun v _ => ⟨rfl, fun y hy => ?_, fun y hy => update_of_ne (fun d : y = z => by rw [d, hz] at hy; cases hy) _ _⟩
        by_cases d : y = z
        · subst d; simp only [update_self]
        · simp only [update_of_ne d, e y hy]
      · rw [ro_some ν c, ro_some ν ((e z hz).symm.trans c)]
        exact Coupled.pure ⟨rfl, e, fun _ _ => rfl⟩
    refine coupled_seq one ?_
    rintro ⟨v, U⟩ ⟨_, U'⟩ ⟨rfl, a, b⟩
    exact (ih v (by simpa [hz] using h.2 v) a).mono (fun _ _ d => ⟨d.1, d.2.1, fun y hy => (d.2.2 y hy).trans (b y hy)⟩) le_rfl le_rfl
/-- New cells at distinct places are independent draws. -/
theorem fresh {n : ℕ} (μ : PMF W) (z : Fin n → Z) (x : Fin n → Prog Z V W) (inj : Injective z)
    (one : ∀ i T, T (z i) = none → Coupled (fun v r => v = r.1 ∧ ∀ y, y ≠ z i → r.2 y = T y) 1 0 μ (lawWith (ro ν) (x i) T))
    (T : Tab V) (h : ∀ i, T (z i) = none) :
    Coupled (fun v r => v = r.1 ∧ ∀ y, (∀ i, y ≠ z i) → r.2 y = T y) 1 0 (each n fun _ => μ) (lawWith (ro ν) (each n x) T) := by
  induction n generalizing T with
  | zero => exact Coupled.pure ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    rw [each, each, lawWith_seq]
    refine coupled_seq (one 0 T (h 0)) ?_
    rintro v ⟨_, T'⟩ ⟨rfl, off⟩
    have := ih (fun i => z i.succ) (fun i => x i.succ) (fun i j e => Fin.succ_injective _ (inj e)) (fun i => one i.succ) T'
      fun i => (off _ fun e => Fin.succ_ne_zero i (inj e)).trans (h _)
    rw [lawWith_seq]
    refine coupled_seq this ?_
    rintro w ⟨_, T''⟩ ⟨rfl, h2⟩
    exact Coupled.pure ⟨rfl, fun y hy => (h2 y fun i => hy i.succ).trans (off y (hy 0))⟩
theorem fresh_one (z : Z) (T : Tab V) (h : T z = none) :
    Coupled (fun v r => v = r.1 ∧ ∀ y, y ≠ z → r.2 y = T y) 1 0 (ν z) (lawWith (ro ν) (call z) T) := by
  rw [lawWith_call, ro_none ν h]
  have := coupled_maps (Rel := fun v (r : V z × Tab V) => v = r.1 ∧ ∀ y, y ≠ z → r.2 y = T y) (ν z) (f := id)
    (g := fun v => (v, update T z (some v))) fun _ _ => ⟨rfl, fun y d => update_of_ne d _ _⟩
  rwa [PMF.map_id] at this
end Kernel

open Common Common.KeyOnly SeedEngine SeedEngine.Setting Wire Frame Over
variable {p : Profile} {F : Frame p} {C : Finset p.Helper} {C' : Sets p.Helper p.h} {σ : Type}
/-- The code for calls of `H` and for moves. -/
def Over.host (k : (x : Move' F C C') → σ → O F C C' (x.Reply ℕ (Adv.Ans _) × σ)) :
    (x : Bytes ⊕ Move' F C C') → σ → O F C C' (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _)) x × σ)
  | .inl z, s => (·, s) <$> hashed z
  | .inr x, s => k x s
/-- The last test. -/
def Over.last (key : Key) (m : Bytes × Sig) (B : Book p) (won : Prop → Prop) : O F C C' Prop := do
  pure (won ((← accepts hashed 55 key.pub.pk m.1 m.2) ∧ B.key ≠ none ∧ m.1 ∉ B.signed))
theorem whole_eq (P : F.RunPlayer C C' (Bytes × Sig)) (key : Key) (k) (book : σ → Book p) (won) (s : σ) :
    Over.whole P key k book won s = P.serve (host k) s >>= fun r => last key r.1 (book r.2) (won r.2) := by
  rw [Over.whole]; congr 2

end OutsideTables.Run
