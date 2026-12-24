import MoulinCores.Proof.Wire.Pads.Message

/-! # Code whose reads all stand in a table -/
noncomputable section
namespace LargeTables.Wire.Pads
open Common Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Pads (ro_eq)
variable {Z α β γ : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {T U : Tab V}

/-- The code draws nothing, finds each read in the table and gives a. -/
def Reads (T : Tab V) : Prog Z V α → α → Prop
  | .ret b, a => b = a
  | .draw .., _ => False
  | .ask z k, a => ∃ v, T z = some v ∧ Reads T (k v) a
def Grows (T U : Tab V) : Prop := ∀ z v, T z = some v → U z = some v
theorem Reads.grow {q : Prog Z V α} {a : α} (h : Reads T q a) (g : Grows T U) : Reads U q a := by
  induction q with
  | ret b => exact h
  | draw => exact h
  | ask z k ih => obtain ⟨v, e, r⟩ := h; exact ⟨v, g _ _ e, ih v r⟩
theorem Reads.unique {q : Prog Z V α} {a b : α} (h : Reads T q a) (h' : Reads T q b) : a = b := by
  induction q with
  | ret c => exact h.symm.trans h'
  | draw => exact h.elim
  | ask z k ih =>
    obtain ⟨v, e, r⟩ := h; obtain ⟨v', e', r'⟩ := h'
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact ih v r r'
theorem Reads.law {q : Prog Z V α} {a : α} (h : Reads T q a) : lawWith (ro ν) q T = .pure (a, T) := by
  induction q with
  | ret c => cases h; rfl
  | draw => exact h.elim
  | ask z k ih => obtain ⟨v, e, r⟩ := h; rw [lawWith, ro_some ν e, PMF.pure_bind]; exact ih v r
theorem read_one (z : Z) (T : Tab V) : ∀ r ∈ (ro ν z T).support, r.2 z = some r.1 ∧ Grows T r.2 := by
  intro r hr
  rw [ro_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨w, hw, rfl⟩ := hr
  refine ⟨by simp, fun y v e => ?_⟩
  by_cases a : y = z
  · subst a; rw [e] at hw; simpa using hw
  · dsimp only; rw [update_of_ne a, e]
theorem grows_run (q : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) q T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun z U h r hr y v e => (read_one z U r hr).2 _ _ (h y v e)) q fun _ _ e => e
theorem reads_run {q : Prog Z V α} (hq : NoDraw q) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) q T).support, Reads r.2 q r.1 := by
  induction q generalizing T with
  | ret c => intro r hr; rw [mem_lawWith_pure.1 hr]; rfl
  | draw => exact hq.elim
  | ask z k ih =>
    intro r hr
    rw [lawWith, PMF.mem_support_bind_iff] at hr
    obtain ⟨a, ha, hr⟩ := hr
    exact ⟨a.1, grows_run _ _ r hr _ _ (read_one z T a ha).1, ih a.1 (hq _) _ r hr⟩
@[simp] theorem reads_pure {a b : α} : Reads T (pure a : Prog Z V α) b ↔ a = b := Iff.rfl
@[simp] theorem reads_call {z : Z} {v : V z} : Reads T (call z) v ↔ T z = some v :=
  ⟨fun ⟨_, e, r⟩ => r ▸ e, fun e => ⟨v, e, rfl⟩⟩
theorem reads_bind {q : Prog Z V α} {f : α → Prog Z V β} {b : β} : Reads T (q >>= f) b ↔ ∃ a, Reads T q a ∧ Reads T (f a) b := by
  induction q with
  | ret c => exact ⟨fun h => ⟨c, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | draw => exact ⟨False.elim, fun ⟨_, e, _⟩ => e⟩
  | ask z k ih => exact ⟨fun ⟨v, e, h⟩ => let ⟨a, x, y⟩ := (ih v).1 h; ⟨a, ⟨v, e, x⟩, y⟩, fun ⟨a, ⟨v, e, x⟩, y⟩ => ⟨v, e, (ih v).2 ⟨a, x, y⟩⟩⟩
theorem reads_map {q : Prog Z V α} {f : α → β} {b : β} : Reads T (f <$> q) b ↔ ∃ a, Reads T q a ∧ f a = b := by
  rw [← bind_pure_comp, reads_bind]; rfl
theorem reads_each {n : ℕ} {f : Fin n → Prog Z V α} {v : Fin n → α} : Reads T (each n f) v ↔ ∀ i, Reads T (f i) (v i) := by
  induction n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    simp only [each, reads_bind, reads_pure, ih]
    exact ⟨fun ⟨a, x, w, y, e⟩ i => e ▸ Fin.cases x y i, fun h => ⟨v 0, h 0, _, fun i => h i.succ, Fin.cons_self_tail v⟩⟩
theorem noDraw_bind {q : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw q) (h' : ∀ a, NoDraw (f a)) : NoDraw (q >>= f) := by
  induction q with
  | ret c => exact h' c
  | draw => exact h
  | ask z k ih => exact fun v => ih v (h v)
theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Z V α) := trivial
theorem noDraw_call (z : Z) : NoDraw (call z : Prog Z V _) := fun _ => trivial
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun i => h i.succ) fun _ => trivial
theorem noDraw_ite {c : Prop} [Decidable c] {q q' : Prog Z V α} (h : NoDraw q) (h' : NoDraw q') : NoDraw (if c then q else q') := by
  split_ifs <;> assumption
/-- A read that earlier reads have fixed may go. -/
theorem blur_known {q : Prog Z V α} (hq : NoDraw q) {q' : Prog Z V β} (g : α → β) (h : ∀ T a, Reads T q a → Reads T q' (g a)) (f : α → β → Prog Z V γ) :
    Blur ν (q >>= fun a => q' >>= f a) (q >>= fun a => f a (g a)) := fun δ k T => by
  rw [bind_assoc, bind_assoc, Blur.lazy_seq, Blur.lazy_seq]
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean_bind]
  refine mean_congr _ fun r hr => ?_
  rw [bind_assoc, Blur.lazy_seq, (h _ _ (reads_run hq T r hr)).law, PMF.pure_bind]

/-- The code makes only calls that meet P. -/
def Avoids (P : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw _ k => ∀ b, Avoids P (k b) | .ask z k => P z ∧ ∀ v, Avoids P (k v)
variable {P : Z → Prop}
theorem Avoids.bind {q : Prog Z V α} {f : α → Prog Z V β} (h : Avoids P q) (h' : ∀ a, Avoids P (f a)) : Avoids P (q >>= f) := by
  induction q with
  | ret c => exact h' c
  | draw _ k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun v => ih v (h.2 v)⟩
theorem Avoids.map {q : Prog Z V α} (f : α → β) (h : Avoids P q) : Avoids P (f <$> q) := by rw [← bind_pure_comp]; exact h.bind fun _ => trivial
theorem Avoids.pure (a : α) : Avoids P (pure a : Prog Z V α) := trivial
theorem Avoids.call {z : Z} (h : P z) : Avoids P (call z : Prog Z V _) := ⟨h, fun _ => trivial⟩
theorem Avoids.each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Avoids P (f i)) : Avoids P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Avoids.ite {c : Prop} [Decidable c] {q q' : Prog Z V α} (h : Avoids P q) (h' : Avoids P q') : Avoids P (if c then q else q') := by
  split_ifs <;> assumption
theorem Avoids.mapM {l : List β} {f : β → Prog Z V α} (h : ∀ b, Avoids P (f b)) : Avoids P (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact (h b).bind fun _ => ih.bind fun _ => trivial
theorem Avoids.via {Z' : Type} {V' : Z' → Type} {P' : Z' → Prop} {q : Prog Z V α} (h : Avoids P q) {g : (z : Z) → Prog Z' V' (V z)}
    (e : ∀ z, P z → Avoids P' (g z)) : Avoids P' (q.via g) := by
  induction q with
  | ret c => trivial
  | draw _ k ih => exact fun b => ih b (h b)
  | ask z k ih => exact (e z h.1).bind fun v => ih v (h.2 v)
theorem Avoids.via_congr {Z' : Type} {V' : Z' → Type} {q : Prog Z V α} (h : Avoids P q) {g g' : (z : Z) → Prog Z' V' (V z)}
    (e : ∀ z, P z → g z = g' z) : q.via g = q.via g' := by
  induction q with
  | ret c => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => rw [Prog.via, Prog.via, e z h.1]; exact congrArg _ (funext fun v => ih v (h.2 v))

end LargeTables.Wire.Pads
