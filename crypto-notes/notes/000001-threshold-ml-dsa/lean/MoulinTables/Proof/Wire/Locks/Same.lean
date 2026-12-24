import MoulinTables.Proof.Wire.Locks.Defs

/-! # Reads of secrets that are drawn change nothing -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {α β : Type}

theorem look_tab (z : Table R) (T : Tbl R) : lawWith tab (look z) T = ro Table.law z T := lawWith_call _ _ _
/-- A value in the table stays. -/
theorem tab_keeps {z : Table R} {y : z.Val} (c : Code' R α) {T : Tbl R} (h : T z = some y) : ∀ r ∈ (lawWith tab c T).support, r.2 z = some y := by
  refine lawWith_inv (Inv := fun T : Tbl R => T z = some y) (fun x T h r hr => ?_) c h
  cases x with
  | inl _ => rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact h
  | inr x =>
    obtain ⟨e, e'⟩ := mem_ro _ hr
    rw [e]
    by_cases c : z = x
    · subst c; rw [update_self, e' y h]
    · rw [update_of_ne c, h]
theorem look_draws (z : Table R) (T : Tbl R) : ∀ r ∈ (lawWith tab (look z) T).support, r.2 z = some r.1 := fun r hr => by
  rw [look_tab] at hr; rw [(mem_ro _ hr).1, update_self]
theorem each_draws {n : ℕ} (κ : Fin n → Name) (T : Tbl R) :
    ∀ r ∈ (lawWith tab (each n fun i => look (.kitKeys (κ i)) : Code' R (Fin n → KitKeys R)) T).support, ∀ i, r.2 (.kitKeys (κ i)) = some (r.1 i) := by
  induction n generalizing T with
  | zero => exact fun _ _ i => i.elim0
  | succ n ih =>
    intro r hr
    rw [each_succ] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
    rw [mem_lawWith_pure.1 hr]
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact tab_keeps _ (look_draws (.kitKeys (κ 0)) T a ha) b hb
    · exact ih (fun i => κ i.succ) _ b hb i
theorem each_known {n : ℕ} (κ : Fin n → Name) {s : Fin n → KitKeys R} {T : Tbl R} (h : ∀ i, T (.kitKeys (κ i)) = some (s i)) :
    lawWith tab (each n fun i => look (.kitKeys (κ i)) : Code' R (Fin n → KitKeys R)) T = .pure (s, T) := by
  induction n with
  | zero => rw [Subsingleton.elim s Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, lawWith_seq, look_tab, ro_some _ (h 0), PMF.pure_bind, lawWith_seq, ih _ fun i => h i.succ, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun x => PMF.pure (x, T)) (Fin.cons_self_tail s)

/-- The secrets of the view stand in the table. -/
def Drawn (v : View p) (s : Secrets R) (T : Tbl R) : Prop :=
  T (.coinKeys v.list.coin) = some s.1 ∧ ∀ i : Fin 16, T (.kitKeys (position v i).kit) = some (s.2 i)
variable {v : View p} {s : Secrets R}
theorem Drawn.keep {T : Tbl R} (h : Drawn v s T) (c : Code' R α) : ∀ r ∈ (lawWith tab c T).support, Drawn v s r.2 :=
  fun r hr => ⟨tab_keeps c h.1 r hr, fun i => tab_keeps c (h.2 i) r hr⟩
theorem secrets_draws (T : Tbl R) : ∀ r ∈ (lawWith tab (secretsOf (.step v) : Code' R _) T).support, Drawn v r.1 r.2 := by
  intro r hr
  obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨b, hb, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  exact ⟨tab_keeps _ (look_draws _ _ a ha) b hb, each_draws _ _ b hb⟩
theorem secrets_drawn {T : Tbl R} (h : Drawn v s T) : lawWith tab (secretsOf (.step v) : Code' R _) T = .pure (s, T) := by
  simp only [secretsOf]
  rw [lawWith_seq, look_tab, ro_some _ h.1, PMF.pure_bind, lawWith_seq, each_known _ h.2, PMF.pure_bind, lawWith_pure]

/-- Two programs act alike on each table that holds the secrets. -/
def Same (v : View p) (s : Secrets R) (c c' : Code' R α) : Prop := ∀ T, Drawn v s T → lawWith tab c T = lawWith tab c' T
theorem bind_congr_support {μ : PMF α} {f g : α → PMF β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g :=
  ext_mean fun φ => by
    rw [mean_bind, mean_bind]
    exact le_antisymm (mean_mono _ fun a ha => by rw [h a ha]) (mean_mono _ fun a ha => by rw [h a ha])
namespace Same
theorem refl (c : Code' R α) : Same v s c c := fun _ _ => rfl
theorem of_eq {c c' : Code' R α} (e : c = c') : Same v s c c' := e ▸ refl c
theorem trans {a b c : Code' R α} (h : Same v s a b) (h' : Same v s b c) : Same v s a c := fun T d => (h T d).trans (h' T d)
theorem symm {a b : Code' R α} (h : Same v s a b) : Same v s b a := fun T d => (h T d).symm
theorem bind {c c' : Code' R α} {f f' : α → Code' R β} (h : Same v s c c') (h' : ∀ a, Same v s (f a) (f' a)) : Same v s (c >>= f) (c' >>= f') :=
  fun T d => by
    rw [lawWith_seq, lawWith_seq, ← h T d]
    exact bind_congr_support fun r hr => h' _ _ (d.keep c r hr)
theorem map {c c' : Code' R α} (f : α → β) (h : Same v s c c') : Same v s (f <$> c) (f <$> c') := h.bind fun _ => refl _
theorem each {n : ℕ} {f f' : Fin n → Code' R α} (h : ∀ i, Same v s (f i) (f' i)) : Same v s (Common.each n f) (Common.each n f') := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => refl _
theorem foldlM {f f' : α → β → Code' R α} {l : List β} (h : ∀ a, ∀ b ∈ l, Same v s (f a b) (f' a b)) (a : α) :
    Same v s (l.foldlM f a) (l.foldlM f' a) := by
  induction l generalizing a with
  | nil => exact refl _
  | cons b l ih =>
    simp only [List.foldlM_cons]
    exact (h a b (by simp)).bind fun a => ih (fun a b hb => h a b (by simp [hb])) a
theorem secrets (f : Secrets R → Code' R α) : Same v s (secretsOf (.step v) >>= f) (f s) := fun T d => by
  rw [lawWith_seq, secrets_drawn d, PMF.pure_bind]
theorem start {f f' : Secrets R → Code' R α} (h : ∀ s, Same v s (f s) (f' s)) (T : Tbl R) :
    lawWith tab (secretsOf (.step v) >>= f) T = lawWith tab (secretsOf (.step v) >>= f') T := by
  rw [lawWith_seq, lawWith_seq]
  exact bind_congr_support fun r hr => h _ _ (secrets_draws T r hr)
end Same
theorem via_foldlM {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (h : (x : Q) → Prog Q' A' (A x)) (f : α → β → Prog Q A α) (l : List β) (a : α) :
    (l.foldlM f a).via h = l.foldlM (fun a b => (f a b).via h) a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldlM_cons, via_bind, ih]

end MoulinTables.Wire.Locks
