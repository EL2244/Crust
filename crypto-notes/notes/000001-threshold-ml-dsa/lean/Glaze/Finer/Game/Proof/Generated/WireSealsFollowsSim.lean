import Glaze.Finer.Game.Proof.Generated.WireSealsBase
-- A copy of `Glaze.Game.Proof.Generated.WireSealsFollowsSim` for cells of 11 bits and more signers.
/-! # Two programs on one table of random oracles -/
noncomputable section
namespace Glaze.Game.Generated.Seal.Follow
open Common hiding Vec
open Function Classical
open WireService
open scoped ENNReal
variable {Z α β γ δ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

/-- The mean of a value after a run. -/
def ev (p : Prog Z V α) (T : Tab V) (φ : α → Tab V → ℝ≥0∞) : ℝ≥0∞ := mean (lawWith (ro ν) p T) fun r => φ r.1 r.2
/-- An early read does not change the value. -/
def Steady (F : Tab V → ℝ≥0∞) : Prop := ∀ y T, mean (ro ν y T) (fun r => F r.2) = F T
variable {ν}
theorem ev_pure (a : α) (T φ) : ev ν (pure a) T φ = φ a T := mean_lawWith_pure ..
theorem ev_seq (p : Prog Z V α) (f : α → Prog Z V β) (T φ) : ev ν (p >>= f) T φ = ev ν p T fun a T => ev ν (f a) T φ := mean_lawWith_seq ..
theorem ev_map (p : Prog Z V α) (f : α → β) (T φ) : ev ν (f <$> p) T φ = ev ν p T fun a T => φ (f a) T := mean_lawWith_map ..
theorem ev_draw (l : PMF γ) (k : γ → Prog Z V α) (T φ) : ev ν (.draw l k) T φ = mean l fun b => ev ν (k b) T φ := by simp only [ev, lawWith, mean_bind]
theorem ev_ask (y : Z) (k : V y → Prog Z V α) (T φ) : ev ν (.ask y k) T φ = mean (ro ν y T) fun r => ev ν (k r.1) r.2 φ := by
  simp only [ev, lawWith, mean_bind]
theorem ev_mono (p : Prog Z V α) (T) {φ φ'} (h : ∀ r ∈ (lawWith (ro ν) p T).support, φ r.1 r.2 ≤ φ' r.1 r.2) : ev ν p T φ ≤ ev ν p T φ' := mean_mono _ h
theorem mean_ro (y : Z) (T : Tab V) (F : V y × Tab V → ℝ≥0∞) :
    mean (ro ν y T) F = (T y).elim (mean (ν y) fun v => F (v, update T y (some v))) fun v => F (v, T) := by
  rcases e : T y with _ | v
  · rw [ro_none ν e, mean_map]; rfl
  · rw [ro_some ν e, mean_pure]; rfl
theorem ro_comm (y y' : Z) (T : Tab V) (F : V y' → Tab V → ℝ≥0∞) :
    mean (ro ν y T) (fun r => mean (ro ν y' r.2) fun s => F s.1 s.2) = mean (ro ν y' T) fun s => mean (ro ν y s.2) fun r => F s.1 r.2 := by
  by_cases e : y = y'
  · subst e
    rcases h : T y with _ | v <;> simp [mean_ro, h]
  · have e' : y' ≠ y := Ne.symm e
    rcases h : T y with _ | v <;> rcases h' : T y' with _ | v' <;> simp only [mean_ro, h, h', update_of_ne e, update_of_ne e', Option.elim]
    rw [mean_comm]; simp only [update_comm e]
theorem Steady.run {φ : α → Tab V → ℝ≥0∞} (h : ∀ a, Steady ν (φ a)) (p : Prog Z V α) : Steady ν fun T => ev ν p T φ := by
  induction p with
  | ret a => simpa only [← Prog.pure_eq, ev_pure] using h a
  | draw l k ih => intro y T; simp only [ev_draw]; rw [mean_comm]; exact congrArg _ (funext fun b => ih b y T)
  | ask x k ih => intro y T; simp only [ev_ask]; rw [ro_comm y x T fun v T => ev ν (k v) T φ]; exact congrArg _ (funext fun r => ih r.1 y r.2)
theorem Steady.skip {F : Tab V → ℝ≥0∞} (h : Steady ν F) (p : Prog Z V α) (T) : ev ν p T (fun _ => F) = F T := by
  induction p generalizing T with
  | ret a => exact ev_pure ..
  | draw l k ih => simp only [ev_draw, ih, mean_const]
  | ask x k ih => simp only [ev_ask, ih]; exact h x T
theorem Steady.const (c : ℝ≥0∞) : Steady ν fun _ => c := fun _ _ => mean_const ..

/-! ## Values that the table fixes -/
def Ext (T T' : Tab V) : Prop := ∀ y v, T y = some v → T' y = some v
theorem Ext.refl (T : Tab V) : Ext T T := fun _ _ => id
theorem Ext.trans {T T' T'' : Tab V} (h : Ext T T') (h' : Ext T' T'') : Ext T T'' := fun y v e => h' y v (h y v e)
theorem ext_ro {y : Z} {T : Tab V} {r} (h : r ∈ (ro ν y T).support) : Ext T r.2 ∧ r.2 y = some r.1 := by
  obtain ⟨e, k⟩ := mem_ro ν h
  refine ⟨fun x v a => ?_, by rw [e, update_self]⟩
  rw [e]; by_cases q : x = y
  · subst q; rw [update_self, k v a]
  · rw [update_of_ne q, a]
theorem ext_run (p : Prog Z V α) (T : Tab V) : ∀ r ∈ (lawWith (ro ν) p T).support, Ext T r.2 :=
  lawWith_inv (Inv := Ext T) (fun _ _ h _ hr => h.trans (ext_ro hr).1) p (.refl T)
/-- The program reads points of the table alone, and returns `a`. -/
def Gives (T : Tab V) : Prog Z V α → α → Prop
  | .ret b, a => b = a
  | .draw .., _ => False
  | .ask y k, a => ∃ v, T y = some v ∧ Gives T (k v) a
namespace Gives
variable {T T' : Tab V} {p : Prog Z V α} {a : α}
theorem ext (h : Gives T p a) (e : Ext T T') : Gives T' p a := by
  induction p with
  | ret => exact h
  | draw => exact h
  | ask y k ih => obtain ⟨v, x, h⟩ := h; exact ⟨v, e y v x, ih v h⟩
theorem pure (a : α) : Gives T (Pure.pure a) a := rfl
theorem bind {f : α → Prog Z V β} {b} (h : Gives T p a) (h' : Gives T (f a) b) : Gives T (p >>= f) b := by
  induction p with
  | ret => cases h; exact h'
  | draw => exact h
  | ask y k ih => obtain ⟨v, x, h⟩ := h; exact ⟨v, x, ih v h⟩
theorem map (f : α → β) (h : Gives T p a) : Gives T (f <$> p) (f a) := bind (f := fun a => Pure.pure (f a)) h rfl
theorem of_bind {f : α → Prog Z V β} {b} (h : Gives T (p >>= f) b) : ∃ a, Gives T p a ∧ Gives T (f a) b := by
  induction p with
  | ret a => exact ⟨a, rfl, h⟩
  | draw => exact h.elim
  | ask y k ih => obtain ⟨v, x, h⟩ := h; obtain ⟨a, h, h'⟩ := ih v h; exact ⟨a, ⟨v, x, h⟩, h'⟩
theorem of_map {f : α → β} {b} (h : Gives T (f <$> p) b) : ∃ a, Gives T p a ∧ f a = b := of_bind (f := fun a => Pure.pure (f a)) h
theorem of_each {n : ℕ} {f : Fin n → Prog Z V α} {v} (h : Gives T (each n f) v) (k : Fin n) : Gives T (f k) (v k) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    obtain ⟨a, h₁, h₂⟩ := of_bind h; obtain ⟨w, h₃, e⟩ := of_bind h₂
    cases e; exact Fin.cases h₁ (ih h₃) k
theorem each {n : ℕ} {f : Fin n → Prog Z V α} {v} (h : ∀ k, Gives T (f k) (v k)) : Gives T (each n f) v := by
  induction n with
  | zero => exact funext fun k => k.elim0
  | succ n ih => exact bind (h 0) (bind (ih fun k => h k.succ) (Fin.cons_self_tail v))
theorem of_across {ι : Type} [Fintype ι] {f : ι → Prog Z V α} {v} (h : Gives T (across f) v) (x : ι) : Gives T (f x) (v x) := by
  obtain ⟨w, h', rfl⟩ := of_map h
  simpa using of_each h' (Fintype.equivFin ι x)
theorem across {ι : Type} [Fintype ι] {f : ι → Prog Z V α} {v} (h : ∀ x, Gives T (f x) (v x)) : Gives T (across f) v := by
  have := map (· ∘ Fintype.equivFin ι) (each (v := fun k => v ((Fintype.equivFin ι).symm k)) fun k => h _)
  have e : (fun k => v ((Fintype.equivFin ι).symm k)) ∘ Fintype.equivFin ι = v := by funext x; simp
  rwa [e] at this
theorem ev_eq (h : Gives T p a) (φ) : ev ν p T φ = φ a T := by
  induction p with
  | ret => cases h; exact ev_pure ..
  | draw => exact h.elim
  | ask y k ih => obtain ⟨v, x, h⟩ := h; rw [ev_ask, ro_some ν x, mean_pure]; exact ih v h
theorem unique {b} (h : Gives T p a) (h' : Gives T p b) : a = b := by
  induction p with
  | ret => exact h.symm.trans h'
  | draw => exact h.elim
  | ask y k ih => obtain ⟨v, x, h⟩ := h; obtain ⟨w, x', h'⟩ := h'; cases x.symm.trans x'; exact ih v h h'
theorem of_run (n : NoDraw p) (T) : ∀ r ∈ (lawWith (ro ν) p T).support, Gives r.2 p r.1 := by
  induction p generalizing T with
  | ret b => intro r hr; rw [← Prog.pure_eq, mem_lawWith_pure] at hr; subst hr; rfl
  | draw => exact n.elim
  | ask y k ih =>
    intro r hr
    obtain ⟨s, hs, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ⟨s.1, ext_run _ _ r hr _ _ (ext_ro hs).2, ih _ (n _) _ r hr⟩
end Gives
theorem noDraw_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : NoDraw p) (h' : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw => exact h
  | ask y k ih => exact fun v => ih v (h v)
theorem noDraw_map {p : Prog Z V α} {f : α → β} (h : NoDraw p) : NoDraw (f <$> p) := noDraw_bind (f := fun a => pure (f a)) h fun _ => trivial
theorem noDraw_call (y : Z) : NoDraw (call y : Prog Z V (V y)) := fun _ => trivial
theorem noDraw_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ k, NoDraw (f k)) : NoDraw (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact noDraw_bind (h 0) fun _ => noDraw_bind (ih fun k => h k.succ) fun _ => trivial
theorem noDraw_across {ι : Type} [Fintype ι] {f : ι → Prog Z V α} (h : ∀ x, NoDraw (f x)) : NoDraw (across f) := noDraw_map (noDraw_each fun _ => h _)

/-! ## The relation between two programs -/
variable (ν) in
/-- From the table `T`, the second program does at least as well as the first, for values that `S` relates. -/
def Sim (T : Tab V) (S : α → β → Prop) (p : Prog Z V α) (q : Prog Z V β) : Prop :=
  ∀ φ ψ, (∀ a, Steady ν (φ a)) → (∀ a b T, S a b → φ a T ≤ ψ b T) → ev ν p T φ ≤ ev ν q T ψ
namespace Sim
variable {T : Tab V} {S S' : α → β → Prop} {W : γ → δ → Prop} {p : Prog Z V α} {q : Prog Z V β}
theorem pure {a b} (h : S a b) : Sim ν T S (pure a) (pure b) := fun φ ψ _ l => by rw [ev_pure, ev_pure]; exact l a b T h
theorem mono (h : Sim ν T S p q) (i : ∀ a b, S a b → S' a b) : Sim ν T S' p q := fun φ ψ s l => h φ ψ s fun a b T x => l a b T (i a b x)
theorem bind {f : α → Prog Z V γ} {g : β → Prog Z V δ} (h : Sim ν T S p q) (h' : ∀ a b T, S a b → Sim ν T W (f a) (g b)) :
    Sim ν T W (p >>= f) (q >>= g) := fun φ ψ s l => by
  rw [ev_seq, ev_seq]; exact h _ _ (fun a => Steady.run s (f a)) fun a b T x => h' a b T x φ ψ s l
theorem map {f : α → γ} {g : β → δ} (h : Sim ν T (fun a b => W (f a) (g b)) p q) : Sim ν T W (f <$> p) (g <$> q) :=
  bind (f := fun a => Pure.pure (f a)) (g := fun b => Pure.pure (g b)) h fun _ _ _ => pure
theorem map_left {f : γ → α} {p : Prog Z V γ} (h : Sim ν T (fun a b => S (f a) b) p q) : Sim ν T S (f <$> p) q := by
  simpa using map (g := id) h
theorem map_right {g : δ → β} {q : Prog Z V δ} (h : Sim ν T (fun a b => S a (g b)) p q) : Sim ν T S p (g <$> q) := by
  simpa using map (f := id) h
theorem same (p : Prog Z V α) : Sim ν T Eq p p := fun _ _ _ l => ev_mono _ _ fun r _ => l _ _ _ rfl
/-- Both programs begin alike. The table only grows. -/
theorem both (r : Prog Z V γ) {f : γ → Prog Z V α} {g : γ → Prog Z V β} (h : ∀ c T', Ext T T' → Sim ν T' S (f c) (g c)) :
    Sim ν T S (r >>= f) (r >>= g) := fun φ ψ s l => by
  rw [ev_seq, ev_seq]; exact ev_mono _ _ fun x hx => h x.1 x.2 (ext_run r T x hx) φ ψ s l
theorem both_map (r : Prog Z V γ) {f : γ → α} {g : γ → β} (h : ∀ c, S (f c) (g c)) : Sim ν T S (f <$> r) (g <$> r) :=
  map ((same r).mono fun a _ e => e ▸ h a)
/-- The second program reads or draws more. -/
theorem skip (r : Prog Z V γ) {g : γ → Prog Z V β} (h : ∀ c T', Ext T T' → Sim ν T' S p (g c)) : Sim ν T S p (r >>= g) := fun φ ψ s l => by
  rw [ev_seq, ← (Steady.run s p).skip r T]; exact ev_mono _ _ fun x hx => h x.1 x.2 (ext_run r T x hx) φ ψ s l
/-- The second program reads points early, and the table keeps what it read. -/
theorem early {r : Prog Z V γ} (n : NoDraw r) {g : γ → Prog Z V β} (h : ∀ c T', Ext T T' → Gives T' r c → Sim ν T' S p (g c)) :
    Sim ν T S p (r >>= g) := fun φ ψ s l => by
  rw [ev_seq, ← (Steady.run s p).skip r T]; exact ev_mono _ _ fun x hx => h x.1 x.2 (ext_run r T x hx) (Gives.of_run n T x hx) φ ψ s l
theorem known {r : Prog Z V γ} {c} {f : γ → Prog Z V α} (g : Gives T r c) (h : Sim ν T S (f c) q) : Sim ν T S (r >>= f) q := fun φ ψ s l => by
  rw [ev_seq, g.ev_eq]; exact h φ ψ s l
theorem left {P : α → Prop} (h : Sim ν T S p q) (l : Leaves P p) : Sim ν T (fun a b => S a b ∧ P a) p q := fun φ ψ s k =>
  (ev_mono (φ' := fun a T => if P a then φ a T else 0) _ _ fun r hr => by rw [if_pos (lawWith_leaves l T r hr)]).trans
    (h _ ψ (fun a => by by_cases e : P a <;> simp only [e, if_true, if_false]; exacts [s a, Steady.const 0]) fun a b T x => by
      split_ifs with e; exacts [k a b T ⟨x, e⟩, zero_le])
theorem right {P : β → Prop} (h : Sim ν T S p q) (l : Leaves P q) : Sim ν T (fun a b => S a b ∧ P b) p q := fun φ ψ s k =>
  (h φ (fun b T => if P b then ψ b T else ⊤) s fun a b T x => by split_ifs with e; exacts [k a b T ⟨x, e⟩, le_top]).trans
    (ev_mono _ _ fun r hr => by rw [if_pos (lawWith_leaves l T r hr)])
/-- One program under two hosts. -/
theorem serve {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)} {P : Q → Prop} {I : σ → τ → Prop}
    (e : ∀ x s t T, P x → I s t → Sim ν T (fun a b => a.1 = b.1 ∧ I a.2 b.2) (h x s) (h' x t)) {c : Prog Q R α} (o : Only P c) {s t} (i : I s t) :
    Sim ν T (fun a b => a.1 = b.1 ∧ I a.2 b.2) (c.serve h s) (c.serve h' t) := by
  induction c generalizing s t T with
  | ret a => exact pure ⟨rfl, i⟩
  | draw l k ih => exact both (sample l) fun b _ _ => ih b (o b) i
  | ask x k ih => exact bind (e x s t T o.1 i) fun a b _ ⟨x, y⟩ => x ▸ ih a.1 (o.2 _) y
end Sim

end Glaze.Game.Generated.Seal.Follow
