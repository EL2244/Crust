import LargeFew.Proof.Wire.Halt
import Common.KeyOnly.Proof.Whole
import Common.Tools.Coupled

/-! # Runs on cells: fixed values, supports and couplings along the rules -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type}

/-! ## Code that draws nothing, under a fixed function -/
def ev (g : (z : Z) → V z) : Prog Z V α → Option α
  | .ret a => some a | .draw .. => none | .ask z k => ev g (k (g z))
abbrev Det (g : (z : Z) → V z) (c : Prog Z V α) (a : α) : Prop := ev g c = some a
variable {g : (z : Z) → V z}
theorem ev_pure (a : α) : ev g (pure a) = some a := rfl
theorem ev_call (z : Z) : ev g (call z) = some (g z) := rfl
theorem ev_bind (c : Prog Z V α) (f : α → Prog Z V β) : ev g (c >>= f) = (ev g c).bind fun a => ev g (f a) := by
  induction c with
  | ret a => rfl
  | draw l k ih => rfl
  | ask x k ih => exact ih _
theorem ev_map (f : α → β) (c : Prog Z V α) : ev g (f <$> c) = (ev g c).map f := by
  rw [← bind_pure_comp, ev_bind]; cases ev g c <;> rfl
theorem ev_ite (P : Prop) [Decidable P] (c c' : Prog Z V α) : ev g (if P then c else c') = if P then ev g c else ev g c' := apply_ite ..
theorem ev_each {n : ℕ} (f : Fin n → Prog Z V α) : ev g (each n f) = each n fun i => ev g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, ev_bind, ih, ev_pure]; rfl
theorem each_some {n : ℕ} (a : Fin n → α) : each n (fun i => some (a i)) = some a := by
  induction n with
  | zero => exact congrArg some (Subsingleton.elim _ _)
  | succ n ih => simp only [each, ih fun i => a i.succ]; exact congrArg some (Fin.cons_self_tail a)
theorem some_ite (P : Prop) [Decidable P] (a b : α) : (if P then some a else some b) = some (if P then a else b) := (apply_ite ..).symm
theorem fixed_det {c : Prog Z V α} {a} (h : Det g c a) (f : α → Prog Z V β) : fixed g (c >>= f) = fixed g (f a) := by
  induction c with
  | ret b => cases h; rfl
  | draw l k ih => cases h
  | ask x k ih => exact ih _ h
theorem fixed_ask {X σ : Type} {Y : X → Type} {h : (x : X) → σ → Prog Z V (Y x × σ)} {x s r} (e : Det g (h x s) r) (k : Y x → Prog X Y α)
    (f : α × σ → Prog Z V β) : fixed g ((Prog.ask x k).serve h s >>= f) = fixed g ((k r.1).serve h r.2 >>= f) := by
  rw [Prog.serve, ← Prog.bind_eq, bind_assoc, fixed_det e]
theorem fixed_draw {X σ γ : Type} {Y : X → Type} (h : (x : X) → σ → Prog Z V (Y x × σ)) (l : PMF γ) (k : γ → Prog X Y α) (s)
    (f : α × σ → Prog Z V β) : fixed g ((Prog.draw l k).serve h s >>= f) = l.bind fun b => fixed g ((k b).serve h s >>= f) := rfl
theorem bind_true (l : PMF α) (f : α → PMF Prop) : l.bind f True = mean l fun a => f a True := by simp only [← mean_ind_true, mean_bind]

/-! ## Supports -/
variable (ν : (z : Z) → PMF (V z))
def Grows (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v
theorem Grows.rfl {T : Tab V} : Grows T T := fun _ _ e => e
theorem Grows.trans {T T' T'' : Tab V} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun z v e => h' z v (h z v e)
/-- All ends of the code from the table T meet Φ. -/
def Wp (c : Prog Z V α) (T : Tab V) (Φ : α → Tab V → Prop) : Prop := ∀ r ∈ (lawWith (ro ν) c T).support, Φ r.1 r.2
/-- The code reads only cells that meet P. -/
def Only (P : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask z k => P z ∧ ∀ r, Only P (k r)
variable {ν} {T : Tab V} {P : Z → Prop}
theorem Only.bind {c : Prog Z V α} {f : α → Prog Z V β} (h : Only P c) (k : ∀ a, Only P (f a)) : Only P (c >>= f) := by
  induction c with
  | ret a => exact k a
  | draw l c ih => exact fun b => ih b (h b)
  | ask x c ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Only.map {c : Prog Z V α} (f : α → β) (h : Only P c) : Only P (f <$> c) := by rw [← bind_pure_comp]; exact h.bind fun _ => trivial
theorem only_call {z : Z} (h : P z) : Only P (call (R := V) z) := ⟨h, fun _ => trivial⟩
theorem only_each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem only_ite {Q : Prop} [Decidable Q] {c c' : Prog Z V α} (h : Q → Only P c) (h' : ¬ Q → Only P c') : Only P (if Q then c else c') := by
  split_ifs with e; exacts [h e, h' e]
theorem grows_ro (z : Z) (T : Tab V) : ∀ r ∈ (ro ν z T).support, Grows T r.2 ∧ r.2 z = some r.1 ∧ ∀ y, y ≠ z → r.2 y = T y := fun r hr => by
  obtain ⟨a, b⟩ := mem_ro ν hr
  refine ⟨fun y v e => ?_, by rw [a, update_self], fun y ne => by rw [a, update_of_ne ne]⟩
  by_cases h : y = z
  · subst h; rw [a, update_self, b v e]
  · rw [a, update_of_ne h, e]
/-- A run keeps all values, and changes only cells that it may read. -/
theorem Only.wp {c : Prog Z V α} (h : Only P c) (T : Tab V) : Wp ν c T fun _ T' => Grows T T' ∧ ∀ z, ¬ P z → T' z = T z := by
  induction c generalizing T with
  | ret a => intro r hr; rw [lawWith, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨.rfl, fun _ _ => rfl⟩
  | draw l k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) T r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨a, -, b⟩ := grows_ro x T u hu
    obtain ⟨c, d⟩ := ih _ (h.2 _) _ r hr
    exact ⟨a.trans c, fun z n => (d z n).trans (b z fun e => n (e ▸ h.1))⟩
theorem only_all (c : Prog Z V α) : Only (fun _ => True) c := by
  induction c with
  | ret => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem wp_grows (c : Prog Z V α) (T : Tab V) : Wp ν c T fun _ T' => Grows T T' := fun r hr => ((only_all c).wp T r hr).1
namespace Wp
variable {Φ Φ' : α → Tab V → Prop} {c : Prog Z V α}
theorem mono (h : Wp ν c T Φ) (i : ∀ a T', Φ a T' → Φ' a T') : Wp ν c T Φ' := fun r hr => i _ _ (h r hr)
theorem and (h : Wp ν c T Φ) (h' : Wp ν c T Φ') : Wp ν c T fun a T' => Φ a T' ∧ Φ' a T' := fun r hr => ⟨h r hr, h' r hr⟩
theorem pure {a : α} (h : Φ a T) : Wp ν (pure a) T Φ := fun r hr => by rw [mem_lawWith_pure] at hr; subst hr; exact h
theorem bind {f : α → Prog Z V β} {Ψ : β → Tab V → Prop} (h : Wp ν c T fun a T' => Wp ν (f a) T' Ψ) : Wp ν (c >>= f) T Ψ := fun r hr => by
  obtain ⟨u, hu, hr⟩ := mem_lawWith_seq.1 hr; exact h u hu r hr
theorem map {f : α → β} {Ψ : β → Tab V → Prop} (h : Wp ν c T fun a T' => Ψ (f a) T') : Wp ν (f <$> c) T Ψ := by
  rw [← bind_pure_comp]; exact bind (h.mono fun _ _ => pure)
theorem call (z : Z) (T : Tab V) : Wp ν (call (R := V) z) T fun a T' => T' z = some a := fun r hr => by
  rw [lawWith_call] at hr; exact (grows_ro z T r hr).2.1
theorem ite {Q : Prop} [Decidable Q] {c' : Prog Z V α} (h : Q → Wp ν c T Φ) (h' : ¬ Q → Wp ν c' T Φ) : Wp ν (if Q then c else c') T Φ := by
  split_ifs with e; exacts [h e, h' e]
theorem each {n : ℕ} {f : Fin n → Prog Z V α} {Q : Fin n → α → Tab V → Prop} (h : ∀ i T, Wp ν (f i) T (Q i))
    (keep : ∀ i a T T', Q i a T → Grows T T' → Q i a T') (T : Tab V) : Wp ν (Common.each n f) T fun a T' => ∀ i, Q i (a i) T' := by
  induction n generalizing T with
  | zero => exact pure fun i => i.elim0
  | succ n ih =>
    refine bind ((h 0 T).mono fun a T₁ q => bind (((ih (fun i => h i.succ) (fun i => keep i.succ) T₁).and (wp_grows _ _)).mono fun v T₂ w => pure ?_))
    exact Fin.cases (keep _ _ _ _ q w.2) w.1
end Wp

/-! ## Couplings along the rules -/
theorem and_left {γ δ : Type} {Rel : γ → δ → Prop} {μ : PMF γ} {μ' : PMF δ} {E : γ → Prop} (c : Coupled Rel 1 0 μ μ') (h : ∀ a ∈ μ.support, E a) :
    Coupled (fun a b => Rel a b ∧ E a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr _ (g' := fun a => if E a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le, hF a b ⟨r, e⟩, zero_le]
theorem bind_rel {γ γ' δ δ' : Type} {Rel₀ : γ → γ' → Prop} {Rel : δ → δ' → Prop} {μ : PMF γ} {μ' : PMF γ'} {f : γ → PMF δ} {f' : γ' → PMF δ'}
    (c : Coupled Rel₀ 1 0 μ μ') (h : ∀ a a', Rel₀ a a' → Coupled Rel 1 0 (f a) (f' a')) : Coupled Rel 1 0 (μ.bind f) (μ'.bind f') :=
  (c.bind h).mono (fun _ _ e => e) (by simp) (by simp)
theorem mean_lazy (c : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) : mean (lazy ν c T) φ = mean (lawWith (ro ν) c T) fun r => φ r.1 := by
  rw [lazy_eq_lawWith, mean_map]; rfl
theorem fair_le {X ρ σ τ : Type} {Y : X → Type} {A : ρ → X → Prop} {after : ρ → (x : X) → Y x → ρ} {h : (x : X) → σ → PMF (Y x × σ)}
    {h' : (x : X) → τ → PMF (Y x × τ)} (Inv : ρ → σ → τ → Prop)
    (step : ∀ B s t x, A B x → Inv B s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv (after B x r.1) r.2 r'.2) 1 0 (h x s) (h' x t))
    {D : Prog X Y Prop} {B s t} (f : Fair A (fun _ _ => True) after D B) (i : Inv B s t) :
    mean (lawWith h D s) (fun r => ind r.1) ≤ mean (lawWith h' D t) fun r => ind r.1 := by
  induction D generalizing B s t with
  | ret a => simp only [lawWith, mean_pure, le_refl]
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b hb => ih b (f b hb) i
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have := step B s t x f.1 i (fun r => mean (lawWith h (k r.1) r.2) fun r => ind r.1) (fun r => mean (lawWith h' (k r.1) r.2) fun r => ind r.1)
      (fun _ => mean_ind_le_one ..) fun r r' e => e.1 ▸ ih _ (f.2 _ trivial) e.2
    rwa [one_mul, add_zero] at this
theorem ro_same {T T' : Tab V} {x : Z} (e : T x = T' x) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = update T x (some r.1) ∧ r'.2 = update T' x (some r.1)) 1 0 (ro ν x T) (ro ν x T') := by
  rcases u : T x with _ | v
  · rw [ro_none ν u, ro_none ν (e.symm.trans u)]
    exact Coupled.map ((Coupled.refl _).mono (fun _ _ r => r ▸ ⟨rfl, rfl, rfl⟩) le_rfl le_rfl)
  · have u' := e.symm.trans u
    rw [ro_some ν u, ro_some ν u']
    exact .pure ⟨rfl, by rw [← u, update_eq_self], by rw [← u', update_eq_self]⟩
/-- The same code on tables that agree on all cells that it reads. -/
theorem Only.coupled {c : Prog Z V α} (h : Only P c) {T T' : Tab V} (e : ∀ z, P z → T z = T' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ z, P z → r.2 z = r'.2 z) ∧ (∀ z, ¬ P z → r.2 z = T z) ∧ ∀ z, ¬ P z → r'.2 z = T' z) 1 0
      (lawWith (ro ν) c T) (lawWith (ro ν) c T') := by
  induction c generalizing T T' with
  | ret a => exact .pure ⟨rfl, e, fun _ _ => rfl, fun _ _ => rfl⟩
  | draw l k ih =>
    exact bind_rel (Coupled.refl l) fun a b r => by subst r; exact ih a (h a) e
  | ask x k ih =>
    refine bind_rel (ro_same (e x h.1)) fun r r' ⟨a, b, c⟩ => ?_
    rw [← a]
    refine (ih r.1 (h.2 _) (T := r.2) (T' := r'.2) fun z pz => ?_).mono (fun s s' ⟨d, d', d'', d'''⟩ => ⟨d, d', fun z n => ?_, fun z n => ?_⟩) le_rfl le_rfl
    · rw [b, c]; by_cases w : z = x
      · subst w; simp
      · simp only [update_of_ne w, e z pz]
    · rw [d'' z n, b, update_of_ne fun w : z = x => n (w ▸ h.1)]
    · rw [d''' z n, c, update_of_ne fun w : z = x => n (w ▸ h.1)]

variable {p : Profile} {R : Rings p}
instance (z : Table R) : Countable z.Val := by
  rcases z with (_ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact Finite.to_countable
theorem win_lazy {X σ : Type} {Y : X → Type} (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) :
    win h s D = lazy Table.law (D.serve h s >>= fun r => pure r.1) (fun _ => none) True := by
  rw [← mean_ind_true, mean_lazy, mean_lawWith_seq, win]
  simp only [mean_lawWith_pure]
theorem onCells_look (z : Table R) : onCells (look z) = call (R := Table.Val) z := via_call ..
theorem onCells_pure (a : α) : onCells (R := R) (pure a) = pure a := rfl
theorem onCells_sample (l : PMF α) : onCells (R := R) (sample l) = sample l := rfl
theorem onCells_bind (q : Bare R α) (f : α → Bare R β) : onCells (q >>= f) = onCells q >>= fun a => onCells (f a) := via_bind ..
theorem onCells_map (f : α → β) (q : Bare R α) : onCells (f <$> q) = f <$> onCells q := via_map ..
theorem onCells_each {n} (f : Fin n → Bare R α) : onCells (each n f) = each n fun i => onCells (f i) := via_each ..
theorem onCells_ite (c : Prop) [Decidable c] (q q' : Bare R α) : onCells (if c then q else q') = if c then onCells q else onCells q' := via_ite ..

end LargeFew.Wire.Coins'
