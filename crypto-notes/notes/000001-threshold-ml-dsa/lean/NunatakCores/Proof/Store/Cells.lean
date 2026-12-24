import NunatakCores.Proof.Tools
import Common.Tools.Prog
/-! # Code that touches some cells of a store alone, and code that reads or sets a list of cells -/
noncomputable section
namespace NunatakCores
open Classical Function Common
open scoped ENNReal
variable {ι β α γ : Type}

/-- Code that calls a store. -/
abbrev Code (ι β α : Type) := Prog (Op ι β) Op.Ans α
def getCell (i : ι) : Code ι β β := call (R := Op.Ans) (.get i)
def putCell (i : ι) (l : PMF β) : Code ι β Unit := call (R := Op.Ans) (.put i l)
def Op.cell : Op ι β → ι | .put i _ => i | .get i => i

/-- A coupling may read the supports. -/
theorem coupled_support {Rel : α → γ → Prop} {l : PMF α} {l' : PMF γ} (c : Coupled Rel 1 0 l l') :
    Coupled (fun a b => Rel a b ∧ a ∈ l.support ∧ b ∈ l'.support) 1 0 l l' := by
  intro F F' h1 h
  have := c (fun a => if a ∈ l.support then F a else 0) (fun b => if b ∈ l'.support then F' b else ⊤)
    (fun a => by split_ifs; exacts [h1 a, zero_le]) fun a b r => by
      split_ifs with x y
      · exact h a b ⟨r, x, y⟩
      · exact le_top
      · exact zero_le
      · exact zero_le
  rwa [mean_congr l (g' := F) fun a ha => if_pos ha, mean_congr l' (g' := F') fun a ha => if_pos ha] at this
/-- Two images of one distribution. -/
theorem coupled_maps {δ : Type} {Rel : α → γ → Prop} (l : PMF δ) (f : δ → α) (f' : δ → γ) (h : ∀ x, Rel (f x) (f' x)) :
    Coupled Rel 1 0 (l.map f) (l.map f') :=
  Coupled.map ((Coupled.refl l).mono (fun a _ e => e ▸ h a) le_rfl le_rfl)
theorem coupled_bind {δ δ' : Type} {Rel : α → γ → Prop} {Rel₂ : δ → δ' → Prop} {l : PMF α} {l' : PMF γ} {f : α → PMF δ}
    {f' : γ → PMF δ'} (c : Coupled Rel 1 0 l l') (c₂ : ∀ a b, Rel a b → Coupled Rel₂ 1 0 (f a) (f' b)) :
    Coupled Rel₂ 1 0 (l.bind f) (l'.bind f') := by simpa using c.bind c₂

/-- Each call of the code names a cell in `S`. -/
def Within (S : ι → Prop) : Code ι β α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Within S (k b)
  | .ask x k => S x.cell ∧ ∀ r, Within S (k r)
namespace Within
variable {S S' : ι → Prop}
theorem pure (a : α) : Within S (Pure.pure a : Code ι β α) := trivial
theorem bind {D : Code ι β α} {f : α → Code ι β γ} (h : Within S D) (hf : ∀ a, Within S (f a)) : Within S (D >>= f) := by
  induction D with
  | ret a => exact hf a
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {D : Code ι β α} (f : α → γ) (h : Within S D) : Within S (f <$> D) := h.bind fun _ => trivial
theorem sample (l : PMF α) : Within S (Common.sample l : Code ι β α) := fun _ => trivial
theorem get {i : ι} (h : S i) : Within S (getCell i : Code ι β β) := ⟨h, fun _ => trivial⟩
theorem put {i : ι} (h : S i) (l : PMF β) : Within S (putCell i l) := ⟨h, fun _ => trivial⟩
theorem each {n : ℕ} {f : Fin n → Code ι β α} (h : ∀ i, Within S (f i)) : Within S (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem ite {c : Prop} [Decidable c] {D D' : Code ι β α} (h : c → Within S D) (h' : ¬ c → Within S D') :
    Within S (if c then D else D') := by split_ifs with e; exacts [h e, h' e]

/-- On two stores that agree on `S`, the code gives one result, the stores agree on `S` again, and other cells stay. -/
theorem agree (late : ι → Prop) {D : Code ι β α} (h : Within S D) {c c' : ι → PMF β} (e : ∀ i, S i → c i = c' i) :
    Coupled (fun r r' => r.1 = r'.1 ∧ (∀ i, S i → r.2 i = r'.2 i) ∧ ∀ i, ¬ S i → r.2 i = c i ∧ r'.2 i = c' i) 1 0
      (lawWith (store late) D c) (lawWith (store late) D c') := by
  induction D generalizing c c' with
  | ret a => exact .pure ⟨rfl, e, fun _ _ => ⟨rfl, rfl⟩⟩
  | draw l k ih => exact coupled_bind (.refl l) fun a b r => r ▸ ih a (h a) e
  | ask x k ih =>
    have up (j : ι) (hj : S j) (l : PMF β) : (∀ i, S i → update c j l i = update c' j l i) ∧
        ∀ i, ¬ S i → update c j l i = c i ∧ update c' j l i = c' i :=
      ⟨fun i hi => by by_cases a : i = j <;> simp [a, e i hi], fun i hi => by
        have a : i ≠ j := fun a => hi (a ▸ hj)
        exact ⟨update_of_ne a .., update_of_ne a ..⟩⟩
    have one : Coupled (fun r r' => r.1 = r'.1 ∧ (∀ i, S i → r.2 i = r'.2 i) ∧ ∀ i, ¬ S i → r.2 i = c i ∧ r'.2 i = c' i) 1 0
        (store late x c) (store late x c') := by
      cases x with
      | put j l =>
        simp only [store]
        split_ifs
        · exact .pure ⟨trivial, up j h.1 l⟩
        · exact coupled_maps l _ _ fun v => ⟨trivial, up j h.1 _⟩
      | get j =>
        simp only [store, e j h.1]
        exact coupled_maps _ _ _ fun v => ⟨rfl, up j h.1 _⟩
    refine coupled_bind one ?_
    rintro ⟨r, d⟩ ⟨r', d'⟩ ⟨a, b, f⟩
    cases a
    exact (ih r (h.2 r) b).mono (fun y y' t => ⟨t.1, t.2.1, fun i hi =>
      ⟨(t.2.2 i hi).1.trans (f i hi).1, (t.2.2 i hi).2.trans (f i hi).2⟩⟩) le_rfl le_rfl
end Within

/-! ## Single calls and lists of calls -/
variable (late : ι → Prop)
theorem law_get (i : ι) (c : ι → PMF β) :
    lawWith (store late) (getCell i) c = (c i).map fun v => (v, update c i (.pure v)) := lawWith_call (h := store late) _ _
theorem law_put_late {i : ι} (h : late i) (l : PMF β) (c : ι → PMF β) :
    lawWith (store late) (putCell i l) c = .pure ((), update c i l) := (lawWith_call (h := store late) _ _).trans (if_pos h)
theorem law_put_early {i : ι} (h : ¬ late i) (l : PMF β) (c : ι → PMF β) :
    lawWith (store late) (putCell i l) c = l.map fun v => ((), update c i (.pure v)) :=
  (lawWith_call (h := store late) _ _).trans (if_neg h)
theorem law_get_point {i : ι} {c : ι → PMF β} {v : β} (h : c i = .pure v) : lawWith (store late) (getCell i) c = .pure (v, c) := by
  rw [law_get, h, PMF.pure_map, ← h, update_eq_self]
/-- Cells that hold points are read with no change. -/
theorem law_gets_points {n : ℕ} (h : Fin n → ι) {c : ι → PMF β} {v : Fin n → β} (e : ∀ o, c (h o) = .pure (v o)) :
    lawWith (store late) (each n fun o => getCell (h o)) c = .pure (v, c) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, c)) (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [each, lawWith_seq, law_get_point late (e 0), PMF.pure_bind, ih (fun o => h o.succ) (v := fun o => v o.succ) fun o => e _,
      lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, c)) (Fin.cons_self_tail v)
theorem extend_zero (h : Fin 0 → ι) (l : Fin 0 → γ) (c : ι → γ) : extend h l c = c :=
  funext fun i => extend_apply' l c i fun e => e.choose.elim0
theorem extend_cons {n : ℕ} {h : Fin (n + 1) → ι} (hi : Injective h) (l : Fin (n + 1) → γ) (c : ι → γ) :
    extend (fun o : Fin n => h o.succ) (fun o => l o.succ) (update c (h 0) (l 0)) = extend h l c := by
  funext i
  by_cases a : ∃ o, h o = i
  · obtain ⟨o, rfl⟩ := a
    rw [hi.extend_apply]
    refine Fin.cases ?_ (fun o => ?_) o
    · rw [extend_apply' _ _ _ (by rintro ⟨o, e⟩; exact Fin.succ_ne_zero _ (hi e)), update_self]
    · exact (hi.comp (Fin.succ_injective n)).extend_apply _ _ o
  · rw [extend_apply' _ _ _ a, extend_apply' _ _ _ (by rintro ⟨o, e⟩; exact a ⟨_, e⟩), update_of_ne fun e => a ⟨0, e.symm⟩]
/-- Late cells take their distributions. -/
theorem law_puts_late {n : ℕ} {h : Fin n → ι} (hi : Injective h) (hl : ∀ o, late (h o)) (l : Fin n → PMF β) (c : ι → PMF β) :
    lawWith (store late) (each n fun o => putCell (h o) (l o)) c = .pure (fun _ => (), extend h l c) := by
  induction n generalizing c with
  | zero => exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (extend_zero h _ c).symm)
  | succ n ih =>
    simp only [each, lawWith_seq, law_put_late late (hl 0), PMF.pure_bind, lawWith_pure]
    rw [ih (h := fun o => h o.succ) (hi.comp (Fin.succ_injective n)) fun o => hl _, PMF.pure_bind]
    exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (extend_cons hi l c))
/-- Early cells take independent draws. -/
theorem law_puts_early {n : ℕ} {h : Fin n → ι} (hi : Injective h) (hl : ∀ o, ¬ late (h o)) (l : Fin n → PMF β) (c : ι → PMF β) :
    lawWith (store late) (each n fun o => putCell (h o) (l o)) c =
      (each n l).map fun v => (fun _ => (), extend h (fun o => .pure (v o)) c) := by
  induction n generalizing c with
  | zero =>
    refine Eq.trans ?_ (PMF.pure_map _ _).symm
    exact congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) (extend_zero h (fun o => PMF.pure (Fin.elim0 o)) c).symm)
  | succ n ih =>
    simp only [each, lawWith_seq, law_put_early late (hl 0), PMF.bind_map, lawWith_pure, comp_def]
    simp only [ih (h := fun o => h o.succ) (hi.comp (Fin.succ_injective n)) fun o => hl _, PMF.bind_map, comp_def, bind, pure,
      PMF.map_bind, PMF.pure_map]
    refine congrArg _ (funext fun a => congrArg _ (funext fun v => congrArg PMF.pure (Prod.ext (Subsingleton.elim _ _) ?_)))
    exact extend_cons hi (fun o => .pure (Fin.cons (α := fun _ => β) a v o)) c
/-- Cells that are drawn early hold points. -/
theorem points_stay {D : Code ι β α} {c : ι → PMF β} (h : ∀ i, ¬ late i → ∃ v, c i = .pure v) :
    ∀ r ∈ (lawWith (store late) D c).support, ∀ i, ¬ late i → ∃ v, r.2 i = .pure v := by
  refine lawWith_inv (Inv := fun c : ι → PMF β => ∀ i, ¬ late i → ∃ v, c i = .pure v) ?_ D h
  intro x c h r hr i hi
  have up (j : ι) (v : β) : ∃ w, update c j (.pure v) i = .pure w := by
    by_cases a : i = j
    · exact ⟨v, by rw [a, update_self]⟩
    · rw [update_of_ne a]; exact h i hi
  cases x with
  | put j l =>
    simp only [store] at hr
    split_ifs at hr with e
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]
      show ∃ v, update c j l i = _
      rw [update_of_ne fun a : i = j => hi (a ▸ e)]; exact h i hi
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact up j v
  | get j => obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact up j v
end NunatakCores
