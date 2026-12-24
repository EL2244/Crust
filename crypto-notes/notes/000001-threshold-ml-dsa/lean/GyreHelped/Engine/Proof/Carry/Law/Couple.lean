import Common.Tools.Law
/-! # Couplings with no loss, and programs that make the same calls

`Cpl Rel p p'` says that each test of `p` lies below every test of `p'` that dominates it along `Rel`. It composes along binds.
`Tw Pc P t t'` says that two programs make the same draws and the same calls, each call meeting `Pc`, and end in results related
by `P`. Two such programs, run under two hosts that are coupled on every call that meets `Pc`, are coupled (`Tw.cpl`). -/
noncomputable section
namespace GyreHelped.Engine.MidLaw
open Common Classical Function
open scoped ENNReal

/-! ## Couplings -/

section Cpl
variable {α β α' β' γ : Type}
/-- Every test of `p` is at most the mean under `p'` of any test that dominates it along `Rel`. -/
def Cpl (Rel : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞), (∀ a b, Rel a b → F a ≤ F' b) → mean p F ≤ mean p' F'
variable {Rel Rel' : α → β → Prop} {p : PMF α} {p' : PMF β}
theorem Cpl.mono (c : Cpl Rel p p') (h : ∀ a b, Rel a b → Rel' a b) : Cpl Rel' p p' :=
  fun F F' hF => c F F' fun a b r => hF a b (h a b r)
theorem Cpl.pure {a : α} {b : β} (r : Rel a b) : Cpl Rel (PMF.pure a) (PMF.pure b) := fun F F' h => by
  simpa using h a b r
theorem Cpl.bind {f : α → PMF α'} {f' : β → PMF β'} {Rel₂ : α' → β' → Prop} (c : Cpl Rel p p')
    (c₂ : ∀ a b, Rel a b → Cpl Rel₂ (f a) (f' b)) : Cpl Rel₂ (p.bind f) (p'.bind f') := fun F F' h => by
  rw [mean_bind, mean_bind]
  exact c _ _ fun a b r => c₂ a b r F F' h
/-- The same draw on both sides. -/
theorem Cpl.same (l : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ b, Cpl Rel (f b) (f' b)) :
    Cpl Rel (l.bind f) (l.bind f') := fun F F' hF => by
  rw [mean_bind, mean_bind]
  exact mean_mono _ fun b _ => h b F F' hF
/-- The same draw, read through a map on each side. -/
theorem Cpl.same_map (l : PMF γ) {f : γ → α} {f' : γ → β} (h : ∀ b, Rel (f b) (f' b)) : Cpl Rel (l.map f) (l.map f') :=
  fun F F' hF => by
    rw [mean_map, mean_map]
    exact mean_mono _ fun b _ => hF _ _ (h b)
theorem Cpl.map {f : α → α'} {f' : β → β'} {Rel₂ : α' → β' → Prop} (c : Cpl (fun a b => Rel₂ (f a) (f' b)) p p') :
    Cpl Rel₂ (p.map f) (p'.map f') := fun F F' h => by
  rw [mean_map, mean_map]
  exact c _ _ fun a b r => h _ _ r
theorem Cpl.map_left {f : α → α'} {Rel₂ : α' → β → Prop} (c : Cpl (fun a b => Rel₂ (f a) b) p p') :
    Cpl Rel₂ (p.map f) p' := fun F F' h => by
  rw [mean_map]
  exact c _ _ fun a b r => h _ _ r
/-- What holds on the support of the second distribution joins the relation. -/
theorem Cpl.and_right (c : Cpl Rel p p') {S : β → Prop} (hS : ∀ b ∈ p'.support, S b) :
    Cpl (fun a b => Rel a b ∧ S b) p p' := fun F F' h => by
  rw [mean_congr p' (g' := fun b => if S b then F' b else ⊤) fun b hb => (if_pos (hS b hb)).symm]
  refine c _ _ fun a b r => ?_
  by_cases hb : S b
  · rw [if_pos hb]; exact h a b ⟨r, hb⟩
  · rw [if_neg hb]; exact le_top
/-- What holds on the support of the first distribution joins the relation. -/
theorem Cpl.and_left (c : Cpl Rel p p') {S : α → Prop} (hS : ∀ a ∈ p.support, S a) :
    Cpl (fun a b => Rel a b ∧ S a) p p' := fun F F' h => by
  rw [mean_congr p (g' := fun a => if S a then F a else 0) fun a ha => (if_pos (hS a ha)).symm]
  refine c _ _ fun a b r => ?_
  by_cases ha : S a
  · rw [if_pos ha]; exact h a b ⟨r, ha⟩
  · rw [if_neg ha]; exact zero_le
end Cpl

/-! ## Programs that make the same calls -/

section Tw
variable {Q : Type} {R : Q → Type} {α β α' β' γ σ τ : Type}
/-- Two programs make the same draws and the same calls, each call meeting `Pc`, and their results are related by `P`. -/
inductive Tw (Pc : Q → Prop) (P : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : P a b → Tw Pc P (.ret a) (.ret b)
  | draw {γ : Type} {l : PMF γ} {k : γ → Prog Q R α} {k' : γ → Prog Q R β} :
      (∀ b, Tw Pc P (k b) (k' b)) → Tw Pc P (.draw l k) (.draw l k')
  | ask {x : Q} {k : R x → Prog Q R α} {k' : R x → Prog Q R β} :
      Pc x → (∀ r, Tw Pc P (k r) (k' r)) → Tw Pc P (.ask x k) (.ask x k')
/-- Each call of the program meets `Pc`. -/
abbrev Only (Pc : Q → Prop) (c : Prog Q R α) : Prop := Tw Pc Eq c c
variable {Pc : Q → Prop}
theorem Tw.mono {P P' : α → β → Prop} {t : Prog Q R α} {t' : Prog Q R β} (h : Tw Pc P t t')
    (hP : ∀ a b, P a b → P' a b) : Tw Pc P' t t' := by
  induction h with
  | ret h => exact .ret (hP _ _ h)
  | draw _ ih => exact .draw ih
  | ask hx _ ih => exact .ask hx ih
theorem Tw.pure {P : α → β → Prop} {a : α} {b : β} (h : P a b) :
    Tw Pc P (Pure.pure a : Prog Q R α) (Pure.pure b : Prog Q R β) := .ret h
theorem Tw.bind {P₁ : α → β → Prop} {P : α' → β' → Prop} {c : Prog Q R α} {c' : Prog Q R β} {f : α → Prog Q R α'}
    {f' : β → Prog Q R β'} (h : Tw Pc P₁ c c') (hf : ∀ a b, P₁ a b → Tw Pc P (f a) (f' b)) :
    Tw Pc P (c >>= f) (c' >>= f') := by
  induction h with
  | ret h => exact hf _ _ h
  | draw _ ih => exact .draw ih
  | ask hx _ ih => exact .ask hx ih
/-- One program first, then two related ones. -/
theorem Tw.bind_same {P : α' → β' → Prop} {c : Prog Q R α} {f : α → Prog Q R α'} {f' : α → Prog Q R β'} (h : Only Pc c)
    (hf : ∀ a, Tw Pc P (f a) (f' a)) : Tw Pc P (c >>= f) (c >>= f') := h.bind fun a _ e => e ▸ hf a
theorem Tw.map {P : α' → β' → Prop} {c : Prog Q R α} {f : α → α'} {f' : α → β'} (h : Only Pc c)
    (hf : ∀ a, P (f a) (f' a)) : Tw Pc P (f <$> c) (f' <$> c) := h.bind fun a _ e => e ▸ .ret (hf a)
theorem Only.pure (a : α) : Only Pc (Pure.pure a : Prog Q R α) := .ret rfl
theorem Only.bind {c : Prog Q R α} {f : α → Prog Q R β} (h : Only Pc c) (hf : ∀ a, Only Pc (f a)) : Only Pc (c >>= f) :=
  Tw.bind_same h hf
theorem Only.map {c : Prog Q R α} {f : α → β} (h : Only Pc c) : Only Pc (f <$> c) := Tw.map h fun _ => rfl
theorem Only.call {x : Q} (h : Pc x) : Only Pc (call x : Prog Q R (R x)) := .ask h fun _ => .ret rfl
theorem Only.sample (l : PMF α) : Only Pc (sample l : Prog Q R α) := .draw fun _ => .ret rfl
theorem Only.each {n : ℕ} {f : Fin n → Prog Q R α} (hf : ∀ i, Only Pc (f i)) : Only Pc (each n f) := by
  induction n with
  | zero => exact Only.pure _
  | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => Only.pure _
theorem Only.mapM (l : List α) {f : α → Prog Q R β} (hf : ∀ a, Only Pc (f a)) : Only Pc (l.mapM f) := by
  induction l with
  | nil => exact Only.pure _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (hf a).bind fun _ => ih.bind fun _ => Only.pure _
theorem Only.foldlM (l : List α) {f : γ → α → Prog Q R γ} (hf : ∀ k, ∀ a ∈ l, Only Pc (f k a)) (k : γ) :
    Only Pc (l.foldlM f k) := by
  induction l generalizing k with
  | nil => exact Only.pure _
  | cons a l ih => exact (hf k a (.head _)).bind fun k' => ih (fun k b hb => hf k b (.tail _ hb)) k'
theorem Only.digest (H : Bytes → Out) (pk : PK) (m : Bytes) :
    Only Pc (digest (fun x => (Pure.pure (H x) : Prog Q R Out)) pk m) := Only.pure _

/-- Two programs that make the same calls, under two hosts that are coupled on each such call, with an invariant of their
states. -/
theorem Tw.cpl {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (hh : ∀ x s t, Pc x → Inv s t → Cpl (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) (h x s) (h' x t))
    {P : α → β → Prop} {c : Prog Q R α} {c' : Prog Q R β} (hc : Tw Pc P c c') {s : σ} {t : τ} (hs : Inv s t) :
    Cpl (fun r r' => P r.1 r'.1 ∧ Inv r.2 r'.2) (lawWith h c s) (lawWith h' c' t) := by
  induction hc generalizing s t with
  | ret e => exact Cpl.pure ⟨e, hs⟩
  | draw _ ih => exact Cpl.same _ fun b => ih b hs
  | ask hx _ ih =>
    refine (hh _ s t hx hs).bind ?_
    rintro ⟨a, s'⟩ ⟨b, t'⟩ ⟨e, i⟩
    cases e
    exact ih a i
/-- Every program makes calls that meet the trivial test. -/
theorem only_all (c : Prog Q R α) : Only (fun _ => True) c := by
  induction c with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw ih
  | ask x k ih => exact .ask trivial ih
end Tw
end GyreHelped.Engine.MidLaw
