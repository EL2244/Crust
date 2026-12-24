import Nunatak.Engine.Keygen.Proof.Coupling.TabRel
import Common.Tools.Given
/-! # Two runs of the code, call by call

The judgement `J` relates a program of the code in the simulator's game to one in the ideal game, within a run whose records
are drawn: the tables stay related and the results meet a relation, unless the left table has left the values that the
coupling was chosen for, or holds a forged keyed hash. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb] {α β α' β' : Type}

theorem exists_not_node (hE : 2 ^ 16 < Fintype.card G.E) : ∃ z, ¬ Check.IsNode G.nodes z := by
  by_contra h
  push Not at h
  have : Surjective G.nd := fun z => by
    obtain ⟨k, hk, e⟩ := h z
    exact ⟨⟨k, hk⟩, by rw [← e, FieldQ.nodes, dif_pos hk]⟩
  have := Fintype.card_le_of_surjective _ this
  simp at this; omega
theorem chain_not_node (hE : 2 ^ 16 < Fintype.card G.E) {s h} {a : Weights G × Str32 × G.E}
    (ha : a ∈ (Call.law (κ := κ) (.chain s h)).support) : ¬ Check.IsNode G.nodes a.2.2 := by
  simp only [Call.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ha
  obtain ⟨w, -, p, -, z, hz, rfl⟩ := ha
  obtain ⟨z₀, h0⟩ := exists_not_node hE
  exact given_passes (test := fun z => ¬ Check.IsNode G.nodes z) (event_ne_zero_iff.2 ⟨z₀, h0, by simp⟩) hz

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (x : ℕ → Ctx G)

/-- Some extension of the table fixes the digests and coins of `x`. -/
def Alive (T : Table G κ Yb) : Prop := ∃ U, Extends T U ∧ ∀ k, (x k).Reads F c U k
/-- The table has left the values of `x`, or holds a forged keyed hash. -/
def DeadT (T : Table G κ Yb) : Prop := ¬ Alive F c x T ∨ Forged T
theorem DeadT.mono {T T' : Table G κ Yb} (e : Extends T T') (d : DeadT F c x T) : DeadT F c x T' := by
  rcases d with d | ⟨k, s, j, y, y', h, n, a, b⟩ | ⟨k, s, j, y, y', h, n, a, b⟩
  · exact Or.inl fun ⟨U, e', r⟩ => d ⟨U, e.trans e', r⟩
  · exact Or.inr (Or.inl ⟨k, s, j, y, y', h, n, e _ _ a, e _ _ b⟩)
  · exact Or.inr (Or.inr ⟨k, s, j, y, y', h, n, e _ _ a, e _ _ b⟩)
theorem deadT_sticky : Sticky (table (G := G) (κ := κ) (Yb := Yb)) (DeadT F c x) :=
  sticky_of_extends _ _ fun _ _ e d => d.mono F c x e

/-- A run and name whose records and key are drawn, and the keys of the pairs with the corrupt party. -/
structure Env (G : FieldQ) where
  (k : ℕ) (s : Str64) (v v' : Plain G) (a : Rho × Pair) (kf : Party → Keys)
/-- The tables are related, and hold the records of `E`. -/
def Inv (E : Env G) (T T' : Table G κ Yb) : Prop := TabRel F c x T T' ∧ Drawn T T' E.k E.s E.v E.v' E.a

/-- Two programs over the tables, from a left table that extends `T₀`. -/
def JT (E : Env G) (T₀ : Table G κ Yb) (p : TProg G κ Yb α) (p' : TProg G κ Yb β) (Q : α → β → Table G κ Yb → Prop) : Prop :=
  ∀ T T', Extends T₀ T → Inv F c x E T T' →
    Until table table (DeadT F c x) (fun r r' => Inv F c x E r.2 r'.2 ∧ Extends T r.2 ∧ Q r.1 r'.1 r.2) p T p' T'

variable {F c x} {E : Env G} {T₀ : Table G κ Yb}
namespace JT
theorem pure {a : α} {b : β} {Q : α → β → Table G κ Yb → Prop} (h : ∀ T, Extends T₀ T → ¬ DeadT F c x T → Q a b T) :
    JT F c x E T₀ (pure a) (pure b) Q := fun T _ e i => by
  by_cases d : DeadT F c x T
  · exact Until.dead (deadT_sticky F c x) d
  · exact Until.pure ⟨i, Extends.refl _, h T e d⟩
theorem bind {p : TProg G κ Yb α} {p' : TProg G κ Yb β} {f : α → TProg G κ Yb α'} {f' : β → TProg G κ Yb β'}
    {Q : α → β → Table G κ Yb → Prop} {Q' : α' → β' → Table G κ Yb → Prop} (h : JT F c x E T₀ p p' Q)
    (k : ∀ a b T₁, Extends T₀ T₁ → Q a b T₁ → JT F c x E T₁ (f a) (f' b) Q') : JT F c x E T₀ (p >>= f) (p' >>= f') Q' :=
  fun T T' e i => Until.bind (deadT_sticky F c x) (h T T' e i) fun r r' _ ⟨i', e', q⟩ =>
    (k _ _ _ (e.trans e') q _ _ (Extends.refl _) i').mono fun _ _ _ ⟨a, b, c⟩ => ⟨a, e'.trans b, c⟩
theorem mono {p : TProg G κ Yb α} {p' : TProg G κ Yb β} {Q Q' : α → β → Table G κ Yb → Prop} (h : JT F c x E T₀ p p' Q)
    (i : ∀ a b T T', Extends T₀ T → Inv F c x E T T' → ¬ DeadT F c x T → Q a b T → Q' a b T) : JT F c x E T₀ p p' Q' :=
  fun T T' e j => (h T T' e j).mono fun _ _ d ⟨a, b, c⟩ => ⟨a, b, i _ _ _ _ (e.trans b) a d c⟩
/-- The judgement may use the match of the records. -/
theorem with_match {p : TProg G κ Yb α} {p' : TProg G κ Yb β} {Q : α → β → Table G κ Yb → Prop}
    (h : (x E.k).Match F c E.v E.v' E.a → JT F c x E T₀ p p' Q) : JT F c x E T₀ p p' Q :=
  fun T T' e i => h (i.1.at i.2).1 T T' e i
theorem with_alive {p : TProg G κ Yb α} {p' : TProg G κ Yb β} {Q : α → β → Table G κ Yb → Prop}
    (h : ∀ T T' : Table G κ Yb, Inv F c x E T T' → ¬ DeadT F c x T → JT F c x E T₀ p p' Q) : JT F c x E T₀ p p' Q := fun T T' e i => by
  by_cases d : DeadT F c x T
  · exact Until.dead (deadT_sticky F c x) d
  · exact h T T' i d T T' e i
theorem dead {p : TProg G κ Yb α} {p' : TProg G κ Yb β} {Q : α → β → Table G κ Yb → Prop} (d : DeadT F c x T₀) :
    JT F c x E T₀ p p' Q := fun _ _ e _ => Until.dead (deadT_sticky F c x) (d.mono F c x e)

theorem shared (hE : 2 ^ 16 < Fintype.card G.E) {z : Pt G κ} (hz : z.Shared) :
    JT F c x E T₀ (at' z) (at' z) fun a b T => a = b ∧ ∃ w, T z = some w ∧ a = z.view w := fun T T' _ i => by
  refine Until.call ?_
  have e := i.1.same z hz
  rcases h : T z with _ | w
  · rw [table, seen_none _ _ h, seen_none _ _ (e.symm.trans h)]
    refine Joint.of_map _ _ _ fun w hw => Or.inr ⟨⟨i.1.shared hz w fun s y a ha => ?_,
      i.2.mono (extends_update (Or.inr h)) (extends_update (Or.inr (e.symm.trans h)))⟩, extends_update (Or.inr h), rfl, w,
      by simp, rfl⟩
    by_cases hy : Pt.pub (.chain s y) = z
    · subst hy; rw [update_self] at ha; cases ha; exact chain_not_node hE hw
    · rw [update_of_ne hy] at ha; exact i.1.node _ _ _ ha
  · rw [table, seen_some _ _ h, seen_some _ _ (e.symm.trans h)]
    exact Joint.pure (Or.inr ⟨i, Extends.refl _, rfl, w, h, rfl⟩)

theorem dig (i : Idx) : JT F c x E T₀ (at' (.dig E.k E.s ((x E.k).name i) ((x E.k).input F c E.s E.v i)))
    (at' (.dig E.k E.s ((x E.k).name i) ((x E.k).input F c E.s E.v' i)))
    fun a b T => a = b ∧ T (.dig E.k E.s ((x E.k).name i) ((x E.k).input F c E.s E.v i)) = some a := fun T T' _ j => by
  refine Until.call ?_
  have e := (j.1.at j.2).2 i
  rcases h : T (.dig E.k E.s ((x E.k).name i) ((x E.k).input F c E.s E.v i)) with _ | w
  · rw [table, seen_none _ _ h, seen_none _ _ (e.symm.trans h)]
    exact Joint.of_map (unif Str64) _ _ fun w _ => Or.inr ⟨⟨j.1.dig j.2 i w,
      j.2.mono (extends_update (Or.inr h)) (extends_update (Or.inr (e.symm.trans h)))⟩, extends_update (Or.inr h), rfl,
      by simp [Pt.view]⟩
  · rw [table, seen_some _ _ h, seen_some _ _ (e.symm.trans h)]
    exact Joint.pure (Or.inr ⟨j, Extends.refl _, rfl, h⟩)

theorem mark {z z' : Pt G κ} (hz : z.Mark) (hz' : z'.Mark) : JT F c x E T₀ (at' z) (at' z') fun _ _ _ => True :=
  fun T T' _ i => by
  refine Until.call (Joint.indep _ _ fun r hr r' hr' => Or.inr ?_)
  have e := seen_extends _ _ hr; have e' := seen_extends _ _ hr'
  obtain ⟨w, rfl, -⟩ := mem_seen _ _ hr
  obtain ⟨w', rfl, -⟩ := mem_seen _ _ hr'
  exact ⟨⟨(i.1.mark_left hz w).mark_right hz' w', i.2.mono e e'⟩, e, trivial⟩
end JT

variable (F c x E T₀)
/-- Two programs of the code that do not stop. -/
def J (p : BProg G α) (p' : BProg G β) (Q : α → β → Table G κ Yb → Prop) : Prop :=
  JT F c x E T₀ (p.via (resolve c E.k E.s E.kf)) (p'.via (resolve c E.k E.s E.kf)) Q
/-- Two programs of the code: both stop, or both give values that meet `Q`. -/
def JO (p : AProg G α) (p' : AProg G β) (Q : α → β → Table G κ Yb → Prop) : Prop :=
  J F c x E T₀ p.run p'.run fun o o' T => Option.Rel (fun a b => Q a b T) o o'
variable {F c x E T₀}

namespace J
theorem pure {a : α} {b : β} {Q : α → β → Table G κ Yb → Prop} (h : ∀ T, Extends T₀ T → Q a b T) :
    J F c x E T₀ (pure a) (pure b) Q := JT.pure fun T e _ => h T e
theorem bind {p : BProg G α} {p' : BProg G β} {f : α → BProg G α'} {f' : β → BProg G β'}
    {Q : α → β → Table G κ Yb → Prop} {Q' : α' → β' → Table G κ Yb → Prop} (h : J F c x E T₀ p p' Q)
    (k : ∀ a b T₁, Extends T₀ T₁ → Q a b T₁ → J F c x E T₁ (f a) (f' b) Q') : J F c x E T₀ (p >>= f) (p' >>= f') Q' := by
  unfold J; rw [via_bind, via_bind]; exact JT.bind h k
theorem mono {p : BProg G α} {p' : BProg G β} {Q Q' : α → β → Table G κ Yb → Prop} (h : J F c x E T₀ p p' Q)
    (i : ∀ a b T, Extends T₀ T → Q a b T → Q' a b T) : J F c x E T₀ p p' Q' :=
  JT.mono h fun a b T _ e _ _ => i a b T e
theorem mono' {p : BProg G α} {p' : BProg G β} {Q Q' : α → β → Table G κ Yb → Prop} (h : J F c x E T₀ p p' Q)
    (i : ∀ a b T T', Extends T₀ T → Inv F c x E T T' → ¬ DeadT F c x T → Q a b T → Q' a b T) : J F c x E T₀ p p' Q' :=
  JT.mono h i
theorem with_match {p : BProg G α} {p' : BProg G β} {Q : α → β → Table G κ Yb → Prop}
    (h : (x E.k).Match F c E.v E.v' E.a → J F c x E T₀ p p' Q) : J F c x E T₀ p p' Q := JT.with_match h
theorem call {y y' : ACall G} {Q : y.Reply → y'.Reply → Table G κ Yb → Prop}
    (h : JT F c x E T₀ (resolve c E.k E.s E.kf y) (resolve c E.k E.s E.kf y') Q) : J F c x E T₀ (bask y) (bask y') Q := by
  unfold J bask; rwa [via_call, via_call]
end J

namespace JO
theorem pure {a : α} {b : β} {Q : α → β → Table G κ Yb → Prop} (h : ∀ T, Extends T₀ T → Q a b T) :
    JO F c x E T₀ (pure a) (pure b) Q := J.pure fun T e => .some (h T e)
theorem fail {Q : α → β → Table G κ Yb → Prop} : JO F c x E T₀ failure failure Q := J.pure fun _ _ => .none
theorem bind {p : AProg G α} {p' : AProg G β} {f : α → AProg G α'} {f' : β → AProg G β'}
    {Q : α → β → Table G κ Yb → Prop} {Q' : α' → β' → Table G κ Yb → Prop} (h : JO F c x E T₀ p p' Q)
    (k : ∀ a b T₁, Extends T₀ T₁ → Q a b T₁ → JO F c x E T₁ (f a) (f' b) Q') : JO F c x E T₀ (p >>= f) (p' >>= f') Q' := by
  unfold JO; rw [run_bind', run_bind']
  refine J.bind h fun o o' T e r => ?_
  cases r with
  | none => exact J.pure fun _ _ => .none
  | some r => exact k _ _ T e r
theorem mono {p : AProg G α} {p' : AProg G β} {Q Q' : α → β → Table G κ Yb → Prop} (h : JO F c x E T₀ p p' Q)
    (i : ∀ a b T, Extends T₀ T → Q a b T → Q' a b T) : JO F c x E T₀ p p' Q' :=
  J.mono h fun _ _ T e r => by
    cases r with
    | none => exact .none
    | some r => exact .some (i _ _ T e r)
theorem map {p : AProg G α} {p' : AProg G β} {f : α → α'} {g : β → β'} {Q : α' → β' → Table G κ Yb → Prop}
    (h : JO F c x E T₀ p p' fun a b T => Q (f a) (g b) T) (hQ : ∀ a b T T', Extends T T' → Q a b T → Q a b T') :
    JO F c x E T₀ (f <$> p) (g <$> p') Q := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact h.bind fun _ _ _ _ q => pure fun _ e => hQ _ _ _ _ e q
theorem with_match {p : AProg G α} {p' : AProg G β} {Q : α → β → Table G κ Yb → Prop}
    (h : (x E.k).Match F c E.v E.v' E.a → JO F c x E T₀ p p' Q) : JO F c x E T₀ p p' Q := J.with_match h
theorem with_alive {p : AProg G α} {p' : AProg G β} {Q : α → β → Table G κ Yb → Prop}
    (h : ∀ T T' : Table G κ Yb, Inv F c x E T T' → ¬ DeadT F c x T → JO F c x E T₀ p p' Q) : JO F c x E T₀ p p' Q := by
  unfold JO J at *; exact JT.with_alive h
theorem dead {p : AProg G α} {p' : AProg G β} {Q : α → β → Table G κ Yb → Prop} (d : DeadT F c x T₀) :
    JO F c x E T₀ p p' Q := by unfold JO J; exact JT.dead d
theorem lift {p : BProg G α} {p' : BProg G β} {Q : α → β → Table G κ Yb → Prop} (h : J F c x E T₀ p p' Q)
    (hQ : ∀ a b T T', Extends T T' → Q a b T → Q a b T') : JO F c x E T₀ (lift p) (lift p') Q :=
  J.bind h fun _ _ _ _ q => J.pure fun _ e => .some (hQ _ _ _ _ e q)
/-- A result that does not read the table. -/
theorem lift' {p : BProg G α} {p' : BProg G β} {Q : α → β → Prop} (h : J F c x E T₀ p p' fun a b _ => Q a b) :
    JO F c x E T₀ (Couple.lift p) (Couple.lift p') fun a b _ => Q a b := lift h fun _ _ _ _ _ q => q
theorem opt {o : Option α} {o' : Option β} {Q : α → β → Prop} (h : Option.Rel Q o o') :
    JO F c x E T₀ (opt o) (opt o') fun a b _ => Q a b ∧ o = some a ∧ o' = some b := J.pure fun _ _ => by
  cases h with
  | none => exact .none
  | some r => exact .some ⟨r, rfl, rfl⟩
theorem opt_eq {o o' : Option α} (h : o = o') :
    JO F c x E T₀ (Couple.opt o) (Couple.opt o') fun a b _ => a = b ∧ o = some a := J.pure fun _ _ => by
  subst h; cases o; exacts [.none, .some ⟨rfl, rfl⟩]
theorem check {b b' : Prop} (h : b ↔ b') : JO F c x E T₀ (check b) (check b') fun _ _ _ => b := by
  unfold Couple.check
  by_cases e : b
  · rw [if_pos e, if_pos (h.1 e)]; exact pure fun _ _ => e
  · rw [if_neg e, if_neg (mt h.2 e)]; exact fail
theorem mapM {ι ι' : Type} {f : ι → AProg G α} {f' : ι' → AProg G β} {R : ι → ι' → Prop}
    {Q : α → β → Table G κ Yb → Prop} (hQ : ∀ a b T T', Extends T T' → Q a b T → Q a b T')
    (h : ∀ i j T₁, Extends T₀ T₁ → R i j → JO F c x E T₁ (f i) (f' j) Q) {l : List ι} {l' : List ι'}
    (hl : List.Forall₂ R l l') :
    JO F c x E T₀ (l.mapM f) (l'.mapM f') fun a b T => List.Forall₂ (fun a b => Q a b T) a b := by
  induction hl generalizing T₀ with
  | nil => exact pure fun _ _ => .nil
  | cons r _ ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine (h _ _ _ (Extends.refl _) r).bind fun a b T₁ e q =>
      (ih fun i j T₂ e' => h i j T₂ (e.trans e')).bind fun as bs T₂ e' qs => pure fun T₃ e'' =>
        .cons (hQ _ _ _ _ (e'.trans e'') q) (qs.imp fun _ _ => hQ _ _ _ _ e'')
theorem out {p : AProg G α} {p' : AProg G β} {Q : α → β → Table G κ Yb → Prop} (h : JO F c x E T₀ p p' Q) {T'}
    (i : Inv F c x E T₀ T') : Until table table (DeadT F c x)
      (fun r r' => Inv F c x E r.2 r'.2 ∧ Option.Rel (fun a b => Q a b r.2) r.1 r'.1)
      (p.run.via (resolve c E.k E.s E.kf)) T₀ (p'.run.via (resolve c E.k E.s E.kf)) T' :=
  (h T₀ T' (Extends.refl _) i).mono fun _ _ _ ⟨a, _, b⟩ => ⟨a, b⟩
theorem mono' {p : AProg G α} {p' : AProg G β} {Q Q' : α → β → Table G κ Yb → Prop} (h : JO F c x E T₀ p p' Q)
    (i : ∀ a b T T', Extends T₀ T → Inv F c x E T T' → ¬ DeadT F c x T → Q a b T → Q' a b T) : JO F c x E T₀ p p' Q' :=
  J.mono' h fun _ _ T T' e j d r => by
    cases r with
    | none => exact .none
    | some r => exact .some (i _ _ T T' e j d r)
end JO

variable (F c x E T₀) in
/-- As `JO`, but for left results that meet `Esc`, on which nothing is claimed. -/
def JE (p : AProg G α) (p' : AProg G β) (Esc : α → Prop) (Q : α → β → Table G κ Yb → Prop) : Prop :=
  ∀ T T', Extends T₀ T → Inv F c x E T T' → Until table table (DeadT F c x)
    (fun r r' => (∃ a, r.1 = some a ∧ Esc a) ∨ (Inv F c x E r.2 r'.2 ∧ Option.Rel (fun a b => Q a b r.2) r.1 r'.1))
    (p.run.via (resolve c E.k E.s E.kf)) T (p'.run.via (resolve c E.k E.s E.kf)) T'
namespace JE
theorem of {p : AProg G α} {p' : AProg G β} {Esc : α → Prop} {Q : α → β → Table G κ Yb → Prop} (h : JO F c x E T₀ p p' Q) :
    JE F c x E T₀ p p' Esc Q := fun T T' e i => (h T T' e i).mono fun _ _ _ ⟨a, _, b⟩ => Or.inr ⟨a, b⟩
theorem esc {p : AProg G α} {p' : AProg G β} {Esc : α → Prop} {Q : α → β → Table G κ Yb → Prop}
    (h : Leaves (fun o => ∃ a, o = some a ∧ Esc a) p.run) : JE F c x E T₀ p p' Esc Q := fun T _ _ _ =>
  Joint.indep _ _ fun r hr _ _ => Or.inr (Or.inl (lawWith_leaves (leaves_via h _) T r hr))
theorem bind {p : AProg G α} {p' : AProg G β} {f : α → AProg G α'} {f' : β → AProg G β'} {Esc : α' → Prop}
    {Q : α → β → Table G κ Yb → Prop} {Q' : α' → β' → Table G κ Yb → Prop} (h : JO F c x E T₀ p p' Q)
    (k : ∀ a b T₁, Extends T₀ T₁ → Q a b T₁ → JE F c x E T₁ (f a) (f' b) Esc Q') :
    JE F c x E T₀ (p >>= f) (p' >>= f') Esc Q' := fun T T' e i => by
  rw [run_bind', run_bind', via_bind, via_bind]
  refine Until.bind (deadT_sticky F c x) (h T T' e i) fun r r' _ ⟨i', e', q⟩ => ?_
  obtain ⟨o, U⟩ := r; obtain ⟨o', U'⟩ := r'
  cases q with
  | none => exact Until.pure (Or.inr ⟨i', .none⟩)
  | some q => exact k _ _ U (e.trans e') q U U' (Extends.refl _) i'
theorem mono {p : AProg G α} {p' : AProg G β} {Esc : α → Prop} {Q Q' : α → β → Table G κ Yb → Prop}
    (h : JE F c x E T₀ p p' Esc Q) (i : ∀ a b T, Q a b T → Q' a b T) : JE F c x E T₀ p p' Esc Q' := fun T T' e j =>
  (h T T' e j).mono fun r r' _ h => h.imp id fun ⟨a, b⟩ => ⟨a, by
    obtain ⟨o, U⟩ := r; obtain ⟨o', U'⟩ := r'
    cases b with
    | none => exact .none
    | some b => exact .some (i _ _ _ b)⟩
theorem out {p : AProg G α} {p' : AProg G β} {Esc : α → Prop} {Q : α → β → Table G κ Yb → Prop}
    (h : JE F c x E T₀ p p' Esc Q) {T'} (i : Inv F c x E T₀ T') : Until table table (DeadT F c x)
    (fun r r' => (∃ a, r.1 = some a ∧ Esc a) ∨ (Inv F c x E r.2 r'.2 ∧ Option.Rel (fun a b => Q a b r.2) r.1 r'.1))
    (p.run.via (resolve c E.k E.s E.kf)) T₀ (p'.run.via (resolve c E.k E.s E.kf)) T' := h T₀ T' (Extends.refl _) i
end JE
attribute [irreducible] JT J JO JE

end Nunatak.Engine.Keygen.Couple
