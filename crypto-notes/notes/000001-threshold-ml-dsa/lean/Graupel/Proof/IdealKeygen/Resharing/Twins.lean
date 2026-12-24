import Graupel.Proof.IdealKeygen.Resharing.Transport
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Text
/-! # Graupel across resharing after the ideal key generation: the count by answered attempts under ideal links -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Layer Game)
open Graupel.Tamper.Release (Opens Test)
variable {I Q Q' I' α α' β β' σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- Two programs make the same draws and calls, and their results meet P. -/
inductive Twins (P : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : P a b → Twins P (.ret a) (.ret b)
  | draw {γ : Type} (μ : PMF γ) {f g} : (∀ c, Twins P (f c) (g c)) → Twins P (.draw μ f) (.draw μ g)
  | ask (x) {f g} : (∀ r, Twins P (f r) (g r)) → Twins P (.ask x f) (.ask x g)
namespace Twins
variable {P : α → β → Prop} {P' : α' → β' → Prop} {p : Prog Q R α} {q : Prog Q R β}
theorem bind (h : Twins P p q) {f : α → Prog Q R α'} {g : β → Prog Q R β'} (k : ∀ a b, P a b → Twins P' (f a) (g b)) :
    Twins P' (p >>= f) (q >>= g) := by
  induction h with
  | ret e => exact k _ _ e
  | draw μ _ ih => exact .draw μ ih
  | ask x _ ih => exact .ask x ih
theorem refl (p : Prog Q R α) : Twins Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw μ _ ih => exact .draw μ ih
  | ask x _ ih => exact .ask x ih
theorem map (h : Twins P p q) {f : α → α'} {g : β → β'} (k : ∀ a b, P a b → P' (f a) (g b)) : Twins P' (f <$> p) (g <$> q) :=
  h.bind fun a b e => .ret (k a b e)
theorem maps (p : Prog Q R α) {f : α → α'} {g : α → β'} (k : ∀ a, P' (f a) (g a)) : Twins P' (f <$> p) (g <$> p) :=
  (refl p).map fun a _ e => e ▸ k a
theorem via (h : Twins P p q) (ρ : (x : Q) → Prog Q' R' (R x)) : Twins P (p.via ρ) (q.via ρ) := by
  induction h with
  | ret e => exact .ret e
  | draw μ _ ih => exact .draw μ ih
  | ask x _ ih => exact (refl (ρ x)).bind fun r _ e => e ▸ ih r
theorem serve (h : Twins P p q) (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) :
    Twins (fun a b => P a.1 b.1 ∧ a.2 = b.2) (p.serve H s) (q.serve H s) := by
  induction h generalizing s with
  | ret e => exact .ret ⟨e, rfl⟩
  | draw μ _ ih => exact .draw μ fun c => ih c s
  | ask x _ ih => exact (refl (H x s)).bind fun r _ e => e ▸ ih r.1 r.2
theorem hosts {S : σ → τ → Prop} {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {H' : (x : Q) → τ → Prog Q' R' (R x × τ)}
    (step : ∀ x s t, S s t → Twins (fun a b => a.1 = b.1 ∧ S a.2 b.2) (H x s) (H' x t)) (p : Prog Q R α) :
    ∀ s t, S s t → Twins (fun a b => a.1 = b.1 ∧ S a.2 b.2) (p.serve H s) (p.serve H' t) := by
  induction p with
  | ret a => exact fun _ _ e => .ret ⟨rfl, e⟩
  | draw μ _ ih => exact fun s t e => .draw μ fun c => ih c s t e
  | ask x k ih => exact fun s t e => (step x s t e).bind fun ⟨r, s'⟩ ⟨_, t'⟩ ⟨rfl, e'⟩ => ih r s' t' e'
/-- One layer runs both programs. -/
theorem run (K : Layer I R Bool I' R' Bool) (last : ∀ a b s, a ≤ b → Twins (· ≤ ·) (K.last a s) (K.last b s))
    {A B : I → Prog Q R Bool} (h : ∀ i, Twins (· ≤ ·) (A i) (B i)) (i) : Twins (· ≤ ·) (K.run A i) (K.run B i) :=
  (((refl (K.first i)).bind fun y _ e => e ▸ ((h y.1).serve K.host y.2).bind fun _ _ u => u.2 ▸ last _ _ _ u.1).serve _ _).map
    fun _ _ u => u.1
theorem fixed_le {p q : Prog Q R Bool} (h : Twins (· ≤ ·) p q) (g : (x : Q) → R x) : fixed g p true ≤ fixed g q true := by
  induction h with
  | @ret a b e => cases a; exacts [(PMF.pure_apply_of_ne false true nofun).trans_le zero_le, by cases Bool.eq_true_of_true_le e; rfl]
  | draw μ _ ih => exact (bind_true ..).trans_le ((Hyb.avg_mono _ ih).trans_eq (bind_true ..).symm)
  | ask x _ ih => exact ih _
end Twins

variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (test : Test E)
attribute [local irreducible] rings dealing Tamper.Short
/-- The states agree, but for a longer record on the left. -/
def Longer (s t : Σ g, Seated F g) : Prop := ∃ g y p l l', s = ⟨g, y, p, l'⟩ ∧ t = ⟨g, y, p, l⟩ ∧ l ⊆ l'
theorem verdict_twins (P f p) {l l' : List (Release.Entry L)} (sub : l ⊆ l') :
    Twins (· ≤ ·) (Release.verdict F P f p l') (Release.verdict F P f p l) := by
  have up {w y z c r} (h : Release.Released (F := F) l w y z c r) : Release.Released l' w y z c r :=
    h.imp_right (.imp fun _ => .imp_right fun m => sub m)
  refine Twins.maps _ fun ok => Bool.le_iff_imp.2 fun u => decide_eq_true ((of_decide_eq_true u).imp_right (And.imp_left ?_))
  exact fun h y z k m ⟨r, own, enough, all, exact⟩ => h y z k m ⟨r, own, enough.trans (Finset.card_le_card fun c n =>
    Finset.mem_filter.2 ((Finset.mem_filter.1 n).imp_right (.imp_left up))), fun c n v => up (all c n v), exact⟩
theorem playing_twins (A : Adversary F) (k) : let fin := fun g => Release.verdict (F.naming g) (Apart (F.naming g))
    Twins (· ≤ ·) ((playing F C fin false fun _ _ _ _ _ => True).run A k) ((playing F C fin false test).run A k) := by
  intro fin
  let S (s t : Option Unit × Option Bool × Σ g, Seated F g) : Prop := s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Longer F s.2.2 t.2.2
  have inner (x) (s t) (h : Longer F s t) : Twins (fun a b => a.1 = b.1 ∧ Longer F a.2 b.2)
      ((recording F C fin fun _ _ _ _ _ => True).host x s) ((recording F C fin test).host x t) := by
    obtain ⟨g, y, p, l, l', rfl, rfl, sub⟩ := h
    have one (x : Move (scheme (F.naming g))) : Twins (fun a b => a.1 = b.1 ∧ Longer F ⟨g, a.2⟩ ⟨g, b.2⟩)
        ((fun r => (r.1, y, r.2, entries (F.naming g) (fun _ _ _ _ _ => True) y.2.1 p.core x r.1 ++ l')) <$>
          (players (F.naming g) C fun _ _ => pure ()).host x p)
        ((fun r => (r.1, y, r.2, entries (F.naming g) test y.2.1 p.core x r.1 ++ l)) <$>
          (players (F.naming g) C fun _ _ => pure ()).host x p) :=
      Twins.maps _ fun r => ⟨rfl, g, y, r.2, _, _, rfl, rfl, List.append_subset.2
        ⟨fun _ m => List.mem_append_left _ (entries_sub _ test _ _ _ _ m), fun _ m => List.mem_append_right _ (sub m)⟩⟩
    rcases x with z | ⟨i, n, x⟩ | i | ⟨_, x⟩
    exacts [(one (.oracle z)).map fun _ _ => id, (one (.step i n x)).map fun _ _ => id, (one (.corrupt i)).map fun _ _ => id, x.elim]
  have step (x s t) (h : S s t) : Twins (fun a b => a.1 = b.1 ∧ S a.2 b.2)
      ((playing F C fin false fun _ _ _ _ _ => True).host x s) ((playing F C fin false test).host x t) := by
    obtain ⟨a, b, s⟩ := s; obtain ⟨_, _, t⟩ := t; obtain ⟨rfl, rfl, h⟩ := h
    rcases x with (x | d) | c
    · simp only [playing, IdealKeygen.drawn, Tamper.late]
      split_ifs
      · exact (((inner x s t h).via _).map (P' := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ Longer F u.2.2 v.2.2)
          fun _ _ e => ⟨e.1, rfl, e.2⟩).map fun _ _ e => ⟨e.1, rfl, e.2⟩
      all_goals exact .ret ⟨rfl, rfl, rfl, h⟩
    · obtain ⟨g, y, p, l, l', rfl, rfl, sub⟩ := h
      simp only [playing, IdealKeygen.drawn, Tamper.late]
      split_ifs
      any_goals exact .ret ⟨trivial, rfl, rfl, g, y, p, l, l', rfl, rfl, sub⟩
      exact .ask _ fun _ => .ret ⟨trivial, rfl, rfl, _, _, _, _, _, rfl, rfl, List.Subset.refl _⟩
    · obtain ⟨g, y, p, l, l', rfl, rfl, sub⟩ := h
      cases a
      · exact .ret ⟨rfl, rfl, rfl, g, y, p, l, l', rfl, rfl, sub⟩
      · exact .draw _ fun κ => .ret ⟨rfl, rfl, rfl, g, _, p, l, l', rfl, rfl, sub⟩
  have first : (playing F C fin false fun _ _ _ _ _ => True).first k = (playing F C fin false test).first k := rfl
  unfold Layer.run
  rw [first]
  refine Twins.map (Twins.serve ((Twins.refl _).bind fun y _ e => e ▸ (Twins.hosts step (A y.1) y.2 y.2
    ⟨rfl, rfl, _, _, _, _, _, rfl, rfl, List.Subset.refl _⟩).bind ?_) _ _) fun _ _ u => u.1
  · rintro ⟨f, a, b, s⟩ ⟨_, _, _, t⟩ ⟨rfl, rfl, rfl, g, y, p, l, l', rfl, rfl, sub⟩
    cases b with
    | none => exact .ret le_rfl
    | some b =>
      dsimp only [playing, IdealKeygen.drawn, Tamper.late, Option.elim, Tamper.wider, recording, family]
      refine Twins.map (((verdict_twins _ _ f p sub).via _).via _) fun _ _ e => ?_
      split_ifs; exacts [e, le_rfl]
theorem idealAnswered : IdealAnswered := fun _ _ _ F C A => by
  have a := Twins.run (picking F C Bool) (fun _ _ _ e => .ret e) (playing_twins F C Opens A)
  have b := Twins.run (toPrf F C 6) (fun a b s e => .ret (by
    cases a; exacts [Bool.false_le _, by cases Bool.eq_true_of_true_le e; rfl])) a
  have c := Twins.run (prfs F false) (fun _ _ _ e => .ret e) b ()
  unfold ideal caller toStores
  rw [composes, composes]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (c.fixed_le _)
end Graupel.Reshare.AfterKeygen
