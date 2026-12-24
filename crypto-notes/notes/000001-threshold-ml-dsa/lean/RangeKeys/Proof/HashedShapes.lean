import RangeKeys.Statement.HashedShapes
import RangeKeys.Proof.ShapesTop
/-! # A run with digests and shapes is a run with digests at the largest shape -/
noncomputable section
namespace RangeKeys.HashedShapes
open Common Common.Hop ShortLived RangeKeys.Lists RangeKeys.Hashed Classical Finset Function
open Shapes (Shape Kinds Beside xOf gS gW)
open scoped ENNReal
variable {G : Setting} {B : Hashed.Book G} {Z : Kinds} {α : Type}

abbrev Answers (B : Hashed.Book G) (Z : Kinds) := (z : Hashed.Point B (Z.dealing G)) → z.Ans
def low (g : Answers B Z) : Lists.Values (bare G) (Z.dealing (bare G)) := fun z => g (.inl z)
theorem mark_inj {κ κ' : Fin G.U} {S S' : Finset (Party G)} (e : B.inner κ S = B.inner κ' S') : κ = κ' ∧ S = S' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨B.index.symm.injective (List.ofFn_injective (Prod.mk.inj e2).1), Finset.ext fun i => ?_⟩
  have := congrFun e1 i
  by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp_all
structure Twin (g : Answers B Z) (a : Rho × Mat) (s : State B) (c : Hashed.State B) (n : Notes G) : Prop where
  front : c.toFront = s.toFront
  passed : c.passed = s.passed
  clash : c.clash = s.clash
  form : n.1 = s.form
  plain : ∀ κ T, s.form κ = some T → T.ks = G.ks
  live : ∀ κ T, s.form κ = some T → ∀ S,
    Beside (Y := marked B S) (sh := fun _ => T) (κ := κ) (xOf (Y := marked B S) (low g) a κ) (s.steps κ S T).1
      (c.steps (B.inner κ S)).1 (n.2 S) ∧ (∀ i, (κ, i) ∈ (c.steps (B.inner κ S)).2 ↔ (κ, i) ∈ (s.steps κ S T).2) ∧
    (c.steps (B.inner κ S)).1.vouched = (s.steps κ S T).1.vouched
  idle : ∀ κ, s.form κ = none → ∀ S, c.steps (B.inner κ S) = (.empty, ∅) ∧ (∀ T, s.steps κ S T = (.empty, ∅)) ∧
    (n.2 S).1 κ = 0 ∧ (n.2 S).2 κ = 0
  other : ∀ κ S k, k ≠ κ → Blank (G := (B.inner κ S).on) k (c.steps (B.inner κ S))
variable {g : Answers B Z} {a : Rho × Mat} {s : State B} {c : Hashed.State B} {n : Notes G}
theorem rel_start : Twin g a (State.empty : State B) .empty (fun _ => none, 0) :=
  ⟨rfl, rfl, rfl, rfl, nofun, nofun, fun _ _ _ => ⟨rfl, fun _ => rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, fun _ => .rfl⟩⟩
theorem rel_front (h : Twin g a s c n) (u : Front B) (p : Prop) :
    Twin g a { s with toFront := u, clash := p } { c with toFront := u, clash := p } n :=
  ⟨rfl, h.passed, rfl, h.form, h.plain, h.live, h.idle, h.other⟩
theorem rel_shape (h : Twin g a s c n) (κ T) : Twin g a { s with form := s.form.set κ T } c (n.1.set κ T, n.2) := by
  refine ⟨h.front, h.passed, h.clash, congrArg (Forms.set · κ T) h.form, ?_, ?_, ?_, h.other⟩ <;> simp only [Forms.set] <;> split
  · intro k T' e
    by_cases q : k = κ
    · subst q; rw [update_self] at e; exact Option.some.inj e ▸ And.right ‹_›
    · rw [update_of_ne q] at e; exact h.plain k T' e
  · exact h.plain
  · rename_i z
    intro k T' e S
    by_cases q : k = κ
    · subst q
      obtain ⟨e1, e2, e3, e4⟩ := h.idle k z.1 S
      rw [e1, e2]
      exact ⟨⟨rfl, fun _ => rfl, fun _ => ⟨fun _ _ h => (h rfl).elim, fun _ h => (by cases h), fun _ h => (h rfl).elim,
        fun _ h => (h rfl).elim⟩, fun i h => (congrFun e3 i).trans (if_pos (h.resolve_right id)).symm, fun l => congrFun e4 l⟩,
        fun _ => .rfl, rfl⟩
    · rw [update_of_ne q] at e; exact h.live k T' e S
  · exact h.live
  · intro k e
    by_cases q : k = κ
    · subst q; rw [update_self] at e; cases e
    · rw [update_of_ne q] at e; exact h.idle k e
  · exact h.idle
theorem rel_turn (h : Twin g a s c n) {κ T} (hT : s.form κ = some T) (S) (t : Request B Z κ S T) :
    let t' := Shapes.wideTurn (Y := marked B S) (sh := fun _ => T) (n.2 S) t
    let r := eval (gS (Y := marked B S) (sh := fun _ => T) (low g) κ) (Full.host a (fun _ => ()) (t.move κ) (s.steps κ S T))
    let r' := eval (gW (Y := marked B S) (low g) κ) (Full.host a (fun _ => ()) (t'.move κ) (c.steps (B.inner κ S)))
    let z := Shapes.back (Y := marked B S) (sh := fun _ => T) (n.2 S) t r'.1
    r.1 = z.1 ∧ Twin g a (s.after κ S T t r.2)
      { c with
        steps := update c.steps (B.inner κ S) r'.2
        passed := c.passed ∪ {x | x.1 = κ ∧ t'.Passes (c.steps (B.inner κ S)).1 κ x.2} } (n.1, update n.2 S z.2) := by
  intro t' r r' z
  obtain ⟨A, sc, vo⟩ := h.live κ T hT S
  obtain ⟨f1, f2, f3, new, f4, f5⟩ := Shapes.turn A sc t
  have o1 : Off (G := (B.inner κ S).on) κ (c.steps _) r'.2 := eval_leaves (turn_off a _ _ _)
  have ne {k S'} (q : ¬ (k = κ ∧ S' = S)) : B.inner k S' ≠ B.inner κ S := fun e => q (mark_inj e)
  have same : update c.steps (B.inner κ S) r'.2 (B.inner κ S) = r'.2 := update_self ..
  have off {k S'} (q : ¬ (k = κ ∧ S' = S)) : update c.steps (B.inner κ S) r'.2 (B.inner k S') = c.steps (B.inner k S') :=
    update_of_ne (ne q) ..
  have notes {k} (q : k ≠ κ) (S') : (update n.2 S z.2 S').1 k = (n.2 S').1 k ∧ (update n.2 S z.2 S').2 k = (n.2 S').2 k := by
    by_cases e : S' = S
    · subst e; rw [update_self]; exact Shapes.back_off t r'.1 q
    · rw [update_of_ne e]; exact ⟨rfl, rfl⟩
  refine ⟨f1, h.front, ?_, h.clash, h.form, h.plain, fun k T' e S' => ?_, fun k e S' => ?_, fun k S' k' q => ?_⟩ <;>
    simp only [State.after]
  · rw [h.passed]
    exact congrArg (s.passed ∪ ·) (Set.ext fun x => and_congr Iff.rfl (Shapes.passes_iff A t x.2))
  · by_cases q : k = κ
    · subst q
      obtain rfl : T' = T := Option.some.inj (e.symm.trans hT)
      by_cases q' : S' = S
      · subst q'; rw [same]; simp only [update_self]; exact ⟨f2, f3, f5.trans (vo ▸ f4.symm)⟩
      · rw [update_self, update_of_ne q', update_of_ne q', off fun y => q' y.2]; exact h.live k T' e S'
    · obtain ⟨A', x⟩ := h.live k T' e S'
      rw [update_of_ne q, off fun y => q y.1]
      exact ⟨⟨A'.dealt, A'.proc, A'.tidy, fun i hi => (notes q S').1 ▸ A'.dig i hi, fun l => (notes q S').2 ▸ A'.size l⟩, x⟩
  · have q : k ≠ κ := by rintro rfl; exact nomatch e.symm.trans hT
    obtain ⟨e1, e2, e3, e4⟩ := h.idle k e S'
    rw [update_of_ne q, off fun y => q y.1]
    exact ⟨e1, e2, (notes q S').1.trans e3, (notes q S').2.trans e4⟩
  · by_cases y : k = κ ∧ S' = S
    · obtain ⟨rfl, rfl⟩ := y
      rw [same]
      have u := h.other k S' k' q; have v := o1 k' q
      exact ⟨v.1.trans u.1, v.2.1.trans u.2.1, fun i => (v.2.2 i).trans (u.2.2 i)⟩
    · rw [off y]; exact h.other k S' k' q
theorem vouch_iff (h : Twin g a s c n) (κ S p) :
    p ∈ (c.steps (B.inner κ S)).1.vouched ↔ ∃ T ∈ s.form κ, p ∈ (s.steps κ S T).1.vouched := by
  cases e : s.form κ with
  | none => rw [(h.idle κ e S).1]; exact ⟨nofun, fun ⟨_, z, _⟩ => nomatch z⟩
  | some T => rw [(h.live κ T e S).2.2]; exact ⟨fun z => ⟨T, rfl, z⟩, fun ⟨_, z, y⟩ => Option.some.inj z ▸ y⟩
theorem held_le (h : Twin g a s c n) (f : Hashed.Forgery B) : c.held a f ⊆ s.held a f := fun z hz => by
  obtain ⟨h0, hp, κ, more, ho, h1⟩ := mem_filter.1 hz
  obtain ⟨-, l, π, r, t, h2, h3, h4, h5⟩ := mem_filter.1 h1
  obtain rfl : κ = z.1 := by
    by_contra q; have := h2.1; rw [(h.other κ f.L.bad z.1 (Ne.symm q)).1] at this; cases this
  cases e : s.form z.1 with
  | none => have := h2.1; rw [(h.idle _ e _).1] at this; cases this
  | some T =>
    have A := (h.live _ T e f.L.bad).1
    obtain ⟨π', r', k, q⟩ := (Shapes.holdsRequest_ex A.proc l z.2 (P := (· = f.msg))).1 ⟨π, r, h2, h3⟩
    refine mem_filter.2 ⟨h0, h.passed ▸ hp, ⟨more, (congrArg (·.opened z.1) h.front).symm.trans ho⟩, T, e,
      mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, mem_range.2 ((A.size_of k).trans_le (min_le_left ..))⟩,
        l, π', r', t, k, q, by rw [A.proc] at h4; exact h4, h5⟩⟩
theorem lots_below (sk) (p : Full.Code (bare G) (bareDealing (Z.dealing G)) α) :
    fixed g ((lots (B := B) p).via (Hashed.below sk)) = fixed (low g) p := by
  induction p with
  | ret => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
theorem move_both (sk) (h : Twin g a s c n) (x : Move B Z) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Twin g a r.2 r'.2 r'.1.2) 1 0 (fixed g ((host a x s).via (Hashed.below sk)))
      (fixed g (((plays x n).serve (Hashed.host a) c).via (Hashed.below sk))) := by
  have passes (y : Hashed.Move B (Z.dealing G)) : (pass y n).serve (Hashed.host a) c =
      (fun r => ((r.1, n), r.2)) <$> Hashed.host a y c := by rw [pass, serve_map, serve_call]
  have op : c.opened = s.opened := congrArg Front.opened h.front
  have sg (j x pk terms o) : Coupled (fun (r : Option G.Γ.Sig × State B) (r' : (Option G.Γ.Sig × Notes G) × Hashed.State B) =>
      r.1 = r'.1.1 ∧ Twin g a r.2 r'.2 r'.1.2) 1 0
      (fixed g (((fun y => (y.1, { s with toFront := y.2 })) <$> signs (fun y => Hashed.named (.list y))
        (fun j m => call (Sum.inr (j, m))) s.toFront j x pk terms o : Upper B (Z.dealing G) _).via (Hashed.below sk)))
      (fixed g (((fun r => ((r.1, n), r.2)) <$> (fun y => (y.1, { c with toFront := y.2 })) <$> signs (fun y => Hashed.named (.list y))
        (fun j m => call (Sum.inr (j, m))) c.toFront j x pk terms o : Upper B (Z.dealing G) _).via (Hashed.below sk))) := by
    rw [h.front]
    simp only [Common.via_map, Hop.fixed_map, PMF.map_comp]
    exact coupled_same _ fun y => Coupled.pure ⟨rfl, rfl, h.passed, h.clash, h.form, h.plain, h.live, h.idle, h.other⟩
  cases x with
  | shape κ T => exact Coupled.pure ⟨rfl, rel_shape h κ T⟩
  | hash | commit | draw | name => exact Coupled.pure ⟨rfl, h⟩
  | «open» x =>
    refine Coupled.pure ⟨rfl, ?_⟩
    have := rel_front h (s.begin (B.index (g (.inr (.session (g (.inr (.list (.inl x.1))), x.2))))) x)
      (s.clash ∨ ∃ x' ∈ s.opened (B.index (g (.inr (.session (g (.inr (.list (.inl x.1))), x.2))))), x' ≠ x)
    dsimp only
    rw [h.front, h.clash]; exact this
  | sign j m =>
    simp only [host, plays, passes, Hashed.host]; split
    · simp only [Common.via_map, Hop.fixed_map, PMF.map_comp]
      exact coupled_same _ fun _ => Coupled.pure ⟨rfl, h⟩
    · exact Coupled.pure ⟨rfl, h⟩
  | other j x pk terms =>
    simp only [host, plays, passes, Hashed.host]; split
    · exact sg _ _ _ _ _
    · exact Coupled.pure ⟨rfl, h⟩
  | vouch κ i pk =>
    simp only [host, plays, passes, Hashed.host, op]
    cases (s.opened κ).bind fun x => (x.1.1 i).map (x, ·) with
    | none => exact Coupled.pure ⟨rfl, h⟩
    | some y =>
      simp only [vouch_iff h]; split
      · exact sg _ _ _ _ _
      · exact Coupled.pure ⟨rfl, h⟩
  | turn κ S T t =>
    simp only [host, plays, h.form]
    by_cases hT : s.form κ = some T
    · rw [if_pos hT, serve_map, serve_call]
      simp only [Hashed.host, op, hT, true_and]; split
      · have th := turn_here (G := small B κ S T) a (fun _ => ()) κ t (s.steps κ S T)
        have th' := turn_here (G := (B.inner κ S).on) a (fun _ => ()) κ
          (Shapes.wideTurn (Y := marked B S) (sh := fun _ => T) (n.2 S) t) (c.steps _)
        have e1 : fixed (low g) ((Full.host a (fun _ => ()) (t.move κ) (s.steps κ S T)).via
            (Shapes.common (Y := marked B S) (sh := fun _ => T) κ)) = .pure (eval (gS (Y := marked B S) (sh := fun _ => T) (low g) κ)
              (Full.host a (fun _ => ()) (t.move κ) (s.steps κ S T))) := by
          rw [fixed_eval _ (noDraw_via th.2 fun z => by cases z <;> exact noDraw_call _), eval_via,
            eval_only (v' := gS (Y := marked B S) (sh := fun _ => T) (low g) κ) (only_mono th.1 fun z _ => ?_)]
          have e (u) : T.lift u = T.number u := Shapes.plain _ T (h.plain κ T hT) _
          cases z with
          | h | mask => rfl
          | g u o => exact congrArg (fun b => low g (.g (u.1, u.2.1, b) o)) (e u.2.2).symm
          | draw u o => exact congrArg (fun b => low g (.draw (u.1, u.2.1, b) o)) (e u.2.2).symm
          | seed u => exact congrArg (fun b => low g (.seed (u.1, u.2.1, b))) (e u.2.2).symm
          | coef u => exact congrArg (fun b => low g (.coef (u.1, u.2.1, b))) (e u.2.2).symm
        have e2 := (fixed_eval (low g) (noDraw_via (r := Lists.common (X := bareDealing (Z.dealing G)) (B.inner κ S)) th'.2
          fun z => by cases z <;> exact noDraw_call _)).trans (congrArg PMF.pure ((eval_via ..).trans
            (eval_only (v' := gW (Y := marked B S) (low g) κ) (only_mono th'.1 fun z _ => by cases z <;> rfl))))
        simp only [Common.via_map, Hop.fixed_map, lots_below]
        rw [e1, PMF.pure_map]
        erw [e2, PMF.pure_map, PMF.pure_map]
        obtain ⟨f1, f2⟩ := rel_turn h hT S t
        exact Coupled.pure ⟨congrArg some f1, h.form ▸ f2⟩
      · exact Coupled.pure ⟨rfl, h.form ▸ h⟩
    · rw [if_neg hT, if_neg fun z => hT z.1]; exact Coupled.pure ⟨rfl, h⟩
theorem serve_both (sk) (p : Prog (Move B Z) Move.Reply α) (h : Twin g a s c n) :
    Coupled (fun r r' => r.1 = r'.1.1 ∧ Twin g a r.2 r'.2 r'.1.2) 1 0 (fixed g ((p.serve (host a) s).via (Hashed.below sk)))
      (fixed g (((p.serve plays n).serve (Hashed.host a) c).via (Hashed.below sk))) := by
  induction p generalizing s c n with
  | ret x => exact Coupled.pure ⟨rfl, h⟩
  | draw l k ih => exact coupled_same l fun b => ih b h
  | ask x k ih =>
    show Coupled _ _ _ (fixed _ ((host a x s >>= _).via _)) (fixed g (((plays x n >>= _).serve _ c).via _))
    rw [serve_seq, Common.via_bind, Common.via_bind, Hop.fixed_bind, Hop.fixed_bind]
    refine coupled_seq (move_both sk h x) fun r r' d => ?_
    have := ih r.1 d.2
    rw [d.1] at this ⊢; exact this
theorem simulates (𝒜 : Adversary B Z) : chance 𝒜 ≤ Hashed.chance (toHashed 𝒜) := by
  rw [chance, Hashed.chance, ← mean_ind_true, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) (averaged _ _ _ _ _ _ _ _ _ fun g => ?_)
  show mean _ _ ≤ mean _ _
  simp only [game, Hashed.game, mean_fixed_bind, mean_fixed_sample, Hop.fixed_pure, mean_pure]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  rw [toHashed, serve_map, Common.via_map, mean_fixed_map]
  refine (serve_both _ _ rel_start _ _ (fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) fun r r' d => ?_).trans
    ((add_zero _).trans (one_mul _)).le
  obtain ⟨f, s⟩ := r; obtain ⟨⟨f', n⟩, c⟩ := r'
  obtain rfl : f = f' := d.1
  exact mean_mono _ fun _ _ => mean_mono _ fun ok _ => ind_mono <|
    Or.imp (fun z => ⟨z.1, (card_le_card (held_le d.2 _)).trans_lt z.2⟩) fun z => d.2.clash ▸ z
end RangeKeys.HashedShapes
