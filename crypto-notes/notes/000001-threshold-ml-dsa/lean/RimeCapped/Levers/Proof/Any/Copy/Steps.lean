import RimeCapped.Levers.Proof.Any.Copy.Desk
/-! # Any T of N: the steps of the late box, sorted by what they do to the source -/
noncomputable section
namespace RimeCapped.Levers.Any
open Classical Finset Function MeasureTheory Common Levers.Row
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ}

/-- The chance on the late box with the source S, from any state. -/
abbrev late (A : Mat) (S : Source G) (p : Box.Player G Prop) (T : Bytes → Option Out) (d : Desk G) (s : S.τ) : ℝ≥0∞ :=
  worth (Box.answer false S A) p T (d.on S s)
section
variable (S : Source G) (A : Mat) {d : Desk G} (s : S.τ)
theorem answer_draw {i : Party G} {ℓ : ℕ} {arm : Option (Box.Arm G)} (o : d.MayDraw i ℓ arm) :
    Box.answer false S A (.draw i ℓ arm) (d.on S s) =
      (fun k => (some (some k), (d.drawn i ℓ arm (some (k, 0))).on S s)) <$> unif G.ρ.Index := by
  refine (if_pos o).trans ?_
  rw [filter_never, Option.elim_none, ← comp_map]; rfl
theorem answer_refine (n : Name G) (I : G.ρ.Places) : Box.answer false S A (.refine n I) (d.on S s) =
    ((d.entries n).filter (·.refined = none)).elim (pure (none, d.on S s)) fun u => (fun r => (r, (d.refined n u I r).on S s)) <$>
      (((u.lead.bind d.armed).bind (·.plan)).filter (·.1 = I)).elim (idealFiner u.k I) fun plan => pure (plan.2 n) := by
  simp only [Box.answer, Bool.false_eq_true, false_and, decide_false, filter_never, Option.elim_none, pure_bind, bind_pure_comp]
  rfl
end

/-- Induction along a run of the late box, beside the ledger of the pool. A step is a draw that reads no vector, or it opens a slot,
closes one or draws a summed response. -/
theorem late_induction (F : Fit G κ ℓ) (A : Mat) {M : Box.Player G Prop → (Bytes → Option Out) → Desk G → Ledger G → Prop}
    (ret : ∀ a T d g, M (.ret a) T d g)
    (mix : ∀ p T d g (β : Type) (l : PMF β) (p' : β → Box.Player G Prop) (T' : β → Bytes → Option Out) (d' : β → Desk G),
      (∀ S s, late A S p T d s = mean l fun a => late A S (p' a) (T' a) (d' a) s) →
      (∀ a, Less d (d' a) ∧ M (p' a) (T' a) (d' a) g) → M p T d g)
    (slot : ∀ p p' T d d' (g : Ledger G) m, Tidy d g → Tidy d' (g.1 + 1, g.2) → Opens d d' m →
      (∀ S s, late A S p T d s = late A S p' T d' (S.opened m s)) → M p' T d' (g.1 + 1, g.2) → M p T d g)
    (close : ∀ p p' T d d' (g : Ledger G) m, Tidy d g → Tidy d' (g.1 - 1, g.2) → Shuts d d' m →
      (∀ S s, late A S p T d s = late A S p' T d' (S.closed m s)) → M p' T d' (g.1 - 1, g.2) → M p T d g)
    (release : ∀ p (p' : Pair → Box.Player G Prop) T d (d' : Pair → Desk G) (g : Ledger G) m n (h : ℕ) c I shift w, Tidy d g →
      d.Live n → n.2 < G.ρ.Qa → Peak G.ρ.P c →
      (∀ z, Tidy (d' z) (g.1 - 1, (h + 1, I, c) :: g.2) ∧ Shuts d (d' z) m ∧ ¬ (d' z).Live n) →
      (∀ S s, late A S p T d s = mean (onCoset (ρ := G.ρ.summed (h + 1)) (S.e / (h + 1)) A (S.centre s m n c + shift) I w) fun z =>
        late A S (p' z) T (d' z) (S.answered m (h + 1) I c shift z s)) →
      (∀ z, M (p' z) T (d' z) (g.1 - 1, (h + 1, I, c) :: g.2)) → M p T d g)
    (p : Box.Player G Prop) : ∀ T d g, Tidy d g → M p T d g := by
  induction p with
  | ret a => exact fun T d g _ => ret a T d g
  | draw l k ih =>
    exact fun T d g t => mix _ T d g _ l k (fun _ => T) (fun _ => d) (fun S s => worth_draw ..) fun a => ⟨.refl d, ih a T d g t⟩
  | ask x k ih =>
    intro T d g t
    rcases x with y | c
    · exact mix _ T d g _ _ k (fun o => update T y (some o)) (fun _ => d) (fun S s => worth_hash ..) fun a => ⟨.refl d, ih a _ d g t⟩
    have still (r : c.Reply) (hr : ∀ (S : Source G) s, Box.answer false S A c (d.on S s) = pure (r, d.on S s)) :
        M (.ask (.inr c) k) T d g :=
      mix _ T d g Unit (pure ()) (fun _ => k r) (fun _ => T) (fun _ => d)
        (fun S s => by rw [late, worth_call, hr, mean_pure', mean_pure']) fun a => ⟨.refl d, ih r T d g t⟩
    cases c with
    | books i => exact still (d.books i) fun _ _ => rfl
    | slot i =>
      by_cases o : i ∉ G.C.1 ∧ (d.books i).MayOpen
      · have t' := t.booked (t.toFair.opened F o.1 o.2) le_rfl le_self_add
        exact slot _ (k ()) T d _ g _ t t' (t.opens o.1 o.2)
          (fun S s => by simp only [late, worth_call, Box.answer, if_pos o, mean_pure']) (ih () T _ _ t')
      · exact still () fun S s => by simp only [Box.answer, if_neg o]
    | close i s =>
      by_cases o : s ∈ (d.books i).slots
      · have t' := t.booked (t.toFair.closed F o) le_rfl le_rfl
        exact close _ (k ()) T d _ g _ t t' (.of t o rfl (Books.slots_closed_one ..) rfl fun _ u hu => ⟨u, hu, rfl⟩)
          (fun S s => by simp only [late, worth_call, Box.answer, if_pos o, mean_pure']) (ih () T _ _ t')
      · exact still () fun S s => by simp only [Box.answer, if_neg o]
    | draw i s arm =>
      by_cases o : d.MayDraw i s arm
      · exact mix _ T d g _ (unif G.ρ.Index) (fun j => k (some (some j))) (fun _ => T) _
          (fun S s => by rw [late, worth_call, answer_draw S A s o, mean_map'])
          fun j => ⟨(t.drawn F o (j, 0)).2, ih _ T _ _ (t.drawn F o (j, 0)).1⟩
      · exact still none fun S s => if_neg o
    | refine n I =>
      rcases e : (d.entries n).filter (·.refined = none) with _ | u
      · exact still none fun S s => by rw [answer_refine, e, Option.elim_none]
      · have hu := (Option.filter_eq_some_iff.1 e).1
        exact mix _ T d g _ _ k (fun _ => T) (d.refined n u I)
          (fun S s => by rw [late, worth_call, answer_refine, e, Option.elim_some, mean_map'])
          fun r => ⟨(t.refined hu I r).2, ih _ T _ _ (t.refined hu I r).1⟩
    | respond n c =>
      rcases e : d.ready n c with _ | u
      · exact still none fun S s => by rw [answer_respond, e, Option.elim_none]
      rcases e' : u.refined.join with _ | ⟨I, r⟩
      · exact still none fun S s => by rw [answer_respond, e, Option.elim_some, e', Option.elim_none]
      obtain ⟨hu, pass⟩ := Option.filter_eq_some_iff.1 e
      obtain ⟨-, o, hc⟩ := of_decide_eq_true pass
      rcases e'' : ((d.armed n).filter (·.arm.c = c)).bind fun x => (d.kept n x.arm I).map (x, ·) with _ | ⟨x, r'⟩
      · have t' := t.responded hu o I (z := none) (by simp) (t.toFair.passed F o I hc)
        exact close _ (k (some ((d.responded n u I c none).shown u))) T d _ g _ t t'.1 t'.2.1 (fun S s => by
          simp only [late, worth_call, answer_respond, e, e', e'', Option.elim_some, Option.elim_none, pure_bind, mean_pure'])
          (ih _ T _ _ t'.1)
      obtain ⟨x', hx, e₁⟩ := Option.bind_eq_some_iff.1 e''
      obtain ⟨_, -, e₂⟩ := Option.map_eq_some_iff.1 e₁
      obtain rfl : x' = x := congrArg Prod.fst e₂
      obtain ⟨hy, same⟩ := Option.filter_eq_some_iff.1 hx
      obtain rfl : x'.arm.c = c := of_decide_eq_true same
      have t' (z : Pair) := t.responded hu o I (z := some (x', z)) (by simp [hy]) (t.toFair.answered F o I hc (Nat.succ_pos x'.arm.h))
      exact release _ (fun z => k (some ((d.responded n u I _ (some (x', z))).shown u))) T d _ g _ n _ _ I x'.arm.shift _ t
        (fun v hv => Option.some.inj (hu.symm.trans hv) ▸ o.2) ((t.entry n u hu).1.trans_le (t.sound _).att) hc t' (fun S s => by
          simp only [late, worth_call, answer_respond, e, e', e'', Option.elim_some, Bool.false_eq_true, if_false, mean_bind', mean_map',
            mean_pure']; rfl) fun z => ih _ T _ _ (t' z).1

/-- The chance on the late box that knows x, from any state. -/
def known (A : Mat) (x φ : Centre) (p : Box.Player G Prop) (T : Bytes → Option Out) (d : Desk G) : ℝ≥0∞ := late A (own G x φ) p T d ()
/-- The same induction, with each step written out for the box with a copy and for the box that knows x. -/
theorem copy_induction (F : Fit G κ ℓ) (A : Mat) (x φ : Centre)
    {M : Box.Player G Prop → (Bytes → Option Out) → Desk G → Ledger G → Prop} (ret : ∀ a T d g, M (.ret a) T d g)
    (mix : ∀ p T d g (β : Type) (l : PMF β) (p' : β → Box.Player G Prop) (T' : β → Bytes → Option Out) (d' : β → Desk G),
      (∀ V ω s, onTape false A φ V ω p T d g s = mean l fun a => onTape false A φ V ω (p' a) (T' a) (d' a) g s) →
      (known A x φ p T d = mean l fun a => known A x φ (p' a) (T' a) (d' a)) →
      (∀ a, Less d (d' a) ∧ M (p' a) (T' a) (d' a) g) → M p T d g)
    (slot : ∀ p p' T d d' (g : Ledger G) m, Tidy d g → Tidy d' (g.1 + 1, g.2) → Opens d d' m →
      (∀ V ω s, onTape false A φ V ω p T d g s = onTape false A φ V ω p' T d' (g.1 + 1, g.2)
        (s.1 - cutOf g s.1 (ω.cell false m), update s.2 m (cutOf g s.1 (ω.cell false m)))) →
      known A x φ p T d = known A x φ p' T d' → M p' T d' (g.1 + 1, g.2) → M p T d g)
    (close : ∀ p p' T d d' (g : Ledger G) m, Tidy d g → Tidy d' (g.1 - 1, g.2) → Shuts d d' m →
      (∀ V ω s, onTape false A φ V ω p T d g s = onTape false A φ V ω p' T d' (g.1 - 1, g.2) (s.1 + s.2 m, s.2)) →
      known A x φ p T d = known A x φ p' T d' → M p' T d' (g.1 - 1, g.2) → M p T d g)
    (release : ∀ p (p' : Pair → Box.Player G Prop) T d (d' : Pair → Desk G) (g : Ledger G) m n (h : ℕ) c I shift w, Tidy d g →
      d.Live n → n.2 < G.ρ.Qa → Peak G.ρ.P c →
      (∀ z, Tidy (d' z) (g.1 - 1, (h + 1, I, c) :: g.2) ∧ Shuts d (d' z) m ∧ ¬ (d' z).Live n) →
      (∀ V ω s, onTape false A φ V ω p T d g s = mean (onCoset (ρ := G.ρ.summed (h + 1)) (G.ρ.η / (h + 1)) A
        (centreOf G.ρ c φ (s.2 m) (ω.cell true n) + shift) I w) fun z => onTape false A φ V ω (p' z) T (d' z)
          (g.1 - 1, (h + 1, I, c) :: g.2) (s.1 + s.2 m - takenOf (h + 1) I c φ shift z, s.2)) →
      (known A x φ p T d = mean (onCoset (ρ := G.ρ.summed (h + 1)) (0 / (h + 1)) A
        (turn G.ρ.υ1 G.ρ.υ2 c x - turn 1 1 c φ + shift) I w) fun z => known A x φ (p' z) T (d' z)) →
      (∀ z, M (p' z) T (d' z) (g.1 - 1, (h + 1, I, c) :: g.2)) → M p T d g)
    (p : Box.Player G Prop) : ∀ T d g, Tidy d g → M p T d g :=
  late_induction F A ret
    (fun p T d g β l p' T' d' eq => mix p T d g β l p' T' d' (fun V ω s => eq _ (pack V φ ω s g)) (eq (own G x φ) ()))
    (fun p p' T d d' g m t t' o eq => slot p p' T d d' g m t t' o (fun V ω s => eq _ (pack V φ ω s g)) (eq (own G x φ) ()))
    (fun p p' T d d' g m t t' o eq => close p p' T d d' g m t t' o (fun V ω s => eq _ (pack V φ ω s g)) (eq (own G x φ) ()))
    (fun p p' T d d' g m n h c I shift w t l hn hc t' eq =>
      release p p' T d d' g m n h c I shift w t l hn hc t' (fun V ω s => eq _ (pack V φ ω s g)) (eq (own G x φ) ())) p

/-- Two tapes and two sets of vectors agree on all that the late box may still read. -/
structure Agree (d : Desk G) (ω ω' : Tape G) (s s' : Vectors G) : Prop where
  pool : s.1 = s'.1
  slots : ∀ m, d.Open m → s.2 m = s'.2 m
  fresh : ∀ m, d.Fresh m → ω.cell false m = ω'.cell false m
  live : ∀ n, d.Live n → ω.cell true n = ω'.cell true n
/-- The late box reads no cell twice, and no vector of a closed slot. -/
theorem onTape_congr (F : Fit G κ ℓ) (A : Mat) (φ : Centre) (p : Box.Player G Prop) (T : Bytes → Option Out) {d : Desk G} {g : Ledger G}
    (t : Tidy d g) (V V' : Centre) {ω ω' : Tape G} {s s' : Vectors G} (h : Agree d ω ω' s s') :
    onTape false A φ V ω p T d g s = onTape false A φ V' ω' p T d g s' := by
  have less {d d' : Desk G} {s s' : Vectors G} (h : Agree d ω ω' s s') (c : Less d d') (W : Centre) :
      Agree d' ω ω' (W, s.2) (W, s'.2) :=
    ⟨rfl, fun m hm => h.slots m (c.opens m hm), fun m hm => h.fresh m (c.fresh m hm), fun n hn => h.live n (c.live n hn)⟩
  revert s s'
  refine copy_induction F A 0 φ (M := fun p T d g => ∀ {s s' : Vectors G}, Agree d ω ω' s s' →
    onTape false A φ V ω p T d g s = onTape false A φ V' ω' p T d g s') ?_ ?_ ?_ ?_ ?_ p T d g t
  · intro a T d g s s' _
    exact (worth_ret ..).trans (worth_ret ..).symm
  · intro p T d g β l p' T' d' eq _ ih s s' h
    rw [eq, eq]
    exact mean_congr _ fun a _ => (ih a).2 ⟨h.pool, (less h (ih a).1 0).slots, (less h (ih a).1 0).fresh, (less h (ih a).1 0).live⟩
  · intro p p' T d d' g m _ _ o eq _ ih s s' h
    rw [eq, eq, h.pool, h.fresh _ o.was]
    refine ih ⟨rfl, fun m' hm => ?_, fun m hm => h.fresh m (o.fresh m hm), fun n hn => h.live n (o.live n hn)⟩
    by_cases c : m' = m
    · simp only [c, update_self]
    · simp only [update_of_ne c]
      exact h.slots m' ((o.opens m' hm).resolve_left c)
  · intro p p' T d d' g m _ _ o eq _ ih s s' h
    rw [eq, eq, h.pool, h.slots m o.was]
    exact ih (less h o.toLess _)
  · intro p p' T d d' g m n k c I shift w _ l _ _ t' eq _ ih s s' h
    rw [eq, eq, h.pool, h.slots m (t' 0).2.1.was, h.live n l]
    exact mean_congr _ fun z _ => ih z (less h (t' z).2.1.toLess _)
end RimeCapped.Levers.Any
