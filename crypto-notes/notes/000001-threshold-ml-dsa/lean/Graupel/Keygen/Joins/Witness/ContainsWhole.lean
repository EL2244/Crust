import Graupel.Keygen.Joins.Witness.Contains
import Graupel.Keygen.Whole.Proof.Step
/-! # The game over ideal channels with plain signing is a case of the new game -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Control
open Classical Finset Function Common Common.Threshold _root_.Graupel.Keygen.Joins Links.Many
open Links (trim)
open Links.Joins.Control (below_maps alone_run last_below entries_any only_of)
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-- A party reaches round 32 by its store alone. -/
theorem step_facts (s : Run) (i : Party) (r : Reply) : Only (fun _ => True) (fun y => (∀ j, j ≠ i → y.2.round j = s.round j) ∧
    (s.round i = 21 → y.2.round i = 21) ∧ match y.1 with
      | some (.inr p) => p.id = i ∧ p.N = N ∧ y.2.round i = 32 | _ => (y.2.round i = 32 ↔ s.round i = 32)) (s.step T N C loads i r) := by
  unfold Run.step; dsimp only
  rcases e : (s.view i).take (s.round i) r with _ | p
  · exact ⟨fun _ _ => rfl, id, .rfl⟩
  have ne : s.round i ≠ 21 ∧ s.round i ≠ 32 := by have := Order.take_range e; omega
  refine (asks_all _).bind fun v => Only.ite (fun _ => ⟨fun _ c => update_of_ne c .., fun c => (ne.1 c).elim, ?_⟩) fun _ => Only.ite (fun _ => ?_) fun c => ?_
  · exact iff_of_false (fun c => absurd ((update_self i 0 s.round).symm.trans c) (by decide)) ne.2
  · exact ⟨fun _ c => (update_of_ne c ..).trans (congrFun (Order.note_round ..) _), fun c => (ne.1 c).elim, rfl, rfl, update_self ..⟩
  refine Only.map (asks_all _) fun u _ => ?_
  have k := Order.send_round (T := T) (N := N) (C := C) (s := s.note i r) (i := i) (ι := s.round i + 1) (v := v) (u := u)
  refine ⟨fun j c => ?_, fun c => (ne.1 c).elim, iff_of_false (fun q => c ?_) ne.2⟩
  · exact (congrFun k j).trans ((update_of_ne c ..).trans (congrFun (Order.note_round ..) _))
  · have := (update_self ..).symm.trans ((congrFun k i).symm.trans q); omega
variable (T N C F) in
abbrev After₀ : After Unit (Forgery types) := (plain F T N C).later T N C .answered Unit
/-- The new game holds the state of Whole.host, with the keys outside the committee cut. -/
structure Holds (Within : Config (scheme F T N) → Prop) (a : Bool × (Whole.host T N C loads F).S) (b : Bool × (host T N C loads (After₀ T N C F)).S) :
    Prop where
  (named : b.1 = a.1) (run : b.2.1 = a.2.1) (game : b.2.2.2.2.1.2 = (trim T N F a.2.2.1, a.2.2.2)) (within : Within a.2.2.1)
  (stored : ∀ i, i ∈ b.2.2.2.2.1.1.1 ↔ a.2.1.round i = 32) (low : ∀ i, a.2.1.round i = 32 → i.val < N) (early : a.1 = false → ∀ i, a.2.1.round i = 21)
theorem served {β γ γ' ρ : Type} {P : β → Prop} {p : Code β} (u : Only (fun _ => True) P p) {q : Code (ρ × γ)} {q' : Code (ρ × γ')} {f f'}
    (e : q = f <$> p) (e' : q' = f' <$> p) {n : Bool} {κ : ρ × Bool × γ → Code Prop} {κ' : ρ × Bool × γ' → Code Prop}
    (h : ∀ a, P a → (κ ((f a).1, n, (f a).2)).Below (κ' ((f' a).1, n, (f' a).2))) :
    ((fun r => (r.1, n, r.2)) <$> q >>= κ).Below (((fun r => (r.1, n, r.2)) <$> q' >>= fun r => pure (r.1, r.2)) >>= κ') := by
  subst e e'
  simp only [Functor.map_map, bind_pure_comp]
  exact below_maps u h
theorem maps {β β' γ γ' γ'' γ''' : Type} (p : Prog Oracle Oracle.Ans β') (z : β' → β) (a : β → γ) (b : γ → γ') (c : γ' → γ'') (d : γ'' → γ''') :
    d <$> onOracle (c <$> b <$> a <$> z <$> p) = (fun x => d (c (b (a (z x))))) <$> onOracle p := by
  simp only [onOracle, via_map, Functor.map_map]
theorem contains : Keygen.Joins.Control.ContainsWhole := fun E F T N C loads A => by
  obtain ⟨Within, first, fixed, put, moves⟩ := Links.spare T N C E F
  refine Prog.Below.pr (Prog.Below.right (sample _) fun f => Prog.Below.right (sample _) fun x => Prog.Below.right (sample _) fun K => ?_) _
  show ((A ()).serve _ _ >>= _).Below (((A ()).via _).serve _ _ >>= _)
  refine Eq.mpr (congrArg (fun q => Prog.Below _ (q >>= _)) (serve_via ..)) ?_
  refine Along.serve (I := Holds Within) ?_ _ ⟨rfl, rfl, congrArg (·, []) fixed.symm, first,
    fun _ => ⟨fun m => absurd m (notMem_empty _), fun c => absurd (show 21 = 32 from c) (by decide)⟩,
    fun _ c => absurd (show 21 = 32 from c) (by decide), fun _ _ => rfl⟩ ?_
  swap
  · rintro a ⟨n, s, g, l⟩ ⟨_, _, f, o, ⟨u, _⟩, t⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, w, -⟩
    exact Eq.mp (congrArg (fun q => Prog.Below (_ <$> onOracle q) _) ((moves g w).2 l a)) (last_below (Release.goal F T N l a (trim T N F g)) _ _ _ t)
  rintro x ⟨n, s, g, l⟩ ⟨_, _, f, o, ⟨⟨U, r, sp⟩, _⟩, t⟩ κ κ' ⟨⟨⟩, ⟨⟩, ⟨⟩, w, stored, low, early⟩ next
  have same {ρ} := next ρ (n, s, g, l) (n, s, f, o, ((U, r, sp), trim T N F g, l), t) ⟨rfl, rfl, rfl, w, stored, low, early⟩
  rcases x with ((z | ⟨i, run, x⟩ | i | ⟨_, x⟩) | z | ⟨i, y⟩) | σ
  · exact served (p := .ask (.inl z) .ret) (asks_all _) (f := fun a => (a, s, g, l)) (if_pos trivial) rfl fun a _ => same
  · by_cases c : s.round i = 32
    · obtain ⟨a, b, d⟩ := (moves g w).1 (.step i run x) (by rintro _ _ _ ⟨⟩; exact low i c)
      refine served (p := onOracle ((model F T N).answer (.step i run x) g)) (P := fun y => Within y.2) ((only_of b).via fun _ _ => asks_all _) (if_pos c)
        (f' := fun a => (a.1, s, f, o, ((U, r, sp), trim T N F a.2, Whole.entries T N F g (.step i run x) a.1 ++ l), t)) ?_
        fun a w => next _ _ _ ⟨rfl, rfl, rfl, w, stored, low, early⟩
      refine (congrArg (fun q => _ <$> onOracle (_ <$> q)) ((alone_run ..).trans (congrArg _ ((if_pos ((stored i).2 c)).trans (congrArg _ a))))).trans ?_
      refine (maps ..).trans (congrArg (· <$> _) (funext fun a => ?_))
      exact congrArg (fun y => (a.1, s, f, o, ((U, r, sp), trim T N F a.2, y ++ l), t)) ((entries_any (carrying 0) ..).trans (d a.1))
    · refine served (p := pure ()) trivial (P := fun _ => True) (f := fun _ => (none, s, g, l)) (if_neg c)
        (f' := fun _ => (none, s, f, o, ((U, r, sp), trim T N F g, l), t)) ?_ fun _ _ => same
      exact congrArg (fun q => _ <$> onOracle (_ <$> q)) ((alone_run ..).trans (congrArg _ (if_neg (mt (stored i).1 c))))
  · exact Eq.mpr (congrArg (fun q => Prog.Below (_ <$> q >>= κ) _) (if_neg not_false)) same
  · exact x.elim
  · exact Prog.Below.right (call _) fun _ => same
  · by_cases c : i ∉ honest N C
    · exact served (p := pure ()) trivial (P := fun _ => True) (f := fun _ => (none, s, g, l)) (if_pos c)
        (f' := fun _ => (none, s, f, o, ((U, r, sp), trim T N F g, l), t)) (if_pos c) fun _ _ => same
    have hi : i.val < N := (mem_filter.1 (not_not.1 c)).2.1
    refine served (step_facts s i y) (if_neg c) (if_neg c) ?_
    rintro ⟨m, s'⟩ ⟨other, stays, now⟩
    have low' (j) (e : s'.round j = 32) : j.val < N := by
      rcases eq_or_ne j i with rfl | d
      exacts [hi, low j ((other j d).symm.trans e)]
    have early' (e : n = false) (j) : s'.round j = 21 := by
      rcases eq_or_ne j i with rfl | d
      exacts [stays (early e j), (other j d).trans (early e j)]
    have stored' (now : s'.round i = 32 ↔ s.round i = 32) (j) : j ∈ U ↔ s'.round j = 32 := by
      rcases eq_or_ne j i with rfl | d
      exacts [(stored j).trans now.symm, (stored j).trans (by rw [show s'.round j = _ from other j d])]
    rcases m with _ | m | p
    · exact next _ _ _ ⟨rfl, rfl, rfl, w, stored' now, low', early'⟩
    · refine next _ _ _ ⟨rfl, rfl, ?_, w, ?_, low', early'⟩ <;> simp only [noted] <;> split_ifs <;> first | rfl | exact stored' now
    obtain ⟨rfl, size, last⟩ := now
    refine next _ _ _ ⟨rfl, rfl, congrArg (fun y => ((⟨{ g.log with pub := p.table }, y, ()⟩ : Config (scheme F T N)), l)) (funext fun j => ?_), put g _ p w rfl size, fun j => mem_insert.trans ?_, low', early'⟩
    · exact (apply_update (fun _ => Links.Trim.cut N) g.state p.id ⟨p, fun _ => .idle, fun _ => none⟩ j).symm
    · rcases eq_or_ne j p.id with rfl | d
      · exact iff_of_true (.inl rfl) last
      · exact (or_iff_right d).trans ((stored j).trans (iff_of_eq (congrArg (· = 32) (other j d).symm)))
  · cases n
    · refine Prog.Below.right (sample Whole.Drawn.law) fun d => next _ _ _ ⟨rfl, rfl, rfl, w, fun j => (stored j).trans ?_, nofun, nofun⟩
      exact iff_of_false (by rw [early rfl j]; decide) nofun
    · exact same
end Graupel.Keygen.Whole.Joins.Control
