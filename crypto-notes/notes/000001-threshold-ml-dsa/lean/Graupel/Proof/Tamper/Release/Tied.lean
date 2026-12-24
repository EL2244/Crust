import Graupel.Proof.Tamper.Release.Join
/-! # Graupel after a tampered key generation: the order of the tests, and what the record reads -/
noncomputable section
namespace Graupel.Tamper.Release
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)

/-! ## A wider test -/
theorem entries_sub {test test' : Test E} (h : ∀ κ p a k v, test κ p a k v → test' κ p a k v) (κ g x r) :
    entries F T N test κ g x r ⊆ entries F T N test' κ g x r := by
  rcases x with z | ⟨i, run, c | (_ | _ | _ | _ | _ | _ | v')⟩ | i | ⟨_, x⟩
  any_goals exact List.Subset.refl _
  rcases r with _ | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
  any_goals exact List.Subset.refl _
  unfold entries
  dsimp only
  cases told : State.run (g.state i) run with
  | told t rid view live =>
    intro e
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.bind_eq_some_iff, Option.ite_none_right_eq_some]
    exact fun ⟨a, k, hk, l, hl, o, e⟩ => ⟨a, k, hk, l, hl, h _ _ _ _ _ o, e⟩
  | _ => exact List.Subset.refl _
/-- Both records in one run. -/
def both (test test' : Test E) : (x : Move (scheme F T N) ⊕ Change) →
    (Bool × Keys × Config (scheme F T N)) × List Graupel.Release.Entry × List Graupel.Release.Entry →
    Prog Oracle Oracle.Ans (Named (Moves F T N) Change x × (Bool × Keys × Config (scheme F T N)) ×
      List Graupel.Release.Entry × List Graupel.Release.Entry)
  | .inl x, s => (fun r => (r.1, r.2, entries F T N test s.1.2.1 s.1.2.2 x r.1 ++ s.2.1,
      entries F T N test' s.1.2.1 s.1.2.2 x r.1 ++ s.2.2)) <$> Tamper.answer F T N C (.inl x) s.1
  | .inr d, s => (fun r => (r.1, r.2, s.2)) <$> Tamper.answer F T N C (.inr d) s.1

theorem both_left {β : Type} (test test' : Test E) (p : Prog _ (Named (Moves F T N) Change) β) (u l l') :
    (fun r => (r.1, r.2.1, r.2.2.1)) <$> p.serve (both F T N C test test') (u, l, l') = p.serve (answer F T N C test) (u, l) := by
  induction p generalizing u l l' with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b u l l')
  | ask x k ih =>
    refine (mb ..).trans ?_
    rcases x with x | d <;> refine Eq.symm ((bm ..).trans (Eq.symm ?_)) <;> exact (bm ..).trans (bind_congr fun r => ih r.1 r.2 _ _)
theorem both_right {β : Type} (test test' : Test E) (p : Prog _ (Named (Moves F T N) Change) β) (u l l') :
    (fun r => (r.1, r.2.1, r.2.2.2)) <$> p.serve (both F T N C test test') (u, l, l') = p.serve (answer F T N C test') (u, l') := by
  induction p generalizing u l l' with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b u l l')
  | ask x k ih =>
    refine (mb ..).trans ?_
    rcases x with x | d <;> refine Eq.symm ((bm ..).trans (Eq.symm ?_)) <;> exact (bm ..).trans (bind_congr fun r => ih r.1 r.2 _ _)
theorem both_sub {β : Type} {test test' : Test E} (h : ∀ κ p a k v, test κ p a k v → test' κ p a k v)
    (p : Prog _ (Named (Moves F T N) Change) β) (u l l') (s : l ⊆ l') :
    Leaves (fun r => r.2.2.1 ⊆ r.2.2.2) (p.serve (both F T N C test test') (u, l, l')) := by
  induction p generalizing u l l' with
  | ret a => exact s
  | draw q k ih => exact fun b => ih b u l l' s
  | ask x k ih =>
    refine Leaves.bind (P := fun r => r.2.2.1 ⊆ r.2.2.2) ?_ fun r m => ih r.1 r.2.1 r.2.2.1 r.2.2.2 m
    rcases x with x | d
    · exact Leaves.map _ (Leaves.of_forall (fun r => List.append_subset.2 ⟨List.Subset.trans (entries_sub F T N h ..)
        (List.subset_append_left ..), List.Subset.trans s (List.subset_append_right ..)⟩) _)
    · exact Leaves.map _ (Leaves.of_forall (fun r => s) _)
attribute [local irreducible] Short in
theorem monotone {test test' : Test E} (h : ∀ κ p a k v, test κ p a k v → test' κ p a k v) (A : Adversary F T N) :
    forge F T N C test' A ≤ forge F T N C test A := by
  let p := opening F T N C >>= fun y => (A y.1).serve (both F T N C test test') ((false, y.2), [], []) >>= fun r =>
    (·, r) <$> (model F T N).valid r.2.1.2.2.log 4 r.1
  have a : forge F T N C test A = (Env.random Oracle.dist).Pr ((fun x => x.2.2.1.1 ∧ Short x.2.2.1.2.1 ∧ x.1 ∧ ∀ y z,
      (model F T N).New x.2.2.1.2.2.log (Graupel.Release.Released F T N x.2.2.2.1 x.2.2.1.2.2.log y z) true 4 x.2.1) <$> p) := by
    unfold forge
    refine congrArg (Env.random Oracle.dist).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => ?_)))
    rw [← both_left F T N C test test' _ _ [] [], bm, mb]
    refine bind_congr fun r => (mm ..).trans (Eq.symm ?_); exact mm ..
  have b : forge F T N C test' A = (Env.random Oracle.dist).Pr ((fun x => x.2.2.2.1 ⊆ x.2.2.2.2 ∧ x.2.2.1.1 ∧ Short x.2.2.1.2.1 ∧ x.1 ∧ ∀ y z,
      (model F T N).New x.2.2.1.2.2.log (Graupel.Release.Released F T N x.2.2.2.2 x.2.2.1.2.2.log y z) true 4 x.2.1) <$> p) := by
    unfold forge
    refine congrArg (Env.random Oracle.dist).Pr (Eq.symm ((mb ..).trans (bind_congr fun y => ?_)))
    rw [← both_right F T N C test test' _ _ [] [], bm, mb]
    refine Graupel.Release.bind_leaves (both_sub F T N C h _ _ _ _ (List.Subset.refl _)) fun r s => (mm ..).trans (Eq.symm ?_)
    refine (mm ..).trans (congrArg (· <$> _) (funext fun _ => propext (and_iff_right s).symm))
  rw [a, b]
  refine Env.pr_mono_map _ _ fun x _ ⟨s, c, sh, v, n⟩ => ⟨c, sh, v, fun y z k l ⟨r, own, enough, all, exact⟩ => n y z k l ⟨r, own,
    enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right (.imp_left fun ⟨f, run, st, e⟩ => ⟨f, run, st, s e⟩))),
    fun c m u => let ⟨f, run, st, e⟩ := all c m u; ⟨f, run, st, s e⟩, exact⟩⟩
theorem wider : Wider := fun _ F T N C A _ _ h => monotone F T N C h A
theorem answered_of (h : Hops) : UnforgeableAnswered :=
  ⟨fun E F T N C ε A qH M tn most few pos right b => (monotone F T N C (fun _ _ _ _ _ _ => trivial) A).trans
      (classical_of h E F T N C ε A qH M tn most few pos right b),
    fun E F T N C ε B q d k M tn most few pos right cap b => (monotone F T N C (fun _ _ _ _ _ _ => trivial) _).trans
      (quantum_of h E F T N C ε B q d k M tn most few pos right cap b)⟩

/-! ## The shares -/
omit F T N C
/-- The multiples of X by the values of the polynomial away are a sharing of X. -/
theorem shift {T : ℕ} {C : Finset Party} (few : #C < T) (X : RQ) : ∃ c : Fin (T - 1) → RQ, (∀ (a : Fin (T - 1) → RQ) (i : Party),
    X + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • (a + c) k = away C i • X + ∑ k, ((i.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k) ∧
    ∀ i ∈ C, away C i • X = 0 := by
  let G : Proof.Offsets.Setting ZQ Unit 128 := ⟨fun i => (i.val + 1 : ℕ), fun _ => T, fun _ => T, fun _ => C, .pure ()⟩
  have fits : G.Fits := Proof.Offsets.meets _ _ (fun _ => rfl) (fun _ => le_rfl) fun _ => few
  have ell (i) : G.ell 0 i = away C i := by
    simp [Proof.Offsets.Setting.ell, Proof.Offsets.Setting.away, Polynomial.eval_prod, G, away]
  refine ⟨fun k => (G.away 0).coeff (k.val + 1) • X, fun a i => ?_, fun i u => ?_⟩
  · have := fits.share_add X a i
    rw [ell, zero_add, add_comm _ (away C i • X)] at this
    exact this
  · rw [← ell, fits.ell_corrupt u, Algebra.smul_def, map_zero, zero_mul]
theorem moved_sum {T : ℕ} {ok : rowsOk.Sec} {c : Fin (T - 1) → RQ} {state : Party → State E} {S : Finset Party} (pos : 0 < T)
    (many : T ≤ #S) (δ : Party → RQ) (h : ∀ j ∈ S, (state j).secrets.id = j ∧ (state j).secrets.share =
      ringElement ok + ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • c k + δ j) (ct : Ciphertext) :
    ∑ j ∈ S, phaseShare (state j).secrets S ct = phase ok ct + ct.2 * ∑ j ∈ S, lagrange S j • δ j := by
  let base (j : Party) : State E := { state j with secrets := { (state j).secrets with share := (state j).secrets.share - δ j } }
  rw [← Graupel.Release.phase_sum (state := base) (c := c) pos many (fun j m => ⟨(h j m).1, sub_eq_of_eq_add (h j m).2⟩) ct,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j m => ?_
  simp only [base, phaseShare, (h j m).1, Algebra.smul_def]
  ring
theorem readings : Readings := fun E F T N => by
  refine ⟨fun C κ c state S few many dealt => ⟨fun p a k v => ?_, fun d ct => ?_⟩,
    fun test κ g i r t rid view live v' y notes => ?_⟩
  · have sum := Graupel.Release.phase_sum (state := state) (c := c) (ok := κ.ok) (by omega) many dealt
    unfold Graupel.Release.Opens Graupel.Release.plaintext Opens
    rw [sum, sum]
  · obtain ⟨c', share, -⟩ := shift few (ringElement κ.ok)
    refine moved_sum (state := fun j => d.state F T N C (ringElement κ.ok) j (state j)) (c := if d.whole then 0 + c' else c)
      (by omega) many d.shares (fun j m => ⟨(dealt j m).1, congrArg (· + d.shares j) ?_⟩) ct
    cases d.whole
    · exact (dealt j m).2
    · exact Eq.symm ((share 0 j).trans ((congrArg _ (sum_eq_zero fun _ _ => (Algebra.smul_def ..).trans (mul_zero _))).trans (add_zero _)))
  · intro s h e
    simp only [entries, s, show State.run (E := E) (g.state i) r = _ from h, List.mem_filterMap, List.mem_finRange, true_and,
      Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun ⟨a, k, hk, l, hl, o, e⟩ => ⟨a, k, l, hk, hl, o, e.symm⟩, fun ⟨a, k, l, hk, hl, o, e⟩ => ⟨a, k, hk, l, hl, o, e.symm⟩⟩
end Graupel.Tamper.Release
