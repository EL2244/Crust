import Graupel.Adaptive.Keys.Refused.Main
import Graupel.Adaptive.Keys.Refused.Witness.Spec
import Graupel.Adaptive.Keys.Witness.Controls
/-! # Proof of the loss and of its absence -/
noncomputable section
namespace Graupel.Adaptive.After.Control
open Classical Finset Function Common Common.Threshold Graupel.Control Common.Threshold.Refused.Proof
open Graupel.Adaptive.Control (fallen mem_fallen can_real sure_breaker sure_valid oraOf few_breaker)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {g : (z : Query) → z.Ans}
attribute [local irreducible] Tamper.Short
theorem one_step {C i} {w : Conf F T N} (o : Only C w) (hi : i ∉ C) (pk) :
    Sure g ((model F T N).answer (.step i 0 (.inl (order T N pk))) w)
      fun r => r.2.log = w.log.add (.step i 0 (.inl (order T N pk)) Output.refused []) := by
  rw [Model.answer, if_pos]
  · intro v _; exact rfl
  · refine ⟨fun m => hi ((o.2.1 i).1 m), ⟨?_, ?_⟩, fun _ t => o.idle _ _ _⟩
    · refine le_of_eq_of_le (List.sum_eq_zero fun x m => ?_) (Nat.zero_le _)
      obtain ⟨e, m', rfl⟩ := List.mem_map.1 m
      rcases List.mem_cons.1 m' with rfl | m
      · rfl
      · obtain ⟨j, rfl⟩ := o.1 e m; rfl
    · refine le_of_eq_of_le (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun _ ⟨j, r, q, I, ⟨a, n, m⟩, _⟩ => ?_)) (by simp)
      rcases List.mem_cons.1 m with m | m
      · cases m
      · exact o.idle _ _ _ ⟨_, _, m⟩
theorem old_zero {C : Finset Party} {i c d msg} (most : #C + 1 = T) (hi : i ∉ C) (inside : ∀ j ∈ insert i C, j.val < N) (test new) :
    chance S F T N test new (spoiler S F T N C i c d msg) = 0 := by
  unfold chance spoiler; rw [answer_eq]
  refine (around_chance _ _ _ C c d _ (fun l => (model F T N).forged 4 (new l)) False fun g κ a K z r key e _ => ?_).trans (if_neg id)
  obtain ⟨o, -, -⟩ := early_falls can_real (by omega) e
  have o' : Only C (changed F T N d (withParts κ z) r.2) := o
  refine sure_move ((one_step o' hi _).mono fun r' lg => (sure_breaker ..).mono ?_)
  rintro _ ⟨e, e'⟩ l; rw [e, e']
  refine sure_valid (sure_all _ fun v => (iff_false _).mpr fun ⟨⟨_, _, all⟩, _⟩ => ?_)
  have := all ⟨_, ⟨0, ∅, ()⟩⟩ (.next .first ⟨.inr (0, ∅), ?_⟩)
  · exact Nat.not_lt_zero _ this
  · rw [if_pos (by decide)]
    show T ≤ _
    refine (most.symm.trans (card_insert_of_notMem hi).symm).le.trans <| card_le_card fun j hj =>
      mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside j hj⟩, ?_⟩
    rcases mem_insert.1 hj with rfl | m
    · exact .inl ⟨j, rfl, 0, _, _, by rw [lg]; exact List.Mem.head _⟩
    · exact .inr fun a => a.2 ⟨j, rfl, by rw [lg]; exact List.Mem.tail _ ((o'.2.1 j).2 m), fun b => b.1⟩
theorem new_passes {C : Finset Party} {i c d msg} (most : #C + 1 = T) (hi : i ∉ C) (test new)
    (le : ∀ l w f, Unsigned F T N .opened w f → new l w f) :
    Refused.chance S F T N test new (spoiler S F T N C i c d msg) = passes S c d := by
  unfold Refused.chance spoiler; rw [answer_eq]
  refine (around_chance _ _ _ C c d _ (fun l => ((model F T N).forged 4 (new l)).voided) True fun g κ a K z r key e _ => ?_).trans (if_pos trivial)
  obtain ⟨o, -, -⟩ := early_falls can_real (by omega) e
  have o' : Only C (changed F T N d (withParts κ z) r.2) := o
  refine sure_move ((one_step o' hi _).mono fun r' lg => (sure_breaker ..).mono ?_)
  rintro _ ⟨e, e'⟩ l; rw [e, e']
  have bad (w : Log (scheme F T N)) (cw : ∀ j, w.Corrupt j → j ∈ C) (h) (j) (n : ¬ (model F T N).Honest w h j) : j ∈ C := by
    by_contra u
    refine n ⟨⟨j, rfl, trivial⟩, ?_⟩
    rintro ⟨_, rfl, b, -⟩
    exact u (cw _ b)
  have c1 (j) (m : r'.2.log.Corrupt j) : j ∈ C := by
    rw [lg] at m
    exact (o'.2.1 j).1 ((List.mem_cons.1 m).resolve_left nofun)
  have c2 (j) (m : r'.2.log.voided.Corrupt j) : j ∈ C := c1 j ((congrFun (corrupt_voided (w := r'.2.log)) j).mp m)
  have tr := (Refused.transfers S E F T N).2.2.2 r'.2.log
  refine sure_valid (c := { r'.2 with log := r'.2.log.voided }) ((forged_accepted ⟨_, key.opens⟩).mono fun v ok => (iff_true _).mpr
    ⟨⟨ok, ((tr _ _).1).2 ⟨.inl (by rw [lg]; rfl), ?_⟩⟩, le _ _ _ fun y h line ⟨q, _, enough, _⟩ => ?_⟩)
  · exact (card_le_card fun j m => bad _ c1 _ j (mem_filter.1 m).2).trans_lt (show #C < T by omega)
  · obtain rfl := ((tr _ _).2 _).1 line
    refine (show #C < T by omega).not_ge (enough.trans (card_le_card fun j m => ?_))
    rcases (mem_filter.1 m).2 with ⟨k, -, run, s, -⟩ | n
    · have s' := sign_voided.1 s
      rw [lg] at s'
      obtain ⟨_, _, s'⟩ := s'
      rcases List.mem_cons.1 s' with u | u
      · cases u
      · exact (o'.idle _ _ _ ⟨_, _, u⟩).elim
    · exact bad _ c2 _ j n
theorem staged_loss (S : Source) (E : Evaluator) (F : Primitives E) (T N) (C : Finset Party) (i c d msg) (most : #C + 1 = T) (hi : i ∉ C)
    (inside : ∀ j ∈ insert i C, j.val < N) : let A := spoiler S F T N C i c d msg
    Bounded F T N A 4 (#C + 1 + 2) ∧
    (∀ m, forge S F T N m A = 0 ∧ Refused.forge S F T N m A = passes S c d) ∧
    ∀ test, forgeBy S F T N test A = 0 ∧ Refused.forgeBy S F T N test A = passes S c d :=
  ⟨few_around fun t r => ⟨⟨Nat.zero_le _, fun _ => few_breaker.1⟩, ⟨le_rfl, fun _ => few_breaker.2⟩⟩,
    fun m => ⟨old_zero most hi inside _ _, new_passes most hi _ _ fun _ _ _ h => by cases m; exacts [h, Adaptive.Control.later h]⟩,
    fun test => ⟨old_zero most hi inside _ _, new_passes most hi _ _ fun l _ _ h => Adaptive.Control.laterStill (Adaptive.Control.later h) l⟩⟩

theorem run_spoil {C : Finset Party} {i msg} (most : #C + 1 = T) (hi : i ∉ C) (κ a K) :
    Sure g ((spoil F T N C i msg (κ.table, fun _ => none)).serve (model F T N).answer (first F T N κ a K)) fun u =>
      u.1 = forged T N (oraOf g) κ.table.pk msg ∧ ∃ w : Conf F T N, Only C w ∧ w.log.pub = κ.table ∧
        u.2.log = w.log.add (.step i 0 (.inl (order T N κ.table.pk)) Output.refused []) := by
  have := Only.falls (g := g) can_real (C := ∅) (C' := C) (w := first F T N κ a K)
    ⟨nofun, fun i => ⟨nofun, nofun⟩, le_rfl⟩ (disjoint_empty_left _) (by rw [card_empty]; omega)
  rw [empty_union] at this
  refine sure_serve_bind.2 (this.mono fun r ⟨o, _, pub, _⟩ => sure_move ((one_step o hi _).mono fun r' lg => (sure_breaker ..).mono ?_))
  rintro _ ⟨e, e'⟩
  exact ⟨e, r.2, o, pub, e' ▸ lg⟩
theorem clear_loss {C : Finset Party} {i msg} (most : #C + 1 = T) (hi : i ∉ C) (inside : ∀ j ∈ insert i C, j.val < N) :
    Adaptive.forgeClear F T N (spoil F T N C i msg) = 0 ∧ Adaptive.Refused.forgeClear F T N (spoil F T N C i msg) = 1 := by
  constructor
  · unfold Adaptive.forgeClear Tamper.dealer
    simp only [via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine chance_zero _ fun g => Sure.bind sure_dealing fun κ key a _ K _ => sure_bind.2 <| sure_pure.2 <| sure_bind.2
      ((sure_reading (model F T N) (entries F T N Tamper.Release.Clear) (κ := κ) (l := []) (run_spoil most hi κ a K)).mono ?_)
    rintro u ⟨e, w, o', pub, lg⟩
    dsimp only at e lg
    rw [e]
    refine sure_valid (sure_all _ fun v ⟨⟨_, _, all⟩, _⟩ => ?_)
    have := all ⟨_, ⟨0, ∅, ()⟩⟩ (.next .first ⟨.inr (0, ∅), ?_⟩)
    · exact Nat.not_lt_zero _ this
    · rw [if_pos (by decide)]
      show T ≤ _
      refine (most.symm.trans (card_insert_of_notMem hi).symm).le.trans <| card_le_card fun j hj =>
        mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, inside j hj⟩, ?_⟩
      rcases mem_insert.1 hj with rfl | m
      · exact .inl ⟨j, rfl, 0, _, _, by rw [lg]; exact List.Mem.head _⟩
      · exact .inr fun a => a.2 ⟨j, rfl, by rw [lg]; exact List.Mem.tail _ ((o'.2.1 j).2 m), fun b => b.1⟩
  · unfold Adaptive.Refused.forgeClear Tamper.dealer
    simp only [via_bind, via_sample, via_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine chance_one _ fun g => Sure.bind sure_dealing fun κ key a _ K _ => sure_bind.2 <| sure_pure.2 <| sure_bind.2
      ((sure_reading (model F T N) (entries F T N Tamper.Release.Clear) (κ := κ) (l := []) (run_spoil most hi κ a K)).mono ?_)
    rintro u ⟨e, w, o', pub, lg⟩
    dsimp only at e lg
    rw [e]
    have hd : u.2.1.log.heeded Output.refused = w.log.heeded Output.refused := by
      rw [lg]; exact (heeded_add _).trans (if_pos ⟨rfl, rfl⟩)
    have idle (j run t) : ¬ (u.2.1.log.heeded Output.refused).Started j run t := fun s => o'.idle _ _ _ (started_of_heeded (hd ▸ s))
    have bad (h) (j) (n : ¬ (model F T N).Honest (u.2.1.log.heeded Output.refused) h j) : j ∈ C := by
      by_contra v
      refine n ⟨⟨j, rfl, trivial⟩, ?_⟩
      rintro ⟨_, rfl, b, -⟩
      rw [hd] at b
      exact v ((o'.2.1 _).1 ((congrFun (corrupt_heeded (w := w.log)) _).mp b))
    have fit (h : Threshold.Holding types) (t : h.com.T = T) (P : Party → Prop) (p : ∀ j, ¬ P j) :
        ¬ (model F T N).Enough (u.2.1.log.heeded Output.refused) h P := fun en =>
      (show #C < h.com.T by omega).not_ge (en.trans (card_le_card fun j m => bad _ j ((mem_filter.1 m).2.resolve_left (p j))))
    refine sure_valid (c := { u.2.1 with log := u.2.1.log.heeded Output.refused }) ((forged_accepted ⟨_, key.opens⟩).mono fun v ok =>
      ⟨⟨ok, .inl (by show _ = (⟨u.2.1.log.pub.pk, _⟩ : Threshold.Holding types); rw [lg, show (w.log.add _).pub = κ.table from pub]; rfl), fun h re => ?_⟩,
        fun y z => Adaptive.Control.laterStill (Adaptive.Control.later fun y h line ⟨q, _, enough, _⟩ => ?_) _ y z⟩)
    · have : h = ⟨κ.table.pk, committee T N⟩ := by
        induction re with
        | first => rfl
        | next _ s ih =>
          subst ih
          obtain ⟨aux, s⟩ := s
          rw [if_pos (by decide)] at s
          exact (fit _ rfl _ (fun j ⟨_, _, _, s⟩ => idle _ _ _ s) s).elim
      subst this
      exact (card_le_card fun j m => bad _ j (mem_filter.1 m).2).trans_lt (show #C < T by omega)
    · have : h = ⟨κ.table.pk, committee T N⟩ := by
        cases line with
        | first => rfl
        | next _ _ _ s => obtain ⟨_, _, _, _, s, _⟩ := s; exact (idle _ _ _ s).elim
      subst this
      exact fit _ rfl _ (fun j ⟨_, _, _, s, _⟩ => idle _ _ _ s) enough
theorem loss : Loss := fun E F T N C i msg most hi inside =>
  ⟨fun S c d => staged_loss S E F T N C i c d msg most hi inside, clear_loss most hi inside⟩
end Graupel.Adaptive.After.Control
