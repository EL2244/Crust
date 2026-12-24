import Graupel.Keygen.Joins.Witness.ReleaseSpec
import Graupel.Witness.Release.Few
import Graupel.Witness.Tamper.Game
/-! # A signing run with the record of any test, from the states of a dealer -/
noncomputable section
namespace Graupel.Control
open Classical Finset Function Common Common.Threshold
open Graupel.LastMessage (Does)
open Graupel.Release (Entry padInputs Released)
open Keygen.Joins.Control (Steady)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Oracle) → z.Ans} {α β : Type}
  {w : Conf F T N} {l : List Entry} {D : Dealt} {τ : Tamper.Release.Test E} {κ : Keys}

variable (τ κ) in
def notingUnder (x : Move (scheme F T N)) (u : Conf F T N × List Entry) : Prog Oracle Oracle.Ans (x.Reply × Conf F T N × List Entry) :=
  (fun r => (r.1, r.2, Tamper.Release.entries F T N τ κ u.1 x r.1 ++ u.2)) <$> (model F T N).answer x u.1
variable (τ κ) in
def ReadUnder (g : (z : Oracle) → z.Ans) (p : Player F T N α) (w : Conf F T N) (l : List Entry)
    (P : α × Conf F T N × List Entry → Prop) : Prop := Sure g (p.serve (notingUnder τ κ) (w, l)) P
theorem ReadUnder.bind {p : Player F T N α} {f : α → Player F T N β} {P P'} (h : ReadUnder τ κ g p w l P)
    (h' : ∀ r, P r → ReadUnder τ κ g (f r.1) r.2.1 r.2.2 P') : ReadUnder τ κ g (p >>= f) w l P' := sure_serve_bind.2 (Sure.mono h h')
theorem ReadUnder.map {p : Player F T N α} {f : α → β} {P : β × Conf F T N × List Entry → Prop}
    (h : ReadUnder τ κ g p w l fun r => P (f r.1, r.2)) : ReadUnder τ κ g (f <$> p) w l P := h.bind fun _ u => u
theorem Plays.markedUnder {p : Player F T N α} {P} {c : Move (scheme F T N) → Prop}
    (new : ∀ w x r, c x → Tamper.Release.entries F T N τ κ w x r = []) (moves : Does (fun _ _ => True) c (fun _ => True) p) :
    ∀ {w}, Plays g p w P → ReadUnder τ κ g p w [] fun r => P (r.1, r.2.1) ∧ r.2.2 = [] := by
  induction p with
  | ret a => exact fun h => ⟨h, rfl⟩
  | draw q f ih => exact fun h b m => ih b (moves b) (h b m)
  | ask x f ih =>
    intro w h
    refine sure_bind.2 (sure_map.2 ((sure_bind.1 h).mono fun r u => ?_))
    dsimp only
    rw [new w x r.1 moves.1]
    exact ih r.1 (moves.2 _ trivial) u
theorem Plays.readUnder {p : Player F T N α} {P} : ∀ {w l}, Plays g p w P → Kept' D w →
    ReadUnder τ κ g p w l fun r => P (r.1, r.2.1) ∧ Kept' D r.2.1 ∧ l ⊆ r.2.2 := by
  induction p with
  | ret a => exact fun h k => ⟨h, k, List.Subset.refl _⟩
  | draw q f ih => exact fun h k b m => ih b (h b m) k
  | ask x f ih =>
    intro w l h k
    exact sure_bind.2 (sure_map.2 (((sure_bind.1 h).and (k.move x)).mono fun r u => Sure.mono (ih r.1 u.1 u.2)
      fun _ v => ⟨v.1, v.2.1, List.Subset.trans (List.subset_append_right ..) v.2.2⟩))
variable {t : Task} {I : Finset Attempt} {msg : Bytes} {rid : Digest}
theorem round_read {run view vs} {live : Party → ByAttempt (Kept E × Pick)} (L : List Party) (nd : L.Nodup) :
    ∀ {w : Conf F T N} {l}, Kept' D w → (∀ j ∈ L, ¬ w.log.Corrupt j) → w.log.events.length + L.length ≤ 2 ^ 40 →
    (∀ j ∈ L, State.run (w.state j) run = .told t rid view (live j) ∧ State.Alive (w.state j) rid ∧
      On (fun a => (live j a).isSome) vs) →
    (∀ p a k, ∀ v ∈ vs a, τ κ p a k v) →
    ReadUnder τ κ g (round F T N run (.inr (.values vs)) L) w l fun r => l ⊆ r.2.2 ∧ ∀ j ∈ L, ∀ a, ∀ k ∈ live j a, ∀ v ∈ vs a,
      (j, run, padInputs F (D.state E T N j).secrets (F.hash (.values view vs)) a k v) ∈ r.2.2 := by
  induction L with
  | nil => exact fun _ _ _ _ _ => ⟨List.Subset.refl _, nofun⟩
  | cons j L ih =>
    intro w l kept clean small told opens
    obtain ⟨out, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨now, alive, full⟩ := told j (.head _)
    have other {i} (m : i ∈ L) : i ≠ j := fun e => out (e ▸ m)
    refine sure_bind.2 (sure_map.2 (((answer_step (x := .inr (.values vs)) ⟨clean j (.head _), allows_short (by simp at small; omega) ..,
      nofun⟩ rfl (step_told now alive full)).and (kept.move _)).mono ?_))
    rintro ⟨y, w'⟩ ⟨⟨_, ⟨u, rfl, -⟩, rfl, log, same⟩, kept'⟩
    dsimp only at log same kept'
    refine ReadUnder.map (Sure.mono (ih nd kept' (fun i m => log ▸ corrupt_add.not.2 (clean i (.tail _ m)))
      (by simp [log, Log.add] at small ⊢; omega) (fun i m => same i (other m) ▸ told i (.tail _ m)) opens) fun r ⟨sub, b⟩ =>
      ⟨List.Subset.trans (List.subset_append_right ..) sub, fun i m a k mk v mv => ?_⟩)
    rcases List.mem_cons.1 m with rfl | m
    swap; · exact b i m a k mk v mv
    refine sub (List.mem_append_left _ ?_)
    simp only [Tamper.Release.entries, now]
    refine List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩
    rw [show live i a = some k from mk, show vs a = some v from mv, Option.bind_some, Option.bind_some,
      if_pos (opens _ a k v mv), (kept i).secrets]
variable (D) (passes : ∀ id, E.passes (E.eval D.table (g (.streams id)))) (few : #C < T) (many : T ≤ #t.signers)
  (good : ∀ j ∈ t.signers, j.val < N ∧ j ∉ C) (any : I.Nonempty) (has : ∀ a ∈ I, t.Has a)
include passes few many good any has in
/-- With a true value and an accepting bit, all signers note the same pad inputs for each attempt with a good challenge. -/
theorem read_stopped {x y v'} (fixed : Steady E x y) (opens : ∀ p a k, τ κ p a k v') :
    ReadUnder τ κ g (stopped F T N (fun _ => v') D.table.pk t I msg t.signers) (D.start F C) [] fun r =>
      ∀ a, (r.1 a).isSome → ∃ z, ∀ j ∈ t.signers, (j, 1, z) ∈ r.2.2 := by
  have bad j m := (good j m).2
  unfold stopped
  refine ((plays_requested D passes few many good any has).readUnder .start).bind ?_
  rintro ⟨⟨⟨rid, b⟩, r⟩, w, l⟩ ⟨⟨sh, no, view, h⟩, kept, -⟩
  choose! k h using h
  dsimp only at sh no h kept ⊢
  refine ((plays_asks (sure_code (sure_each_eq fun a => sure_each_eq fun j => sure_unmask D no h j a)) w).readUnder kept).bind ?_
  rintro ⟨o, _, l⟩ ⟨⟨eo, rfl⟩, -⟩
  have ho a j (m : j ∈ t.signers) : o a j = (k j a).map (·.opener) := (congrFun₂ eo a j).trans (if_pos m)
  have ho' a j (m : j ∉ t.signers) : o a j = none := (congrFun₂ eo a j).trans (if_neg m)
  have fit a (u : a ∈ I) j (m : j ∈ t.signers) : (b a).2 j = some (g (.wCommit rid a j ((o a j).getD 0))).1 := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (((h j m).has a).2 u)
    rw [ho a j m, e]; exact (h j m).fit a v e
  clear eo
  refine ((plays_asks (sure_code (sure_digest ..)) _).readUnder kept).bind ?_
  rintro ⟨_, _, l⟩ ⟨⟨rfl, rfl⟩, -⟩
  refine (Plays.readUnder (plays_asks (sure_code (sure_each_eq (v := fun a => if a ∈ I then
    chosen g D.table.pk.A (digestOf g D.table.pk msg) t.signers rid b o a else none) fun a => ?_)) _) kept).bind ?_
  · split_ifs with u
    · with_reducible refine Sure.next (sure_openAll (fun _ _ => sure_oracle _) (fit a u)) ?_
      delta chosen
      dsimp only
      with_reducible exact sure_pick ..
    · rfl
  rintro ⟨c, w, l⟩ ⟨⟨ec, rfl⟩, -⟩
  dsimp only at ec sh h kept ⊢
  refine (Plays.readUnder (round_message sh (by omega) bad fun j m => ⟨_, rfl, step_picked (h j m).run (h j m).alive (fun a => ⟨fun i => ?_,
    fun v e => ?_⟩) fun a u => fit a (((h j m).has a).1 u)⟩) kept).bind ?_
  · by_cases n : i ∈ t.signers
    · simp [ho a i n, (h i n).has, (h j m).has, n]
    · simp [ho' a i n, n]
  · rw [(h j m).secrets]; exact (ho a j m).trans (by rw [e]; rfl)
  rintro ⟨r', w', l⟩ ⟨⟨sh', yes, -, -⟩, kept', -⟩
  let live (j : Party) (a : Attempt) := (k j a).bind fun y => (c a).map (y, ·)
  have held j (m : j ∈ t.signers) a (p) (u : c a = some p) : ∃ y, k j a = some y := Option.isSome_iff_exists.1
    (((h j m).has a).2 (by_contra fun n => by simp [ec, n] at u))
  refine ReadUnder.bind (round_read (D := D) (t := t) (rid := rid) (view := F.hash (.openers view o)) (live := live) _ t.signers.nodup_toList
    kept' (fun j m u => bad j (mem_toList.1 m) ((sh'.corrupt j).1 u))
    (by have := sh'.short; have : t.signers.toList.length ≤ 128 := by simpa using card_le_univ t.signers
        dsimp only at *; omega) (fun j m => ?_) fun p a y v m => ?_) fun r ⟨_, got⟩ a u => ?_
  · have m := mem_toList.1 m
    obtain ⟨_, -, ⟨z, e⟩, -⟩ := yes j m
    have e : w'.state j = _ := congrArg (·.2) e
    refine ⟨?_, by rw [e]; exact (h j m).alive, fun a => ?_⟩
    · rw [e, (h j m).secrets]
      refine (congrArg (Run.told t rid _) (funext fun a => ?_) : Run.told t rid _ _ = _)
      by_cases n : a ∈ I
      · simp only [live, ec, if_pos n]; rfl
      · simp [live, Option.not_isSome_iff_eq_none.1 (mt ((h j m).has a).1 n)]
    · cases u : c a with
      | none => simp [live, u]
      | some p => obtain ⟨y, e⟩ := held j m a p u; simp [live, u, e]
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m
    exact opens ..
  · obtain ⟨p, u⟩ : ∃ p, c a = some p := Option.isSome_iff_exists.1 u
    obtain ⟨j₀, m₀⟩ := card_pos.1 (show 0 < #t.signers by omega)
    obtain ⟨y₀, -⟩ := held j₀ m₀ a p u
    refine ⟨padInputs F (D.state E T N j₀).secrets (F.hash (.values (F.hash (.openers view o)) fun a => (c a).map fun _ => v'))
      a (y₀, p) v', fun j m => ?_⟩
    obtain ⟨y, e⟩ := held j m a p u
    have := got j (mem_toList.2 m) a (y, p) (by simp [live, u, e]) v' (by simp [u])
    simpa only [padInputs, Evaluator.lockInput, fixed.1, fixed.2.1, fixed.2.2 _ 0, Dealt.state] using this

include passes few many good any has in
/-- If the test fails on the reported value, the forger wins. -/
theorem read_shut {v'} (shut : ∀ p a k, ¬ τ κ p a k v') (opens : ∃ s, Opens D.table.pk s) :
    ReadUnder τ κ g (stopped F T N (fun _ => v') D.table.pk t I msg t.signers >>= fun _ => breaker F T N D.table.pk msg) (D.start F C) []
      fun r => Sure g (Release.goal F T N r.2.2 r.1 r.2.1) id := by
  have none (w : Conf F T N) (x r) (u : Causes (Valued v') x) : Tamper.Release.entries F T N τ κ w x r = [] := by
    unfold Tamper.Release.entries
    split
    swap; · rfl
    dsimp only
    split
    swap; · rfl
    refine List.filterMap_eq_nil_iff.2 fun a _ => Option.bind_eq_none_iff.2 fun k _ => Option.bind_eq_none_iff.2 fun v e => if_neg ?_
    obtain rfl := u Output.refused [] a v e
    exact shut _ _ _
  refine (Plays.markedUnder none (valued_stopped v' _) (plays_stopped D passes few many good any has _ (Subset.refl _))).bind ?_
  rintro ⟨_, w, _⟩ ⟨⟨rid, -, -, -, sh, -⟩, rfl⟩
  refine Sure.mono (Plays.markedUnder none (within_asks _) (plays_breaker _)) ?_
  rintro ⟨_, _, _⟩ ⟨⟨rfl, rfl⟩, rfl⟩
  refine sure_unreleased sh few opens (by rintro _ _ _ _ _ (⟨-, u⟩ | ⟨-, u⟩) <;> cases u) ?_
  rintro _ _ _ y z (⟨-, u⟩ | ⟨-, u⟩) each <;> cases u
  obtain ⟨j, m⟩ := card_pos.1 (show 0 < #t.signers by omega)
  obtain ⟨_, _, _, e⟩ := each j m (good j m).2
  cases e
include passes few many good any has in
/-- If the test holds on the reported value, the forgery does not count once an attempt had a good challenge. -/
theorem read_open {x y v'} (fixed : Steady E x y) (opens : ∀ p a k, τ κ p a k v') :
    ReadUnder τ κ g (stopped F T N (fun _ => v') D.table.pk t I msg t.signers >>= fun c => (c, ·) <$> breaker F T N D.table.pk msg) (D.start F C) []
      fun r => Sure g (Release.goal F T N r.2.2 r.1.2 r.2.1) fun won => (∃ a, (r.1.1 a).isSome) → ¬ won := by
  refine ReadUnder.bind (Sure.and (Plays.readUnder ((plays_stopped D passes few many good any has _ (Subset.refl _)).and
    (plays_within (within_stopped D.table.pk t.signers) _ fun e m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; trivial)) .start)
    (read_stopped D passes few many good any has fixed opens)) ?_
  rintro ⟨c, w, l⟩ ⟨⟨⟨⟨rid, view, o, vs, sh, picks, h⟩, placed⟩, kept, -⟩, got⟩
  refine ReadUnder.bind ((plays_breaker _).readUnder kept) ?_
  rintro ⟨_, w, l'⟩ ⟨⟨rfl, rfl⟩, -, sub⟩
  refine sure_map.2 (sure_all _ fun _ ⟨a, pick⟩ u => ?_)
  obtain ⟨z, got⟩ := got a pick
  refine trivial_of sh many good (fun i n => ?_) _ (u.2 (view, o, vs) z)
  obtain ⟨⟨_, rfl, run, ⟨_, _, s⟩, noted⟩, ⟨z, second⟩, z', third⟩ := h i n
  obtain rfl : run = 1 := placed _ s
  exact ⟨⟨⟨a, picks a pick⟩, 1, z, z', ⟨_, _, s⟩, noted, second, third⟩, 1, ⟨_, _, s⟩, sub (got _ n)⟩
/-- The event is a step of a party in S. -/
def StepsOf (S : Finset Party) : Event (scheme F T N) → Prop | .step j .. => j ∈ S | _ => True
theorem among_stopped (lie pk) : Causing (StepsOf t.signers) (stopped F T N lie pk t I msg t.signers) := by
  have r {run x} : Causing (StepsOf t.signers) (round F T N run x t.signers.toList) := within_round _ fun j m _ _ => mem_toList.1 m
  unfold stopped requested prepare
  refine Does.then (Does.then ?_ fun _ => Does.over r fun _ => trivial) fun ⟨⟨_, _⟩, _⟩ => ?_
  · refine Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => Does.then ?_ fun _ => trivial <;> exact r
  exact (within_asks _).then fun _ => (within_asks _).then fun _ => (within_asks _).then fun _ =>
    Does.then r fun _ => Does.over r fun _ => trivial
end Graupel.Control
