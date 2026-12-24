import RobustTables.Proof.Batches.Over.Cover.Shown

/-! # The run for the product: a party passes -/
noncomputable section
namespace RobustTables.Batch.Over.Cover
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {ε : ℝ}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key} {c : Guess F} {υ : F.Dg → Finset p.Party → F.Rounds} {ω : Drawn F}
  {s : Home Y} {e : Eng E} {k : Copy Y E} {G : Y.firm.Front} {W : Y.firm.Held} {V : Vault p}

/-- What a party holds after it has formed its points of the second form for the listed attempts. -/
def seconds (v : Name → (Sets p.Party p.f → Fin 256 → Short) × (Fin 256 → Short)) (j : p.Party) (l : List Name) (m : Mine F) : Mine F :=
  l.foldl (fun m a => update m (some (.attempt a)) { m (some (.attempt a)) with second := fun c _ => lifted (v a).1 (v a).2 c j }) m
theorem seconds_cons (v j a) (l : List Name) (m : Mine F) : seconds v j (a :: l) m = seconds v j l
    (update m (some (.attempt a)) { m (some (.attempt a)) with second := fun c _ => lifted (v a).1 (v a).2 c j }) := rfl
theorem seconds_off {v j} {l : List Name} {y} (h : ∀ a ∈ l, y ≠ some (.attempt a)) (m : Mine F) : seconds v j l m y = m y := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => exact (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _).trans (update_of_ne (h a List.mem_cons_self) ..)
theorem seconds_on {v j} {l : List Name} {a} (h : a ∈ l) (m : Mine F) :
    seconds v j l m (some (.attempt a)) = { m (some (.attempt a)) with second := fun c _ => lifted (v a).1 (v a).2 c j } := by
  induction l generalizing m with
  | nil => cases h
  | cons a' l ih =>
    by_cases u : a ∈ l
    · refine (ih u _).trans ?_
      by_cases d : a = a'
      · subst d; simp only [update_self]
      · simp only [update_of_ne (show some (Item.attempt a) ≠ some (.attempt a') by simpa using d)]
    · obtain rfl := (List.mem_cons.1 h).resolve_right u
      rw [seconds_cons, seconds_off fun b hb d => u (by cases d; exact hb), update_self]
theorem runL_seconds (s : Home Y) (j : p.Party) (l : List Name) (m : Mine F) : runL X g (l.foldlM (fun (m : Mine F) a => do
      let r ← covered (C' := C') key s a
      pure (update m (some (.attempt a)) { m (some (.attempt a)) with second := fun c _ => lifted r.1 r.2 c j })) m) e =
    .pure (seconds (coverOf C' g.hidden key s) j l m, e) := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => rw [List.foldlM_cons, runL_bind, runL_bind, runL_covered, PMF.pure_bind, runL_pure, PMF.pure_bind]; exact ih _
theorem mem_attempts (J : Joined Y E X ε) {a b} : a ∈ Y.firm.attempts b ↔ Y.batch (.attempt a) = b := by
  refine .trans ?_ ((J.fine.ok.items b).2 (.attempt a))
  rw [Firm.attempts, List.mem_filterMap]
  refine ⟨fun ⟨y, h, d⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
  cases y <;> cases d
  exact h

/-- The record lets the party pass with the set K. -/
def Goes (Φ : Y.firm.Front) (j : p.Party) (b : Name) (K : Finset Name) : Prop :=
  Φ.stage j b = .ready ∧ K ⊆ (Y.firm.attempts b).toFinset ∧ ∀ K' ∈ Φ.chosen b, K' = K
/-- The record after the pass. -/
def passed (Φ : Y.firm.Front) (j : p.Party) (b : Name) (K : Finset Name) : Y.firm.Front := { Φ.move j b .passed with chosen := update Φ.chosen b (some K) }
variable {Φ : Y.firm.Front} {j : p.Party} {b : Name} {K : Finset Name}
theorem note_yes (h : Goes Φ j b K) : Φ.note ∅ (.pass j b K) = passed Φ j b K := if_pos h
theorem note_no (h : ¬ Goes Φ j b K) : Φ.note ∅ (.pass j b K) = Φ := if_neg h
theorem passed_chosen : (passed Φ j b K).chosen = update Φ.chosen b (some K) := rfl
theorem passed_stage (j' b') : (passed Φ j b K).stage j' b' = if j' = j ∧ b' = b then .passed else Φ.stage j' b' := by
  show update Φ.stage j _ j' b' = _
  by_cases u : j' = j
  · subst u; simp [update_apply]
  · simp [u]

variable (J : Joined Y E X ε) (R : Rel X g key c υ ω (s, e) (k, G, W, V))
include R
theorem goes_copy : Goes k.home.front j b K ↔ Goes s.front j b K := by
  simp only [Goes, show k.home.front.stage = s.front.stage from R.copied.stage, show k.home.front.chosen = s.front.chosen from R.copied.chosen]
theorem goes_game : Goes G j b K ↔ Goes s.front j b K := by
  simp only [Goes, show G.stage j b = .ready ↔ s.front.stage j b = .ready from (R.fronts.stage j b).2.1,
    show G.chosen = s.front.chosen from R.fronts.chosen]
include J
theorem fronts_pass (go : Goes s.front j b K) (big : p.f < #(s.takers b)) (all : ∀ a ∈ K, .attempt a ∈ s.has j) :
    Fronts X g key { s with front := passed s.front j b K, mine := update s.mine j (seconds (coverOf C' g.hidden key s) j
      ((Y.firm.attempts b).filter fun a => decide (.attempt a ∈ s.has j)) (s.mine j)) } e.2 (passed G j b K) V := by
  have T : Fronts X g key s e.2 G V := R.fronts
  set l := (Y.firm.attempts b).filter fun a => decide (.attempt a ∈ s.has j) with hl
  have mem {a} : a ∈ l ↔ Y.batch (.attempt a) = b ∧ .attempt a ∈ s.has j := by rw [hl, List.mem_filter, mem_attempts J, decide_eq_true_iff]
  refine ⟨congrArg (fun u : Name → Option (Finset Name) => update u b (some K)) T.chosen, T.summed, T.spoiled, fun j' b' => ?_, fun j' b' K' a st ch ha => ?_, fun j' b' st => ?_,
    ⟨fun h => ?_, T.dealer.2⟩, T.named, fun j' y hy => ?_⟩
  · dsimp only
    rw [passed_stage, passed_stage]
    split_ifs
    · simp
    · exact T.stage j' b'
  · dsimp only at st ch ⊢
    rw [passed_stage] at st
    rw [passed_chosen] at ch
    by_cases u : b' = b
    · subst u
      rw [update_self] at ch
      obtain rfl : K = K' := Option.some.inj ch
      split_ifs at st with d
      · exact d.1 ▸ all a ha
      · obtain ⟨K₀, h₀⟩ := Option.ne_none_iff_exists'.1 (T.chose j' b' st)
        exact T.audits j' b' K₀ a st h₀ (go.2.2 K₀ h₀ ▸ ha)
    · rw [if_neg fun d => u d.2] at st
      rw [update_of_ne u] at ch
      exact T.audits j' b' K' a st ch ha
  · dsimp only at st ⊢
    rw [passed_chosen]
    by_cases u : b' = b
    · subst u; simp
    · rw [passed_stage, if_neg fun d => u d.2] at st
      rw [update_of_ne u]; exact T.chose j' b' st
  · obtain ⟨n, hn, km⟩ := T.dealer.1 h
    refine ⟨n, hn, fun j' => ?_⟩
    dsimp only
    by_cases u : j' = j
    · subst u; rw [update_self, seconds_off fun _ _ d => by cases d]; exact km _
    · rw [update_of_ne u]; exact km _
  obtain ⟨hj, hk, s₁, s₂, n, hn, M, rest⟩ := T.has j' y hy
  refine ⟨hj, hk, ?_, ?_, n, hn, ?_⟩
  · dsimp only; rw [passed_stage]; split_ifs; exacts [nofun, s₁]
  · dsimp only; rw [passed_stage]; split_ifs; exacts [nofun, s₂]
  dsimp only
  by_cases u : j' = j ∧ ∃ a ∈ l, y = .attempt a
  · obtain ⟨rfl, a, ha, rfl⟩ := u
    rw [update_self, seconds_on ha]
    refine ⟨M, fun a' d => ?_⟩
    obtain rfl := Item.attempt.inj d
    refine ⟨fun _ i => ?_, (rest a rfl).2⟩
    obtain ⟨bt, -⟩ := mem.1 ha
    obtain ⟨rid, o, i', B, d', z, -, -, -, -, nm, -⟩ := T.named _ n hn
    rw [cover_eq J R ⟨bt ▸ big, fun l hl => takers_have J R hy hl⟩, nm]
    exact lifted_fill J.frame (V.nonces a) _ (nonce_facts R hy).1 i j'
  · have same : update s.mine j (seconds (coverOf C' g.hidden key s) j l (s.mine j)) j' (some y) = s.mine j' (some y) := by
      by_cases d : j' = j
      · subst d; rw [update_self, seconds_off fun a ha d => u ⟨rfl, a, ha, Option.some.inj d⟩]
      · rw [update_of_ne d]
    rw [same]
    refine ⟨M, fun a d => ⟨fun h => (rest a d).1 (h.imp_left fun h => ?_), (rest a d).2⟩⟩
    subst d
    rwa [passed_stage, if_neg fun q : j' = j ∧ Y.batch (.attempt a) = b => u ⟨q.1, a, mem.2 ⟨q.2, q.1 ▸ hy⟩, rfl⟩] at h
omit R in
/-- A pass. -/
theorem agree_pass : Agree X N g key c υ ω (.move (.pass j b K)) := by
  rintro ⟨s, e⟩ ⟨k, G, W, V⟩ R
  have same : (p.f < #(k.home.takers b) ∧ ∀ a ∈ K, .attempt a ∈ k.home.has j) ↔ p.f < #(s.takers b) ∧ ∀ a ∈ K, .attempt a ∈ s.has j := by
    rw [show k.home.takers = s.takers from R.copied.takers, show k.home.has = s.has from R.copied.has]
  have r : ahead X N g key true ω (.move (.pass j b K)) (k, G, W, V) = .pure (if p.f < #(k.home.takers b) ∧ ∀ a ∈ K, .attempt a ∈ k.home.has j then
      (some (), k.note (.pass j b K), G.note ∅ (.pass j b K), W, V) else (some (), k, G, W, V)) := by
    show PMF.map _ (runR N g key (if Stays (.pass j b K) then k.moved (.pass j b K) else _) _) = _
    rw [if_pos (show Stays (X := Y.firm) (.pass j b K) from trivial), Copy.moved]
    split_ifs
    · rw [runR_map, runR_relay]
      exact (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
    · exact PMF.pure_map ..
  rw [r, left, turn, if_pos (show Stays (X := Y.firm) (.pass j b K) from trivial), moved]
  by_cases go : Goes s.front j b K
  · rw [note_yes go]
    by_cases h : p.f < #(s.takers b) ∧ ∀ a ∈ K, .attempt a ∈ s.has j
    · rw [if_pos ⟨go.1, (passed_stage ..).trans (if_pos ⟨rfl, rfl⟩), h⟩, if_pos (same.2 h), runL_bind, runL_seconds, PMF.pure_bind, runL_pure, PMF.pure_map,
        Copy.note, note_yes ((goes_copy R).2 go), note_yes ((goes_game R).2 go)]
      have a : Copied s k := R.copied
      have n : Noted X υ s e.2 := R.noted
      have t : Stocked X key υ ω s e.2 k W.desk V := R.stocked
      have d : Desks s G W V := R.desks
      exact Coupled.pure (.inr ⟨rfl, R.linked, R.sim, R.sound, R.twin,
        ⟨a.fixed, a.salts, a.runs, a.has, a.takers, a.under, a.leaf, a.set, congrArg (fun u : p.Party → Name → Firm.Stage => update u j (update (u j) b .passed)) a.stage,
          congrArg (fun u : Name → Option (Finset Name) => update u b (some K)) a.chosen, a.keyed, a.key, a.leaves⟩,
        ⟨n.salts, n.fixed, n.known, n.runs, n.has, n.takers⟩, ⟨t.made, t.recorded, t.values⟩, fronts_pass J R go h.1 h.2,
        ⟨d.held, d.all, d.shifts, d.named, d.marks, d.lists⟩⟩)
    · rw [if_neg fun q => h q.2.2, if_neg (mt same.1 h), runL_pure, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, R⟩)
  · rw [note_no go, if_neg (by rintro ⟨q, q', -⟩; cases q.symm.trans q'), runL_pure, PMF.pure_map, Copy.note, note_no (mt (goes_copy R).1 go),
      note_no (mt (goes_game R).1 go), ite_self]
    exact Coupled.pure (.inr ⟨rfl, R⟩)
end RobustTables.Batch.Over.Cover

namespace RobustTables.Batch.Over
/-- The two sides agree on a look at the value that the run shows, and on a pass. -/
theorem simCover : SimCover := by
  intro p F Y C C' E X N ε J g key c υ ω x _ h
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | a | x <;> try exact h.elim
  · exact Cover.agree_cover J a
  · cases x <;> try exact h.elim
    exact Cover.agree_pass J

end RobustTables.Batch.Over
