import RimeCapped.Levers.Proof.Front.LinkRel
/-! # Sign and Respond in the middle game and behind the front -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open RimeCapped.Mid (Hashes hashHost mean_each_succ folds folds_inv getD_set getD_snoc mean_each_pair mean_each_both)
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {t : St ρ} {f : Front.State D} {c : Core.State ρ}

theorem respond_sim (hn : 1 ≤ ρ.ns) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (L : Tied t f c) (T : Table D) (h : ℕ) (j : Fin ρ.K) :
    Sim a.2 x (answer D i a x (.respond h j) (t, T)) (Front.answer D i a (.respond h j)) (world T f c) Moved := by
  refine take_sim hn L T h 5 _ _ (fun k sh g hk hs hst hg F Φ hF => ?_) fun k hk hs => ?_
  · have m := L.recs h k hk
    rw [hs] at m
    cases hl : t.log k <;> rw [hl] at m <;> try (first | exact m.elim | exact absurd (m.1.symm.trans hst) (by decide))
    rename_i first ready
    have no : F (none, T) ≤ Φ none (world T f c) := hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
    simp only [mean_pure', after_obind, after_test, Option.elim_some, Option.elim_none, respond, (m.2.2 j).1]
    rcases hr : ready j with _ | v
    · simpa using no
    obtain ⟨base, keys, y, s, h1, h2⟩ := (m.2.2 j).2 v hr
    rw [if_pos (by rfl)]
    erw [after_core]
    simp only [world, Core.answer, h1]
    rcases h2 with rfl | ⟨rfl, h2⟩
    · simp only [mean_lawWith_pure, L.books]
      by_cases q : t.books.MayAnswer (first + j % ρ.ns)
      · simp only [q, if_true, Option.elim_some, after_opure, Option.filter, decide_true, Option.map_some]
        refine hF _ _ _ (.inr ⟨_, _, sh, _, rfl, rfl, rfl, ?_⟩)
        refine L.set hn hk (u := .flagged first ready) (L.far_own hs (by omega)) ⟨rfl, rfl, rfl, rfl, by rw [← hl, update_eq_self]⟩ rfl rfl
          ⟨le_rfl, le_rfl, fun _ _ => mem_of_mem_erase⟩ L.next L.aimed L.flagged (fun n l => ?_) ⟨m.1, m.2.1, fun j' => ⟨(m.2.2 j').1, fun v' hv => ?_⟩⟩ ?_
        · have := j.2; exact update_of_ne (by omega) _ _
        · by_cases e : j' = j
          · subst e; exact ⟨base, keys, y, .done, update_self .., .inr ⟨rfl, notMem_erase _ _⟩⟩
          · obtain ⟨b', k', y', s', e1, e2⟩ := (m.2.2 j').2 v' hv
            have : j'.val ≠ j.val := Fin.val_ne_of_ne e
            exact ⟨b', k', y', s', (update_of_ne (by omega) _ _).trans e1, e2.imp_right fun z => ⟨z.1, fun w => z.2 (mem_of_mem_erase w)⟩⟩
        · rintro _ ⟨⟩; exact ⟨L.room h sh hs, fun _ => rfl⟩
      · simp only [q, if_false, Option.elim_none, Option.filter, decide_false, Bool.false_eq_true, Option.map_none]
        exact no
    · have q : ¬ t.books.MayAnswer (first + j % ρ.ns) := fun z => h2 z.2
      simp only [mean_lawWith_pure, q, Option.elim_none, Option.filter, decide_false, Bool.false_eq_true, if_false, Option.map_none]
      exact no
  · have m := L.recs h k hk
    cases hl : t.log k <;> try rfl
    rw [hl] at m
    rcases e : f.sessions.getD h none with _ | sh <;> rw [e] at m
    · exact m.elim
    · exact absurd m.1 (hs sh e)

/-- What the flag of the attempt n leaves in the core's state. -/
def raise (n : ℕ) (u : Core.Attempt ρ) (r : Option (Ready ρ)) (s : Core.State ρ) : Core.State ρ :=
  { s with
    attempts := update s.attempts n (some { u with stage := r.elim .done .flagged })
    flagged := (r.map (·.input)).toList ++ s.flagged }
theorem after_flag {A : Mat} {x : Pair} {n : ℕ} {u : Core.Attempt ρ} {v : Option (Ready ρ)} {live : Prop} [Decidable live] (hl : v.isSome → live)
    {s : Core.State ρ} (hs : s.attempts n = some { u with stage := v.elim .done .aimed }) (T : Table D) (Φ : Bool → World D → ℝ≥0∞) :
    after A x (if live then Front.core D (.flag n) else pure false) (world T f s) Φ =
      mean (run (sample (flag (D := D) x v)) T) fun r => Φ r.1.isSome (world r.2 f (raise n u r.1 s)) := by
  rw [mean_run_sample]
  rcases v with _ | v
  · have e : raise n u none s = s := by
      simp only [raise, Option.elim_none] at hs ⊢
      rw [← hs, update_eq_self]; rfl
    simp only [flag, Option.elim_none, mean_pure', e, Option.isSome_none]
    split_ifs
    · erw [after_core]
      simp only [world, Core.answer, hs, Option.elim_none, mean_lawWith_pure]
    · exact after_pure _ _ _
  · rw [if_pos (hl rfl)]
    erw [after_core]
    simp only [world, Core.answer, hs, Option.elim_some, flag, mean_map', mean_lawWith_sample_seq, mean_lawWith_pure]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> rfl

theorem sign_sim (hn : 1 ≤ ρ.ns) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (L : Tied t f c) (T : Table D) (h : ℕ) (sds : Fin ρ.T → Seed) :
    Sim a.2 x (answer D i a x (.sign h sds) (t, T)) (Front.answer D i a (.sign h sds)) (world T f c) Moved := by
  refine take_sim hn L T h 4 _ _ (fun k sh g hk hs hst hg F Φ hF => ?_) fun k hk hs => ?_
  · have m := L.recs h k hk
    rw [hs] at m
    cases hl : t.log k <;> rw [hl] at m <;> try (first | exact m.elim | exact absurd (m.1.symm.trans hst) (by decide))
    rename_i u seeds aimed
    obtain ⟨-, m1, m2, m3, m4⟩ := m
    choose live base keys y att using m4
    simp only [hg, Option.elim_some, sign, mean_bind', after_obind, after_odiscard, m2, m3]
    rw [Mirrors.highs]
    refine mean_mono _ fun l _ => ?_
    have no : F (none, l.2) ≤ Φ none (world l.2 f c) := hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
    rcases hp : l.1 with _ | p
    · simpa using no
    by_cases q : seeds = some sds
    swap
    · simpa [q, after_test] using no
    let w (j : Fin ρ.K) : Core.Attempt ρ := ⟨u.first + j % ρ.ns, base j, keys j, y j, .done⟩
    let I (n : ℕ) (s : Core.State ρ) : Prop :=
      ∀ j : Fin ρ.K, n ≤ j → s.attempts (sh.start + j) = some { w j with stage := (aimed j).elim .done .aimed }
    have keep (j : Fin ρ.K) (s : Core.State ρ) (r : Option (Ready ρ)) (e : I j s) : I (j + 1) (raise (sh.start + j) (w j) r s) :=
      fun j' l => (update_of_ne (by omega) _ _).trans (e j' (by omega))
    simp only [q, Option.isSome_some, and_self, if_true, Option.map_some, Option.elim_some, after_test, after_lift, after_opure, mean_bind',
      mean_pure']
    rw [after_each _ (fun j => sample (flag (D := D) x (aimed j))) (fun _ r => r.isSome) (fun j => raise (sh.start + j) (w j)) I f
      (fun j s e => after_flag (live j) (e j le_rfl)) keep (fun j _ => att j), mean_run_samples]
    refine mean_mono _ fun r _ => hF _ _ _ (.inr ⟨_, _, _, _, rfl, rfl, rfl, ?_⟩)
    have fa := folds_attempts (b := sh.start) (g := fun j => raise (sh.start + j) (w j) (r j))
      (new := fun j => some { w j with stage := (r j).elim .done .flagged }) I (fun j s => keep j s (r j)) (fun _ _ _ => rfl) fun j _ => att j
    have fi := folds_inv (g := fun j => raise (sh.start + j) (w j) (r j)) (fun _ s => s.key = c.key ∧ s.books = c.books ∧ s.aimed = c.aimed ∧
      ∀ z ∈ s.flagged, z ∈ (List.ofFn r).filterMap (·.map (·.input)) ++ t.flagged) (fun j s e => ⟨e.1, e.2.1, e.2.2.1, fun z hz => by
        rcases List.mem_append.1 hz with hz | hz
        · exact List.mem_append_left _ (List.mem_filterMap.2 ⟨r j, List.mem_ofFn.2 ⟨j, rfl⟩, Option.mem_toList.1 hz⟩)
        · exact e.2.2.2 z hz⟩) (s := c) ⟨rfl, rfl, rfl, fun z hz => List.mem_append_right _ (L.flagged z hz)⟩
    refine L.set hn hk (u := .flagged u.first r) (L.far_own hs (by omega)) ⟨rfl, rfl, rfl, rfl, rfl⟩ fi.1 (fi.2.1.trans L.books)
      ⟨le_rfl, le_rfl, fun _ _ z => z⟩ L.next (fun z hz => L.aimed z (fi.2.2.1 ▸ hz)) fi.2.2.2 fa.2
      ⟨rfl, m1, fun j => ⟨rfl, fun v hv => ⟨base j, keys j, y j, .flagged v, ?_, .inl rfl⟩⟩⟩ ?_
    · rw [fa.1 j, show r j = some v from hv]; rfl
    · rintro _ ⟨⟩; exact ⟨fun _ => L.room h sh hs (by omega), fun _ => rfl⟩
  · have m := L.recs h k hk
    cases hl : t.log k <;> try rfl
    rw [hl] at m
    rcases e : f.sessions.getD h none with _ | sh <;> rw [e] at m
    · exact m.elim
    · exact absurd m.1 (hs sh e)
end RimeCapped.Levers.Mid
