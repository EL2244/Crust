import ExactSeeds.SlotRuns.Proof.HonestRound
/-! A whole run on slots. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Setup
open ExactSeeds.Proof.Runs (Ready Moved Settles started agreed begun putAll_in putAll_out)
variable {Y : Trial} {d m : Y.Mem} {st x x' : Y.St} {T : Y.Tb} {r : RunReq Y.Γ.N} {n : ℕ} {j : Y.G.H} {g : Y.G.Dg} {u : Y.G.Sight}
  {pl : Y.G.Plan}

/-- The run begins with a round of approval. -/
def Waits (r : RunReq Y.Γ.N) : Prop := Y.Γ.approval = true ∧ (!r.again) = true
theorem first_goes (m : Y.Mem) (r pl g) : (m.first r pl g).Goes Y.t := ⟨nofun, nofun⟩
theorem acts_start (w : Within d st.values r) (e : Y.side.rules (.start j r) x = pure (.done, x')) (l : (m.runs j).length = n) :
    ∃ K, Y.acts (.inr (.start j r pl)) (m, x) = call (R := Hash.Ans) (Hash.name (m.naming r pl)) >>= K ∧ ∀ g, ∃ f,
      K g = pure (if Waits r then .macs fun v => if j ∈ r.S ∧ v ∈ r.O.erase j then (Y.μ.mix Y.C m.streams).mac g j v else 0
        else .sent (message Y.A Y.t (Y.toSetup.points m x' j) (Y.μ.mix Y.C m.streams) (m.first r pl g) j),
        { m with runs := update m.runs j f }, x') ∧ f.length = n + 1 ∧ f[n]? = some (some (decide (¬ Waits r), m.first r pl g)) := by
  simp only [acts, front, if_pos w.caps, e, pure_bind]
  refine ⟨_, rfl, fun g => ?_⟩
  by_cases c : Waits r
  · exact ⟨_, by rw [if_pos c]; exact if_pos c, by simp [l], by simp [← l, c]⟩
  · refine ⟨(m.runs j ++ [some (false, m.first r pl g)]).set n (some (true, m.first r pl g)), ?_, by simp [l], by simp [← l, c]⟩
    rw [if_neg c]
    refine (if_neg c).trans ((speaks_eq _).trans ?_)
    simp [Mem.put, first_goes, l, Setup.points, Mem.streams]
theorem acts_approved (hm : (m.runs j)[n]? = some (some (false, u))) {o} (e : Y.side.rules (.approved j n) x = pure (o, x'))
    (go : u.Goes Y.t) :
    Y.acts (.inr (.approved j n (∑ i ∈ u.req.S.erase j, (Y.μ.mix Y.C m.streams).mac u.g i j))) (m, x) =
      pure (.sent (message Y.A Y.t (Y.toSetup.points m x' j) (Y.μ.mix Y.C m.streams) u j), m.put j n (some (true, u)), x') := by
  have pass : Y.side.admits m j u (∑ i ∈ u.req.S.erase j, (Y.μ.mix Y.C m.streams).mac u.g i j) x = pure (True, x) :=
    congrArg (fun p => pure (p, x)) (eq_true rfl)
  simp only [acts, front, hm, pass, pure_bind, if_true, e]
  rw [speaks_eq, if_pos go]
theorem Agree.mac (a : Agree d m) : (Y.μ.mix Y.C m.streams).mac = (Y.μ.mix Y.C Y.known).mac := by
  simp only [Streams.mix, a.pads.2.2.1]
theorem base_of (h : Ready (E := Y.scene) r n st) (w : Within d st.values r) (pl g) : Base d st.values r pl g :=
  let ⟨j, hj⟩ := h.online.honest
  ⟨h.online.honest, w, w.basis ⟨h.online.card, h.sub, (h.may j hj).2.2.2.1⟩ (h.may j hj).2.2.2.2.2.1 pl g⟩
theorem moved_values {D f} (h : Moved (E := Y.scene) r st D f x) : x.values = st.values := by rw [h.1]; rfl
theorem moved_empty {f} : Moved (E := Y.scene) r st ∅ f st :=
  ⟨by rw [ExactSeeds.Proof.Runs.putAll_empty (E := Y.scene)], .of_eq rfl rfl⟩

/-- All honest online parties start the run. -/
theorem likely_starts (h : Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) :
    Y.Likely 0 (toAll Y.H Y.E Y.C r.O (.start · r pl)) ((m, st), T) fun o s => ∃ g, s.2 (.name (d.naming r pl)) = some g ∧
      Moved (E := Y.scene) r st (r.O \ Y.C) (started r) s.1.2 ∧ (Y.Γ.approval = false → ∀ a ∈ r.attempts, s.1.2.settled a ≠ none) ∧
      Agree d s.1.1 ∧ (∀ k g e, s.2 (.chain k g e) = T (.chain k g e)) ∧ ∀ j ∈ r.O \ Y.C, (s.1.1.runs j).length = n + 1 ∧
        (s.1.1.runs j)[n]? = some (some (decide (¬ Waits r), d.first r pl g)) ∧
        o j = if Waits r then .macs fun v => if j ∈ r.S ∧ v ∈ r.O.erase j then (Y.μ.mix Y.C Y.known).mac g j v else 0
          else .sent (Y.spoken Y.μ Y.model st (d.first r pl g) j) := by
  refine (likely_toAll r.O _ (fun j o T' => ∃ g, T' (.name (d.naming r pl)) = some g ∧
      o = if Waits r then .macs fun v => if j ∈ r.S ∧ v ∈ r.O.erase j then (Y.μ.mix Y.C Y.known).mac g j v else 0
        else .sent (Y.spoken Y.μ Y.model st (d.first r pl g) j))
    (fun D s => Moved (E := Y.scene) r st D (started r) s.1.2 ∧
      (D = r.O \ Y.C → Y.Γ.approval = false → ∀ a ∈ r.attempts, s.1.2.settled a ≠ none) ∧ Agree d s.1.1 ∧
      (∀ k g e, s.2 (.chain k g e) = T (.chain k g e)) ∧ (∀ j ∈ r.O \ Y.C, j ∉ D → (s.1.1.runs j).length = n) ∧
      ∃ g, (D ≠ ∅ → s.2 (.name (d.naming r pl)) = some g) ∧ ∀ j ∈ D, (s.1.1.runs j).length = n + 1 ∧
        (s.1.1.runs j)[n]? = some (some (decide (¬ Waits r), d.first r pl g)))
    (fun _ _ _ _ ⟨y, c, k⟩ l => ⟨y, l _ _ c, k⟩) ⟨moved_empty, fun e => absurd e.symm h.online.honest.ne_empty,
      agree, fun _ _ _ => rfl, fun j hj _ => len j hj, Classical.arbitrary _, fun c => absurd rfl c, by simp⟩
    fun D hD j hj nj s hs => ?_).mono fun o s hs => ?_
  · obtain ⟨⟨m, x⟩, T'⟩ := s
    obtain ⟨mv, -, A, t1, l, g₀, t2, runs⟩ := hs
    dsimp only at mv A t1 l t2 runs
    have hc := (mem_sdiff.1 hj).2
    obtain ⟨x', e, e1, e2, e3⟩ := rules_start hc
      (ExactSeeds.Proof.Runs.mayStart_congr (h.may j hj) (by rw [mv.party, putAll_out nj]) (by rw [mv.1]; rfl))
    have mv' := mv.step nj e1 e2
    obtain ⟨K, e4, e5⟩ := acts_start (pl := pl) w e (l j hj nj)
    rw [A.naming] at e4
    refine likely_call _ e4 (fun _ => False) (fun _ _ => id) (fun _ => by simp) fun g _ same => ?_
    obtain ⟨f, e6, f1, f2⟩ := e5 g
    have up : update T' (.name (d.naming r pl)) (some g) (.name (d.naming r pl)) = some g := update_self ..
    have b := base_of h w pl g
    refine ⟨_, _, e6, ⟨g, up, ?_⟩, mv', fun all ap => e3 ap fun i hi hc => ?_, A.runs _,
      fun k g e => (update_of_ne (by simp) ..).trans (t1 k g e), fun i hi ni => ?_, g, fun _ => up, fun i hi => ?_⟩
    · rw [A.mac, A.first, (bridge A w (b.grown (V := Y.truths st) .refl) .refl (moved_values mv') hc).1]
    · have hi' : i ∈ insert j D := all ▸ mem_sdiff.2 ⟨by split_ifs at hi; exacts [h.sub hi, hi], hc⟩
      refine ⟨⟨r, !Y.Γ.approval || r.again, [], true⟩, ?_, rfl⟩
      have ep : update x.party j (started (E := Y.scene) r (x.party j)) = x'.party := by rw [e1]
      dsimp only
      rw [ep, mv'.party, putAll_in hi']; simp [started]
    · exact (congrArg List.length (update_of_ne (fun k : i = j => ni (k ▸ mem_insert_self _ _)) ..)).trans
        (l i hi fun c => ni (mem_insert_of_mem c))
    · by_cases k : i = j
      · subst k; simpa [A.first] using And.intro f1 f2
      · have hi := (mem_insert.1 hi).resolve_left k
        simpa [k, same _ (t2 (ne_empty_of_mem hi))] using runs i hi
  · obtain ⟨got, mv, set, A, t1, -, g, t2, runs⟩ := hs
    have c := t2 h.online.honest.ne_empty
    refine ⟨g, c, mv, set rfl, A, t1, fun j hj => ⟨(runs j hj).1, (runs j hj).2, ?_⟩⟩
    obtain ⟨g', c', k⟩ := got j hj
    obtain rfl : g' = g := Option.some.inj (c'.symm.trans c)
    exact k

/-- All honest online parties pass the round of approval. -/
theorem likely_approved (b : Base d st.values r pl g) (sub : r.S ⊆ r.O) (agree : Agree d m)
    (runs : ∀ j ∈ r.O \ Y.C, (st.party j).runs[n]? = some ⟨r, false, [], true⟩ ∧ (m.runs j).length = n + 1 ∧
      (m.runs j)[n]? = some (some (false, d.first r pl g))) (y : Y.G.H → Y.G.Mac)
    (hy : ∀ v ∈ r.O \ Y.C, y v = ∑ i ∈ r.S.erase v, (Y.μ.mix Y.C Y.known).mac g i v) :
    Y.Likely 0 (toAll Y.H Y.E Y.C r.O fun v => .approved v n (y v)) ((m, st), T) fun o s =>
      (∀ j ∈ r.O \ Y.C, o j = .sent (Y.spoken Y.μ Y.model st (d.first r pl g) j)) ∧
      Moved (E := Y.scene) r st (r.O \ Y.C) (agreed r n) s.1.2 ∧ (∀ a ∈ r.attempts, s.1.2.settled a ≠ none) ∧ Agree d s.1.1 ∧
      s.2 = T ∧ ∀ j ∈ r.O \ Y.C, (s.1.1.runs j).length = n + 1 ∧ (s.1.1.runs j)[n]? = some (some (true, d.first r pl g)) := by
  refine (likely_toAll r.O _ (fun j o _ => o = .sent (Y.spoken Y.μ Y.model st (d.first r pl g) j))
    (fun D s => Moved (E := Y.scene) r st D (agreed r n) s.1.2 ∧ (D.Nonempty → ∀ a ∈ r.attempts, s.1.2.settled a ≠ none) ∧
      Agree d s.1.1 ∧ s.2 = T ∧ ∀ j ∈ r.O \ Y.C, (s.1.1.runs j).length = n + 1 ∧
        (s.1.1.runs j)[n]? = some (some (decide (j ∈ D), d.first r pl g)))
    (fun _ _ _ _ k _ => k) ⟨moved_empty, fun e => absurd e not_nonempty_empty, agree, rfl,
      fun j hj => by simpa using (runs j hj).2⟩ fun D hD j hj nj s hs => ?_).mono fun o s hs =>
    ⟨hs.1, hs.2.1, hs.2.2.1 b.online, hs.2.2.2.1, hs.2.2.2.2.1, fun j hj => by simpa [hj] using hs.2.2.2.2.2 j hj⟩
  obtain ⟨⟨m, x⟩, T'⟩ := s
  obtain ⟨mv, -, A, t1, l⟩ := hs
  dsimp only at mv A t1 l
  obtain ⟨x', e, e1, e2, e3⟩ := rules_approved (s := x) (j := j) (r := r) (n := n) (by rw [mv.party, putAll_out nj]; exact (runs j hj).1)
  have mv' := mv.step nj e1 e2
  have := acts_approved (m := m) (by simpa [nj] using (l j hj).2) e (first_goes d r pl g)
  rw [A.mac, (bridge A b.within (b.grown (V := Y.truths st) .refl) .refl (moved_values mv') (mem_sdiff.1 hj).2).1] at this
  rw [hy j hj]
  refine likely_ask this ⟨rfl, mv', fun _ => e3 fun i hi hc => ?_, A.runs _, t1, fun i hi => ⟨(put_length _ _).trans (l i hi).1, ?_⟩⟩
  · have hi' := (runs i (mem_sdiff.2 ⟨sub hi, hc⟩)).1
    rw [mv.party]
    by_cases c : i ∈ D
    · rw [putAll_in c]
      exact ⟨_, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 hi').1), rfl⟩
    · rw [putAll_out c]; exact ⟨_, List.mem_of_getElem? hi', rfl⟩
  · by_cases k : i = j
    · subst k; rw [put_self (by rw [(l i hi).1]; omega)]; simp
    · rw [put_other k]; simpa [k] using (l i hi).2

theorem mem_givenOf {h v y} : y ∈ Y.scene.givenOf r h v (Y.scene.stepAt r v) ↔ ∃ σ ∈ outAt Y.scene r h v, y = (r.msg, σ) := by
  unfold outAt
  cases Y.scene.stepAt r v <;> simp [Scene.givenOf]
/-- The rounds, after all honest online parties have sent Top. -/
theorem likely_begun (b : Base d st.values r pl g) (mv : Moved (E := Y.scene) r st (r.O \ Y.C) (begun r n) x)
    (set : r.again = false → ∀ a ∈ r.attempts, x.settled a ≠ none) (agree : Agree d m) (fresh : Fresh T 4)
    {o : Y.G.H → Y.G.Answer Y.ρ} (runs : ∀ j ∈ r.O \ Y.C, (x.party j).runs[n]? = some ⟨r, true, [], true⟩ ∧
      (m.runs j).length = n + 1 ∧ (m.runs j)[n]? = some (some (true, d.first r pl g)) ∧
      o j = .sent (Y.spoken Y.μ Y.model st (d.first r pl g) j)) :
    Y.Likely (Y.risk r st.values) (rounds Y.H Y.E Y.C Y.pk Y.known Y.points n
      (8 + r.attempts.length * (Y.G.levels (d.first r pl g).one + 7)) (d.first r pl g)
      (gather Y.C Y.pk Y.known Y.points (d.first r pl g) o)) ((m, x), T) fun p s =>
      Ran r n st p s.1.2 ∧ Agree d s.1.1 ∧ (∀ j ∈ r.O \ Y.C, (s.1.1.runs j).length = n + 1) ∧ (p.2.length = 3 → Fresh s.2 4) := by
  have val := moved_values mv
  rw [← val] at b
  rw [show ∀ k, 8 + k = 7 + k + 1 from fun k => by omega, ← val]
  refine (likely_rounds b (course b.basis) (u' := d.first r pl g) .refl ⟨agree, rfl, fun _ _ => rfl,
    fun j hj => ⟨.first (runs j hj).1, fun _ => (runs j hj).2.2.1⟩, fun j hj c => absurd hj c, fun j hj => (runs j hj).2.1,
    fun y => by simp [Mem.first, Scene.stepAt, step, Scene.givenOf]⟩ fresh fun _ =>
      gather_eq (b.grown (V := Y.truths st) .refl) b.basis.fit fun j hj => ?_).mono fun p s hs => ?_
  · rw [(runs j hj).2.2.2]
    simp only [spoken, Setup.points, val]
  obtain ⟨u', u, p, stop, o, f, rfl⟩ := hs
  have gr := b.grown p
  have er : u.req = r := after_req p.after
  have dead : liveOf (Y.scene.stepAt r u.view) = false := by simpa [er] using mt gr.goes.2 stop
  have last := (er ▸ exact_view b.basis p : Trail Y.scene r x.values [] u.view).last dead
  refine ⟨⟨val ▸ last.1, fun y => ?_, mv.2.trans (.of_eq (by rw [o.frame]) (by rw [o.frame])), by rw [o.frame]; exact set, ?_,
    fun j hj => ?_, val ▸ last.2, fun l j hj => ?_⟩, o.agree, o.length, fun l => ?_⟩
  · rw [o.given, mem_givenOf, and_iff_right b.online, mv.1]; rfl
  · rw [o.frame, mv.1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [o.others j hj, mv.party, putAll_out hj]
  · rw [(o.done j hj).1.closed l ((ExactSeeds.Proof.step_length_three l).resolve_right fun c => ?_), mv.party, putAll_in hj]
    rw [Scene.stepAt, c] at dead; cases dead
  · rwa [max_eq_left (gr.three_early l stop)] at f
theorem likely_run (ready : ExactSeeds.Proof.Runs.Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) (fresh : Fresh T 4) :
    Y.Likely (Y.risk r st.values) (run Y.H Y.E Y.C Y.pk Y.known Y.points d r pl n) ((m, st), T) fun p s =>
      Ran r n st p s.1.2 ∧ Agree d s.1.1 ∧ (∀ j ∈ r.O \ Y.C, (s.1.1.runs j).length = n + 1) ∧ (p.2.length = 3 → Fresh s.2 4) := by
  refine (likely_starts (pl := pl) ready w agree len).then fun o s hs => ?_
  obtain ⟨⟨m, x⟩, T'⟩ := s
  obtain ⟨g, c, mv, set, A, t, runs⟩ := hs
  dsimp only at c mv set A t runs
  have b := base_of ready w pl g
  have f : Fresh T' 4 := fun k g e l => (t k g e).trans (fresh k g e l)
  have last j (hj : j ∈ r.O \ Y.C) : (started (E := Y.scene) r (st.party j)).runs[n]? =
      some ⟨r, !Y.Γ.approval || r.again, [], true⟩ := by
    rw [← ready.length j hj]; simp [started]
  refine (likely_hashes (A := fun y' s' => y' = g ∧ s' = ((m, x), T')) c ⟨rfl, rfl⟩).then fun y' s' hs => ?_
  rw [hs.1, hs.2]
  by_cases k : Waits r
  · have k' : Y.Γ.approval = true ∧ r.again = false := by simpa [Waits] using k
    have val := moved_values mv
    refine (if_pos k : _ = _) ▸ (likely_approved (val ▸ b) ready.sub A (fun j hj => ⟨?_, (runs j hj).1, by
      simpa [k] using (runs j hj).2.1⟩) _ fun v hv => sum_congr rfl fun i hi => ?_).then fun o' s hs => ?_
    · rw [mv.party, putAll_in hj, last j hj, k'.1, k'.2]; rfl
    · by_cases c : i ∈ Y.C
      · simp [c, Streams.mix, Mem.first]
      · rw [if_neg c, (runs i (mem_sdiff.2 ⟨ready.sub (mem_erase.1 hi).2, c⟩)).2.2, if_pos k]
        exact if_pos ⟨(mem_erase.1 hi).2, mem_erase.2 ⟨(mem_erase.1 hi).1.symm, (mem_sdiff.1 hv).1⟩⟩
    obtain ⟨⟨m', x'⟩, T''⟩ := s
    obtain ⟨sent, mv', set', A', rfl, runs'⟩ := hs
    refine likely_begun b ⟨?_, mv.2.trans mv'.2⟩ (fun _ => set') A' f fun j hj => ⟨?_, (runs' j hj).1, (runs' j hj).2, ?_⟩
    · rw [mv'.1, mv.1]
      simp only [Scene.putAll, begun, if_pos k']
      congr 1
      funext j
      split_ifs <;> rfl
    · rw [mv'.party, putAll_in hj, mv.party, putAll_in hj]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (last j hj)).1
    · rw [sent j hj]; simp only [spoken, Setup.points, val]
  · have k' : ¬ (Y.Γ.approval = true ∧ r.again = false) := by simpa [Waits] using k
    refine (if_neg k : _ = _) ▸ likely_begun b ?_ (fun a => set (by simpa [a] using k')) A f fun j hj =>
      ⟨?_, (runs j hj).1, by simpa [k] using (runs j hj).2.1, by rw [(runs j hj).2.2, if_neg k]⟩
    · rw [show begun (E := Y.scene) r n = started r from funext fun p => if_neg k']; exact mv
    · rw [mv.party, putAll_in hj, last j hj]
      cases a : Y.Γ.approval <;> simp_all
end ExactSeeds.SlotRuns.Proof.Trial
