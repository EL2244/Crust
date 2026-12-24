import ExactSeeds.Shares.Proof.HonestRun
/-! A run on shares after earlier runs. Each round pays for a coin that meets a node, so that no answer in the table has such a coin. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf Ready Moved started agreed begun putAll_in putAll_out)
open SeedEngine (Meets)
open scoped ENNReal
open Setup
variable {Y : Trial} {d m : Y.Mem} {st x : Y.St} {T : Y.Tb} {r : RunReq Y.Γ.N} {n : ℕ} {g : Y.G.Dg} {u u' : Y.G.Sight} {e : Y.G.Msg}

/-- A coin of a ring with levels meets a node. -/
def Hits (y : Y.G.Dg × Y.G.Coins) : Prop := ∃ c ∈ ({.two, .short} : Finset Rg), Meets (Y.G.node c) (y.2 c).2
/-- No answer of the chain in the table has such a coin. -/
def Calm (T : Y.Tb) : Prop := ∀ r g e y, T (.chain r g e) = some y → ¬ Hits y
variable (Y) in
/-- The price of a round, and of a run. -/
def price : ℝ≥0∞ := 15 / (Fintype.card (Y.G.K .two) : ℝ≥0∞) + 15 / (Fintype.card (Y.G.K .short) : ℝ≥0∞)
variable (Y) in
def toll (r : RunReq Y.Γ.N) : ℝ≥0∞ := (7 + r.attempts.length * (Y.G.levels (r.attempts.length == 1) + 7) : ℕ) * Y.price
theorem hits_of {y : Y.G.Dg × Y.G.Coins} (h : u.Stops Y.t y.2) : Hits y := by
  obtain ⟨c, l, k⟩ := h
  obtain ⟨_, q⟩ := Option.ne_none_iff_exists'.1 l
  have := (Sched.level_iff.1 q).1
  exact ⟨c, by cases c <;> simp_all, k⟩
theorem hits_le : mean (unif (Y.G.Dg × Y.G.Coins)) (fun y => ind (Hits y)) ≤ Y.price := by
  rw [mean_unif_prod]
  simp only [Hits, mean_const]
  refine (mean_ind_exists_le ..).trans ?_
  rw [sum_pair (by decide)]
  exact add_le_add ((Checks.mean_z fun z => ind (Meets (Y.G.node .two) z)).trans_le (meets_le _))
    ((Checks.mean_z fun z => ind (Meets (Y.G.node .short) z)).trans_le (meets_le _))
variable (d r n st) in
/-- What a whole run leaves. It is closed at all honest online parties. -/
def Over (p : Option Sig × List Reply) (s : Y.Full) : Prop :=
  Ran r n st p s.1.2 ∧ Agree d s.1.1 ∧ (∀ j ∈ r.O \ Y.C, (s.1.1.runs j).length = n + 1) ∧ Calm s.2 ∧
    ∀ j ∈ r.O \ Y.C, (s.1.2.party j).runs[n]? = some ⟨r, true, p.2, false⟩

theorem calm_round (b : Base d st.values r g) (p : (Y.truths st).Exact (d.first r g) u) (go : u.Goes Y.t)
    (o : On d r n st (r.O \ Y.C) u' u m x) {T : Y.Tb} (calm : Calm T) (he : e = (Y.truths st).reply u) :
    Y.Likely Y.price (toAll Y.H Y.E Y.C u.req.O fun v => .reply v n e
        (if u.check Y.t = none then none else some ((∑ j ∈ u.req.O, Y.spoken Y.μ Y.model st u j).2 v)))
      ((m, x), T) fun a s => ∃ y, s.2 (.chain (u.round + 1) u.g e) = some y ∧ ¬ u.Stops Y.t y.2 ∧
        On d r n st (r.O \ Y.C) u (Y.next u e y) s.1.1 s.1.2 ∧ Calm s.2 ∧
        ((Y.next u e y).step Y.t ≠ .stop → ∀ j ∈ r.O \ Y.C, a j = .sent (Y.spoken Y.μ Y.model st (Y.next u e y) j)) := by
  have gr := b.grown p
  have er : u.req = r := after_req p.after
  have live : liveOf (Y.scene.stepAt r u.view) = true := er ▸ gr.goes.1 go
  have keep : u.keep Y.t e = e := by
    funext a y; simp only [he, Vals.reply, Sight.keep]; split_ifs <;> rfl
  have trail : Trail Y.scene r st.values u.view (u.replies Y.t e (Y.ch u e)) := by
    rw [he, ← er]; exact exact_replies b.basis p go
  rw [show toAll (ρ := Y.ρ) Y.H Y.E Y.C u.req.O = toAll Y.H Y.E Y.C r.O by rw [er]]
  refine (likely_toAll r.O _ (fun j a T' => ∃ y, T' (.chain (u.round + 1) u.g e) = some y ∧
      ((Y.next u e y).step Y.t ≠ .stop → a = .sent (Y.spoken Y.μ Y.model st (Y.next u e y) j)))
    (fun D s => (∀ z' ≠ (.chain (u.round + 1) u.g e), s.2 z' = T z') ∧ (∀ y, s.2 (.chain (u.round + 1) u.g e) = some y → ¬ Hits y) ∧
      ∃ y, (D ≠ ∅ → s.2 (.chain (u.round + 1) u.g e) = some y) ∧ On d r n st D u (Y.next u e y) s.1.1 s.1.2)
    (fun _ _ _ _ ⟨y, c, k⟩ l => ⟨y, l _ _ c, k⟩) ⟨fun _ _ => rfl, calm _ _ _, Classical.arbitrary _, fun c => absurd rfl c, o.agree,
      o.frame, o.others, by simp, fun j hj _ => ⟨(o.done j hj).1, (o.done j hj).2 go⟩, o.length, fun y => ?_⟩
    fun D hD j hj nj s hs => ?_).mono fun a s hs => ?_
  · rw [o.given, ExactSeeds.Proof.Runs.givenOf_live (E := Y.scene) live]; simp
  · obtain ⟨⟨m, x⟩, T'⟩ := s
    obtain ⟨t1, t2, y₀, t3, o⟩ := hs
    dsimp only at t1 t2 t3 o
    have hc := (mem_sdiff.1 hj).2
    obtain ⟨K, e1, e2⟩ := acts_reply (x := x) (o.todo j hj nj).2 keep ((∑ j ∈ u.req.O, Y.spoken Y.μ Y.model st u j).2 j)
      fun c w => by
        obtain ⟨k, a, q, -⟩ := id w
        rw [(bridge o.agree b.within gr p.after o.values hc).2]
        exact sum_verdict gr (er ▸ b.basis.fit) q w (true_tested gr q (exact_true b.basis p q)) (er ▸ hj)
    refine likely_call (.chain (u.round + 1) u.g e) e1 Hits t2 (fun c => ?_) fun y miss same => ?_
    · rw [if_pos (by_contra fun k => absurd ((t3 k).symm.trans c) nofun)]
      exact hits_le
    have c : ¬ u.Stops Y.t y.2 := mt hits_of miss
    have p' : (Y.truths st).Exact (d.first r g) (Y.next u e y) := p.tail ⟨y, he ▸ ⟨go, keep, c⟩, he ▸ rfl⟩
    obtain ⟨o', q, gv, e3, mine, given⟩ := rules_trail trail .done x o.values (fun i hi _ => by
      by_cases k : i ∈ D
      exacts [⟨_, List.mem_of_getElem? (o.done i k).1.runs, rfl⟩, ⟨_, List.mem_of_getElem? (o.todo i hi k).1.runs, rfl⟩])
      (er ▸ exact_view b.basis p) (o.todo j hj nj).1
    rw [← next_view (y := y)] at mine given
    have hy : D ≠ ∅ → y = y₀ := fun k => same _ (t3 k)
    have up : update T' (.chain (u.round + 1) u.g e) (some y) (.chain (u.round + 1) u.g e) = some y := update_self ..
    refine ⟨_, _, e2 y c _ _ e3, ⟨y, up, fun k => ?_⟩, fun z' k => (update_of_ne k ..).trans (t1 z' k),
      fun y' k => Option.some.inj (up.symm.trans k) ▸ miss, y, fun _ => up, o.agree.runs _, ?_,
      fun i hi => ?_, fun i hi => ?_, fun i hi ni => ?_, fun i hi => (put_length _ _).trans (o.length i hi), fun w => ?_⟩
    · rw [if_neg k]
      exact congrArg _ (bridge o.agree b.within (b.grown p') p'.after o.values hc).1
    · dsimp only; rw [o.frame]
    · exact (update_of_ne (fun k : i = j => hi (k ▸ hj)) ..).trans (o.others i hi)
    · by_cases k : i = j
      · subst k
        exact ⟨by simpa using mine, fun k => by rw [put_self (by rw [o.length i hj]; omega), if_pos k]⟩
      · have hi := (mem_insert.1 hi).resolve_left k
        rw [put_other k, hy (ne_empty_of_mem hi)]
        simpa [k] using o.done i hi
    · have k : i ≠ j := fun k => ni (k ▸ mem_insert_self _ _)
      rw [put_other k]
      simpa [k] using o.todo i hi fun c => ni (mem_insert_of_mem c)
    · rw [given, o.given]
      simp only [insert_nonempty, true_and]
      refine ⟨fun k => k.elim (Or.imp_right fun k => hy k.1.ne_empty ▸ k.2) fun k => .inr k.2,
        fun k => k.elim (.inl ∘ .inl) fun k => .inr ⟨fun c => ?_, k⟩⟩
      rw [next_view, c, List.append_nil, ExactSeeds.Proof.Runs.givenOf_live (E := Y.scene) live] at k
      cases k
  · obtain ⟨got, t1, t2, y, t3, o⟩ := hs
    have c := t3 b.online.ne_empty
    refine ⟨y, c, mt hits_of (t2 y c), o, fun k g' e' y' l => ?_, fun k j hj => ?_⟩
    · by_cases q : Hash.chain k g' e' = .chain (u.round + 1) u.g e
      · cases q; exact t2 _ l
      · exact calm _ _ _ _ ((t1 _ q).symm.trans l)
    · obtain ⟨y', c', k'⟩ := got j hj
      obtain rfl : y' = y := Option.some.inj (c'.symm.trans c)
      exact k' k

/-- The rounds end on a view of true replies. -/
theorem calm_rounds (b : Base d st.values r g) {left ε} (c : (Y.truths st).Course u left ε) :
    ∀ {u' m x T y}, (Y.truths st).Exact (d.first r g) u → On d r n st (r.O \ Y.C) u' u m x → Calm T →
    (u.step Y.t ≠ .stop → y = ∑ j ∈ u.req.O, Y.spoken Y.μ Y.model st u j) →
    Y.Likely (left * Y.price) (rounds Y.H Y.E Y.C Y.pk Y.known Y.points n (left + 1) u y) ((m, x), T) fun a s =>
      ∃ u' u, (Y.truths st).Exact (d.first r g) u ∧ ¬ u.Goes Y.t ∧ On d r n st (r.O \ Y.C) u' u s.1.1 s.1.2 ∧
        Calm s.2 ∧ a = (outAt Y.scene r st.values u.view, u.view) := by
  induction c with
  | done stop => exact fun p o f hy => by rw [On.ends b p stop hy]; exact .pure ⟨_, _, p, stop, o, f, rfl⟩
  | @more u left ε ε' go _ le ih =>
    intro u' m x T y p o f hy
    have gr := b.grown p
    have er : u.req = r := after_req p.after
    obtain rfl := hy go.1
    have he := sum_round (μ := Y.μ) (m := Y.model) (st := st) gr (er ▸ b.basis.fit)
    rw [rounds]
    split
    · rename_i k; exact absurd k go.1
    · rename_i a k; exact absurd k (go.2 a)
    refine (Likely.bind (calm_round b p go o f he) (ε' := left * Y.price) fun a s hs => ?_).mono (fun _ _ => id)
      (by rw [Nat.cast_succ, add_one_mul, add_comm])
    obtain ⟨⟨m, x⟩, T⟩ := s
    obtain ⟨y, c, k, o, f, sent⟩ := hs
    rw [ExactSeeds.Proof.challenges_eq Y.Γ Y.pk (fun _ => rfl), pure_bind]
    refine (likely_hashes (A := fun y' s' => y' = y ∧ s' = ((m, x), T)) c ⟨rfl, rfl⟩).then fun y' s' hs => ?_
    rw [hs.1, hs.2, he]
    rw [he] at o sent
    refine ih y k (p.tail ⟨y, ⟨go, ?_, k⟩, rfl⟩) o f fun k => sum_congr rfl fun j hj => ?_
    · funext a y; simp only [Vals.reply, Sight.keep]; split_ifs <;> rfl
    · by_cases c : j ∈ Y.C
      · rw [if_pos c, spoken, if_pos c]; rfl
      · rw [if_neg c, sent k j (mem_sdiff.2 ⟨er ▸ hj, c⟩)]; rfl
/-- The rounds, after all honest online parties have sent Top. -/
theorem calm_begun (b : Base d st.values r g) (mv : Moved (E := Y.scene) r st (r.O \ Y.C) (begun r n) x)
    (set : r.again = false → ∀ a ∈ r.attempts, x.settled a ≠ none) (agree : Agree d m) (calm : Calm T)
    {o : Y.G.H → Y.G.Answer Y.ρ} (runs : ∀ j ∈ r.O \ Y.C, (x.party j).runs[n]? = some ⟨r, true, [], true⟩ ∧
      (m.runs j).length = n + 1 ∧ (m.runs j)[n]? = some (some (true, d.first r g)) ∧
      o j = .sent (Y.spoken Y.μ Y.model st (d.first r g) j)) :
    Y.Likely (Y.toll r) (rounds Y.H Y.E Y.C Y.pk Y.known Y.points n
      (8 + r.attempts.length * (Y.G.levels (d.first r g).one + 7)) (d.first r g)
      (gather Y.C Y.pk Y.known Y.points (d.first r g) o)) ((m, x), T) (Over d st r n) := by
  have val := moved_values mv
  rw [← val] at b
  rw [show ∀ k, 8 + k = 7 + k + 1 from fun k => by omega]
  refine (calm_rounds b (course b.basis) (u' := d.first r g) .refl ⟨agree, rfl, fun _ _ => rfl,
    fun j hj => ⟨.first (runs j hj).1, fun _ => (runs j hj).2.2.1⟩, fun j hj c => absurd hj c, fun j hj => (runs j hj).2.1,
    fun y => by simp [Mem.first, Scene.stepAt, step, Scene.givenOf]⟩ calm fun _ => sum_congr rfl fun j hj => ?_).mono fun p s hs => ?_
  · by_cases c : j ∈ Y.C
    · rw [if_pos c, spoken, if_pos c]; rfl
    · rw [if_neg c, (runs j (mem_sdiff.2 ⟨hj, c⟩)).2.2.2]
      simp only [spoken, Setup.points, val]
  obtain ⟨u', u, p, stop, o, f, rfl⟩ := hs
  have gr := b.grown p
  have er : u.req = r := after_req p.after
  have dead : liveOf (Y.scene.stepAt r u.view) = false := by simpa [er] using mt gr.goes.2 stop
  have last := (er ▸ exact_view b.basis p : Trail Y.scene r x.values [] u.view).last dead
  refine ⟨⟨val ▸ last.1, fun y => ?_, mv.2.trans (.of_eq (by rw [o.frame]) (by rw [o.frame])), by rw [o.frame]; exact set, ?_,
    fun j hj => ?_, val ▸ last.2, fun l j hj => ?_⟩, o.agree, o.length, f, fun j hj => dead ▸ (o.done j hj).1.runs⟩
  · rw [o.given, mem_givenOf, and_iff_right b.online, mv.1]; rfl
  · rw [o.frame, mv.1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [o.others j hj, mv.party, putAll_out hj]
  · rw [(o.done j hj).1.closed l ((ExactSeeds.Proof.step_length_three l).resolve_right fun c => ?_), mv.party, putAll_in hj]
    rw [Scene.stepAt, c] at dead; cases dead
/-- A whole run, from a table with no coin on a node. -/
theorem calm_run (ready : ExactSeeds.Proof.Runs.Ready (E := Y.scene) r n st) (w : Within d st.values r) (agree : Agree d m)
    (len : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n) (calm : Calm T) :
    Y.Likely (Y.toll r) (run Y.H Y.E Y.C Y.pk Y.known Y.points d r n) ((m, st), T) (Over d st r n) := by
  refine (likely_starts ready w agree len).then fun o s hs => ?_
  obtain ⟨⟨m, x⟩, T'⟩ := s
  obtain ⟨g, c, mv, set, A, t, runs⟩ := hs
  dsimp only at c mv set A t runs
  have b := base_of ready w g
  have f : Calm T' := fun k g e y l => calm k g e y ((t k g e).symm.trans l)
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
    refine calm_begun b ⟨?_, mv.2.trans mv'.2⟩ (fun _ => set') A' f fun j hj => ⟨?_, (runs' j hj).1, (runs' j hj).2, ?_⟩
    · rw [mv'.1, mv.1]
      simp only [Scene.putAll, begun, if_pos k']
      congr 1
      funext j
      split_ifs <;> rfl
    · rw [mv'.party, putAll_in hj, mv.party, putAll_in hj]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 (last j hj)).1
    · rw [sent j hj]; simp only [spoken, Setup.points, val]
  · have k' : ¬ (Y.Γ.approval = true ∧ r.again = false) := by simpa [Waits] using k
    refine (if_neg k : _ = _) ▸ calm_begun b ?_ (fun a => set (by simpa [a] using k')) A f fun j hj =>
      ⟨?_, (runs j hj).1, by simpa [k] using (runs j hj).2.1, by rw [(runs j hj).2.2, if_neg k]⟩
    · rw [show begun (E := Y.scene) r n = started r from funext fun p => if_neg k']; exact mv
    · rw [mv.party, putAll_in hj, last j hj]
      cases a : Y.Γ.approval <;> simp_all
end ExactSeeds.Shares.Proof.Trial
