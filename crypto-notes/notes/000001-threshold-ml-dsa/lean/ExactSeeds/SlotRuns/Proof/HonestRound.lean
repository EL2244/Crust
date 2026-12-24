import ExactSeeds.SlotRuns.Proof.HonestRules
import ExactSeeds.SlotRuns.Proof.HonestSums
import ExactSeeds.SlotRuns.Proof.HonestCourse
/-! One round on true replies. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Trial
open Classical Finset Function Common Engine Relation
open ExactSeeds.Proof.Runs (Scene liveOf)
open scoped ENNReal
open Setup
variable {Y : Trial} {d m : Y.Mem} {st x : Y.St} {h : Held Y.ρ} {r : RunReq Y.Γ.N} {n a : ℕ} {j : Y.G.H} {g : Y.G.Dg}
  {u₀ u u' v : Y.G.Sight} {s : Y.Full} {e : Y.G.Msg} {pl : Y.G.Plan}

theorem Agree.runs (a : Agree d m) (f) : Agree d { m with runs := f } :=
  ⟨⟨a.reqs, a.digest, a.known, a.pads, a.named, a.later⟩, a.masks⟩
theorem Agree.first (a : Agree d m) (r pl g) : m.first r pl g = d.first r pl g := by
  simp only [Mem.first, a.reqs, show m.tag = d.tag from funext fun x => by simp only [Mem.tag, a.digest]]
theorem Agree.naming (a : Agree d m) (r pl) : m.naming r pl = d.naming r pl := by
  simp only [Mem.naming, show m.tag = d.tag from funext fun x => by simp only [Mem.tag, a.digest]]
theorem Within.seen (w : Within d h r) (l : a < r.attempts.length) : ((d.first r pl g).seen a).name = r.attempts[a] ∧
    ((d.first r pl g).seen a).tag = d.tag r.attempts[a] ∧ ((d.first r pl g).seen a).kept = (h.parts r.attempts[a]).1 ∧
    ((d.first r pl g).seen a).fresh = (h.parts r.attempts[a]).2 := by
  simp [Mem.first, l, (w.parts _ (List.getElem_mem l)).1]
theorem Within.basis (w : Within d h r) (f : Fit (X := Y.toSetup) r) (nd : r.attempts.Nodup) (pl g) : Basis h (d.first r pl g) :=
  ⟨⟨w.caps.1, nd, d, rfl⟩, f, fun a l => by
    obtain ⟨e1, -, e2, e3⟩ := w.seen (g := g) (pl := pl) l
    rw [e1, e2, e3], w.hot⟩
theorem Within.inside (w : Within d h r) {y} (hy : y ∈ r.attempts) : y.1 < d.reqs.length := Nat.lt_of_succ_le (w.newest y hy).le
/-- An honest party computes what it would compute from the points and streams that the coordinator named. -/
theorem bridge (A : Agree d m) (w : Within d st.values r) (b : Y.Grown u) (p : Y.After (d.first r pl g) u)
    (e : x.values = st.values) (hj : j ∉ Y.C) :
    message Y.A Y.t (Y.toSetup.points m x j) (Y.μ.mix Y.C m.streams) u j = Y.spoken Y.μ Y.model st u j ∧
      ∀ v, toward Y.A Y.t (Y.toSetup.points m x j) (Y.μ.mix Y.C m.streams) u v j =
        toward Y.A Y.t (Y.toSetup.points Y.model st j) (Y.μ.mix Y.C Y.model.streams) u v j := by
  have er : u.req = r := after_req p
  have tag a (l : a < u.req.attempts.length) : ∃ y : Name, y.1 + 1 = d.reqs.length ∧ (u.seen a).tag = d.tag y := by
    rw [er] at l
    exact ⟨_, w.newest _ (List.getElem_mem l), (after_names p a).2.2.2.trans (w.seen l).2.1⟩
  rw [spoken, if_neg hj]
  refine message_congr b (fun a l => ⟨fun c y _ => by simp only [vals, e], ?_⟩) (fun a l => ⟨fun c y q i => ?_, ?_⟩)
    ⟨A.pads.1, A.pads.2.1, A.pads.2.2.2⟩
  · obtain ⟨y, hy, e'⟩ := tag a l
    simp only [vals, Streams.mix, e', (A.masks y hy).1]; rfl
  · refine A.named i c y fun k hk => ?_
    obtain q | ⟨z, hz, q⟩ := q
    · simp [q] at hk
    obtain rfl : z.1 = k := Option.some.inj (q.symm.trans hk)
    rw [er] at l hz
    obtain ⟨e1, e2, e3, -⟩ := after_names p a
    obtain ⟨f1, -, f2, f3⟩ := w.seen (g := g) (pl := pl) l
    have := w.parts _ (List.getElem_mem l)
    simp only [List.mem_cons, e1, e2, e3, f1, f2, f3] at hz
    obtain rfl | rfl | rfl | hz := hz
    exacts [w.inside (List.getElem_mem l), this.2.1, this.2.2, w.gates z hz]
  · obtain ⟨y, hy, e'⟩ := tag a l
    rw [e', (A.masks y hy).2]; rfl

/-- The true replies of a round with the sums of Verdict. -/
def told (Y : Trial) (st : Y.St) (u : Y.G.Sight) : Y.G.Msg × (Y.G.H → Y.G.Ver) :=
  ((Y.truths st).reply u, (∑ j ∈ u.req.O, Y.spoken Y.μ Y.model st u j).2.1)
/-- From the messages of all online parties the coordinator gathers the true replies. -/
theorem gather_eq (gr : Y.Grown u) (f : Fit (X := Y.toSetup) u.req) {o : Y.G.H → Y.G.Answer Y.ρ}
    (sent : ∀ j ∈ u.req.O \ Y.C, o j = .sent (Y.spoken Y.μ Y.model st u j)) :
    gather Y.C Y.pk Y.known Y.points u o = Y.told st u := by
  have one j (hj : j ∈ u.req.O) : heard Y.C Y.pk Y.known Y.points u o j = Y.spoken Y.μ Y.model st u j := by
    unfold heard
    by_cases c : j ∈ Y.C
    · rw [if_pos c, spoken, if_pos c]; rfl
    · rw [if_neg c, sent j (mem_sdiff.2 ⟨hj, c⟩)]
  unfold gather told
  rw [sum_congr rfl one]
  refine Prod.ext (funext₂ fun a z => ?_) rfl
  rcases z with ⟨c, z⟩ | _ | _
  · dsimp only
    split_ifs with q
    · rw [SeedEngine.Slots.decode, sum_congr rfl fun j hj => by rw [one j hj]]
      exact packed_round gr f q
    · exact sum_round gr f a fun k => q (mem_filter.2 ⟨mem_univ _, k⟩)
  · exact sum_round gr f a fun k => k.2
  · exact sum_round gr f a fun k => k.2

theorem speaks_eq (last) : speaks Y.pk Y.side m j n v last x =
    pure (.sent (message Y.A Y.t (Y.toSetup.points m x j) (Y.μ.mix Y.C m.streams) v j),
      m.put j n (if v.Goes Y.t then some (true, v) else none), x) := rfl
theorem acts_reply (hm : (m.runs j)[n]? = some (some (true, u))) (keep : u.keep Y.t e = e) (w : Y.G.Ver)
    (ok : ∀ c, u.Tests Y.t c → w c + toward Y.A Y.t (Y.toSetup.points m x j) (Y.μ.mix Y.C m.streams) u j j c = 0) :
    ∃ K, Y.acts (.inr (.reply j n e (if u.check Y.t = none then none else some w))) (m, x) =
      call (R := Hash.Ans) (Hash.chain (u.round + 1) u.g e) >>= K ∧ ∀ y, ¬ u.Stops Y.t y.2 → ∀ o x',
        (u.replies Y.t e (Y.ch u e)).foldlM (fun s z => Y.side.rules (.reply j n z) s.2) (.done, x) = pure (o, x') →
        K y = pure (if (Y.next u e y).step Y.t = .stop then .stopped else
            .sent (message Y.A Y.t (Y.toSetup.points m x' j) (Y.μ.mix Y.C m.streams) (Y.next u e y) j),
          m.put j n (if (Y.next u e y).Goes Y.t then some (true, Y.next u e y) else none), x') := by
  have pass : Y.side.passes m j u w x = pure (True, x) := congrArg (fun p => pure (p, x)) (eq_true ok)
  refine ⟨fun y => if u.Stops Y.t y.2 then closes Y.side m j n x else
    (u.replies Y.t e (Y.ch u e)).foldlM (fun s z => Y.side.rules (.reply j n z) s.2) (.done, x) >>= fun z =>
      if (Y.next u e y).step Y.t = .stop then pure (.stopped, m.put j n none, z.2) else
        speaks Y.pk Y.side m j n (Y.next u e y) z.1 z.2, ?_, fun y c o x' f => ?_⟩
  · simp only [acts, front, hm, ExactSeeds.Proof.challenges_eq Y.Γ Y.pk (fun _ => rfl)]
    by_cases k : u.check Y.t = none
    · simp only [if_pos k, pure_bind, not_true, if_false]; rw [keep]; rfl
    · simp only [if_neg k, Option.elim, pass, pure_bind, not_true, if_false]; rw [keep]; rfl
  simp only [if_neg c, f, pure_bind]
  by_cases k : (Y.next u e y).step Y.t = .stop
  · rw [if_pos k, if_pos k, if_neg fun c : (Y.next u e y).Goes Y.t => c.1 k]
  · rw [if_neg k, if_neg k, speaks_eq]

/-! ## All honest online parties take one reply -/

/-- The parties of `D` hold the view `v`, and the other honest online parties hold `u`. The rounds began in the state `st`. -/
structure On (d : Y.Mem) (r : RunReq Y.Γ.N) (n : ℕ) (st : Y.St) (D : Finset Y.G.H) (u v : Y.G.Sight) (m : Y.Mem) (x : Y.St) : Prop where
  agree : Agree d m
  frame : x = { st with party := x.party, given := x.given }
  others : ∀ j ∉ r.O \ Y.C, x.party j = st.party j
  done : ∀ j ∈ D, Mine r n (st.party j) v.view (x.party j) ∧ (v.Goes Y.t → (m.runs j)[n]? = some (some (true, v)))
  todo : ∀ j ∈ r.O \ Y.C, j ∉ D → Mine r n (st.party j) u.view (x.party j) ∧ (m.runs j)[n]? = some (some (true, u))
  length : ∀ j ∈ r.O \ Y.C, (m.runs j).length = n + 1
  given : ∀ y, y ∈ x.given ↔ y ∈ st.given ∨
    (D.Nonempty ∧ y ∈ Y.scene.givenOf r st.values v.view (Y.scene.stepAt r v.view))
theorem On.values {D} (o : On d r n st D u v m x) : x.values = st.values := by rw [o.frame]
/-- What stays fixed along a run. -/
structure Base (d : Y.Mem) (h : Held Y.ρ) (r : RunReq Y.Γ.N) (pl : Y.G.Plan) (g : Y.G.Dg) : Prop where
  online : (r.O \ Y.C).Nonempty
  within : Within d h r
  basis : Basis h (d.first r pl g)
theorem Base.grown (b : Base d h r pl g) {V : Y.Vals} (p : V.Exact (d.first r pl g) u) : Y.Grown u := ⟨_, b.basis.first, p.after⟩
theorem put_self (l : n < (m.runs j).length) (y) : ((m.put j n y).runs j)[n]? = some y := by simp [Mem.put, l]
theorem put_other {i} (c : i ≠ j) (y) : (m.put j n y).runs i = m.runs i := by simp [Mem.put, c]
theorem put_length (i y) : ((m.put j n y).runs i).length = (m.runs i).length := by
  by_cases c : i = j
  · subst c; simp [Mem.put]
  · rw [put_other c]

theorem likely_round (b : Base d st.values r pl g) (p : (Y.truths st).Exact (d.first r pl g) u) (go : u.Goes Y.t)
    (o : On d r n st (r.O \ Y.C) u' u m x) {T : Y.Tb} (fresh : Fresh T (max 4 u.round)) (he : e = (Y.truths st).reply u) :
    Y.Likely (cost u) (toAll Y.H Y.E Y.C u.req.O fun v => .reply v n e
        (if u.check Y.t = none then none else some ((Y.told st u).2 v)))
      ((m, x), T) fun a s => ∃ y, s.2 (.chain (u.round + 1) u.g e) = some y ∧ ¬ u.Stops Y.t y.2 ∧
        On d r n st (r.O \ Y.C) u (Y.next u e y) s.1.1 s.1.2 ∧ Fresh s.2 (max 4 (u.round + 1)) ∧
        ((Y.next u e y).step Y.t ≠ .stop → ∀ j ∈ r.O \ Y.C, a j = .sent (Y.spoken Y.μ Y.model st (Y.next u e y) j)) := by
  have gr := b.grown p
  have er : u.req = r := after_req p.after
  have live : liveOf (Y.scene.stepAt r u.view) = true := er ▸ gr.goes.1 go
  have keep : u.keep Y.t e = e := by
    funext a y; simp only [he, Vals.reply, Sight.keep]; split_ifs <;> rfl
  have trail : Trail Y.scene r st.values u.view (u.replies Y.t e (Y.ch u e)) := by
    rw [he, ← er]; exact exact_replies b.basis p go
  have old y (c : T (.chain (u.round + 1) u.g e) = some y) : ¬ u.Stops Y.t y.2 := fun ⟨k, l, _⟩ => by
    have := gr.level_late l
    rw [fresh _ _ _ (by omega)] at c; cases c
  rw [show toAll (ρ := Y.ρ) Y.H Y.E Y.C u.req.O = toAll Y.H Y.E Y.C r.O by rw [er]]
  refine (likely_toAll r.O _ (fun j a T' => ∃ y, T' (.chain (u.round + 1) u.g e) = some y ∧
      ((Y.next u e y).step Y.t ≠ .stop → a = .sent (Y.spoken Y.μ Y.model st (Y.next u e y) j)))
    (fun D s => (∀ z' ≠ (.chain (u.round + 1) u.g e), s.2 z' = T z') ∧ (∀ y, s.2 (.chain (u.round + 1) u.g e) = some y → ¬ u.Stops Y.t y.2) ∧
      ∃ y, (D ≠ ∅ → s.2 (.chain (u.round + 1) u.g e) = some y) ∧ On d r n st D u (Y.next u e y) s.1.1 s.1.2)
    (fun _ _ _ _ ⟨y, c, k⟩ l => ⟨y, l _ _ c, k⟩) ⟨fun _ _ => rfl, old, Classical.arbitrary _, fun c => absurd rfl c, o.agree, o.frame,
      o.others, by simp, fun j hj _ => ⟨(o.done j hj).1, (o.done j hj).2 go⟩, o.length, fun y => ?_⟩
    fun D hD j hj nj s hs => ?_).mono fun a s hs => ?_
  · rw [o.given, ExactSeeds.Proof.Runs.givenOf_live (E := Y.scene) live]; simp
  · obtain ⟨⟨m, x⟩, T'⟩ := s
    obtain ⟨t1, t2, y₀, t3, o⟩ := hs
    dsimp only at t1 t2 t3 o
    have hc := (mem_sdiff.1 hj).2
    obtain ⟨K, e1, e2⟩ := acts_reply (x := x) (o.todo j hj nj).2 keep ((Y.told st u).2 j)
      fun c w => by
        obtain ⟨k, a, q, -⟩ := id w
        rw [(bridge o.agree b.within gr p.after o.values hc).2]
        exact sum_verdict gr (er ▸ b.basis.fit) q w (true_tested gr q (exact_true b.basis p q)) (er ▸ hj)
    refine likely_call (.chain (u.round + 1) u.g e) e1 (fun y => u.Stops Y.t y.2) t2 (fun c => ?_) fun y c same => ?_
    · rw [if_pos (by_contra fun k => absurd ((t3 k).symm.trans c) nofun)]
      exact stops_le u
    have p' : (Y.truths st).Exact (d.first r pl g) (Y.next u e y) := p.tail ⟨y, he ▸ ⟨go, keep, c⟩, he ▸ rfl⟩
    obtain ⟨o', q, gv, e3, mine, given⟩ := rules_trail trail .done x o.values (fun i hi _ => by
      by_cases k : i ∈ D
      exacts [⟨_, List.mem_of_getElem? (o.done i k).1.runs, rfl⟩, ⟨_, List.mem_of_getElem? (o.todo i hi k).1.runs, rfl⟩])
      (er ▸ exact_view b.basis p) (o.todo j hj nj).1
    rw [← next_view (y := y)] at mine given
    have hy : D ≠ ∅ → y = y₀ := fun k => same _ (t3 k)
    have up : update T' (.chain (u.round + 1) u.g e) (some y) (.chain (u.round + 1) u.g e) = some y := update_self ..
    refine ⟨_, _, e2 y c _ _ e3, ⟨y, up, fun k => ?_⟩, fun z' k => (update_of_ne k ..).trans (t1 z' k),
      fun y' k => Option.some.inj (up.symm.trans k) ▸ c, y, fun _ => up, o.agree.runs _, ?_,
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
    refine ⟨y, c, t2 y c, o, fun k g' e' l => ?_, fun k j hj => ?_⟩
    · rw [t1 _ fun c => by injection c; omega]
      exact fresh _ _ _ (by omega)
    · obtain ⟨y', c', k'⟩ := got j hj
      obtain rfl : y' = y := Option.some.inj (c'.symm.trans c)
      exact k' k

/-! ## All rounds -/

theorem On.ends (b : Base d st.values r pl g) (p : (Y.truths st).Exact (d.first r pl g) u) (stop : ¬ u.Goes Y.t) {y}
    (hy : u.step Y.t ≠ .stop → y = Y.told st u) (left : ℕ) :
    rounds (ρ := Y.ρ) Y.H Y.E Y.C Y.pk Y.known Y.points n (left + 1) u y = pure (outAt Y.scene r st.values u.view, u.view) := by
  have gr := b.grown p
  have er : u.req = r := after_req p.after
  have e := gr.stepAt
  rw [er] at e
  rw [rounds, outAt, ← e]
  split
  · rename_i k; rw [k]
  · rename_i a k
    rw [hy (by simp [k]), k, ← er]
    exact congrArg (fun σ => pure (some σ, u.view)) (exact_release b.basis p k)
  · rename_i k k'
    exact absurd ⟨k, k'⟩ stop
/-- The rounds end on a view of true replies. -/
theorem likely_rounds (b : Base d st.values r pl g) {left ε} (c : (Y.truths st).Course u left ε) :
    ∀ {u' m x T y}, (Y.truths st).Exact (d.first r pl g) u → On d r n st (r.O \ Y.C) u' u m x → Fresh T (max 4 u.round) →
    (u.step Y.t ≠ .stop → y = Y.told st u) →
    Y.Likely ε (rounds Y.H Y.E Y.C Y.pk Y.known Y.points n (left + 1) u y) ((m, x), T) fun a s =>
      ∃ u' u, (Y.truths st).Exact (d.first r pl g) u ∧ ¬ u.Goes Y.t ∧ On d r n st (r.O \ Y.C) u' u s.1.1 s.1.2 ∧
        Fresh s.2 (max 4 u.round) ∧ a = (outAt Y.scene r st.values u.view, u.view) := by
  induction c with
  | done stop => exact fun p o f hy => by rw [On.ends b p stop hy]; exact .pure ⟨_, _, p, stop, o, f, rfl⟩
  | @more u left ε ε' go _ le ih =>
    intro u' m x T y p o f hy
    have gr := b.grown p
    have er : u.req = r := after_req p.after
    obtain rfl := hy go.1
    have he : (Y.told st u).1 = (Y.truths st).reply u := rfl
    rw [rounds]
    split
    · rename_i k; exact absurd k go.1
    · rename_i a k; exact absurd k (go.2 a)
    refine (Likely.bind (likely_round b p go o f he) fun a s hs => ?_).mono (fun _ _ => id) le
    obtain ⟨⟨m, x⟩, T⟩ := s
    obtain ⟨y, c, k, o, f, sent⟩ := hs
    rw [ExactSeeds.Proof.challenges_eq Y.Γ Y.pk (fun _ => rfl), pure_bind]
    refine (likely_hashes (A := fun y' s' => y' = y ∧ s' = ((m, x), T)) c ⟨rfl, rfl⟩).then fun y' s' hs => ?_
    rw [hs.1, hs.2, he]
    rw [he] at o sent
    have p' : (Y.truths st).Exact (d.first r pl g) (Y.next u ((Y.truths st).reply u) y) :=
      p.tail ⟨y, ⟨go, by funext a y; simp only [Vals.reply, Sight.keep]; split_ifs <;> rfl, k⟩, rfl⟩
    exact ih y k p' o f fun k => gather_eq (b.grown p') (er ▸ b.basis.fit : Fit u.req) fun j hj => sent k j (er ▸ hj)
end ExactSeeds.SlotRuns.Proof.Trial
