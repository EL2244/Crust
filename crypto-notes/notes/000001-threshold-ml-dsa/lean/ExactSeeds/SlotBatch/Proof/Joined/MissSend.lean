import ExactSeeds.SlotBatch.Proof.Joined.MissActs
/-! # A party sends -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (put Adv Hash sendsRound sends Others)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

/-- The message of `j` on the view `v` completes the place of the first coin. -/
def Completes (s : J.E.Sim) (P : J.E.Program) (v : J.E.View) (j : J.E.H) : Prop :=
  P.when (.coin false) = v.len + 1 ∧ j ∈ P.narrow ∧ Others P.narrow j (s.sent (v.len + 1) v.now)
/-- What a message of `j` in its run `n` does to the state of the simulator. -/
structure Sends (s s' : J.E.Sim) (l' : Low J h) (j : J.E.H) (n : ℕ) (L : J.E.Copy) (T T' : J.E.Track) : Prop where
  own : ∃ L', s'.runs j n = .live L' ∧ L'.req = L.req ∧ L'.view = L.view
  runs : ∀ i m, (i, m) ≠ (j, n) → s'.runs i m = s.runs i m
  track : s'.tracks L.view.rid = some T'
  tracks : ∀ rid ≠ L.view.rid, s'.tracks rid = s.tracks rid
  alike : Alike T T'
  page : L.view.len < L.req.prog.last → l'.pages L.view.rid ≠ none
  sent : ∀ r d i, (s'.sent r d i).isSome ↔ (s.sent r d i).isSome ∨
    (L.view.len < L.req.prog.last ∧ r = L.view.len + 1 ∧ d = L.view.now ∧ i = j)
  told : ∀ d i, (s'.told d i).isSome → (s.told d i).isSome ∨ (L.req.prog.last ≤ L.view.len ∧ d = L.view.now ∧ i = j)
  coin : if L.view.len < L.req.prog.last ∧ Completes s L.req.prog L.view j then T'.record (.coin false) ≠ none
    else T'.record (.coin false) = T.record (.coin false)

theorem coin_record (s : J.E.Sim) (P : J.E.Program) (v : J.E.View) (j : J.E.H) (a b : J.E.K.Λ) (old : Option J.E.K.Λ) :
    let new := if P.Recorded (.coin false) ∧ P.when (.coin false) = v.len + 1 ∧ P.Ends (.coin false) j (s.sent (v.len + 1) v.now)
      then some a else if P.Recorded (.coin false) ∧ P.when (.coin false) = v.len + 1 ∧ P.owner (.coin false) = some j then some b
      else old
    if Completes s P v j then new ≠ none else new = old := by
  intro new
  have no : ¬ P.Bundled (.coin false) := fun ⟨_, e, _⟩ => by cases e
  by_cases c : Completes s P v j
  · have rec' : P.Recorded (.coin false) :=
      ⟨by rw [c.1]; omega, fun ⟨_, _, _, _, _, _, e, _⟩ => (by cases e), fun ⟨_, e, _⟩ => (by cases e),
        fun _ e => (by cases e), fun ⟨_, e⟩ => (by cases e)⟩
    rw [if_pos c]
    have e : new = some a := if_pos ⟨rec', c.1, .inl c.2⟩
    rw [e]; simp
  · rw [if_neg c]
    exact (if_neg fun x => c ⟨x.2.1, x.2.2.resolve_right fun y => no y.1⟩).trans (if_neg fun x => by cases x.2.2)
theorem track_same (s : J.E.Sim) (rid T) : (s.note rid T).tracks rid = some T := by
  simp [SeedEngine.Setting.Sim.note]
theorem track_ne (s : J.E.Sim) {rid rid'} (T) (e : rid' ≠ rid) : (s.note rid T).tracks rid' = s.tracks rid' := by
  simp [SeedEngine.Setting.Sim.note, update_of_ne e]

variable (B : Below J h) {l₀ l : Low J h} {want : Option J.E.Dg}
include B
theorem Below.round {R : J.E.Record} (s j n L T) (f : Fine l₀ l) (hR : l.s.records L.view.rid = some R) (hJ : R.Joined) :
    Tri (adv l₀ want) l₀ (sendsRound s j n L T) l fun o l' => Soft l₀ l l' ∧ l'.pages L.view.rid ≠ none ∧ Alike T o.2 ∧
      if Completes s L.req.prog L.view j then o.2.record (.coin false) ≠ none
      else o.2.record (.coin false) = T.record (.coin false) := by
  unfold sendsRound
  refine B.then (B.calls .points trivial (by simp) f) fun las l₁ f₁ s₁ => ?_
  obtain ⟨R', r1, r2, r3⟩ := s₁.records _ R hR
  have hJ' : R'.Joined := fun j hj hc => r3 j (hJ j (r2 ▸ hj) hc)
  refine Tri.bind B.keeps (Tri.call (post := fun _ l₂ => Soft l₀ l₁ l₂ ∧ l₂.pages L.view.rid ≠ none) fun r hr =>
    (B.light l₀ want _ l₁ (by trivial) (by simp) f₁ r hr).imp_right fun x => ⟨x.1, x.2.1, x.2.2 _ _ _ rfl r1 hJ'⟩)
    fun a l₂ f₂ ⟨s₂, p₂⟩ => B.draws f₂ fun u => B.draws f₂ fun u' => ?_
  refine B.then (B.calls (.enter ..) trivial (by simp) f₂) fun b l₃ f₃ s₃ => ?_
  refine B.then (B.grows _ _ _ (fun i z l f => ?_) f₃ _) fun g l₄ f₄ s₄ => ?_
  · split_ifs
    · exact .pure f (.refl ..)
    · exact (Tri.sample f).mono fun _ _ _ e => e ▸ .refl ..
  exact .pure f₄ ⟨s₁.trans (s₂.trans (s₃.trans s₄)), page_some (s₃.trans s₄).toGrows p₂, ⟨rfl, rfl, rfl, rfl⟩, coin_record ..⟩

theorem Below.send {R : J.E.Record} (M s j n L T) (f : Fine l₀ l) (hR : l.s.records L.view.rid = some R) (hJ : R.Joined)
    (hj : j ∈ L.req.prog.preparers) : Tri (adv l₀ want) l₀ (sends J.X M s j n L T) l fun o l' =>
      Soft l₀ l l' ∧ ∃ T', Sends s o.2 l' j n L T T' := by
  unfold sends
  dsimp only
  split_ifs with a
  · refine (B.round s j n L T f hR hJ).bind B.keeps fun o l₁ f₁ ⟨s₁, p, al, c⟩ => .pure f₁ ⟨s₁, o.2, ⟨_, put_same .., rfl, rfl⟩,
      fun i m e => put_ne _ _ e, track_same .., fun rid e => track_ne _ _ e, al, fun _ => p, fun r d i => ?_,
      fun _ _ => .inl, by simpa only [a, true_and] using c⟩
    dsimp only
    by_cases e : r = L.view.len + 1 ∧ d = L.view.now ∧ i = j
    · obtain ⟨rfl, rfl, rfl⟩ := e; simp [a]
    · have : update s.sent (L.view.len + 1) (update (s.sent (L.view.len + 1)) L.view.now
          (update (s.sent (L.view.len + 1) L.view.now) j (some o.1))) r d i = s.sent r d i := by
        by_cases e1 : r = L.view.len + 1
        · subst e1; rw [update_self]
          by_cases e2 : d = L.view.now
          · subst e2; rw [update_self, update_of_ne fun e3 => e ⟨rfl, rfl, e3⟩]
          · rw [update_of_ne e2]
        · rw [update_of_ne e1]
      rw [this]; exact ⟨.inl, fun x => x.elim id fun y => (e y.2).elim⟩
  · refine B.then (B.calls (.enter ..) trivial (by simp) f) fun _ l₁ f₁ s₁ =>
      B.then (B.calls .points trivial (by simp) f₁) fun _ l₂ f₂ s₂ => B.draws f₂ fun m => .pure f₂ ⟨s₁.trans s₂, T,
        ⟨_, put_same .., rfl, rfl⟩, fun i m e => put_ne _ _ e, track_same .., fun rid e => track_ne _ _ e,
        ⟨rfl, rfl, rfl, rfl⟩, fun x => (a x).elim, fun r d i => by simp [a, SeedEngine.Setting.Sim.note], fun d i x => ?_,
        by rw [if_neg fun x => a x.1]⟩
    by_cases e : d = L.view.now ∧ i = j
    · exact .inr ⟨not_lt.1 a, e⟩
    · refine .inl ?_
      dsimp only at x
      by_cases e2 : d = L.view.now
      · subst e2; rwa [update_self, update_of_ne fun e3 => e ⟨rfl, e3⟩] at x
      · rwa [update_of_ne e2] at x
omit B

/-- Party `j` is about to send on the view of `L`, and its run `n` stands as ended in `s`. -/
structure Pending (s : J.E.Sim) (l : Low J h) (j : J.E.H) (n : ℕ) (L : J.E.Copy) (T : J.E.Track) : Prop where
  honest : j ∉ J.E.corrupt
  record : ∃ B, l.s.records L.view.rid = some B ∧ B.req = L.req ∧ (B.priv j).isSome ∧ B.Joined
  target : j ∈ L.req.prog.targets
  stands : Stands l j n L.view.rid
  alone : ∀ m L', Holds s j m L' → L'.view.rid ≠ L.view.rid
  track : s.tracks L.view.rid = some T
  path : Path l.T L.req.prog L.view
  main : ¬ T.doomed → L.view = T.main.upto L.view.len ∧
    (L.req.prog.tied < L.view.len → (s.sent (L.req.prog.tied + 1) (key L.req.prog T) j).isSome)
  fresh : ∀ r d ms, (s.sent r d j).isSome → J.Leads l.T L.req.prog L.view.rid ms d → ms.length < L.view.len
  page : L.view.len < L.req.prog.last ∨ l.pages L.view.rid ≠ none

theorem Pending.soft {l₀ l l' : Low J h} {s j n L T} (p : Pending s l j n L T) (ok : ∀ r d, (s.sent r d j).isSome →
    ∃ rid B ms, l.s.records rid = some B ∧ J.Leads l.T B.req.prog rid ms d) (lo' : LowOk l') (mv : Moves l₀ l l') : Pending s l' j n L T := by
  obtain ⟨B, b1, b2, b3, b4⟩ := p.record
  obtain ⟨B', r1, r2, r3⟩ := mv.records _ B b1
  refine ⟨p.honest, ⟨B', r1, r2.trans b2, r3 _ b3, fun j hj hc => r3 j (b4 j (r2 ▸ hj) hc)⟩, p.target, p.stands.move mv, p.alone,
    p.track, p.path.mono mv.table, p.main, fun r d ms a w => ?_, p.page.imp_right (page_some mv.toGrows)⟩
  obtain ⟨rid, B₁, ms₁, k1, k2⟩ := ok r d a
  obtain ⟨B₁', m1, m2, -⟩ := mv.records _ B₁ k1
  obtain ⟨rfl, rfl⟩ := oneWalk l' lo' _ _ _ _ _ _ d m1 r1 (m2 ▸ leads_mono mv.table k2) (by rw [r2, b2]; exact w)
  obtain rfl : B₁ = B := Option.some.inj (k1.symm.trans b1)
  exact p.fresh r d _ a (b2 ▸ k2)
theorem TopOk.walk {s : J.E.Sim} {l : Low J h} (ok : TopOk s l) (j r d) (a : (s.sent r d j).isSome) :
    ∃ rid B ms, l.s.records rid = some B ∧ J.Leads l.T B.req.prog rid ms d :=
  let ⟨rid, B, ms, k1, k2, _⟩ := ok.sent r d j a; ⟨rid, B, ms, k1, k2⟩
end ExactSeeds.SlotBatch.Joined.Proof.Miss
