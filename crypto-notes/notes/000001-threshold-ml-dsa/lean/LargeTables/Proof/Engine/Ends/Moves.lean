import LargeTables.Proof.Engine.Ends.Twin

/-! The twin state at a start and at a pass. -/
noncomputable section
namespace LargeTables.Engine.Ends
open Finset Function Classical Common Setting
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {ω : Omega G} {z : Pub G} {s : G.Sim} {F : G.Func} {τ : Log G}

theorem Twin.start (h : Twin C C' X ω z s F) (f : Facts C X z τ) {i x y T b m} {p : Past G} {B : G.Record} (blank : z.runs i (z.salts.count i) = none)
    (hx : X x = some y) (tab : ∀ y v, z.tab y = some v → T y = some v) (new : T (.name x) = some p.L.rid)
    (hB : B = (F.records p.L.rid).getD { x, prog := y.prog }) (e : B.x = x) :
    Twin C C' X ω ((Pub.begun { z with tab := T, clash := b } i p).say i (z.salts.count i) m)
      { s with
        parties := { s.parties with runs := put s.parties.runs i (z.salts.count i) (.live (p.as C' true i)) }
        run := update s.run p.L.rid (update (s.run p.L.rid) i (z.salts.count i)) }
      { F with
        salts := F.salts.spend i, joined := put F.joined i (z.salts.count i) (some p.L.rid)
        records := update F.records p.L.rid (some { B with priv := update B.priv i (some p.L.priv) }) } := by
  have old (rid j) (q : ¬ (rid = p.L.rid ∧ j = i)) : ((Pub.begun { z with tab := T, clash := b } i p).say i (z.salts.count i) m).past rid j = z.past rid j := by
    have : update z.run p.L.rid (update (z.run p.L.rid) i (some (z.salts.count i))) rid j = z.run rid j := by
      by_cases a : rid = p.L.rid
      · subst a; rw [update_self, update_of_ne fun c => q ⟨rfl, c⟩]
      · rw [update_of_ne a]
    simp only [Pub.past, Pub.say, Pub.begun, Pub.set, this]
    cases o : z.run rid j with
    | none => rfl
    | some n =>
      obtain ⟨q, a, hq, -⟩ := f.run rid j n o
      rw [Option.bind_some, Option.bind_some, put_ne _ _ fun c => by rw [c.1, c.2, blank] at hq; cases hq]
  refine ⟨?_, fun rid j => ?_, h.ready, h.store, congrArg (·.spend i) h.salts, fun j n => ?_, fun j n g => ?_, h.results, h.made, h.madeOf, h.memory,
    fun rid o => ?_, fun rid B' o => ?_, h.unnamed, h.named⟩
  · rw [parties_put (z := z) (p := p) (a := .live) (by rfl) (by rfl), h.parties]; rfl
  · simp only [Pub.say, Pub.begun]
    by_cases a : rid = p.L.rid
    · subst a; rw [update_self, update_self]
      by_cases c : j = i
      · subst c; simp
      · rw [update_of_ne c, update_of_ne c, h.run]
    · rw [update_of_ne a, update_of_ne a, h.run]
  · show put F.joined i _ _ j n = (put z.runs i _ _ j n).map _
    by_cases q : j = i ∧ n = z.salts.count i
    · rw [q.1, q.2, put_self, put_self]; rfl
    · rw [put_ne _ _ q, put_ne _ _ q, h.joined]
  · refine (h.passed j n g).trans ?_
    show _ ↔ ∃ q, put z.runs i _ _ j n = _ ∧ _
    by_cases q : j = i ∧ n = z.salts.count i
    · rw [q.1, q.2, put_self, blank]; simp
    · rw [put_ne _ _ q]
  · have a : rid ≠ p.L.rid := fun a => by subst a; simp at o
    simp only [update_of_ne a] at o
    exact ⟨fun j => (congrFun (update_of_ne a _ z.run) j).trans ((h.blank rid o).1 j), (h.blank rid o).2⟩
  · by_cases a : rid = p.L.rid
    · subst a
      simp only [update_self, Option.some.injEq] at o
      subst o
      have k : (∃ y, X B.x = some y ∧ y.prog = B.prog) ∧ (∀ j, B.priv j = (z.past p.L.rid j).map (·.L.priv)) ∧ B.first = z.first p.L.rid := by
        cases o : F.records p.L.rid with
        | none =>
          rw [o] at hB; subst hB
          exact ⟨⟨y, hx, rfl⟩, fun j => by simp only [Pub.past, (h.blank _ o).1 j]; rfl, (h.blank _ o).2.symm⟩
        | some B' => rw [o] at hB; subst hB; exact (h.records _ _ o).2
      refine ⟨e ▸ new, k.1, fun j => ?_, k.2.2⟩
      by_cases c : j = i
      · subst c; simp only [update_self, Pub.past, Pub.say, Pub.begun, Pub.set, Option.bind_some, put_self, Option.map_some]
      · rw [old _ _ fun q => c q.2, ← k.2.1]; exact update_of_ne c ..
    · simp only [update_of_ne a] at o
      obtain ⟨a₁, a₂, a₃, a₄⟩ := h.records rid B' o
      exact ⟨tab _ _ a₁, a₂, fun j => by rw [old _ _ fun q => a q.1]; exact a₃ j, a₄⟩

theorem Twin.opened (h : Twin C C' X ω z s F) {p : Past G} {B : G.Record} (hB : F.records p.L.rid = some B) (none : z.made p.L.now = none)
    (Pr : G.Program) (w : G.Vals) (y : G.Vectors) :
    Twin C C' X ω (z.opened p (some (Pr.outs C' w y))) { s with named := update s.named p.L.now (some y) }
      { F with records := update F.records p.L.rid (some { B with first := some p.L.now }), made := update F.made p.L.now (some (Pr.outs C' w y)) } := by
  have ne {i n g} (e : F.passed i n = some g) : g ≠ p.L.now := fun a => by simpa [a, none] using h.madeOf i n g e
  have made : (z.opened p (some (Pr.outs C' w y))).made = update z.made p.L.now (some (Pr.outs C' w y)) := by simp only [Pub.opened, none, Option.none_or]
  refine ⟨h.parties, h.run, h.ready, h.store, h.salts, h.joined, h.passed, fun i n => (h.results i n).trans ?_, by rw [made, ← h.made], fun i n g e => ?_,
    fun i => (h.memory i).trans (funext fun g => ?_), fun rid o => ?_, fun rid B' o => ?_, fun g o => ?_, fun g m o => ?_⟩
  · cases e : F.passed i n with
    | none => rfl
    | some g => simp only [Option.map_some, Func.outs, update_of_ne (ne e)]
  · rw [made, update_of_ne (ne e)]; exact h.madeOf i n g e
  · simp only [Func.held, Func.outs]
    split_ifs with q
    · rw [update_of_ne (ne q.choose_spec)]
    · rfl
  · have a : rid ≠ p.L.rid := fun a => by subst a; simp at o
    simp only [update_of_ne a] at o
    exact ⟨(h.blank rid o).1, (update_of_ne a _ z.first).trans (h.blank rid o).2⟩
  · by_cases a : rid = p.L.rid
    · subst a
      simp only [update_self, Option.some.injEq] at o
      subst o
      obtain ⟨a₁, a₂, a₃, -⟩ := h.records _ B hB
      exact ⟨a₁, a₂, a₃, (update_self p.L.rid (some p.L.now) z.first).symm⟩
    · simp only [update_of_ne a] at o
      obtain ⟨a₁, a₂, a₃, a₄⟩ := h.records rid B' o
      exact ⟨a₁, a₂, a₃, a₄.trans (update_of_ne a _ z.first).symm⟩
  · rw [made] at o
    have a : g ≠ p.L.now := fun a => by subst a; simp at o
    rw [update_of_ne a] at o
    exact (update_of_ne a _ s.named).trans (h.unnamed g o)
  · rw [made] at o
    by_cases a : g = p.L.now
    · subst a; rw [update_self] at o; cases o; exact ⟨y, update_self p.L.now (some y) s.named, Pr, w, rfl⟩
    · rw [update_of_ne a] at o
      obtain ⟨y', e, k⟩ := h.named g m o
      exact ⟨y', (update_of_ne a _ s.named).trans e, k⟩

theorem Twin.kept (h : Twin C C' X ω z s F) {i n p} {p' : Past G} {b : Prop} (hp : z.runs i n = some (p, .live)) (rid : p'.L.rid = p.L.rid)
    (priv : p'.L.priv = p.L.priv) (some' : (z.made p'.L.now).isSome) :
    Twin C C' X ω ((Pub.set { z with forged := b } i n p' .passed).kept i n p' (z.outs i p'.L.now))
      { s with parties := { s.parties with runs := put s.parties.runs i n (.passed (p'.as C' true i)) } }
      { F with passed := put F.passed i n (some p'.L.now) } := by
  refine ⟨?_, h.run, h.ready, h.store, h.salts, fun j m => ?_, fun j m g => ?_, fun j m => ?_, h.made, fun j m g e => ?_, fun j => funext fun g => ?_,
    h.blank, fun r B hB => ?_, h.unnamed, h.named⟩
  · rw [parties_put (z := z) (p := p') (a := .passed) (by rfl) (by rfl), h.parties]; rfl
  · show F.joined j m = (put z.runs i n _ j m).map _
    rw [h.joined]
    rcases put_cases z.runs i n (some (p', .passed)) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩ <;> rw [x]
    simp only [hp, Option.map_some, rid]
  · show put F.passed i n _ j m = _ ↔ ∃ q, put z.runs i n _ j m = _ ∧ _
    by_cases q : j = i ∧ m = n
    · rw [q.1, q.2, put_self, put_self]; simp
    · rw [put_ne _ _ q, put_ne _ _ q, h.passed]
  · show put z.results i n _ j m = (put F.passed i n _ j m).map fun g => (g, F.outs j g)
    by_cases q : j = i ∧ m = n
    · rw [q.1, q.2, put_self, put_self, h.outs]; rfl
    · rw [put_ne _ _ q, put_ne _ _ q, h.results]
  · rcases put_cases F.passed i n (some p'.L.now) j m with ⟨-, -, x⟩ | ⟨-, x⟩
    · cases x.symm.trans e; exact some'
    · exact h.madeOf j m g (x.symm.trans e)
  · show update z.memory i (update (z.memory i) p'.L.now (z.outs i p'.L.now)) j g = if ∃ m, put F.passed i n _ j m = some g then F.outs j g else _
    by_cases q : j = i ∧ g = p'.L.now
    · rw [q.1, q.2, update_self, update_self, if_pos ⟨n, put_self ..⟩, h.outs]
    · have none : F.passed i n = none := Option.eq_none_iff_forall_ne_some.2 fun g e => by
        obtain ⟨_, x, -⟩ := (h.passed i n g).1 e; cases hp.symm.trans x
      have l : update z.memory i (update (z.memory i) p'.L.now (z.outs i p'.L.now)) j g = z.memory j g := by
        by_cases c : j = i
        · subst c; rw [update_self, update_of_ne fun a => q ⟨rfl, a⟩]
        · rw [update_of_ne c]
      rw [l, h.memory, Func.held]
      refine if_congr (exists_congr fun m => ?_) rfl rfl
      rcases put_cases F.passed i n (some p'.L.now) j m with ⟨rfl, rfl, x⟩ | ⟨-, x⟩ <;> rw [x]
      rw [none]; exact ⟨fun e => (by cases e), fun e => absurd ⟨rfl, (Option.some.inj e).symm⟩ q⟩
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := h.records r B hB
    exact ⟨a₁, a₂, fun j => (a₃ j).trans (past_put (z := z) hp (by rfl) (by rfl) priv r j).symm, a₄⟩

end LargeTables.Engine.Ends
