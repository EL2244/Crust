import ExactSeeds.Robust.Proof.ProgressActsKeep
/-! Progress: acts on runs and audits touch the part of their own party only. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
variable {Y : Scene} {m : Y.X.Mem} {w w' : Desk Y} {u v : Y.G.Sight} {e : Y.G.Msg} {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ}
  {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {list : Option (Y.G.H → Y.G.Shown)} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
variable {x : Y.G.Ask Y.ρ}
/-- What the trace notes of such an ask. -/
theorem note_mine (q : Mine j x) (L : Trace Y.X) : (∀ l ≠ j, (L.note x z).opened l = L.opened l) ∧ L.passed ⊆ (L.note x z).passed ∧
    (L.note x z).drawn = L.drawn ∧ (L.note x z).plan = L.plan ∧
    ((L.note x z).started = L.started ∨ ∃ r l, x = .start j r l ∧ (L.note x z).started = r :: L.started) := by
  cases x <;> first | exact q.elim | skip
  case plain x =>
    cases x <;> first | exact q.elim | skip
    cases z <;> exact ⟨fun _ _ => rfl, fun _ => id, rfl, rfl, .inl rfl⟩
  all_goals cases q
  case start r l => exact ⟨fun _ _ => rfl, fun _ => id, rfl, rfl, .inr ⟨r, l, rfl, rfl⟩⟩
  case audit l => cases z <;> exact ⟨fun _ n => by first | rfl | exact update_of_ne n .., fun _ => id, rfl, rfl, .inl rfl⟩
  case reply au n e root list =>
    cases au
    · cases z <;> exact ⟨fun _ _ => rfl, fun _ => id, rfl, rfl, .inl rfl⟩
    · cases z
      case plain y => cases y <;> exact ⟨fun _ _ => rfl, by first | exact fun _ => id | exact List.subset_append_right .., rfl, rfl, .inl rfl⟩
      all_goals exact ⟨fun _ _ => rfl, fun _ => id, rfl, rfl, .inl rfl⟩
theorem act_apart (q : Mine j x) (a : Asks x w z w') : Apart {j} w w' := by
  have k := keep_front q a.1
  obtain ⟨n₁, n₂, n₃, n₄, n₅⟩ := note_mine (z := z) q w.L
  rw [← a.2.1] at n₁ n₂ n₃ n₄ n₅
  refine ⟨k.level, k.batches, k.count, k.values, fun l n => ?_, fun l r ⟨x, hx, e⟩ => ?_, k.given, ?_, n₂, n₃, n₄⟩
  · have n : l ≠ j := fun e => n (mem_singleton.2 e)
    rw [Desk.own, n₁ l n]
    exact k.others l n _
  · by_cases n : l = j
    · subst n
      exact let ⟨y, hy, e'⟩ := k.runs x hx; ⟨y, hy, e'.trans e⟩
    · exact ⟨x, (congrArg (x ∈ ·.party.runs) (k.others l n [])).mpr hx, e⟩
  · obtain e | ⟨r, l, -, e⟩ := n₅ <;> rewrite [e]
    exacts [fun _ => id, List.subset_cons_self ..]
theorem act_base (q : Mine j x) (b : Base m w)
    (s : ∀ r l, x = .start j r l → ∀ a ∈ r.attempts, a.1 < m.reqs.length ∧ ∀ r' ∈ w.L.started, a ∈ r'.attempts → r' = r)
    (a : Asks x w z w') : Base m w' := by
  have k := keep_front q a.1
  have ap := act_apart q a
  have plain : ¬ Acc.Special (X := Y.X) (Q₀ := Empty) (.inr x) := by
    cases x <;> first | exact q.elim | exact id
  obtain ⟨g, -, pr, sg⟩ := a.1.leaves (b.good.front plain _ _)
  obtain ⟨e₁, e₂, e₃, -, e₅, e₆, e₇⟩ := k.level
  have str : w'.m.streams = w.m.streams := by rw [Mem.streams, Mem.streams, show w'.m.known = w.m.known from e₁]
  have stay := Acc.Level.kept (st := w.st) (st' := w'.st) k.level k.values b.known
  refine ⟨g, e₃.trans b.reqs, e₆.trans b.digest, e₁ ▸ b.known, fun l c x h => (congrFun (congrFun (congrFun e₂ l) c) x).trans (b.key l c x h),
    fun g h => ap.drawn ▸ b.shown g ((congrFun e₅ g).mp h), str ▸ b.streams, b.offers, ap.drawn ▸ b.drawn, b.single, fun i sm h => ?_,
    by rw [show w'.m.proved = w.m.proved from pr, show w'.m.signed = w.m.signed from sg]; exact b.proved, ?_, fun i c h => ?_⟩
  · obtain ⟨y, h₁, h₂, h₃, h₄⟩ := b.signed i sm ((congrFun (congrFun sg i) sm).mp h)
    exact ⟨y, h₁, h₂, stay.firm h₃, by rw [(ap.held i).1, str]; exact h₄⟩
  · obtain e | ⟨r, l, rfl, e⟩ := (note_mine (z := z) q w.L).2.2.2.2 <;> rw [a.2.1, e]
    · exact b.started
    have s := s r l rfl
    intro r₁ h₁ c hc
    rcases List.mem_cons.1 h₁ with rfl | h₁
    · exact ⟨(s c hc).1, fun r' h' k => (List.mem_cons.1 h').elim id fun h' => (s c hc).2 r' h' k⟩
    · exact ⟨(b.started r₁ h₁ c hc).1, fun r' h' k => (List.mem_cons.1 h').elim (fun e => e ▸ ((s c (e ▸ k)).2 r₁ h₁ hc).symm)
        fun h' => (b.started r₁ h₁ c hc).2 r' h' k⟩
  · by_cases n : i = j
    · subst n
      exact (congrFun k.joined c).trans (b.joined i c h)
    · exact (congrArg (·.party.joined c) (k.others i n [])).trans (b.joined i c h)
/-- A close keeps all that an audit needs. -/
theorem close_act (a : Asks (.plain (.closeRun j n)) w z w') : Still (w.own j) (w'.own j) ∧ (w'.own j).ended = (w.own j).ended ∧
    (w'.own j).party.refused = (w.own j).party.refused := by
  obtain ⟨p, hp, e⟩ := path_map.1 a.1
  obtain ⟨p', hp', rfl⟩ := path_map.1 hp
  obtain ⟨e₀, e₁, e₂, e₃⟩ : z = _ ∧ w'.m = _ ∧ w'.st = _ ∧ w'.tl = _ := by simpa only [Prod.mk.injEq] using e
  rw [Desk.own, Desk.own, e₁, e₂, e₃, a.2.1, e₀]
  suffices k : _ ∧ _ ∧ _ from ⟨⟨put_length, rfl, rfl, fun _ => Iff.rfl, k.1, k.2.1⟩, rfl, k.2.2⟩
  simp only [memory, host] at hp'
  split at hp'
  · split_ifs at hp' <;> cases path_pure.1 hp'
    · simp [Local.closeRun, Local.close]
    · exact ⟨rfl, rfl, rfl⟩
  · cases path_pure.1 hp'
    exact ⟨rfl, rfl, rfl⟩
theorem Mirror.still {b} {p p' : Own Y} (h : Mirror m b j p) (s : Still p p') : Mirror m b j p' :=
  ⟨⟨fun au => (s.tasks au).trans (h.counted.tasks au), s.runs.trans h.counted.runs, s.opened ▸ h.counted.opened⟩, s.trail.trans h.trail,
    fun g n => s.trail ▸ h.seats g (mt (s.seat g).2 n), s.audits ▸ h.audits⟩
end ExactSeeds.Robust.Proof.Progress
