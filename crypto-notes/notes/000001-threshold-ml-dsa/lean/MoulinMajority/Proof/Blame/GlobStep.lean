import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Blame.Gather
import MoulinMajority.Proof.Invariants.Set
import MoulinMajority.Proof.Invariants.Take
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {U : Above G} {g : Oracles} {z : St (later G g)}

theorem name_laws_pure {a : α} {s : U.σ} {r} : r ∈ ((pure a : Laws U α) s).support ↔ r = (a, s) := PMF.mem_support_pure_iff ..
theorem name_laws_bind {x : Laws U α} {f : α → Laws U β} {s : U.σ} {r} :
    r ∈ ((x >>= f) s).support ↔ ∃ y ∈ (x s).support, r ∈ (f y.1 y.2).support := PMF.mem_support_bind_iff ..
theorem name_laws_map {x : Laws U α} {f : α → β} {s : U.σ} {r} : r ∈ ((f <$> x) s).support ↔ ∃ y ∈ (x s).support, r = (f y.1, y.2) := by
  rw [map_eq_pure_bind, name_laws_bind]; simp only [name_laws_pure]
theorem pick_state {p : PMF α} {s : U.σ} {r} (h : r ∈ (U.pick p s).support) : r.2 = s := by
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; rfl
theorem mem_step {ρ : Task G → Plan} {μ : Mode G (Laws U)} {x : Move G} {z : St U} {r} :
    r ∈ (step ρ μ x z).support ↔ ((r.1, r.2.1), r.2.2) ∈ (answer ρ μ x z.1 z.2).support := by
  rw [step, PMF.mem_support_map_iff]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

structure Still (z z' : St (later G g)) : Prop where
  above : z'.2 = z.2
  passed : z'.1.committed = z.1.committed
  runs : ∀ (c : ℕ) (b : PrepRun G), z'.1.runs[c]? = some b → (∃ a, z.1.runs[c]? = some a ∧ b.party = a.party ∧ b.transcript.task = a.transcript.task ∧
    b.result = a.result) ∨ (b.result = none ∧ (z.2.1.share b.transcript.task b.party).isSome)
structure Crosses (z : St (later G g)) (c : ℕ) (r : Broadcast G) (p : Private G) (a b : PrepRun G) (κ : PrepResult G) (I : SessionId G)
    (x : Response G) (z' : St (later G g)) : Prop where
  get : z.1.runs[c]? = some a
  hears : z.1.hears c r p = some (.inr (.done κ))
  form : ∃ v, (¬ Draws a → v = a.own.2) ∧ b = { heard a r p v with result := some κ }
  rid : b.transcript.sid = some I
  runs : z'.1.runs = z.1.runs.set c b
  tags : z'.1.tags = z.1.tags
  tables : TablesGrow z.1 z'.1
  first : ((z.1.committed.lookup I).isSome ∧ z'.1.committed = z.1.committed ∧ z'.2.2 = z.2.2) ∨ (z.1.committed.lookup I = none ∧
    z'.1.committed = z.1.committed ++ [(I, 0)] ∧ (z'.2.2 = false ↔ z.2.2 = false ∧ z'.1.Sound Task.plan b.transcript))
  enter : (x, z'.2.1) ∈ (fixed g (State.enter realHooks (z'.1.entryAt I b κ) z.2.1)).support

theorem still_set {w : World G} {c a b} (ha : z.1.runs[c]? = some a) (e : w.runs = z.1.runs.set c b) (e' : w.committed = z.1.committed)
    (h1 : b.party = a.party) (h2 : b.transcript.task = a.transcript.task) (h3 : b.result = a.result) : Still z (w, z.2) := by
  refine ⟨rfl, e', fun c' b' hb => .inl ?_⟩
  dsimp only at hb
  rw [e] at hb
  by_cases hc : c = c'
  · subst hc
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
    cases hb; exact ⟨a, ha, h1, h2, h3⟩
  · rw [List.getElem?_set_ne hc] at hb
    exact ⟨b', hb, rfl, rfl, rfl⟩
theorem Still.refl (z : St (later G g)) : Still z z := ⟨rfl, rfl, fun _ b h => .inl ⟨b, h, rfl, rfl, rfl⟩⟩
theorem drawn_strict {w : World G} {d : Transcript G} {s r} (h : r ∈ (w.drawn (strict G g) d s).support) :
    r.2 = s ∧ r.1.runs = w.runs ∧ r.1.tags = w.tags ∧ r.1.committed = w.committed ∧ TablesGrow w r.1 := by
  unfold World.drawn at h
  rcases e : d.sid with _ | I
  · rw [e] at h; cases name_laws_pure.1 h; exact ⟨rfl, rfl, rfl, rfl, .refl w⟩
  · rw [e] at h
    dsimp only at h
    split_ifs at h with hl
    · cases name_laws_pure.1 h; exact ⟨rfl, rfl, rfl, rfl, .refl w⟩
    · obtain ⟨y, hy, rfl⟩ := name_laws_map.1 h
      exact ⟨(pick_state hy : y.2 = s), rfl, rfl, rfl, .inr ⟨I, y.1, Option.not_isSome_iff_eq_none.1 hl, rfl⟩⟩
theorem first_strict {w : World G} {a κ} {s : (later G g).σ} {r} (h : r ∈ ((strict G g).firstCommit w a κ s).support) :
    r.1 = 0 ∧ r.2.1 = s.1 ∧ (r.2.2 = false ↔ s.2 = false ∧ w.Sound Task.plan a.transcript) := by
  by_cases hs : w.Sound Task.plan a.transcript
  · simp only [strict, mode', hs, not_true, and_false, if_false, Nat.not_lt_zero, exists_false] at h
    cases name_laws_pure.1 h; simp [hs]
  · simp only [strict, mode', hs, not_false_iff, and_true, if_true] at h
    cases (PMF.mem_support_pure_iff ..).1 h; simp [hs, later]

theorem strict_reply {c r p y} (h : y ∈ (step Task.plan (strict G g) (.reply c r p) z).support) :
    (Still z y.2 ∧ ∀ κ, z.1.hears c r p ≠ some (.inr (.done κ))) ∨ ∃ a b κ I, Crosses z c r p a b κ I y.1 y.2 := by
  obtain ⟨x, w', s'⟩ := y
  rw [mem_step] at h
  dsimp only at h ⊢
  rcases e : z.1.hears c r p with _ | x' | q
  · rw [answer_reply_none _ _ _ e] at h
    cases name_laws_pure.1 h; exact .inl ⟨.refl z, nofun⟩
  · obtain ⟨a, ha⟩ := hears_inl e
    rw [answer_reply_word _ _ _ ha e] at h
    cases name_laws_pure.1 h; exact .inl ⟨still_set ha rfl rfl rfl rfl rfl, nofun⟩
  obtain ⟨a, ha, -⟩ := hears_inr.1 e
  rw [answer_reply _ _ _ ha e] at h
  obtain ⟨⟨w₁, s₁⟩, h₁, h⟩ := name_laws_bind.1 h
  obtain ⟨rfl, e1, e2, e3, e4⟩ := drawn_strict h₁
  obtain ⟨⟨v, s₂⟩, h₂, h⟩ := name_laws_bind.1 h
  dsimp only at e1 e2 e3 e4 h₂ h
  have hv : s₂ = z.2 ∧ (¬ Draws a → v = a.own.2) := by
    split_ifs at h₂ with hd
    · exact ⟨pick_state h₂, fun n => absurd hd n⟩
    · cases name_laws_pure.1 h₂; exact ⟨rfl, fun _ => rfl⟩
  obtain ⟨rfl, hv⟩ := hv
  cases q with
  | ask x k => exact x.elim
  | fail => cases name_laws_pure.1 h; exact .inl ⟨still_set ha (congrArg (List.set · c _) e1) e3 rfl rfl rfl, nofun⟩
  | send s k =>
    rw [settle_fly] at h
    cases name_laws_pure.1 h; exact .inl ⟨still_set ha (congrArg (List.set · c _) e1) e3 rfl rfl rfl, nofun⟩
  | done κ =>
    obtain ⟨I, hI⟩ : ∃ I, ({ heard a r p v with result := some κ } : PrepRun G).transcript.sid = some I :=
      Option.isSome_iff_exists.1 (Transcript.rid_isSome.2 (List.cons_ne_nil _ _))
    rw [settle_done, pass_eq _ _ hI] at h
    obtain ⟨⟨w₃, s₃⟩, h₃, h⟩ := name_laws_bind.1 h
    obtain ⟨⟨x', s₄⟩, h₄, h⟩ := name_laws_map.1 h
    cases h
    obtain ⟨u, hu, e4'⟩ := (PMF.mem_support_map_iff ..).1 h₄
    cases e4'
    refine .inr ⟨a, { heard a r p v with result := some κ }, κ, I, ?_⟩
    unfold World.firstAt at h₃
    split_ifs at h₃ with hl
    · cases name_laws_pure.1 h₃
      exact ⟨ha, e, ⟨v, hv, rfl⟩, hI, by rw [← e1], e2, e4, .inl ⟨e3 ▸ hl, e3, rfl⟩, hu⟩
    · obtain ⟨y, hy, e5⟩ := name_laws_map.1 h₃
      obtain ⟨y1, y2, y3⟩ := first_strict hy
      cases e5
      refine ⟨ha, e, ⟨v, hv, rfl⟩, hI, by rw [← e1], e2, e4, .inr ⟨e3 ▸ Option.not_isSome_iff_eq_none.1 hl,
        by rw [← e3, ← y1], y3⟩, ?_⟩
      rw [← y2]; exact hu

theorem strict_step {x : Move G} {y} (h : y ∈ (step Task.plan (strict G g) x z).support) : Still z y.2 ∨
    (y.2.1 = z.1 ∧ y.2.2.2 = z.2.2 ∧ ∃ (x' : OnlineMove G) (v : x'.Reply), (v, y.2.2.1) ∈ (fixed g (State.answer realHooks x' z.2.1)).support) ∨
    ∃ c r p a b κ I x', Crosses z c r p a b κ I x' y.2 := by
  cases x with
  | look => rw [step_look, PMF.mem_support_pure_iff] at h; subst h; exact .inl (.refl z)
  | online x =>
    rw [step_after, PMF.mem_support_map_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    exact .inr (.inl ⟨rfl, rfl, x, v.1, hv⟩)
  | reply c r p => exact (strict_reply h).imp (·.1) fun ⟨a, b, κ, I, h⟩ => .inr ⟨c, r, p, a, b, κ, I, _, h⟩
  | abort c =>
    obtain ⟨x, w', s'⟩ := y
    rw [mem_step, answer_stop, name_laws_pure] at h
    left
    rcases e : z.1.runs[c]? with _ | a <;> rw [e] at h <;> cases h
    · exact .refl z
    · exact still_set e rfl rfl rfl rfl rfl
  | start j t =>
    obtain ⟨x, w', s'⟩ := y
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := name_laws_bind.1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    left
    rw [name_laws_pure] at h
    split_ifs at h with hs <;> cases h
    · refine ⟨rfl, rfl, fun c b hb => ?_⟩
      by_cases hc : c < z.1.runs.length
      · exact .inl ⟨b, (List.getElem?_append_left hc).symm.trans hb, rfl, rfl, rfl⟩
      · dsimp only [World.begun] at hb
        rw [List.getElem?_append_right (not_lt.1 hc)] at hb
        cases List.mem_singleton.1 (List.mem_of_getElem? hb)
        exact .inr ⟨rfl, hs.2.2.2.1⟩
    · exact .refl z
end MoulinMajority
