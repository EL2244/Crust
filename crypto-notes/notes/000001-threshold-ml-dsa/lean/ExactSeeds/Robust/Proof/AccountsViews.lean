import ExactSeeds.Robust.Proof.AccountsViewsSpeak
import ExactSeeds.Robust.Proof.Fronts
/-! Each round in a trail holds what its view gives on the present store of its party. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Acc
open Classical Finset Function Common Engine Setup
open RobustTools (Quad Claim Checks Accounting Veiling Affine Lies veil)
open Shares (Rg Place Wire)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)

variable {X : Setup} {μ : X.G.Streams} {m : X.Mem} {st : X.St} {tl : X.G.tallies.State} {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type}
theorem Good.start : Good μ (Mem.start _ _) (.start (Held.empty _)) (.start _) :=
  ⟨.start, fun _ _ => nofun, fun _ _ => nofun, fun _ _ _ _ e => by simp [Mem.start] at e, fun _ _ => nofun⟩
theorem Good.notes (h : Good μ m st tl) (p s) : Good μ { m with proved := p, signed := s } st tl :=
  ⟨h.book.level level_refl, h.trail, h.count, h.tasks, h.ended⟩
/-- A new task has no earlier round. -/
theorem Good.fresh (h : Good μ m st tl) {i au} {v : X.G.Sight} (e : v.au = au) (a : i ∉ X.C) (b : m.known ≠ none) (c : X.First v)
    (d : Pinned m v) : Pend μ (m.add au i) st tl i (m.tasks au i).length v := by
  subst e
  refine ⟨a, b, ⟨v, c, .refl⟩, d, add_self .., fun z hz e₁ e₂ => ?_⟩
  have := h.count i z hz
  rw [e₁, e₂] at this
  exact absurd this (lt_irrefl _)
/-- The first view of an audit reads what its attempts read. -/
theorem pinned_audit {z : X.Shut} {zs g} (h : ∀ w ∈ z :: zs, Shelved m w) : Pinned m (auditing X.t z zs g) := fun a l => by
  have l : a < (z :: zs).length := by simpa [Sight.count, Sight.key, auditing, Sight.arm] using l
  have k := h _ (List.getElem_mem l)
  have e : (z :: zs).getD a z = (z :: zs)[a] := List.getD_eq_getElem _ _ l
  have e' : gates (auditing X.t z zs g) a = (z :: zs)[a].1.req.gates := by
    show ((((z :: zs).map (·.1))[a]?).map (·.req.gates)).getD [] = _
    rw [List.getElem?_map, List.getElem?_eq_getElem l]; rfl
  rw [← e] at k
  refine ⟨fun c w r => k.1 c w ?_, k.2⟩
  rw [Setup.Reads, e', ← e] at r
  exact r
variable {oracle : (z : X.G.Hash) → Prog Q R z.Ans} (up : (y : Q₀) → Prog Q R (R₀ y))
theorem Good.starts (h : Good μ m st tl) (i r l) : Leaves (Done μ m st.values)
    (Engine.front up oracle (fun y => pure (X.H y)) X.pk (holders μ oracle) (.inr (.start i r l)) (m, st, tl)) := by
  refine leaves_when (fun c => leaves_bind (leaves_both (h.ruled rfl (y := .start i r) trivial)
    (leaves_map (P' := fun z => z.1 = .done → i ∉ X.C ∧ r.attempts.Nodup ∧ m.known ≠ none ∧ ∀ l g, Pinned m (m.first r l g))
      (h.book.starts i r) fun _ d => d)) ?_) fun _ => ⟨h, level_refl, rfl, rfl, rfl⟩
  rintro ⟨z, st', _⟩ ⟨⟨k, e, rfl⟩, d⟩
  cases z
  case done =>
    obtain ⟨d₁, d₂, d₃, d₄⟩ := d rfl
    exact leaves_then fun g => (k.add false i).speaks e (k.fresh (Sched.run_au rfl) d₁ d₃ (.inl ⟨m, r, l, c.1, d₂, rfl⟩) (d₄ l g)) _ _
  all_goals exact ⟨k, level_refl, e, rfl, rfl⟩
theorem Good.audits (h : Good μ m st tl) (i l) : Leaves (Done μ m st.values)
    (Engine.front up oracle (fun y => pure (X.H y)) X.pk (holders μ oracle) (.inr (.audit i l)) (m, st, tl)) := by
  simp only [Engine.front]
  generalize c : List.mapM (m := Option) _ l = found
  rcases found with _ | _ | ⟨y, ys⟩
  · exact ⟨h, level_refl, rfl, rfl, rfl⟩
  · exact ⟨h, level_refl, rfl, rfl, rfl⟩
  have mem (w) (hw : w ∈ y :: ys) : w ∈ m.ended i := let ⟨_, _, ha⟩ := mem_of_mapM c w hw; List.mem_of_find?_eq_some ha
  refine leaves_bind (leaves_both (h.ruled rfl (y := .audit i _) trivial)
    (leaves_map (P' := fun z => z.1 = .done → i ∉ X.C ∧ (st.party i).MayAudit ((y :: ys).map (·.1))) (Acc.audits st i _) fun _ d => d)) ?_
  rintro ⟨z, st', _⟩ ⟨⟨k, e, rfl⟩, d⟩
  cases z
  case done =>
    obtain ⟨d₁, -, d₂, d₃, d₄⟩ := d rfl
    refine leaves_then fun g => (k.add true i).speaks e (k.fresh rfl d₁ (h.ended i y (mem y List.mem_cons_self)).1
      (.inr ⟨y, ys, g, rfl, ⟨by simpa using d₂, by rwa [List.map_map] at d₃, fun z hz z' hz' => ?_⟩, fun w hw => (h.ended i w (mem w hw)).2.2⟩)
      (pinned_audit fun w hw => (h.ended i w (mem w hw)).2.1)) _ _
    exact (d₄ _ (List.mem_map_of_mem hz)).2.1 _ (List.mem_map_of_mem hz')
  all_goals exact ⟨k, level_refl, e, rfl, rfl⟩
theorem Good.reply (h : Good μ m st tl) (i au n e root list) : Leaves (Done μ m st.values)
    (Engine.front up oracle (fun y => pure (X.H y)) X.pk (holders μ oracle) (.inr (.reply i au n e root list)) (m, st, tl)) := by
  simp only [Engine.front]
  rcases c : (m.tasks au i)[n]? with _ | _ | u
  · exact ⟨h, level_refl, rfl, rfl, rfl⟩
  · exact ⟨h, level_refl, rfl, rfl, rfl⟩
  refine leaves_when (fun _ => leaves_bind (P := fun r => r.2.1 = st ∧ Lasts tl r.2.2) ?_ ?_) fun _ => h.takes rfl c _ _
  · cases list
    exacts [⟨rfl, .refl⟩, passes _ _ _ _]
  rintro ⟨z, st, tl'⟩ ⟨rfl, L⟩
  have k := h.tally L
  exact leaves_when (fun _ => k.closes rfl _ _ _) fun _ =>
    leaves_when (fun _ => ⟨k.shut _ _ _, level_refl, rfl, rfl, rfl⟩) fun _ => k.takes rfl c _ _
/-- Each ask but an account or an answer keeps the invariant, all that is fixed, and the record of accounts. -/
theorem Good.front (h : Good μ m st tl) {x} (q : ¬ Special x) (up : (y : Q₀) → Prog Q R (R₀ y))
    (oracle : (z : X.G.Hash) → Prog Q R z.Ans) :
    Leaves (fun r => Good μ r.2.1 r.2.2.1 r.2.2.2 ∧ Kept m st r.2.1 r.2.2.1 ∧ r.2.1.proved = m.proved ∧ r.2.1.signed = m.signed)
      (Engine.front up oracle (fun y => pure (X.H y)) X.pk (holders μ oracle) x (m, st, tl)) := by
  have done {α : Type} {p : Prog Q R (α × X.Mem × X.St × X.G.tallies.State)} (k : Leaves (Done μ m st.values) p) :
      Leaves (fun r => Good μ r.2.1 r.2.2.1 r.2.2.2 ∧ Kept m st r.2.1 r.2.2.1 ∧ r.2.1.proved = m.proved ∧ r.2.1.signed = m.signed) p :=
    leaves_mono k fun _ c => ⟨c.1, c.2.1.kept c.2.2.1, c.2.2.2⟩
  rcases x with (y | z) | y
  · exact done (leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ⟨h, level_refl, rfl, rfl, rfl⟩)
  · exact done (leaves_map (leaves_all (P := fun _ => True) (fun _ => trivial) _) fun _ _ => ⟨h, level_refl, rfl, rfl, rfl⟩)
  by_cases c : Clerical y
  · refine leaves_mono (h.book.front c up oracle tl) ?_
    rintro ⟨a, m', st', _⟩ ⟨b, s, e₁, e₂, e₃, e₄, e₅, rfl⟩
    exact ⟨h.moved b s e₁ e₂ e₃, s, e₄, e₅⟩
  cases y
  case start => exact done (h.starts up ..)
  case audit => exact done (h.audits up ..)
  case reply => exact done (h.reply up ..)
  case account => exact (q trivial).elim
  case answer => exact (q trivial).elim
  case plain y =>
    cases y
    case closeRun i n =>
      exact done (leaves_map ((h.shut false i n).ruled rfl (y := .closeRun i n) trivial) fun _ d => ⟨d.1, level_refl, d.2.1, rfl, rfl⟩)
    case restart i =>
      exact done (leaves_map ((h.restart i).ruled rfl (y := .restart i) trivial) fun _ d => ⟨d.1, level_refl, d.2.1, rfl, rfl⟩)
    all_goals exact (c trivial).elim
  all_goals exact (c trivial).elim
end ExactSeeds.Robust.Proof.Acc
