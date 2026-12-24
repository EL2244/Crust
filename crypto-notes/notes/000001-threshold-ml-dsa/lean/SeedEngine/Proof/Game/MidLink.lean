import Pingo.Engine.Proof.Shift
import SeedEngine.Proof.Game.MidSteps
/-! General rules for comparisons with the protocol, and for uniform links given the logs. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

open Pingo.Engine.Proof (on_passes on_congr mem_on mean_on_split mean_on_equiv on_const)
variable {m m' : Mid G} {Γ Γ' : Ghost G} {β γ : Type} {left left' : G.Table → PMF (β × G.Real × Tape G)}
  {right : PMF (β × Mid G)} {δ : ℝ≥0∞}

/-! ## The links given the logs -/

theorem post_matches (hm : ∃ u, Matches X m Γ u) {u : G.Table} (hu : u ∈ (post X m Γ).support) : Matches X m Γ u :=
  on_passes hm hu

theorem post_congr (e : ∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) : post X m' Γ' = post X m Γ := on_congr e

/-- If each `δ` gives a bijection of tables that keeps the test, a shown value has the law of a moved value. -/
theorem given_moves {W D Y : Type} [Fintype W] [Nonempty W] [Fintype D] [Nonempty D] {K : W → Prop} (h : ∃ w, K w) (φ : W → Y)
    (e : D → W ≃ W) (keeps : ∀ δ w, K (e δ w) ↔ K w) (μ : PMF Y) (law : ∀ w, K w → (unif D).map (fun δ => φ (e δ w)) = μ) :
    (given (unif W) K).map φ = μ := ext_mean fun g => by
  have one : ∀ δ, mean (given (unif W) K) (fun w => g (φ (e δ w))) = mean (given (unif W) K) fun w => g (φ w) := fun δ =>
    mean_on_equiv (e δ) (keeps δ) fun w => g (φ w)
  rw [mean_map, ← mean_const (unif D) (mean (given (unif W) K) fun w => g (φ w))]
  rw [mean_congr (unif D) fun δ _ => (one δ).symm, mean_comm, ← mean_const (given (unif W) K) (mean μ g)]
  exact mean_congr _ fun w hw => by rw [← law w (on_passes h hw), mean_map]

/-- The table with its links moved by those of `d`. -/
def shifted (u d : G.Table) : G.Table :=
  { u with blind := u.blind + d.blind, join := u.join + d.join, pad := u.pad + d.pad, verdict := u.verdict + d.verdict }

/-- The opposite move. -/
def back (d : G.Table) : G.Table := { d with blind := -d.blind, join := -d.join, pad := -d.pad, verdict := -d.verdict }

theorem shifted_back (u d : G.Table) : shifted (shifted u d) (back d) = u := by simp [shifted, back]
theorem back_shifted (u d : G.Table) : shifted (shifted u (back d)) d = u := by simp [shifted, back]

/-- A move as a bijection. -/
def shiftBy (d : G.Table) : G.Table ≃ G.Table := ⟨(shifted · d), (shifted · (back d)), (shifted_back · d), (back_shifted · d)⟩

/-- If moves of the links keep the logs, a shown value has the law of a moved value. -/
theorem post_moves {D Y : Type} [Fintype D] [Nonempty D] (hm : ∃ u, Matches X m Γ u) (φ : G.Table → Y) (d : D → G.Table)
    (keeps : ∀ δ u, Matches X m Γ u → Matches X m Γ (shifted u (d δ)) ∧ Matches X m Γ (shifted u (back (d δ)))) (μ : PMF Y)
    (law : ∀ u, Matches X m Γ u → (unif D).map (fun δ => φ (shifted u (d δ))) = μ) : (post X m Γ).map φ = μ :=
  given_moves hm φ (fun δ => shiftBy (d δ))
    (fun δ u => ⟨fun k => shifted_back u (d δ) ▸ (keeps δ _ k).2, fun k => (keeps δ u k).1⟩) μ law

theorem post_const {Y : Type} (hm : ∃ u, Matches X m Γ u) (φ : G.Table → Y) {y : Y} (e : ∀ u, Matches X m Γ u → φ u = y) :
    (post X m Γ).map φ = .pure y := on_const hm φ e

/-! ## Rules -/

theorem Linked.le (h : Linked X M m Γ left right δ) {δ' : ℝ≥0∞} (e : δ ≤ δ') : Linked X M m Γ left right δ' :=
  fun φ ψ a b c => (h φ ψ a b c).trans (add_le_add_right e _)

/-- The base state may change while the same links match. -/
theorem Linked.move (h : Linked X M m' Γ' left right δ) (e : ∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) :
    Linked X M m Γ left right δ := fun φ ψ a b c => post_congr e ▸ h φ ψ a b c

/-- The left side counts on links that match only. -/
theorem Linked.congr_left (hm : ∃ u, Matches X m Γ u) (h : Linked X M m Γ left' right δ)
    (e : ∀ u, Matches X m Γ u → left u = left' u) : Linked X M m Γ left right δ := fun φ ψ a b c =>
  le_trans (le_of_eq (mean_congr _ fun u hu => by rw [e u (post_matches hm hu)])) (h φ ψ a b c)

/-- If all outcomes in the middle game are bad, nothing is to show. -/
theorem Linked.of_bad (h : ∀ r ∈ right.support, Bad X r.2.2) : Linked X M m Γ left right δ := fun φ ψ a b _ =>
  (mean_le_one _ fun _ => mean_le_one _ fun _ => a _ _).trans
    ((le_mean _ fun r hr => b r.1 r.2 (h r hr)).trans le_self_add)

/-- Both sides draw from `ν` first. -/
theorem Linked.bind (ν : PMF γ) {l : γ → G.Table → PMF (β × G.Real × Tape G)} {r : γ → PMF (β × Mid G)}
    (h : ∀ k ∈ ν.support, Linked X M m Γ (l k) (r k) δ) : Linked X M m Γ (fun u => ν.bind fun k => l k u) (ν.bind r) δ :=
  fun φ ψ a b c => by
    simp only [mean_bind]
    rw [mean_comm, ← mean_add_const]
    exact mean_mono _ fun k hk => h k hk φ ψ a b c

/-- The middle game draws alone. -/
theorem Linked.bind_right (ν : PMF γ) {r : γ → PMF (β × Mid G)} (h : ∀ k ∈ ν.support, Linked X M m Γ left (r k) δ) :
    Linked X M m Γ left (ν.bind r) δ := fun φ ψ a b c => by
  rw [mean_bind, ← mean_add_const]
  exact le_mean _ fun k hk => h k hk φ ψ a b c

/-- Answers may be mapped. -/
theorem Linked.map (h : Linked X M m Γ left right δ) (f : β → γ) :
    Linked X M m Γ (fun u => (left u).map fun r => (f r.1, r.2)) (right.map fun r => (f r.1, r.2)) δ := fun φ ψ a b c => by
  simp only [mean_map]
  exact h (fun x => φ (f x)) (fun x => ψ (f x)) (fun _ => a _) (fun _ => b _) fun _ => c _

/-- Both sides answer at once, and the same links match. -/
theorem Linked.pure (hm : ∃ u, Matches X m Γ u) {a : β} (hs : Inv X M m' Γ' none)
    (e : ∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) (hl : ∀ u, Matches X m Γ u → left u = .pure (a, realOf m' Γ' u)) :
    Linked X M m Γ left (.pure (a, m')) δ := Linked.congr_left hm (fun φ ψ _ _ c => by
  simp only [mean_pure]
  rw [← post_congr e]
  exact (c a m' Γ' ⟨hs, hm.imp fun u k => (e u).2 k⟩).trans le_self_add) hl

/-- The same, where the new state may hold a clash. -/
theorem Linked.pure' (hm : ∃ u, Matches X m Γ u) {a : β}
    (h : ¬ m'.2.2.bad → ∃ Γ', Inv X M m' Γ' none ∧ (∀ u, Matches X m' Γ' u ↔ Matches X m Γ u) ∧
      ∀ u, Matches X m Γ u → left u = .pure (a, realOf m' Γ' u)) : Linked X M m Γ left (.pure (a, m')) δ := by
  by_cases hb : m'.2.2.bad
  · exact Linked.of_bad fun r hr => by rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .inl hb
  · obtain ⟨Γ', hs, e, hl⟩ := h hb
    exact Linked.pure hm hs e hl

/-- The protocol shows `f` of the links, and the middle game draws it from its law. -/
theorem Linked.shows (hm : ∃ u, Matches X m Γ u) {Y : Type} (f : G.Table → Y) {ν : PMF Y} (law : (post X m Γ).map f = ν)
    {l : Y → G.Table → PMF (β × G.Real × Tape G)} {r : Y → PMF (β × Mid G)}
    (h : ∀ y, (∃ u, Matches X m Γ u ∧ f u = y) → ∃ m' Γ', (∀ u, Matches X m' Γ' u ↔ Matches X m Γ u ∧ f u = y) ∧
      Linked X M m' Γ' (l y) (r y) δ) : Linked X M m Γ (fun u => l (f u) u) (ν.bind r) δ := fun φ ψ a b c => by
  rw [post, mean_on_split hm f fun y u => mean (l y u) fun r => φ r.1 r.2, mean_bind, ← mean_add_const, ← law]
  refine mean_mono _ fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨m', Γ', e, k⟩ := h _ ⟨u, post_matches hm hu, rfl⟩
  rw [← on_congr e]
  exact k φ ψ a b c

/-- A test that passes in the protocol with chance at most `ε`, and fails in the middle game. -/
theorem Linked.test {E : G.Table → Prop} {ε : ℝ≥0∞} (rare : mean (post X m Γ) (fun u => ind (E u)) ≤ ε)
    (h : Linked X M m Γ left' right δ) (e : ∀ u ∈ (post X m Γ).support, ¬ E u → left u = left' u) :
    Linked X M m Γ left right (δ + ε) := fun φ ψ a b c => by
  refine le_trans ?_ ((add_le_add (h φ ψ a b c) rare).trans (add_assoc _ _ _).le)
  rw [← mean_add]
  refine mean_mono _ fun u hu => ?_
  by_cases k : E u
  · rw [ind_pos k]; exact (mean_le_one _ fun _ => a _ _).trans le_add_self
  · rw [e u hu k]; exact le_self_add

/-! ## Keeping the invariant -/

theorem Keeps.bind (ν : PMF γ) {r : γ → PMF (β × Mid G)} (h : ∀ k ∈ ν.support, Keeps X M (r k)) : Keeps X M (ν.bind r) :=
  fun o ho => by
    obtain ⟨k, hk, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
    exact h k hk o ho

theorem Keeps.pure {a : β} (h : ¬ m'.2.2.bad → ∃ Γ', Inv X M m' Γ' none) : Keeps X M (.pure (a, m')) := fun o ho => by
  rw [(PMF.mem_support_pure_iff _ _).1 ho]; exact h

theorem Keeps.of_bad (h : ∀ r ∈ right.support, r.2.2.2.bad) : Keeps X M right := fun r hr hb => absurd (h r hr) hb

theorem Keeps.map (h : Keeps X M right) (f : β → γ) : Keeps X M (right.map fun r => (f r.1, r.2)) := fun o ho => by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact h r hr

/-! ## What the links enter -/

theorem tbl_congr (e₁ : m'.2.1.F.hid = m.2.1.F.hid) (e₂ : m'.2.1.side = m.2.1.side) (e₃ : m'.1.known = m.1.known) (u : G.Table) :
    tbl m' u = tbl m u := funext fun P => by simp only [tbl, glue, e₁, e₂, e₃]

theorem tbl_known {k : G.Program → G.Table} (hk : m.1.known = some k) (u : G.Table) {P : G.Program} :
    tbl m u P = (glue m.2.1 u).mix (k P) ∧ m.1.table P = k P := by
  simp only [tbl, Sim.table, hk, Option.getD_some, and_self]

theorem pick_pick {α : Type} (a : α) (t t' : G.Sets → α) : pick (pick a t G.plus) t' = pick a t' := by simp [pick]

/-- Once streams are named, honest parties read the streams of the helper. -/
theorem tbl_streams (hs : Base X m Γ) (hk : m.1.known.isSome) (u : G.Table) {P : G.Program} :
    (tbl m u P).src = m.2.1.F.streams P ∧ (tbl m u P).side = (m.2.1.streams P).2 := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
  have := hs.known
  rw [hk] at this
  rw [(tbl_known hk u).1]
  constructor <;> funext n <;> simp [Table.mix, glue, pick_pick, Func.streams, Vault.streams, this.1, this.2]

/-- The same links match if the history, the MACs, the shown terms and the messages stay. -/
theorem matches_congr (e₁ : m'.2.1.F.hid = m.2.1.F.hid) (e₂ : m'.2.1.side = m.2.1.side) (e₃ : m'.1.known = m.1.known)
    (macs : ∀ rid, (m'.1.tracks rid).map (·.macs) = (m.1.tracks rid).map (·.macs))
    (terms : ∀ rid, (m'.2.1.F.records rid).map (·.terms) = (m.2.1.F.records rid).map (·.terms))
    (sent : m'.1.sent = m.1.sent) (told : m'.1.told = m.1.told) (hist : Γ'.hist = Γ.hist) (u : G.Table) :
    Matches X m' Γ' u ↔ Matches X m Γ u := by
  have key : ∀ {m m' : Mid G} {Γ Γ' : Ghost G}, tbl m' u = tbl m u →
      (∀ rid, (m'.1.tracks rid).map (·.macs) = (m.1.tracks rid).map (·.macs)) →
      (∀ rid, (m'.2.1.F.records rid).map (·.terms) = (m.2.1.F.records rid).map (·.terms)) → m'.1.sent = m.1.sent →
      m'.1.told = m.1.told → Γ'.hist = Γ.hist → Matches X m' Γ' u → Matches X m Γ u := by
    intro m m' Γ Γ' t macs terms sent told hist k i n h hh
    obtain ⟨a, b, c⟩ := k i n h (hist ▸ hh)
    refine ⟨fun T x hT hx => ?_, fun hp B hB y e h1 h2 h3 h4 => ?_, fun hp hs => t ▸ told ▸ c hp hs⟩
    · have := macs h.rid
      rw [hT] at this
      obtain ⟨T', hT', e⟩ := Option.map_eq_some_iff.1 this
      exact t ▸ a T' x hT' (e ▸ hx)
    · have := terms h.rid
      rw [hB] at this
      obtain ⟨B', hB', e'⟩ := Option.map_eq_some_iff.1 this
      have := b hp B' hB' y e h1 h2 h3 h4
      rw [t] at this
      rw [← this]
      cases y <;> simp only [uncut, msg, sent, show B'.terms = B.terms from e']
  have t := tbl_congr e₁ e₂ e₃ u
  exact ⟨key t macs terms sent told hist, key t.symm (fun r => (macs r).symm) (fun r => (terms r).symm) sent.symm told.symm
    hist.symm⟩

end SeedEngine.Proof.Game
