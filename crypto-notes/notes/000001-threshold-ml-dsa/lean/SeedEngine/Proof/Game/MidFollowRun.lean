import SeedEngine.Proof.Game.MidSteps
import SeedEngine.Proof.Game.Sums
/-! A run takes a view: the facts on each run. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

theorem upto_upto (v : G.View) (a b : ℕ) : (v.upto a).upto b = v.upto (min b a) := by simp [View.upto, List.take_take]
theorem upto_len (v : G.View) : v.upto v.len = v := by simp [View.upto, View.len]
theorem len_upto (v : G.View) (r : ℕ) : (v.upto r).len = min r v.len := by simp [View.upto, View.len]
theorem upto_ge {v : G.View} {r : ℕ} (hr : v.len ≤ r) : v.upto r = v := by
  simp only [View.upto, View.len] at *; rw [List.take_of_length_le hr]

/-- The view `v` extends the view of the run by one step. -/
structure Took (h : Past G) (v : G.View) : Prop where
  rid : v.rid = h.rid
  len : v.len = h.v.len + 1
  pre : v.upto h.v.len = h.v

namespace Took
variable {v : G.View} {y : G.Entry} (k : Took h v)
include k

theorem upto {r : ℕ} (hr : r ≤ h.v.len) : v.upto r = h.v.upto r := by
  conv_rhs => rw [← k.pre]
  rw [upto_upto, min_eq_left hr]

theorem label {r : ℕ} (hr : r ≤ h.v.len + 1) : (h.took v y).label r = h.label r :=
  congrArg View.now (k.upto (r := r - 1) (by omega))

theorem at_round {r : ℕ} (hr : r ≤ h.v.len + 1) : (h.took v y).on r = h.on r := by
  have := k.upto (r := r - 1) (by omega)
  simp only [Past.on, Past.took, Past.v] at *
  rw [this]

theorem entry {r : ℕ} (hr : r ≤ h.v.len + 1) : (h.took v y).entry r = h.entry r :=
  update_of_ne (by rw [k.len]; omega) _ _

theorem agree : Agree h.v.len v.seen h.v.seen := by
  have := (Agree.upto v h.v.len).symm
  rwa [k.pre] at this

theorem done {s : G.Sim} {z : G.Spot} (hz : h.P.when z ≤ h.v.len + 1) : Done s (h.took v y) z ↔ Done s h z := by
  unfold Done
  rw [show (h.took v y).P = h.P from rfl, k.label hz]
end Took

/-- The helper's state with a new record, log and drawn stream under one name. -/
def Vault.shift (V : Vault G) (rid : G.Dg) (B : G.Record) (lg : (y : G.Spot) → Option (G.Seen × (ℕ → G.K.Λ) × Spot.V G y))
    (op : Option G.Stream) : Vault G :=
  { V with F := V.F.note rid B, log := update V.log rid lg, opened := update V.opened rid op }

/-- A record with other named values and another flag for the spoil. -/
abbrev renamed (B : G.Record) (e : G.Replies) (k : ℕ) (sp : Prop) : G.Record := { B with named := e, stage := k, spoiled := sp }

/-- A track with another main view, record and spoil. -/
abbrev retracked (T : G.Track) (mv : G.View) (d : Prop) (k : ℕ) (e : G.Replies) (rc : (y : G.Spot) → Option (Spot.V G y))
    (sp : Option (G.Hand × (G.H → G.Priv))) : G.Track :=
  { T with main := mv, doomed := d, stage := k, named := e, record := rc, spoil := sp }

section Frame
variable {rid : G.Dg} {c : G.Copy} {T₀ : G.Track} {B₀ : G.Record} {lg op} {e e' : G.Replies} {k k' : ℕ} {sp d : Prop} {mv : G.View}
  {rc sw}

/-- A run other than the one that takes a view. -/
theorem RunOk.other (w : RunOk X m none j n' h' B T) (ne : (j, n') ≠ (i, n))
    (hrc : ∀ y b, T.record y = some b → rc y = some b)
    (hlg : ∀ y l, m.2.1.log h'.rid y = some l → (m.2.1.shift rid B₀ lg op).log h'.rid y = some l)
    (hsw : sw = none → T.spoil = none)
    (hmain : j ∈ h'.P.preparers → min h'.v.len h'.P.span ≤ k' ∧ (¬ d → h'.v = mv.upto h'.v.len ∧ h'.v.len ≤ mv.len)) :
    RunOk X (pending m.1 i n c T₀, m.2.1.shift rid B₀ lg op, m.2.2) (some (i, n)) j n' h' (renamed B e k sp)
      (retracked T mv d k' e' rc sw) := by
  have ne' : some (i, n) ≠ some (j, n') := fun a => ne (Option.some.inj a).symm
  have runs : (pending m.1 i n c T₀).runs j n' = m.1.runs j n' := by
    simp only [pending, put]
    by_cases a : j = i
    · subst a; rw [update_self, update_of_ne fun b => ne (by rw [b])]
    · rw [update_of_ne a]
  refine ⟨w.honest, w.name, w.salt, w.leads, w.clear, w.tests, w.record, ?_, ?_, w.entries, ?_, w.went, w.car, w.las, w.last,
    w.stands, w.given, w.terms, w.zero, ?_, w.own, ?_, hmain, w.first⟩
  · simpa [ne'] using w.count
  · intro a
    exact w.joined (a.imp_right fun b => absurd b ne')
  · have := w.state
    dsimp only
    rw [runs]
    revert this
    rcases m.1.runs j n' with _ | c | c | _
    exacts [id, id, fun a => ⟨a.1, a.2.1.imp_right fun b => (nomatch b), a.2.2⟩, id]
  · intro hp r h1 h2 h3
    obtain ⟨z, hz, hl⟩ := w.lists hp r h1 h2 h3
    exact ⟨z, hz, fun y a b => ⟨(hl y a b).1, fun q => hrc _ _ ((hl y a b).2 q)⟩⟩
  · intro hp y h1 h2 h3 h4
    obtain ⟨a, b, q⟩ := w.done hp y h1 h2 h3 h4
    refine ⟨fun z => hrc _ _ (a z), fun z z' => ?_, q⟩
    obtain ⟨v, zz, l1, l2⟩ := b z fun p hp => (z' p hp).imp_left hsw
    exact ⟨v, zz, hlg _ _ l1, l2⟩

/-- The run that takes a view. -/
theorem RunOk.took {v : G.View} {y : G.Entry} (w : RunOk X m none i n h B T) (hl : m.1.runs i n = .live (copy h.L))
    (lt : h.v.len < h.P.last) (hy : m.2.1.F.entry i n = some fun _ => y) (leads : Leads X m.2.2.tab h.P h.rid v) (t : Took h v)
    (own : ∀ z, h.P.when z = v.len → h.P.owner z = some i → h.P.reply v.seen z = h.L.sent z)
    (prep : ∀ z, h.P.when z ≠ 0 → h.P.owner z = some i → i ∈ h.P.preparers)
    (test : v.len ≤ h.P.depth → h.P.test v.len (h.P.pub (h.P.replies v.seen))) (clear : i ∈ h.P.preparers → Clear h.P v.seen)
    (hrc : ∀ y b, T.record y = some b → rc y = some b)
    (hlg : ∀ y l, m.2.1.log h.rid y = some l → (m.2.1.shift rid B₀ lg op).log h.rid y = some l)
    (hsw : sw = none → T.spoil = none)
    (hmain : i ∈ h.P.preparers → min v.len h.P.span ≤ k' ∧ (¬ d → v = mv.upto v.len ∧ v.len ≤ mv.len)) :
    RunOk X (pending m.1 i n (copy (h.took v y).L) T₀, m.2.1.shift rid B₀ lg op, m.2.2) (some (i, n)) i n (h.took v y)
      (renamed B e k sp) (retracked T mv d k' e' rc sw) := by
  have st := w.state
  rw [hl] at st
  have s0 : h.sent ≠ 0 := by simpa using st.2.1
  have sent : h.sent = h.v.len + 1 := by simpa [s0] using w.count
  have hr : (h.took v y).rid = h.rid := t.rid
  have hs : (h.took v y).sent = h.sent := rfl
  have hP : (h.took v y).P = h.P := rfl
  have hv : (h.took v y).v = v := rfl
  have runs : (pending m.1 i n (copy (h.took v y).L) T₀).runs i n = .live (copy (h.took v y).L) := by simp [pending, put]
  refine ⟨w.honest, by rw [hr]; exact w.name, w.salt, by rw [hr]; exact leads, clear, ?_, w.record, ?_, fun _ => w.joined (.inl s0),
    ?_, ?_, by rw [hr]; exact w.went, w.car, w.las, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmain, w.first⟩
  · intro r h1 h2 h3
    rw [hv, hP] at *
    rcases Nat.lt_or_ge h.v.len r with a | a
    · obtain rfl : r = v.len := by have := t.len; omega
      rw [upto_len]; exact test h3
    · rw [t.upto a]; exact w.tests r h1 a h3
  · rw [if_pos rfl]
    refine ⟨by rw [hs, hv, t.len, sent], ⟨_, hy, ?_⟩, _, runs⟩
    rw [hs, sent, ← t.len]; exact update_self ..
  · intro r h1 h2
    rw [t.entry (by omega)]; exact w.entries r h1 h2
  · dsimp only
    rw [runs]
    exact ⟨rfl, .inr rfl, by rw [hr]; exact st.2.2⟩
  · rw [hs, hP, t.label (by omega)]; exact w.last
  · intro z h1 h2 h3
    rw [hv, hP] at *
    rw [t.label (by have := t.len; omega)]
    rcases Nat.lt_or_ge h.v.len (h.P.when z) with a | a
    · have e1 : h.P.when z = v.len := by have := t.len; omega
      rw [own z e1 h1, w.last, if_pos ⟨prep z h2 h1, by omega⟩, min_eq_left (by omega), sent, ← t.len, ← e1]
      rfl
    · rw [t.agree.reply a]; exact w.stands z h1 h2 a
  · intro hp r h1 h2 h3
    rw [t.at_round (by omega)]; exact w.given hp r h1 h2 h3
  · intro hp p h1 h2
    have := w.terms hp p h1 h2
    rw [hs, hP, hr]
    split_ifs at this ⊢ with a
    · rw [t.entry (by omega), t.at_round (by omega), t.label (by omega)]; exact this
    · exact this
  · intro hp r z h1 h2 h3 h4
    rw [t.label (by omega)]; exact w.zero hp r z h1 h2 h3 h4
  · intro hp r h1 h2 h3
    obtain ⟨z, hz, hl⟩ := w.lists hp r h1 h2 h3
    rw [t.label (by omega), t.at_round (by omega), hr]
    exact ⟨z, hz, fun y a b => ⟨(hl y a b).1, fun q => hrc _ _ ((hl y a b).2 q)⟩⟩
  · intro p b h1 h2
    obtain ⟨a, q⟩ := w.own p b h1 h2
    rw [hP, t.label (by omega)]; exact ⟨a, q⟩
  · intro hp z h1 h2 h3 h4
    have le : h.P.when z ≤ h.v.len + 1 := by rw [← sent]; exact h2
    obtain ⟨a, b, q⟩ := w.done hp z h1 h2 h3 ((t.done le).1 h4)
    rw [hP, t.at_round le, hr]
    refine ⟨fun z => hrc _ _ (a z), fun z z' => ?_, q⟩
    obtain ⟨v, zz, l1, l2⟩ := b z fun p hp => (z' p hp).imp_left hsw
    exact ⟨v, zz, hlg _ _ l1, l2⟩
end Frame

end SeedEngine.Proof.Game
