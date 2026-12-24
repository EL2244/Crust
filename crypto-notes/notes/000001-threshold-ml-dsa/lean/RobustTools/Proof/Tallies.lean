import RobustTools.Proof.TalliesDefs
import RobustTools.Proof.EntriesForm
import RobustTools.Proof.WordsSpan
/-! Tallies: from true entries to drawn ones, and from the steps on drawn entries to the simulation. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Tallying Entries
open Committing (State Act Hash)
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Tallies
variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f} {s : G.commits.State} {L : G.Log} {κ : G.Key} {j : H} {a : G.Frame}
  {d : G.Own} {θ : G.Key → Prop}

/-- The seats hold the frames and entries of the log. -/
def Tied (s : G.commits.State) (L : G.Log) : Prop :=
  ∀ κ l, (s.seat κ l).map (fun x => (x.frame, x.m)) = (L.made κ l).map fun y => (y.1, y.2.2)
theorem Tied.none (h : Tied s L) {κ l} : s.seat κ l = none ↔ L.made κ l = none := by
  have := congrArg Option.isNone (h κ l)
  simpa [← Option.isNone_iff_eq_none] using this
theorem Tied.others (h : Tied s L) {P} : s.Others κ P j ↔ L.Others κ P j := by simp only [State.Others, Log.Others, ne_eq, h.none]
theorem Tied.entry (h : Tied s L) (κ l) : ((s.seat κ l).map (·.m)).getD 0 = ((L.made κ l).map (·.2.2)).getD 0 := by
  simpa [Function.comp_def] using congrArg (fun o => (o.map Prod.snd).getD 0) (h κ l)
theorem Tied.frame (h : Tied s L) {p : H → G.Frame → Prop} :
    (∃ l x, s.seat κ l = some x ∧ p l x.frame) ↔ ∃ l y, L.made κ l = some y ∧ p l y.1 := by
  refine exists_congr fun l => ?_
  have := h κ l
  cases e : s.seat κ l <;> cases e' : L.made κ l <;> simp_all
theorem Tied.total (h : Tied s L) (neat : Neat L) (fair : Fair L κ j a) : s.total κ a.P j = L.total κ (·.2) := by
  rw [State.total, sum_subset (subset_univ _) fun l _ no => ?_]
  · exact sum_congr rfl fun l _ => h.entry κ l
  · rw [h.entry]
    cases e : L.made κ l with
    | none => rfl
    | some y =>
      refine absurd (mem_erase.2 ⟨fun e' => ?_, fair.same _ _ e ▸ (neat _ _ _ e).1⟩) no
      simp [e', fair.new] at e
theorem Tied.sum (h : Tied s L) {b c} (done : L.Done κ b c) : s.sum κ b = some (L.total κ (·.2)) := by
  obtain ⟨j, y, e, hb, -, all⟩ := done
  rw [State.sum, if_pos ((h.frame (p := fun l a => a.blind = b ∧ s.Others κ a.P l)).2 ⟨j, y, e, hb, h.others.2 all⟩)]
  exact congrArg some (sum_congr rfl fun l _ => h.entry κ l)
theorem Tied.put (h : Tied s L) {x x' : G.commits.Seat} (e : s.seat κ j = some x) (e₁ : x'.frame = x.frame) (e₂ : x'.m = x.m) :
    Tied (s.put κ j x') L := fun κ' l => by
  rw [← h κ' l]
  by_cases c : κ' = κ
  · subst c
    by_cases c' : l = j
    · subst c'; simp [State.put, e, e₁, e₂]
    · simp [State.put, c']
  · simp [State.put, c]
theorem Tied.commit (h : Tied s L) {x : G.commits.Seat} (e₁ : x.frame = a) : Tied (s.put κ j x) (note L κ j a d x.m) := fun κ' l => by
  by_cases c : κ' = κ
  · subst c
    by_cases c' : l = j
    · subst c'; simp [State.put, note, e₁]
    · simpa [State.put, note, c'] using h κ' l
  · simpa [State.put, note, c] using h κ' l

/-- Whether a commit fixes the honest sum, as the simulation notes it. -/
abbrev tightly (L : G.Log) (κ : G.Key) (j : H) (a : G.Frame) (d : G.Own) : Prop := L.Others κ a.P j ∧ (L.goal κ a d).Tight a.rings
variable (strict : Prop) (tight : G.Log → G.Key → H → G.Frame → G.Own → Prop)
/-- The steps on simulated entries, as one host. -/
abbrev whole := under (hash G) (steps ideal tight strict)
/-- The same as a caller of the steps on drawn entries. -/
abbrev layered := under (under (hash G) (Committing.steps (S := G.commits) strict)) wrap
/-- The states agree, up to entries in the log and, where no test is strict, up to the marks on keys. -/
def Rel (u : (G.commits.State × G.Log) × Tb G) (v : G.Log × G.commits.State × Tb G) : Prop :=
  v.2.2 = u.2 ∧ v.1 = blank u.1.2 ∧ Tied u.1.1 u.1.2 ∧ Neat u.1.2 ∧ ∃ θ, v.2.1 = { u.1.1 with tight := θ } ∧ (strict → θ = u.1.1.tight)
variable {strict tight}

theorem whole_foul (x : G.commits.Act G.Own) (u) (h : u.1.2.foul ∨ ∃ κ j a d, x = .commit κ j a d ∧ u.1.1.Open κ j a ∧ u.1.2.Fouls κ j a) :
    ∀ r ∈ (whole strict tight x u).support, r.2.1.2.foul := by
  obtain ⟨⟨s, L⟩, T⟩ := u
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x <;> simp only [steps] at hy
  case commit κ j a d =>
    split_ifs at hy with o
    · obtain ⟨z, hz, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨z', -, hy⟩ := mem_lawWith_seq.1 hy
      obtain rfl := mem_lawWith_pure.1 hy
      obtain ⟨u, -, e⟩ := (PMF.mem_support_map_iff ..).1 (mem_lawWith_sample.1 hz).1
      rw [← e]
      exact h.imp id fun ⟨_, _, _, _, e, _, c⟩ => by cases e; exact c
    · obtain rfl := mem_lawWith_pure.1 hy
      exact h.elim id fun ⟨_, _, _, _, e, c, _⟩ => by cases e; exact absurd c o
  all_goals replace h : L.foul := h.elim id fun ⟨_, _, _, _, e, _⟩ => by cases e
  case free b =>
    obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hy
    exact stay (.open b) L h _ (mem_lawWith_sample.1 hz).1
  all_goals first | (obtain rfl := mem_lawWith_pure.1 hy; exact h) | (obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy; exact h)

theorem layered_foul (x : G.commits.Act G.Own) (v) (h : v.1.foul ∨ ∃ κ j a d, x = .commit κ j a d ∧
    (j ∈ a.P \ G.corrupt ∧ v.1.made κ j = none ∧ a.rings.Nonempty) ∧ v.1.Fouls κ j a) :
    ∀ r ∈ (layered strict x v).support, r.2.1.foul := by
  obtain ⟨L, s⟩ := v
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  cases x <;> simp only [wrap] at hy
  case commit κ j a d =>
    split_ifs at hy with o
    · obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy
      exact h.imp id fun ⟨_, _, _, _, e, _, c⟩ => by cases e; exact c
    · obtain rfl := mem_lawWith_pure.1 hy
      exact h.elim id fun ⟨_, _, _, _, e, c, _⟩ => by cases e; exact absurd c o
  all_goals replace h : L.foul := h.elim id fun ⟨_, _, _, _, e, _⟩ => by cases e
  case free b =>
    obtain ⟨z, -, hy⟩ := mem_lawWith_seq.1 hy
    have := (mem_lawWith_sample.1 hy).1
    simp only [opens] at this
    split at this
    · rw [(PMF.mem_support_pure_iff ..).1 this]; exact h
    · obtain ⟨β, -, e⟩ := (PMF.mem_support_map_iff ..).1 this
      rw [← e]; exact h
  all_goals obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hy; exact h

theorem layered_ask (x : G.commits.Act G.commits.Goal) {β : Type} (g : x.Ans (G.Key → Option G.Entry) → β) (t : G.commits.State × Tb G) :
    lawWith (under (hash G) (Committing.steps (S := G.commits) strict)) (g <$> ask x) t =
      (lawWith (hash G) (Committing.steps strict x t.1) t.2).map fun r => (g r.1.1, r.1.2, r.2) := by
  rw [lawWith_map, ask, lawWith_call, under, PMF.map_comp]; rfl

/-- A call with no foul has one outcome in both hosts. -/
theorem joint (ok : G.Ok) (ht : strict → tight = tightly) (x : G.commits.Act G.Own) (u v) (h : Rel strict u v)
    (fair : ∀ κ j a d, x = .commit κ j a d → u.1.1.Open κ j a → ¬ u.1.2.Fouls κ j a) :
    Joint (fun r r' => r.1 = r'.1 ∧ Rel strict r.2 r'.2) (whole strict tight x u) (layered strict x v) := by
  obtain ⟨⟨s, L⟩, T⟩ := u
  obtain ⟨L', s', T'⟩ := v
  obtain ⟨e₁, e₂, tied, neat, θ, e₃, hθ⟩ := h
  dsimp only at e₁ e₂ e₃ tied neat hθ fair
  subst e₁ e₂ e₃
  cases x <;> simp only [whole, layered, under, steps, wrap]
  case hash z =>
    refine ⟨_, hash G z T', fun y => (y.1, (s, L), y.2), fun y => (y.1, blank L, { s with tight := θ }, y.2), ?_, ?_, fun y => ⟨rfl, rfl, rfl, tied, neat, θ, rfl, hθ⟩⟩
    · rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · rw [layered_ask (.hash z), Committing.steps, lawWith_map, lawWith_call, PMF.map_comp, PMF.map_comp]; rfl
  case commit κ j a d =>
    by_cases o : s.Open κ j a
    · have fr := fair_of (fair κ j a d rfl o)
      let m (u : G.Entry) := (L.goal κ a d).entry a.rings (L.Others κ a.P j) (L.total κ (·.2)) u
      refine ⟨G.Entry × G.Salt × G.Dg × Tb G, (unif G.Entry).bind fun u => (unif G.Salt).bind fun z =>
        (hash G (.commit κ j (m u) z) T').map fun y => (u, z, y),
        fun y => (some y.2.2.1, (State.put { s with tight := update s.tight κ (tight L κ j a d) } κ j ⟨a, m y.1, y.2.1, none, False, False, False⟩,
          note L κ j a d (m y.1)), y.2.2.2),
        fun y => (some y.2.2.1, note (blank L) κ j a d 0, State.put { s with tight := update θ κ (tightly L κ j a d) } κ j
          ⟨a, m y.1, y.2.1, none, False, False, False⟩, y.2.2.2), ext_mean fun g => ?_, ext_mean fun g => ?_,
        fun y => ⟨rfl, rfl, (blank_note _).symm, Tied.commit (s := { s with tight := _ }) tied rfl, neat_note neat fr _, _, rfl,
          fun c => by rw [hθ c, ht c]; rfl⟩⟩
      · simp only [if_pos o, ideal, State.commitTo, mean_map, mean_bind, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure,
          lawWith_call]
        rfl
      · have c : State.Open { s with tight := θ } κ j a ∧ ¬ State.Split { s with tight := θ } κ a ∧ Committing.Goal.Ok (L.goal κ a d) :=
          ⟨o, fun c => by
            obtain ⟨l, y, e, ne⟩ := (tied.frame (p := fun _ a' => a' ≠ a)).1 c
            exact ne (fr.same _ _ e), goal_ok ok⟩
        have e₁ : State.Others { s with tight := θ } κ a.P j = L.Others κ a.P j := propext tied.others
        have e₂ : State.total { s with tight := θ } κ a.P j = L.total κ (·.2) := tied.total neat fr
        rw [if_pos ⟨o.1, blank_none.2 fr.new, o.2.2⟩, blank_goal, layered_ask (.commit κ j a _)]
        simp only [Committing.steps, if_pos c, State.draw, e₁, e₂, State.commitTo, mean_map, mean_bind, mean_lawWith_seq,
          mean_lawWith_sample, mean_lawWith_pure, lawWith_call]
        rfl
    · rw [if_neg o, if_neg fun c => o ⟨c.1, tied.none.2 (blank_none.1 c.2.1), c.2.2⟩]
      exact ⟨Unit, .pure (), fun _ => (none, (s, L), T'), fun _ => (none, blank L, { s with tight := θ }, T'), by simp [PMF.pure_map],
        by simp [PMF.pure_map], fun _ => ⟨rfl, rfl, rfl, tied, neat, θ, rfl, hθ⟩⟩
  case root κ j ρ =>
    refine ⟨Unit, .pure (), fun _ => ((s.reveal κ j ρ).1, ((s.reveal κ j ρ).2, L), T'),
      fun _ => ((s.reveal κ j ρ).1, blank L, { (s.reveal κ j ρ).2 with tight := θ }, T'), by simp [PMF.pure_map], ?_, fun _ => ?_⟩
    · rw [layered_ask (.root κ j ρ)]
      simp only [Committing.steps, lawWith_pure, PMF.pure_map, State.reveal]
      split <;> [split_ifs; skip] <;> rfl
    · refine ⟨rfl, rfl, rfl, ?_, neat, θ, rfl, fun c => (hθ c).trans ?_⟩ <;> simp only [State.reveal] <;> split <;> [split_ifs; skip; split_ifs; skip]
      exacts [by rename_i e _; exact tied.put e rfl rfl, tied, tied, rfl, rfl, rfl]
  case give κ j =>
    refine ⟨Unit, .pure (), fun _ => ((s.give κ j).1, ((s.give κ j).2, L), T'),
      fun _ => ((s.give κ j).1, blank L, { (s.give κ j).2 with tight := θ }, T'), by simp [PMF.pure_map], ?_, fun _ => ?_⟩
    · rw [layered_ask (.give κ j)]
      simp only [Committing.steps, lawWith_pure, PMF.pure_map, State.give]
      split <;> [split_ifs; skip] <;> rfl
    · refine ⟨rfl, rfl, rfl, ?_, neat, θ, rfl, fun c => (hθ c).trans ?_⟩ <;> simp only [State.give] <;> split <;> [split_ifs; skip; split_ifs; skip]
      exacts [by rename_i e _; exact tied.put e rfl rfl, tied, tied, rfl, rfl, rfl]
  case list κ j E =>
    have still : Joint (fun (r : Option Prop × (G.commits.State × G.Log) × Tb G) (r' : Option Prop × G.Log × G.commits.State × Tb G) =>
        r.1 = r'.1 ∧ Rel strict r.2 r'.2) (.pure (none, (s, L), T')) (.pure (none, blank L, { s with tight := θ }, T')) :=
      ⟨Unit, .pure (), fun _ => (none, (s, L), T'), fun _ => (none, blank L, { s with tight := θ }, T'), by rw [PMF.pure_map],
        by rw [PMF.pure_map], fun _ => ⟨rfl, rfl, rfl, tied, neat, θ, rfl, hθ⟩⟩
    rw [layered_ask (.list κ j E), lawWith_map]
    simp only [Committing.steps, State.test]
    split
    · rename_i x e
      split
      · rename_i ρ _
        split_ifs
        · have may : (strict → State.May { s with tight := θ } κ x) = (strict → s.May κ x) :=
            propext (imp_congr_right fun c => by rw [hθ c])
          refine ⟨_, lawWith (hash G) (Committing.fits κ x.frame ρ (update E j (x.m, x.salt))) T',
            fun y => (some (y.1 ∧ (strict → s.May κ x)), (s.put κ j { x with listed := True }, L), y.2),
            fun y => (some (y.1 ∧ (strict → s.May κ x)), blank L, { s.put κ j { x with listed := True } with tight := θ }, y.2), ?_, ?_,
            fun y => ⟨rfl, rfl, rfl, tied.put e rfl rfl, neat, θ, rfl, hθ⟩⟩
          · simp only [lawWith_map, PMF.map_comp]; rfl
          · simp only [lawWith_map, PMF.map_comp, may]; rfl
        · simpa only [lawWith_pure, PMF.pure_map] using still
      · simpa only [lawWith_pure, PMF.pure_map] using still
    · simpa only [lawWith_pure, PMF.pure_map] using still
  case free b =>
    have same : opens (blank L) b (fun κ => State.sum { s with tight := θ } κ b) = (ideal (.open b) L).map fun y => (y.1, blank y.2) := by
      rcases (L.shown b).eq_none_or_eq_some.symm with ⟨β, sh⟩ | sh <;>
        simp only [opens, ideal, show (blank L).shown = L.shown from rfl, sh]
      · rw [PMF.pure_map]
      · rw [PMF.map_comp]
        congr 2
        funext β
        refine propext (forall₂_congr fun κ c => blank_done.imp .rfl |>.trans (imp_congr_right fun done => ?_))
        rw [show State.sum { s with tight := θ } κ b = _ from tied.sum done, Option.getD_some, total_sub, total_apply,
          blank_total (fun y => y.t c)]
        simp only [fun i => blank_total (L := L) (κ := κ) fun y => y.e c i]
    have keep : ∀ y ∈ (ideal (.open b) L).support, y.2.made = L.made := fun y hy => by
      simp only [ideal] at hy
      split at hy
      · rw [(PMF.mem_support_pure_iff ..).1 hy]
      · obtain ⟨β, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl
    refine ⟨G.Blinds × G.Log, ideal (.open b) L,
      fun y => (y.1, ({ s with freed := update s.freed b True }, { y.2 with made := L.made }), T'),
      fun y => (y.1, blank { y.2 with made := L.made }, { s with tight := θ, freed := update s.freed b True }, T'),
      ext_mean fun g => ?_, ext_mean fun g => ?_, fun y => ⟨rfl, rfl, rfl, tied, neat, θ, rfl, hθ⟩⟩
    · simp only [mean_map, mean_lawWith_map, mean_lawWith_sample]
      exact mean_congr _ fun y hy => by rw [← keep y hy]
    · simp only [mean_map, mean_lawWith_seq, ask, lawWith_call, under, Committing.steps, mean_lawWith_pure, mean_lawWith_sample, same]
      exact mean_congr _ fun y hy => by rw [← keep y hy]

theorem Rel.foul {u : (G.commits.State × G.Log) × Tb G} {v} (h : Rel strict u v) : v.1.foul ↔ u.1.2.foul := by rw [h.2.1]; rfl

theorem down (ok : G.Ok) (ht : strict → tight = tightly) (x : G.commits.Act G.Own) (u v) (h : Rel strict u v) :
    Coupled (fun r r' => r'.2.1.foul ∨ (r.1 = r'.1 ∧ Rel strict r.2 r'.2)) 1 0 (whole strict tight x u) (layered strict x v) := by
  by_cases c : ∃ κ j a d, x = .commit κ j a d ∧ u.1.1.Open κ j a ∧ u.1.2.Fouls κ j a
  · obtain ⟨κ, j, a, d, e, o, c⟩ := c
    refine .of_forall _ fun r hr _ => .inl (layered_foul x v (.inr ⟨κ, j, a, d, e, ?_⟩) r hr)
    rw [h.2.1]
    exact ⟨⟨o.1, blank_none.2 (h.2.2.1.none.1 o.2.1), o.2.2⟩, blank_fouls.2 c⟩
  · exact (joint ok ht x u v h fun κ j a d e o n => c ⟨κ, j, a, d, e, o, n⟩).left.mono (fun _ _ => .inr) le_rfl le_rfl

theorem up (ok : G.Ok) (ht : strict → tight = tightly) (x : G.commits.Act G.Own) (v u) (h : Rel strict u v) :
    Coupled (fun r' r => r.2.1.2.foul ∨ (r'.1 = r.1 ∧ Rel strict r.2 r'.2)) 1 0 (layered strict x v) (whole strict tight x u) := by
  by_cases c : ∃ κ j a d, x = .commit κ j a d ∧ u.1.1.Open κ j a ∧ u.1.2.Fouls κ j a
  · exact .of_forall _ fun r hr _ => .inl (whole_foul x u (.inr c) r hr)
  · exact (joint ok ht x u v h fun κ j a d e o n => c ⟨κ, j, a, d, e, o, n⟩).right.mono (fun _ _ e => .inr ⟨e.1.symm, e.2⟩) le_rfl le_rfl

theorem first : Rel (G := G) strict ((.start _, .start), fun _ => none) (.start, .start _, fun _ => none) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ e => (by cases e), _, rfl, fun _ => rfl⟩

theorem mean_oracle {α σ : Type} {Q : Type} {R : Q → Type} (k : (x : Q) → σ → G.commits.Code (R x × σ)) (p : Prog Q R α) (s : σ)
    (φ : α × σ → ℝ≥0∞) : mean (G.commits.oracle.law (p.serve k s)) φ =
      mean (lawWith (under (hash G) k) p (s, fun _ => none)) fun r => φ (r.1, r.2.1) := by
  rw [Env.mean_law]
  exact (mean_pure _ _).trans (mean_lawWith_serve ..)
end Tallies
open Tallies

theorem entryForm : EntryForm := entryForm_of wordForm
theorem knownOffset : KnownOffset := by
  intro H K S I _ _ _ _ π T f d s₁ C P U F b Δ Δ₀ r hC hF t
  refine ⟨fun l hl => ?_, fun hd hΔ zero => ?_⟩
  · have w : word T P {s₁} (only F r) l = 0 := sum_eq_zero fun V hV => by
      have : V ∉ F := fun h => (mem_filter.1 hV).2 (hF V h hl)
      simp [wordPiece, only, this]
    rw [(entryForm H K S I π T f d s₁ C P U F b Δ Δ₀ r).1 l, w]
    simp [t, factor, π.phi_mem _ (hC hl)]
  · have := ((entryForm H K S I π T f d s₁ C P U F (fun i => update (b i) U 0) Δ Δ₀ (only Fᶜ r)).2 hd hΔ).2
    simp only [zero, mul_zero, sum_const_zero] at this
    rw [eq_neg_iff_add_eq_zero, inter_comm, add_comm, sum_inter_add_sum_sdiff]
    exact this
theorem entries : Entries := entries_of wordForm wordSpan

theorem tallies_of (commits : Commits) : Tallies := fun H _ f G ok α A n hn F hF => by
  let F' (y : α × G.Log) : ℝ≥0∞ := if y.2.foul then 1 else F y.1
  have hF' (y) : F' y ≤ 1 := by unfold F'; split_ifs; exacts [le_rfl, hF _]
  have h₁ := entries H f G ok _ (A.serve outer (.start _, fun _ => none)) (fun r => F r.1) fun _ => hF _
  have h₂ := until_foul (fun x v b => layered_foul x v (.inl b)) (down (strict := False) (tight := fun _ _ _ _ _ => True) ok False.elim)
    A first (fun r => F' (r.1, r.2.1.2)) (fun r => F' (r.1, r.2.1)) (fun _ => hF' _) fun r r' e => e.elim
      (fun b => (hF' _).trans_eq (if_pos b).symm) fun e => by simp only [F', e.1, e.2.foul, le_rfl]
  have h₃ := commits H G.commits _ (A.serve wrap .start) n (wrap_bound hn _) F' hF'
  have h₄ := until_foul (Rel := fun v u => Rel True u v) (fun x u b => whole_foul x u (.inl b)) (up (tight := tightly) ok fun _ => rfl)
    A first (fun r => F' (r.1, r.2.1)) (fun r => F' (r.1, r.2.1.2)) (fun _ => hF' _) fun r' r e => e.elim
      (fun b => (hF' _).trans_eq (if_pos b).symm) fun e => by simp only [F', e.1, e.2.foul, le_rfl]
  rw [one_mul, add_zero] at h₂ h₄
  rw [mean_oracle, mean_oracle, mean_lawWith_serve, mean_lawWith_serve] at h₃
  rw [add_zero, mean_outer ideal A _ _ _ fun a L => F' (a, L)] at h₁
  rw [simulated, mean_oracle]
  refine le_trans (le_of_eq ?_) (h₁.trans (h₂.trans (h₃.trans (add_le_add_left h₄ _))))
  rw [played, mean_bind, mean_bind]
  refine mean_congr _ fun w _ => ?_
  rw [mean_map, mean_oracle, fixed_eq_lawWith, mean_map]
  exact (mean_outer (fun x _ => .pure (real w x, ())) A _ () _ fun a _ => F a).symm

end RobustTools.Proof
