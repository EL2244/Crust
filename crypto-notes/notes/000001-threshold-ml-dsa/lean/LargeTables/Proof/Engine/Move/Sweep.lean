import LargeTables.Proof.Engine.Move.Hits

/-! # A shift of x₀ on all names at which Blind completes -/
noncomputable section
namespace LargeTables.Engine.Move
open Finset Function Classical Common LargeTables.Setting Tests Program SeedEngine
open scoped ENNReal TensorProduct
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {fake : Bool}

variable (C τ) in
/-- The message of j in the state p completes Blind on the name. -/
def Closer (rid : G.Dg) (a : G.H × Past G) : Prop := ∃ S m, ⟨.send a.1 a.2 S, m⟩ ∈ τ ∧ a.2.L.rid = rid ∧ S.Completes C a.1 a.2
variable (C τ) in
def closer (rid : G.Dg) : Option (G.H × Past G) := if h : ∃ a, Closer C τ rid a then some h.choose else none
variable (G) in
abbrev Moves := (ρ : G.Rg) → G.σ → Fin (G.kind ρ).ℓ → G.P ρ
def changeX (x : Moves G) : G.Slotted := fun s ρ => fun | .x₀ t => x ρ s t | _ => 0
variable (C C' z τ fake) in
def part (x : G.Dg → Moves G) (t : G.Table) (rid : G.Dg) : G.Table :=
  (closer C τ rid).elim 0 fun a => nudge C C' z rid a.2.L.prog a.1 fake (changeX (x rid)) t
variable (C C' z τ fake) in
def sweep (x : G.Dg → Moves G) (t : G.Table) : G.Table := ∑ rid, part C C' z τ fake x t rid
variable (C C' X z τ η) in
structure Scene : Prop where
  given : Given G C C' X η
  reach : Reach C C' X z τ
  good : z.Good
  facts : Facts C X z τ
  kept : Kept C z τ
  prior : Prior τ
theorem closer_spec {rid a} (h : closer C τ rid = some a) : Closer C τ rid a := by
  unfold closer at h; split_ifs at h with c; cases h; exact c.choose_spec
theorem closer_none {rid a} (h : closer C τ rid = none) : ¬ Closer C τ rid a := fun c => by simp [closer, show ∃ a, Closer C τ rid a from ⟨a, c⟩] at h
theorem points_apart (F : Facts C X z τ) {rid} {S : Snap G} (B : S.Before z rid) {s : G.Table} (h : s.deal rid = 0) (t : G.Table) :
    S.points C C' fake (t + s) = S.points C C' fake t := by
  funext l
  cases hq : S.runs l with
  | none => simp only [Snap.points, hq, Option.map_none]
  | some q =>
    obtain ⟨q', a, -, e, -⟩ := B l q hq
    obtain ⟨_, _, -, -, -, r⟩ := past_ok F a
    have r' : (q.as C' fake l).rid = rid := by rw [e]; cases fake <;> exact r
    have : (S.table C C' (t + s)).deal rid = (S.table C C' t).deal rid := by funext k; simp [Snap.table, Table.mix, h]
    simp only [Snap.points, hq, Option.map_some, Option.getD_some, Live.points, Live.drafts, r', this]
namespace Scene
variable (h : Scene C C' X z τ η)
include h
/-- The last state of the party that completes Blind. -/
theorem last {rid a} (c : Closer C τ rid a) : ∃ p, z.past rid a.1 = some p ∧ a.2 = p.upto (p.L.levels + 2) ∧ p.L.levels + 2 ≤ p.L.taken ∧
    z.Full C rid (p.L.levels + 2) (p.L.prog.height + 2) := by
  obtain ⟨S, m, he, rfl, c⟩ := c
  obtain ⟨own, B, -⟩ := h.facts.peeks _ he _ _ S rfl
  obtain ⟨p, hp, le, e, -⟩ := B _ _ own
  have lv := (levels_eq h.facts hp B own).1
  have pp : a.2.L.prog = p.L.prog := by rw [e]; rfl
  have tk : a.2.L.taken = p.L.levels + 2 := lv ▸ c.1
  refine ⟨p, hp, tk ▸ e, tk ▸ le, a.2.digest (p.L.prog.height + 2), fun l hl => ?_⟩
  have dg {l q q'} (hq : S.runs l = some q) (hq' : z.past a.2.L.rid l = some q') (le : q.Le q') (k : p.L.levels + 2 ≤ q.L.taken) :
      q'.digest (p.L.prog.height + 2) = q.digest (p.L.prog.height + 2) :=
    le_digest le (by rw [le.prog, ← h.facts.one _ _ _ _ _ hp hq']; exact (pubs_two _).ge.trans (Tests.pubs_mono _ k))
  by_cases lj : l = a.1
  · exact ⟨p, lj ▸ hp, tk ▸ le, dg own hp ⟨le, e⟩ tk.ge⟩
  · obtain ⟨q, b, k, d⟩ := c.2 l hl lj
    obtain ⟨q', b', le', e', -⟩ := B l q b
    exact ⟨q', b', (lv ▸ k).trans le', (dg b b' ⟨le', e'⟩ (lv ▸ k)).trans (pp ▸ d)⟩
theorem unique {rid a b} (c : Closer C τ rid a) (c' : Closer C τ rid b) : a = b := by
  obtain ⟨p, hp, e, -⟩ := h.last c
  obtain ⟨p', hp', e', -⟩ := h.last c'
  obtain ⟨S, m, he, r, c⟩ := c
  obtain ⟨S', m', he', r', c'⟩ := c'
  have := completes_once h.facts h.prior he he' (r.trans r'.symm) c c'
  rw [this] at hp
  cases hp.symm.trans hp'
  exact Prod.ext this (e.trans e'.symm)
theorem closer_eq {rid a} (c : Closer C τ rid a) : closer C τ rid = some a := by
  cases e : closer C τ rid with
  | none => exact absurd c (closer_none e)
  | some b => rw [h.unique c (closer_spec e)]
theorem ready {rid a} (c : Closer C τ rid a) (x : Moves G) : Ready C C' X z τ η rid a.2.L.prog a.1 (changeX x) := by
  obtain ⟨p, hp, e, -⟩ := h.last c
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok h.facts hp
  exact ⟨h.given, h.facts, h.kept, ⟨a.1, p, hp, by rw [e]; rfl⟩, ok.honest, fun _ _ => ⟨0, fun _ => (map_zero _).symm⟩, fun _ _ _ => rfl⟩
variable (x : G.Dg → Moves G) (t : G.Table)
theorem hidden : (sweep C C' z τ fake x t).Hidden C C' := sum_hidden fun rid => by
  unfold part
  cases e : closer C τ rid with
  | none => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | some a => exact (h.ready (closer_spec e) _).hidden
theorem meets (rid : G.Dg) : Meets z rid (sweep C C' z τ fake x t) (part C C' z τ fake x t rid) := by
  refine sum_meets (fun r r' ne => ?_) (fun r => ?_) rid <;> unfold part <;> cases closer C τ r
  exacts [⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩, shiftOf_apart h.facts ne, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
theorem meets_some {rid a} (c : Closer C τ rid a) : Meets z rid (sweep C C' z τ fake x t) (nudge C C' z rid a.2.L.prog a.1 fake (changeX (x rid)) t) := by
  simpa only [part, h.closer_eq c, Option.elim_some] using h.meets (fake := fake) x t rid
theorem meets_none {rid} (c : closer C τ rid = none) : Meets z rid (sweep C C' z τ fake x t) 0 := by
  simpa only [part, c, Option.elim_none] using h.meets (fake := fake) x t rid
theorem sweep_eq {t t' : G.Table} (a : t + sweep C C' z τ fake x t = t' + sweep C C' z τ fake x t') : sweep C C' z τ fake x t = sweep C C' z τ fake x t' := by
  refine sum_congr rfl fun rid _ => ?_
  cases e : closer C τ rid with
  | none => simp only [part, e, Option.elim_none]
  | some c =>
    simp only [part, e, Option.elim_some]
    exact (h.ready (closer_spec e) (x rid)).nudge_eq (h.hidden x t) (h.meets_some x t (closer_spec e)) (h.hidden x t') (h.meets_some x t' (closer_spec e)) a
theorem sweep_inj : Injective fun ω : Omega G => (ω.1 + sweep C C' z τ fake x ω.1, ω.2) := fun ω ω' e => by
  have a : ω.1 + sweep C C' z τ fake x ω.1 = ω'.1 + sweep C C' z τ fake x ω'.1 := congrArg Prod.fst e
  rw [h.sweep_eq x a] at a
  exact Prod.ext (add_right_cancel a) (congrArg Prod.snd e :)
/-- In a snapshot in which all honest parties hold their slices, the shift keeps the fit and moves values off the wires that rows, Y and β read. -/
theorem moved {rid j p} (hp : z.past rid j = some p) {S : Snap G} (B : S.Before z rid) (full : Tests.Full C S p.L.prog.depth) :
    (p.L.prog.FitsOn Cᶜ (S.points C C' fake (t + sweep C C' z τ fake x t)) ↔ p.L.prog.FitsOn Cᶜ (S.points C C' fake t)) ∧
    ∃ d : G.Slotted, (∀ s, Aside (d s)) ∧ (∀ s ρ u, d s ρ (.blind u) = 0) ∧ (∀ s ρ u, d s ρ (.y₀ u) = 0) ∧
      ∀ s, p.L.prog.Same (S.values C C' fake (t + sweep C C' z τ fake x t) s) ((S.values C C' fake t + d) s) := by
  cases e : closer C τ rid with
  | none =>
    have := points_apart (C' := C') (fake := fake) h.facts B (h.meets_none (fake := fake) x t e).deal t
    exact ⟨by rw [this], 0, fun _ => .zero, fun _ _ _ => rfl, fun _ _ _ => rfl, fun s => by simp only [Snap.values, this, add_zero, Same.refl]⟩
  | some a =>
    have r := h.ready (closer_spec e) (x rid)
    have sh := r.shifted (h.hidden (fake := fake) x t) (h.meets_some x t (closer_spec e))
    have pp := r.prog hp
    obtain ⟨_, _, -, -, -, rr⟩ := past_ok h.facts hp
    have sn : z.snap p = z.last rid a.2.L.prog := by rw [← pp, ← rr]; rfl
    have all : ∀ l ∉ C, (z.past rid l).isSome := fun l hl => let ⟨p₁, b, _⟩ := full l hl; let ⟨p₂, b', _⟩ := B l p₁ b; Option.isSome_iff_exists.2 ⟨p₂, b'⟩
    refine ⟨?_, slid a.2.L.prog 0 (drafts C C' z rid a.2.L.prog fake (changeX (x rid)) t), slid_aside, fun _ _ _ => r.slid_blind .., fun _ _ _ => r.slid_y ..,
      fun s => by rw [values_eq h.given h.facts hp B full, values_eq h.given h.facts hp B full, sn, pp]; exact sh.values all s⟩
    rw [pp]
    refine forall_congr' fun ρ => forall_congr' fun w => forall_congr' fun hw => forall_congr' fun hf => ?_
    have fit : (G.kind ρ).Fits Cᶜ ((a.2.L.prog.held w).deg G.f) fun l => a.2.L.prog.moved (drafts C C' z rid a.2.L.prog fake (changeX (x rid)) t l) 0 ρ w := by
      have z0 : (G.kind ρ).Fits Cᶜ ((a.2.L.prog.held w).deg G.f) fun _ => 0 := (Ring.Has.zero ..).fits
      have wd (hd : a.2.L.prog.Drafted w) := let ⟨g, b, c⟩ := ((sh.words.2 ρ).1 w hd).1
        (⟨g, b, fun l _ => c l (mem_univ _)⟩ : (G.kind ρ).Fits Cᶜ _ _)
      cases w
      case prog => simpa only [(drafts_aside _).prog] using z0
      case seed => simpa only [(drafts_aside _).seed] using z0
      case root => exact z0
      case iota => exact z0
      all_goals exact wd ⟨hw, nofun, nofun⟩
    have eq (l) (hl : l ∈ Cᶜ) : S.points C C' fake (t + sweep C C' z τ fake x t) l ρ w = S.points C C' fake t l ρ w +
        a.2.L.prog.moved (drafts C C' z rid a.2.L.prog fake (changeX (x rid)) t l) 0 ρ w := by
      rw [points_eq h.given h.facts hp B full _ _ (mem_compl.1 hl), points_eq h.given h.facts hp B full _ _ (mem_compl.1 hl), sn]
      exact sh.last_points (all l (mem_compl.1 hl)) ρ w (used_of_slice hw)
    obtain ⟨m, fit⟩ := Ring.fits_iff.1 fit
    simp only [Ring.fits_iff]
    exact ⟨fun ⟨_, a⟩ => ⟨_, (a.sub fit).congr (fun l hl => by rw [eq l hl, add_sub_cancel_right]) fun _ => rfl⟩,
      fun ⟨_, a⟩ => ⟨_, (a.add fit).congr (fun l hl => (eq l hl).symm) fun _ => rfl⟩⟩
end Scene

end LargeTables.Engine.Move
