import LargeTables.Proof.Engine.Swap.Unique
import LargeTables.Proof.Engine.Swap.Closer
import LargeTables.Proof.Engine.Swap.Law
import LargeTables.Proof.Engine.Shift.Tool
import LargeTables.Proof.Engine.Move.Given

/-! The map from real tables to the simulator's, for fixed hidden values of the functionality. It is one to one. -/
noncomputable section
namespace LargeTables.Engine.Swap
open Finset Function Classical Common LargeTables.Setting Program Tests
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {η : ℝ} {z : Pub G} {τ : Log G}

variable (C C' X η z τ) in
structure Ctx : Prop where
  g : Given G C C' X η
  hF : StepFacts
  reach : Reach C C' X z τ
  good : z.Good
  F : Facts C X z τ
  K : Kept C z τ
  prior : Move.Prior τ
  giv : Move.Givens C' z τ
  fits : ∀ (Pr : G.Program) ρ x, (G.kind ρ).Fits univ ((Pr.shape ρ x).deg G.f) (z.given Pr ρ x)
variable (C' z) in
def gap (Pr : G.Program) (j : G.H) : Givens G := fun ρ x => (G.kind ρ).fill (Pr.shape ρ x).used C' 0 (z.given Pr ρ x) j - z.given Pr ρ x j
variable (C' z) in
def drop (rid : G.Dg) (j : G.H) : G.Priv := if j ∈ C' then 0 else -((z.past rid j).map (·.L.priv)).getD 0
variable (z) in
def progOf (rid : G.Dg) : Option G.Program := if h : ∃ p, ∃ j, z.past rid j = some p then some h.choose.L.prog else none
variable (z) in
def viewOf (rid : G.Dg) (Pr : G.Program) : Option G.Seen :=
  if ∃ p : Past G, (∃ j, z.past rid j = some p) ∧ Pr.depth + 1 + Pr.height + 1 ≤ p.L.taken then some (z.view rid (Pr.depth + 1 + Pr.height + 1)).1 else none
variable (C C' z) in
abbrev baseAt (r : G.Dg → G.Vals) (t : G.Table) (rid : G.Dg) (Pr : G.Program) : G.H → G.Drafts :=
  base C C' Pr ((z.last rid Pr).points C C' false t) (gap C' z Pr) (drop C' z rid) (pick Pr (r rid)) (viewOf z rid Pr)
namespace Ctx
variable (c : Ctx C C' X η z τ) (r : G.Dg → G.Vals) (t : G.Table)
/-- The new points, as old points and their change. -/
abbrev fresh (_ : Ctx C C' X η z τ) (r : G.Dg → G.Vals) (t : G.Table) (rid : G.Dg) (Pr : G.Program) (l : G.H) : G.Pts := (z.last rid Pr).points C C' false t l +
  Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' false t) (baseAt C C' z r t rid Pr) (gap C' z Pr) l) (gap C' z Pr l)
def part (rid : G.Dg) : G.Table := ((progOf z rid).map fun Pr => shiftOf C C' z rid Pr ((z.last rid Pr).points C C' false t) (baseAt C C' z r t rid Pr)
  (gap C' z Pr) (drop C' z rid) (closer τ c.g rid)).getD 0
def map (ω : Omega G) : Omega G := (ω.1 + ∑ rid, c.part r ω.1 rid, ω.2)
variable {rid : G.Dg} {j : G.H} {p : Past G}
include c
theorem prog_eq (hp : z.past rid j = some p) : progOf z rid = some p.L.prog := by
  have h : ∃ p, ∃ j, z.past rid j = some p := ⟨p, j, hp⟩
  obtain ⟨l, hl⟩ := h.choose_spec
  rw [progOf, dif_pos h, c.F.one rid l j _ p hl hp]
omit c in
theorem prog_some {Pr} (h : progOf z rid = some Pr) : ∃ j p, z.past rid j = some p ∧ p.L.prog = Pr := by
  unfold progOf at h; split_ifs at h with e
  obtain ⟨l, hl⟩ := e.choose_spec
  exact ⟨l, _, hl, Option.some.inj h⟩
/-- The view of the base change is that of a run that has sent Open. -/
theorem view_run (hp : z.past rid j = some p) {w} (h : viewOf z rid p.L.prog = some w) :
    ∃ l q, z.past rid l = some q ∧ p.L.levels + 1 ≤ q.L.taken ∧ w = q.L.seen := by
  unfold viewOf at h; split_ifs at h with e
  obtain ⟨⟨l, hl⟩, k⟩ := e.choose_spec
  exact ⟨l, _, hl, k, by rw [← Option.some.inj h, Pub.view, dif_pos e]⟩
theorem data (hp : z.past rid j = some p) : Data C C' p.L.prog (gap C' z p.L.prog) (drop C' z rid) (pick p.L.prog (r rid)) (viewOf z rid p.L.prog) where
  ok := c.g.ok
  good := good_of c.g c.F hp
  sub := c.g.sub
  card := c.g.card
  zero l hl := ⟨if_pos hl, by funext ρ x; simp [gap, Ring.fill_mem _ _ _ hl]⟩
  given ρ x := by
    obtain ⟨m, -, h⟩ := (G.kind ρ).has_fill (p.L.prog.shape ρ x).used C' 0 (z.given p.L.prog ρ x) univ
    obtain ⟨m', h'⟩ := Ring.fits_iff.1 (c.fits p.L.prog ρ x)
    rw [c.g.card] at h
    exact (h.sub h').fits
  piece := pick_mem _ _
  clear w hw ρ hρ i hi := by
    obtain ⟨l, q, hq, k, rfl⟩ := c.view_run hp hw
    obtain ⟨_, _, -, -, ok, -⟩ := past_ok c.F hq
    have one := c.F.one rid l j q p hq hp
    have := length_le_height hρ
    refine ok.clear ρ (one ▸ hρ) i (one ▸ hi) ?_
    rw [ok.shape.2.1, one]
    exact lt_of_lt_of_le (by omega) ((pubs_one _).ge.trans (pubs_mono _ k))
theorem part_eq (hp : z.past rid j = some p) : c.part r t rid = shiftOf C C' z rid p.L.prog ((z.last rid p.L.prog).points C C' false t)
    (baseAt C C' z r t rid p.L.prog) (gap C' z p.L.prog) (drop C' z rid) (closer τ c.g rid) := by simp only [part, c.prog_eq hp, Option.map_some, Option.getD_some]
theorem part_cases (rid : G.Dg) : (c.part r t rid = 0 ∧ ∀ t', c.part r t' rid = 0) ∨ ∃ j p, z.past rid j = some p := by
  cases h : progOf z rid with
  | none => exact .inl ⟨by simp [part, h], fun _ => by simp [part, h]⟩
  | some Pr => obtain ⟨j, p, a, -⟩ := prog_some h; exact .inr ⟨j, p, a⟩
theorem shifted (hp : z.past rid j = some p) : Shifted C C' X η z τ rid p.L.prog false true t (∑ rid, c.part r t rid) (baseAt C C' z r t rid p.L.prog)
    (gap C' z p.L.prog) (drop C' z rid) (closer τ c.g rid) where
  given := c.g
  facts := c.F
  kept := c.K
  named := ⟨j, p, hp, rfl⟩
  honest := closer_honest c.g c.F rid
  base := base_base (c.data r hp)
  modes l q hq := by
    have one := c.F.one rid l j q p hq hp
    have hq' : z.past rid l = some q := hq
    refine ⟨by by_cases h : l ∈ C' <;> simp [Past.as, drop, h, hq'], ?_⟩
    funext ρ x
    simp [Past.as, gap, c.giv.given rid l q hq, c.giv.fake rid l q hq, one]
  hidden := sum_hidden fun n => by
    rcases c.part_cases r t n with h | ⟨l, q, hq⟩
    · rw [h.1]; exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [c.part_eq r t hq]; exact shiftOf_hidden c.g c.F ⟨l, q, hq, rfl⟩ (base_base (c.data r hq)) (closer_honest c.g c.F n)
  meets := by
    rw [← c.part_eq r t hp]
    refine sum_meets (fun n n' ne => ?_) (fun n => ?_) rid <;> rcases c.part_cases r t n with h | ⟨l, q, hq⟩
    · rw [h.1]; exact ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩
    · rw [c.part_eq r t hq]; exact shiftOf_apart c.F ne
    · rw [h.1]; exact ⟨rfl, rfl⟩
    · rw [c.part_eq r t hq]; exact ⟨rfl, rfl⟩
/-- The new points in the last state. -/
theorem points (hp : z.past rid j = some p) {l q} (hq : z.past rid l = some q) : let Pr := p.L.prog
    Pr.Same ((z.last rid Pr).points C C' true (t + ∑ rid, c.part r t rid) l) ((z.last rid Pr).points C C' false t l +
      Pr.moved (full C C' z rid Pr ((z.last rid Pr).points C C' false t) (baseAt C C' z r t rid Pr) (gap C' z Pr) l) (gap C' z Pr l)) := by
  have := (c.shifted r t hp).points hq q.L.taken
  obtain ⟨_, _, -, -, ok, -⟩ := past_ok c.F hq
  rw [← ok.shape.1] at this
  simpa only [Snap.points, Pub.last, hq, Option.map_some, Option.getD_some] using this
theorem map_inj : Injective (c.map r) := fun ω ω' e => by
  obtain ⟨a, b⟩ := Prod.ext_iff.1 e
  simp only [map] at a b
  suffices ∀ rid, c.part r ω.1 rid = c.part r ω'.1 rid by
    simp only [this] at a; exact Prod.ext (add_right_cancel a) b
  intro rid
  rcases c.part_cases r ω.1 rid with h | ⟨j, p, hp⟩
  · rw [h.1, h.2]
  have key (l) : (z.last rid p.L.prog).points C C' false ω.1 l = (z.last rid p.L.prog).points C C' false ω'.1 l ∨
      p.L.prog.Same (c.fresh r ω.1 rid p.L.prog l) (c.fresh r ω'.1 rid p.L.prog l) := by
    cases hq : z.past rid l with
    | none => left; simp only [Snap.points, Pub.last, hq, Option.map_none]
    | some q => exact .inr fun ρ x u => (c.points r ω.1 hp hq ρ x u).symm.trans (by rw [a]; exact c.points r ω'.1 hp hq ρ x u)
  have eb : baseAt C C' z r ω.1 rid p.L.prog = baseAt C C' z r ω'.1 rid p.L.prog := base_unique (c.data r hp) fun l _ => (key l).imp_right fun h ρ x u => by
    have := h ρ x (by cases x <;> first | trivial | exact u.elim | exact u.1 | simp [Used, Program.slice, isSome_of_liftRound u.1])
    cases x <;> first | exact u.elim | exact this
  rw [c.part_eq r _ hp, c.part_eq r _ hp, ← eb]
  refine (shiftOf_congr (good_of c.g c.F hp) (fun l ρ => ⟨((base_base (c.data r hp)).clean l ρ).1, ((base_base (c.data r hp)).clean l ρ).2.1⟩) fun l _ => ?_).2
  have := key l
  simp only [fresh] at this
  rwa [← eb] at this
end Ctx
end LargeTables.Engine.Swap
