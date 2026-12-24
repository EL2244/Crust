import LargeTables.Proof.Engine.Tests.Basic
import LargeTables.Proof.Rings.Error

/-! What passed tests leave in a good state and its log, and snapshots against the last state. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)

def snapOf : Peek G → Snap G | .send _ _ S | .test _ _ S _ | .first _ S _ | .result _ _ S _ => S
/-- A run has passed an echo or a list only after all other honest parties have sent it under its digest. -/
def Tight (S : Snap G) : Prop := ∀ l, ∀ q ∈ S.runs l,
  (q.L.levels < q.L.taken → S.Others C l q q.L.levels (q.L.prog.height + 1)) ∧
  (q.L.levels + 1 < q.L.taken → S.Others C l q (q.L.levels + 1) (q.L.prog.height + 1)) ∧
  (q.L.levels + 3 < q.L.taken → S.Others C l q (q.L.levels + 3) (q.L.prog.height + 3))
structure Kept (z : Pub G) (τ : Log G) : Prop where
  tight : ∀ e ∈ τ, Tight C (snapOf e.1)
  form : ∀ rid j p, z.past rid j = some p → p.L.levels + 1 < p.L.taken → ∃ S sum y o, ∃ b : Prop, b ∧
    ⟨.test j (p.upto (p.L.levels + 1)) S (.form sum y o), b⟩ ∈ τ ∧ ¬ z.Forges C j (p.upto (p.L.levels + 1)) (.form sum y o)
  last : ∀ rid j p, z.past rid j = some p → p.L.levels + 3 < p.L.taken → ∃ S sum y, ∃ b : Prop, b ∧
    ⟨.test j (p.upto (p.L.levels + 3)) S (.last sum y), b⟩ ∈ τ ∧ Due (p.upto (p.L.levels + 3)).L j (.last sum y) ∧
    ¬ z.Forges C j (p.upto (p.L.levels + 3)) (.last sum y)
  lead : ∀ rid j p, z.past rid j = some p → p.L.levels + 3 ≤ p.L.taken → ∃ l q S m, ⟨.send l q S, m⟩ ∈ τ ∧ q.L.rid = rid ∧ FirstLast (.send l q S)
def StepKept : Prop := Under fun _ C C' X _ => ∀ z τ, Reach C C' X z τ → z.Good → Kept C z τ

variable {C C' X} {z : Pub G} {τ : Log G} {η : ℝ}
theorem past_run {rid j p} (h : z.past rid j = some p) : ∃ n a, z.run rid j = some n ∧ z.runs j n = some (p, a) := by
  simp only [Pub.past, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  obtain ⟨⟨p', a⟩, ⟨n, h1, h2⟩, rfl⟩ := h
  exact ⟨n, a, h1, h2⟩
theorem past_ok (F : Facts C X z τ) {rid j p} (h : z.past rid j = some p) :
    ∃ n a, z.run rid j = some n ∧ z.runs j n = some (p, a) ∧ RunOk C X z j n p a ∧ p.L.rid = rid := by
  obtain ⟨n, a, h1, h2⟩ := past_run h
  obtain ⟨p', a', h3, h4⟩ := F.run rid j n h1
  cases h2.symm.trans h3
  exact ⟨n, a, h1, h2, F.runs j n p a h2, h4⟩
theorem past_of_run (F : Facts C X z τ) {j n p a} (h : z.runs j n = some (p, a)) : z.past p.L.rid j = some p := by
  simp [Pub.past, (F.runs j n p a h).named.1, h]
theorem good_of (g : Given G C C' X η) (F : Facts C X z τ) {rid j p} (h : z.past rid j = some p) : p.L.prog.Good := by
  obtain ⟨n, a, -, -, ok, -⟩ := past_ok F h
  obtain ⟨x, y, hx, e, -⟩ := ok.named.2
  exact e ▸ (g.profile x y hx).1
theorem honest_lt (g : Given G C C' X η) : G.f' < #Cᶜ := by
  have := g.ok.holders; have := card_le_card g.sub; have := g.card; have : G.f ≤ G.f' := f_le
  rw [card_compl]; omega

/-- All honest parties hold all their slices in the snapshot. -/
def Full (C : Finset G.H) (S : Snap G) (d : ℕ) : Prop := ∀ l ∉ C, ∃ q ∈ S.runs l, d ≤ q.L.taken
theorem points_eq (g : Given G C C' X η) (F : Facts C X z τ) {S : Snap G} {rid j p} (hp : z.past rid j = some p) (B : S.Before z rid)
    (full : Full C S p.L.prog.depth) (fake : Bool) (t : G.Table) {l : G.H} (hl : l ∉ C) : S.points C C' fake t l = (z.snap p).points C C' fake t l := by
  obtain ⟨q, hq, le⟩ := full l hl
  obtain ⟨p', hp', -, e, k⟩ := B l q hq
  have one := F.one rid j l p p' hp hp'
  obtain ⟨-, -, -, -, -, r⟩ := past_ok F hp
  have tab : S.table C C' t = (z.snap p).table C C' t := by simp only [Snap.table, k, Pub.snap, one]
  have run : (z.snap p).runs l = some p' := by simp only [Pub.snap, r]; exact hp'
  simp only [Snap.points, Option.mem_def.1 hq, run, Option.map_some, Option.getD_some, tab]
  rw [e]
  exact upto_points p' (good_of g F hp') (one ▸ le) ..
theorem values_eq (g : Given G C C' X η) (F : Facts C X z τ) {S : Snap G} {rid j p} (hp : z.past rid j = some p) (B : S.Before z rid)
    (full : Full C S p.L.prog.depth) (fake : Bool) (t : G.Table) : S.values C C' fake t = (z.snap p).values C C' fake t := by
  funext s ρ x
  exact Ring.extend_congr (fun l hl => by rw [points_eq g F hp B full fake t (mem_compl.1 hl)]) _
theorem fits_of (g : Given G C C' X η) (F : Facts C X z τ) {S : Snap G} {rid j p} (hp : z.past rid j = some p) (B : S.Before z rid)
    (full : Full C S p.L.prog.depth) (fake : Bool) (ω : Omega G) {P : G.Program} (h : (z.snap p).Fits C C' fake ω P) : S.Fits C C' fake ω P := by
  intro ρ x a b
  obtain ⟨f, hf, e⟩ := h ρ x a b
  exact ⟨f, hf, fun l hl => (e l hl).trans (by simp only [points_eq g F hp B full fake ω.1 (mem_compl.1 hl)])⟩

end LargeTables.Engine.Tests
