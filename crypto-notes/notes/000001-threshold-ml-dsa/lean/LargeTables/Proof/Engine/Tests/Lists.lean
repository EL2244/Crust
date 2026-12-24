import LargeTables.Proof.Engine.Tests.Kept

/-! A list that has passed shows the true points of all honest parties, on one polynomial. -/
noncomputable section
namespace LargeTables.Engine.Tests
open Finset Function Classical Common LargeTables.Setting
variable {G : Setting} {C C' : Finset G.H} {X : G.Profile} {z : Pub G} {τ : Log G} {η : ℝ} {ω : Omega G} {fake moved : Bool}

theorem message_form {L : G.Live} (h : L.taken = L.levels + 1) (t : G.Table) (j : G.H) : L.message t j =
    .form (fun l => if l = j then 0 else t.list false L.now j l (L.listed t j false)) (L.listed t j false)
      (L.prog.openTerm (L.points t j) L.seen (L.drafts t j)) := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
theorem message_last {L : G.Live} (h : L.levels + 3 ≤ L.taken) (t : G.Table) (j : G.H) : L.message t j =
    .last (fun l => if l = j then 0 else t.list true L.now j l (L.listed t j true)) (L.listed t j true) := by
  have e : L.levels = L.prog.depth + 1 + L.prog.height := rfl
  simp only [Live.message]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
theorem message_plain {j p S} (h : p.L.taken ≠ p.L.levels + 2) :
    message C C' fake moved ω j p S = (p.as C' fake j).message (S.table C C' ω.1) j := if_neg fun c => h c.2.1
theorem has_list (ρ : G.Rg) {d : ℕ} (hd : #(G.shown d) = d + 1) (y : G.H → G.Ver) :
    (G.kind ρ).Has (G.kind ρ).up univ d (fun l => listAt ρ d y ((G.kind ρ).pts.x l)) fun s => listAt ρ d y ((G.kind ρ).slots.a s) := by
  have := (Ring.has_through (k := (G.kind ρ).toRing) (G.kind ρ).up (G.shown d) (y · ρ)).extended (by omega) univ
  rw [hd, Nat.add_sub_cancel] at this
  simpa only [listAt, Algebra.smul_def] using this

theorem table_eq (F : Facts C X z τ) {e} (he : e ∈ τ) {j q S} (w : e.1.who = some (j, q, S)) {p} (hp : z.past q.L.rid j = some p) (t : G.Table) :
    S.table C C' t = (z.snap p).table C C' t := by
  obtain ⟨a, B, -⟩ := F.peeks e he j q S w
  obtain ⟨p', hp', -, -, k⟩ := B j q a
  cases hp.symm.trans hp'
  simp only [Snap.table, k]
theorem snap_points (F : Facts C X z τ) {rid j l p p'} (hp : z.past rid j = some p) (hp' : z.past rid l = some p') (t : G.Table) :
    (z.snap p).points C C' false t l = p'.L.points ((z.snap p).table C C' t) l := by
  obtain ⟨-, -, -, -, -, r⟩ := past_ok F hp
  have run : (z.snap p).runs l = some p' := by simp only [Pub.snap, r]; exact hp'
  simp only [Snap.points, run, Option.map_some, Option.getD_some]
  rfl
/-- The point that was said in a list is the point of the run. -/
theorem listed_eq (F : Facts C X z τ) (hw : (world C C' false moved).weight ω τ ≠ 0) {rid l p a} (hp : z.past rid l = some p) (last : Bool)
    (h : z.listed rid l (p.L.levels + if last then 3 else 1) = some a) :
    a = (p.upto (p.L.levels + if last then 3 else 1)).L.listed ((z.snap p).table C C' ω.1) l last := by
  obtain ⟨n, st, h1, h2, -, r⟩ := past_ok F hp
  simp only [Pub.listed, h1, Option.bind_some, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, ha⟩ := h
  obtain ⟨S, he⟩ := F.sends l n p st _ m h2 hm
  have e : m = _ := pure_ne (factor_ne hw he)
  have tab := table_eq (C' := C') F he rfl (p := p) (r ▸ hp) ω.1
  rw [message_plain (by cases last <;> simp [Past.upto, Live.levels]), tab] at e
  cases last
  · rw [message_form rfl] at e; subst e; exact (Option.some.inj ha).symm
  · rw [message_last le_rfl] at e; subst e; exact (Option.some.inj ha).symm
/-- Two runs on one digest hold one view. -/
theorem same_view (F : Facts C X z τ) {rid rid' j l p p' k i} (hp : z.past rid j = some p) (hp' : z.past rid' l = some p') (hk : k ≤ p.L.taken)
    (hk' : k ≤ p'.L.taken) (hi : i ≤ pubs p.L.prog k) (one : p.L.prog = p'.L.prog) (e : p'.digest i = p.digest i) :
    p.L.seen.take i = p'.L.seen.take i ∧ ∀ m ≤ i, p.digest m = p'.digest m := by
  obtain ⟨n, a, -, h, ok, -⟩ := past_ok F hp
  obtain ⟨n', a', -, h', ok', -⟩ := past_ok F hp'
  have := pubs_mono p.L.prog hk; have := pubs_mono p'.L.prog hk'
  exact (F.views j n p a l n' p' a' i i h h' (by rw [ok.shape.2.2.1, ok.shape.2.1]; omega)
    (by rw [ok'.shape.2.2.1, ok'.shape.2.1, ← one] at *; omega) e.symm).2.2
theorem snap_upto (p : Past G) (k : ℕ) : z.snap (p.upto k) = z.snap p := rfl
theorem snap_runs (F : Facts C X z τ) {rid j p} (hp : z.past rid j = some p) (l : G.H) : (z.snap p).runs l = z.past rid l := by
  obtain ⟨-, -, -, -, -, r⟩ := past_ok F hp
  simp only [Pub.snap, r]

end LargeTables.Engine.Tests
