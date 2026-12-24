import Refine.Nunatak.Proof.Whole.Sem
import Refine.Nunatak.Proof.Whole.KeepRuns
/-! # The engine's invariants when one run moves on -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 B64 Body View RState Part)
open _root_.Nunatak.Engine.Inputs (halvesOf)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire

/-- Run i, which is r and not done, moves to the state st' with the digests gs'. Its party may drop its old nonces. -/
structure Steps (z : Z) (i : ℕ) (r : ERun) (st' : St) (gs' : Option (Fin 6 → B64)) (z' : Z) : Prop where
  run : z.runs[i]? = some r ∧ r.done = false
  runs : z'.runs = z.runs.set i { r with st := st', gs := gs' }
  fixed : z'.names = z.names ∧ z'.kept = z.kept ∧ z'.index = z.index ∧ z'.settled = z.settled
  dropped : ∀ y ∈ z'.dropped, y ∈ z.dropped ∨ ∃ o ∈ r.plan.old, y = (r.party, o.1, o.2.val)
  grows : r.st.mine <+: st'.mine ∧ r.st.theirs <+: st'.theirs
  part : (r.st.part.isSome → st'.part = r.st.part) ∧ (st'.mine ≠ [] → st'.part.isSome)
  tags : r.st.part = none → ∀ P ∈ st'.part, (Part.tags gfField etaMac P).isSome
/-- What run r took from an honest signer, that signer sent. -/
def Heard (Y : Scene) (z : Z) (r : ERun) (theirs : List (Body gfField)) : Prop := ∀ sid ∈ r.sid,
  ¬ Y.c.At r.plan.roles (roleOf (1 - r.me)) → theirs ≠ [] →
    ∃ r' ∈ z.runs, r'.sid = some sid ∧ r'.me = 1 - r.me ∧ r'.st.part.isSome ∧ theirs <+: r'.st.mine

variable {Y : Scene} {z z' : Z} {i : ℕ} {r : ERun} {st' : St} {gs' : Option (Fin 6 → B64)} {rq : Request} {sd : Sid}
theorem Steps.alike (S : Steps z i r st' gs' z') {z'' : Z} (a : Alike z' z'') : Steps z i r st' gs' z'' :=
  ⟨S.run, a.runs.trans S.runs, ⟨a.names.trans S.fixed.1, a.kept.trans S.fixed.2.1, a.index.trans S.fixed.2.2.1,
    a.settled.trans S.fixed.2.2.2⟩, a.dropped ▸ S.dropped, S.grows, S.part, S.tags⟩
theorem Steps.mem (S : Steps z i r st' gs' z') : r ∈ z.runs := List.mem_of_getElem? S.run.1
theorem Steps.new (S : Steps z i r st' gs' z') : z'.runs[i]? = some { r with st := st', gs := gs' } := by
  simp [S.runs, (List.getElem?_eq_some_iff.1 S.run.1).1]
theorem Steps.length (S : Steps z i r st' gs' z') : z'.runs.length = z.runs.length := by simp [S.runs]
theorem Steps.other (S : Steps z i r st' gs' z') {j : ℕ} (h : j ≠ i) : z'.runs[j]? = z.runs[j]? := by
  simp [S.runs, List.getElem?_set, Ne.symm h]
theorem Steps.back (S : Steps z i r st' gs' z') {a : ERun} (h : a ∈ z'.runs) : a = { r with st := st', gs := gs' } ∨ a ∈ z.runs :=
  (List.mem_or_eq_of_mem_set (S.runs ▸ h)).symm
theorem Steps.forth (S : Steps z i r st' gs' z') {a : ERun} (h : a ∈ z.runs) : a = r ∨ a ∈ z'.runs := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h
  by_cases e : j = i
  · exact .inl (Option.some.inj (hj.symm.trans (e ▸ S.run.1)))
  · exact .inr (List.mem_of_getElem? ((S.other e).trans hj))
/-- Each run goes on, with its name, role and part, and with what it sent. -/
theorem Steps.later (S : Steps z i r st' gs' z') {a : ERun} (h : a ∈ z.runs) : ∃ a' ∈ z'.runs, a'.sid = a.sid ∧ a'.me = a.me ∧
    (a.st.part.isSome → a'.st.part.isSome) ∧ a.st.mine <+: a'.st.mine := by
  rcases S.forth h with rfl | x
  · exact ⟨_, List.mem_of_getElem? S.new, rfl, rfl, fun y => (S.part.1 y).symm ▸ y, S.grows.1⟩
  · exact ⟨a, x, rfl, rfl, id, List.prefix_rfl⟩
theorem Steps.done (S : Steps z i r st' gs' z') {p sid} : Done z' p sid ↔ Done z p sid := by
  refine ⟨fun ⟨a, h, x⟩ => (S.back h).elim (fun e => ?_) (⟨a, ·, x⟩), fun ⟨a, h, x⟩ => (S.forth h).elim (fun e => ?_) (⟨a, ·, x⟩)⟩
  · subst e; exact absurd (S.run.2.symm.trans x.2.2) (by simp)
  · subst e; exact absurd (S.run.2.symm.trans x.2.2) (by simp)
theorem Steps.ran (S : Steps z i r st' gs' z') (R : Runs Y z) (heard : Heard Y z r st'.theirs) : Runs Y z' := by
  obtain ⟨names, kept, -, settled⟩ := S.fixed
  have m := S.mem
  refine {
    honest := fun a h => ?_, own := ?_, named := fun a h => ?_, names := names ▸ R.names
    faithful := fun a h sid s c t => ?_, done := fun a h d => ?_, served := fun x hx s j c => ?_
    delivered := ⟨fun y hy => S.done.2 (R.delivered.1 y (kept ▸ hy)), fun a h o ho => S.done.2 ?_, fun y hy => S.done.2 ?_⟩
    parted := fun a h => ?_
    parts := fun a h => (S.back h).elim (fun e P hP => ?_) (R.parts a) }
  · rcases S.back h with rfl | h
    exacts [R.honest r m, R.honest a h]
  · have : z'.runs.map (·.own) = z.runs.map (·.own) := by
      rw [S.runs, List.map_set]
      obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 S.run.1
      exact List.ext_getElem (by simp) fun j _ _ => by
        simp only [List.getElem_set, List.getElem_map]; split
        · rename_i w; subst w; rw [e]
        · rfl
    exact this ▸ R.own
  · rw [names]
    rcases S.back h with rfl | h
    exacts [R.named r m, R.named a h]
  · obtain ⟨b, hb, x, y, w, v⟩ : ∃ b ∈ z.runs, b.sid = some sid ∧ b.me = 1 - a.me ∧ b.st.part.isSome ∧ a.st.theirs <+: b.st.mine := by
      rcases S.back h with rfl | h
      exacts [heard sid s c t, R.faithful a h sid s c t]
    obtain ⟨b', hb', x', y', w', v'⟩ := S.later hb
    exact ⟨b', hb', x'.trans x, y'.trans y, w' w, v.trans v'⟩
  · rw [settled]
    rcases S.back h with rfl | h
    exacts [absurd (S.run.2.symm.trans d) (by simp), R.done a h d]
  · obtain ⟨b, hb, x, y, w⟩ := R.served x (names ▸ hx) (settled ▸ s) j c
    obtain ⟨b', hb', x', y', w', -⟩ := S.later hb
    exact ⟨b', hb', y'.trans x, x'.trans y, w' w⟩
  · subst e
    cases o : r.st.part with
    | none => exact S.tags o P hP
    | some Q => exact R.parts r m P ((S.part.1 (by rw [o]; rfl)).symm.trans hP)
  · rcases S.back h with rfl | h
    exacts [R.delivered.2.1 r m o ho, R.delivered.2.1 a h o ho]
  · rcases S.dropped y hy with x | ⟨o, ho, rfl⟩
    exacts [R.delivered.2.2 y x, R.delivered.2.1 r m o ho]
  · rcases S.back h with rfl | h
    exacts [S.part.2, R.parted a h]
theorem Steps.full (S : Steps z i r st' gs' z') (h : ∀ a ∈ z.runs, Full a) (F : Full { r with st := st' }) :
    ∀ a ∈ z'.runs, Full a := fun a ha => (S.back ha).elim (fun e => e ▸ F) (h a)
/-- A run of a batch that joined signing holds its part. -/
theorem Runs.parted_of (R : Runs Y z) (hr : r ∈ z.runs) (q : r.request = some rq) (s : r.sid = some sd) (t : sd ∈ z.settled) :
    r.st.part.isSome := by
  have h := R.honest r hr
  obtain ⟨b, hb, x, y, w⟩ := R.served _ (R.name hr s q) t r.me (by rw [request_plan q]; exact honest_at.1 (h.1 ▸ h.2.1))
  exact R.unique hb hr y s x ▸ w
theorem Steps.ground {M link st} (S : Steps z i r st' gs' z') (G : Ground Y z M link st) (R : Runs Y z) (F : Full r)
    (F' : Full { r with st := st' }) : Ground Y z' M link st := by
  obtain ⟨names, kept, index, settled⟩ := S.fixed
  refine ⟨G.listed, settled ▸ G.settled, by simpa only [RState.indexOf, index] using G.index, settled ▸ names ▸ G.seeds,
    fun a h rq q sid s t w => ?_, settled ▸ kept ▸ G.kept, fun a h => ?_⟩
  · rw [settled] at t
    rcases S.back h with rfl | h
    · have x := R.parted_of S.mem q s t
      have A := (G.agrees r S.mem rq q sid s t x).grow (d := r.done) F F' (S.part.1 x) S.grows.1 S.grows.2
      exact ⟨A.ended, A.tags, A.rounding, A.masked⟩
    · exact G.agrees a h rq q sid s t w
  · rw [settled]
    rcases S.back h with rfl | h
    exacts [G.old r S.mem, G.old a h]
/-- The stage of another party stays. -/
theorem Steps.atStage (S : Steps z i r st' gs' z') {q x w s} (d : q ≠ r.party) (h : AtStage Y q x z w s) :
    AtStage Y q x z' w s := by
  have k {j : ℕ} {a : ERun} (e : a ∈ z.runs[j]?) (o : a.party = q) : a ∈ z'.runs[j]? := by
    have : j ≠ i := by
      rintro rfl; exact d (o.symm.trans (congrArg (·.party) (Option.some.inj (e.symm.trans S.run.1))))
    exact (S.other this).trans e
  unfold AtStage at *
  split at h
  · trivial
  · obtain ⟨a, b, c, u, e, o, v⟩ := h; exact ⟨a, b, c, u, k e o, o, v⟩
  · obtain ⟨a, b, c, u, e, o, v⟩ := h; exact ⟨a, b, c, u, k e o, o, v⟩
  · obtain ⟨a, b, c, c', u, e, o, v⟩ := h; exact ⟨a, b, c, c', u, k e o, o, v⟩
  · obtain ⟨a, b, c, u, e, o, v⟩ := h; exact ⟨a, b, c, u, k e o, o, v⟩
  · exact h.elim
/-- Another party stays placed. -/
theorem Steps.placed (S : Steps z i r st' gs' z') {q x B} (d : q ≠ r.party) (h : Placed Y q x B z) : Placed Y q x B z' := by
  refine ⟨S.atStage d h.stage, h.seen, fun a ha o sid s => ?_, fun y hy e => ?_, fun m hm s => ?_⟩
  · rcases S.back ha with rfl | ha
    · exact absurd o.symm d
    · exact ⟨(h.runs a ha o sid s).1, (h.runs a ha o sid s).2.trans S.done.symm⟩
  · obtain ⟨sid, a, b, c⟩ := h.kept y hy e; exact ⟨sid, a, b, S.done.2 c⟩
  · obtain ⟨sid, ρ, g, a, b, c, e⟩ := h.takes m hm s
    refine ⟨sid, ρ, g, a, b, S.fixed.2.1 ▸ c, fun x => (S.dropped _ x).elim e fun ⟨o, _, y⟩ => d (congrArg (·.1) y)⟩

/-! ## The steps of the host's equations -/

variable (hr : z.runs[i]? = some r)
include hr
theorem steps_set (d : r.done = false) (a : r.st.mine <+: st'.mine) (b : r.st.theirs <+: st'.theirs)
    (c : r.st.part.isSome → st'.part = r.st.part) (e : st'.mine ≠ [] → st'.part.isSome)
    (t : r.st.part = none → ∀ P ∈ st'.part, (Part.tags gfField etaMac P).isSome) :
    Steps z i r st' gs' (z.setRun i { r with st := st', gs := gs' }) :=
  ⟨⟨hr, d⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl, ⟨a, b⟩, ⟨c, e⟩, t⟩
theorem steps_drop (d : r.done = false) (a : r.st.mine <+: st'.mine) (b : r.st.theirs <+: st'.theirs)
    (c : r.st.part.isSome → st'.part = r.st.part) (e : st'.mine ≠ [] → st'.part.isSome)
    (t : r.st.part = none → ∀ P ∈ st'.part, (Part.tags gfField etaMac P).isSome) :
    let z₁ := z.setRun i { r with st := st' }
    Steps z i r st' r.gs (if r.st.mine = [] then z₁ else z₁.drop r.party r.plan) := by
  dsimp only
  split
  · exact steps_set hr d a b c e t
  · refine ⟨⟨hr, d⟩, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun y hy => (List.mem_append.1 hy).imp id fun x => ?_, ⟨a, b⟩, ⟨c, e⟩, t⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 x; exact ⟨o, ho, rfl⟩
/-- A part, refused or taken. -/
theorem steps_refused (w : Waits r) : Steps z i r { fresh with failed := true } r.gs
    (z.setRun i { r with st := { fresh with failed := true } }) :=
  steps_set hr w.2.1 (w.1 ▸ List.prefix_rfl) (w.1 ▸ List.prefix_rfl) (fun x => by rw [w.1] at x; cases x) (fun x => absurd rfl x)
    fun _ _ e => by cases e
theorem steps_part (w : Waits r) {P} (t : (Part.tags gfField etaMac P).isSome) (l gs) : Steps z i r ⟨some P, l, [], false⟩ (some gs)
    (z.setRun i { r with st := ⟨some P, l, [], false⟩, gs := some gs }) :=
  steps_set hr w.2.1 (w.1 ▸ List.nil_prefix) (w.1 ▸ List.prefix_rfl) (fun x => by rw [w.1] at x; cases x) (fun _ => rfl) fun _ _ e => Option.some.inj e ▸ t
theorem steps_fail {P} (hP : r.st.part = some P) (d : r.done = false) :
    Steps z i r { r.st with failed := true } r.gs (z.failRun i r) :=
  steps_drop hr d List.prefix_rfl List.prefix_rfl (fun _ => rfl) (fun _ => by rw [show _ = some P from hP]; rfl) (fun o => by rw [hP] at o; cases o)
theorem steps_untaken {g} {I : In} {P b} (hP : r.st.part = some P) (d : r.done = false) (e : val g (I.take P r.st b) = (none, st')) :
    let z₁ := z.setRun i { r with st := st' }
    Steps z i r st' r.gs (if r.st.mine = [] then z₁ else z₁.drop r.party r.plan) := by
  obtain ⟨-, x, y, w⟩ := take_none e
  exact steps_drop hr d (y ▸ List.prefix_rfl) (w.elim (· ▸ List.prefix_rfl) (· ▸ List.prefix_append _ _)) (fun _ => x)
    (fun _ => by rw [x, hP]; rfl) (fun o => by rw [hP] at o; cases o)
theorem steps_taken {g} {I : In} {P b out d'} (hP : r.st.part = some P) (d : r.done = false)
    (e : val g (I.take P r.st b) = (some (out, d'), st')) : Steps z i r st' r.gs (z.setRun i { r with st := st' }) := by
  obtain ⟨rfl, -⟩ := take_some e
  exact steps_set hr d (List.prefix_append _ _) (List.prefix_append _ _) (fun _ => rfl) (fun _ => by rw [show _ = some P from hP]; rfl) (fun o => by rw [hP] at o; cases o)
omit hr
theorem opened_tags {I x mac P} (e : Y.opened I x mac = some P) : (Part.tags gfField etaMac P).isSome := by
  unfold Scene.opened at e
  dsimp only at e
  split_ifs at e with h
  exact Option.some.inj e ▸ h.2
theorem heard_nil : Heard Y z r [] := fun _ _ _ t => absurd rfl t
theorem heard_same (R : Runs Y z) (hr : r ∈ z.runs) : Heard Y z r r.st.theirs := R.faithful r hr
theorem heard_of_sent (R : Runs Y z) (hr : r ∈ z.runs) (q : r.request = some rq) (s : r.sid = some sd) {gs b}
    (sent : ¬ Y.c.At rq.plan.roles (roleOf (1 - r.me)) →
      Nunatak.Engine.Wire.Sent z ⟨sd, r.me, rq.plan, gs, r.st.mine, r.st.theirs, true⟩ b) :
    Heard Y z r (r.st.theirs ++ [b]) := by
  intro sid s' c _
  obtain rfl : sd = sid := Option.some.inj (s.symm.trans s')
  obtain ⟨a, ha, v, hv, x, y, -, w⟩ := sent (request_plan q ▸ c)
  unfold Nunatak.Engine.Run.view at hv
  split at hv
  swap; · cases hv
  rename_i e _
  obtain rfl := Option.some.inj hv
  dsimp only at x y w
  subst x
  have pre : r.st.theirs <+: a.st.mine := by
    by_cases t : r.st.theirs = []
    · exact t ▸ List.nil_prefix
    · obtain ⟨a', ha', x', y', -, w'⟩ := R.faithful r hr _ s c t
      exact R.unique ha' ha x' e (y'.trans y.symm) ▸ w'
  obtain ⟨l, el⟩ := pre
  refine ⟨a, ha, e, y, R.parted a ha (List.ne_nil_of_mem (List.mem_of_getElem? w)), ?_⟩
  rw [← el, List.getElem?_append_right le_rfl, Nat.sub_self] at w
  cases l with
  | nil => cases w
  | cons c l => obtain rfl : c = b := by simpa using w
                exact ⟨l, by simp [← el]⟩
theorem heard_untaken (R : Runs Y z) (hr : r ∈ z.runs) (q : r.request = some rq) (s : r.sid = some sd) {g} {I : In} {P gs b}
    (e : val g (I.take P r.st b) = (none, st')) (sent : ¬ Y.c.At rq.plan.roles (roleOf (1 - r.me)) →
      Nunatak.Engine.Wire.Sent z ⟨sd, r.me, rq.plan, gs, r.st.mine, r.st.theirs, true⟩ b) : Heard Y z r st'.theirs :=
  (take_none e).2.2.2.elim (· ▸ heard_same R hr) (· ▸ heard_of_sent R hr q s sent)

/-! ## The counts of halves -/

theorem full_refused : Full { r with st := { fresh with failed := true } } := by
  simp [Full, mineN, theirsN, Ended, halvesOf, fresh]
theorem full_second (P) : Full { r with st := ⟨some P, [], [], false⟩ } := by simp [Full, mineN, theirsN, Ended, halvesOf]
theorem full_fail (F : Full r) : Full { r with st := { r.st with failed := true } } := F
theorem val_seq {α β : Type} (g : Replies) (p : Nunatak.Engine.Ask gfField etaMac α)
    (f : α → Nunatak.Engine.Ask gfField etaMac β) : val g (p >>= f) = val g (f (val g p)) := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact ih _
  | ask x k ih => exact ih _
theorem accepts_halves {g} {I : In} {P st b} (h : val g (I.accepts P st b)) : theirsN st + b.halves.length ≤ I.total := by
  unfold Nunatak.Engine.Inputs.accepts at h
  rw [val_seq, val_seq] at h
  dsimp only at h
  repeat' first | exact h.2.2.1 | rw [val_seq] at h | split at h
theorem full_untaken {g} {I : In} {P b} (F : Full r) (p : I.rq.plan = r.plan) (e : val g (I.take P r.st b) = (none, st')) :
    Full { r with st := st' } := by
  unfold Nunatak.Engine.Inputs.take at e
  rw [val_seq] at e
  split at e
  · rename_i a
    dsimp only at e
    split at e
    · cases e
    · rename_i n
      rw [val_seq] at e
      split at e
      · obtain rfl := (Prod.mk.inj e).2
        have := accepts_halves a
        refine ⟨F.1, ?_, fun x => absurd x n⟩
        simpa [theirsN, halvesOf, Nunatak.Engine.Inputs.total, Nunatak.Engine.Inputs.nonceOpenings, p,
          totalOf] using this
      · cases e
  · obtain rfl := (Prod.mk.inj e).2; exact F

end Refine.Nunatak.Whole
