import Refine.Nunatak.Proof.Whole.KeepRuns
import Refine.Nunatak.Proof.Game.GrowHolds
/-! # A run is marked delivered, and its batch joins signing -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Plan Request Sid B32 RState toCap records verifierPiece Part)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire
open Refine.Nunatak.Code (app PristineN PristineR ARec NRec)

theorem mem_set_or {α : Type} {l : List α} {i : ℕ} {a b : α} (c : α) (h : l[i]? = some b) (ha : a ∈ l) : a ∈ l.set i c ∨ a = b := by
  obtain ⟨x, lx, rfl⟩ := List.getElem_of_mem ha
  by_cases e : i = x
  · subst e; exact .inr (by simpa [lx] using h)
  · exact .inl (List.mem_of_getElem? (i := x) (by simp [e, lx]))
theorem orElse_none {α : Type} {a b : Option α} (h : (a.orElse fun _ => b) = none) : a = none ∧ b = none := by
  cases a <;> simp_all [Option.orElse]
theorem orElse_some {α : Type} {a b : Option α} {x} (h : (a.orElse fun _ => b) = some x) : a = some x ∨ b = some x := by
  cases a <;> simp_all [Option.orElse]
theorem mem_set_self {α : Type} {l : List α} {i : ℕ} {b : α} (c : α) (h : l[i]? = some b) : c ∈ l.set i c :=
  List.mem_of_getElem? (i := i) (by simp [(List.getElem?_eq_some_iff.1 h).1])

variable {Y : Scene} {z z' : Z} {run : ℕ} {r : ERun} {rq : Request} {sid : Sid} {st : MState}
/-- The run at place run has both ends and is not yet marked. -/
structure Ripe (Y : Scene) (z : Z) (run : ℕ) (r : ERun) (rq : Request) (sid : Sid) : Prop where
  runs : Runs Y z
  at' : z.runs[run]? = some r
  named : r.request = some rq ∧ r.sid = some sid
  ends : r.st.delivered ∧ r.st.part.isSome
abbrev marked (r : ERun) : ERun := { r with done := true }
/-- The engine's state once the run is marked and has kept its nonces. -/
abbrev Scene.kept (Y : Scene) (z : Z) (run : ℕ) (r : ERun) (rq : Request) (sid : Sid) : Z :=
  (z.setRun run (marked r)).keep (marked r) (Y.inputs (marked r) rq sid)
theorem Ripe.mem (h : Ripe Y z run r rq sid) : r ∈ z.runs := List.mem_of_getElem? h.at'
theorem Ripe.name (h : Ripe Y z run r rq sid) : (rq, sid) ∈ z.names := h.runs.name h.mem h.named.2 h.named.1
/-- Each honest signer has a run with its part and its end. -/
theorem Ripe.signers (h : Ripe Y z run r rq sid) (i : Signer) (hi : ¬ Y.c.At rq.plan.roles (roleOf i)) :
    ∃ a ∈ z.runs.set run (marked r), a.me = i ∧ a.sid = some sid ∧ a.party = rq.plan.roles (roleOf i) ∧ a.st.part.isSome ∧
      Ended a.st.mine := by
  have p := request_plan h.named.1
  by_cases e : r.me = i
  · exact ⟨marked r, mem_set_self _ h.at', e, h.named.2, by rw [p, ← e]; exact (h.runs.honest r h.mem).1, h.ends.2, h.ends.1.1⟩
  have m : i = 1 - r.me := (by decide : ∀ a b : Signer, ¬ a = b → b = 1 - a) _ _ e
  obtain ⟨a, ha, s, me, part, pre⟩ := h.runs.faithful r h.mem sid h.named.2 (by rw [← p, ← m]; exact hi)
    (by intro o; exact h.ends.1.2 (by rw [o]; rfl))
  rcases mem_set_or (marked r) h.at' ha with x | rfl
  · refine ⟨a, x, me.trans m.symm, s, ?_, part, ended_prefix pre h.ends.1.2⟩
    rw [(h.runs.honest a ha).1, ← request_plan (h.runs.request ha s h.name), me, m]
  · exact absurd (me.trans m.symm) e
theorem Ripe.ready (h : Ripe Y z run r rq sid) : (Y.kept z run r rq sid).ready Y.c rq sid ↔ sid ∉ z.settled :=
  ⟨fun x => x.1, fun x => ⟨x, ⟨marked r, mem_set_self _ h.at', h.named.2, rfl⟩, h.signers⟩⟩
theorem Done.mark (h : Ripe Y z run r rq sid) (e : z'.runs = z.runs.set run (marked r)) {p s} (d : Done z p s) : Done z' p s := by
  obtain ⟨a, ha, x⟩ := d
  rcases mem_set_or (marked r) h.at' ha with y | rfl
  exacts [⟨a, e ▸ y, x⟩, ⟨marked a, e ▸ mem_set_self _ h.at', x.1, x.2.1, rfl⟩]
/-- The engine's invariant once the run is marked and its name has joined. -/
theorem Ripe.marks (h : Ripe Y z run r rq sid) (runs : z'.runs = z.runs.set run (marked r)) (names : z'.names = z.names)
    (dropped : z'.dropped = z.dropped) (kept : z'.kept = (Y.kept z run r rq sid).kept)
    (settled : ∀ s, s ∈ z'.settled ↔ s ∈ z.settled ∨ s = sid) : Runs Y z' := by
  have R := h.runs
  have back {a} (ha : a ∈ z'.runs) : a ∈ z.runs ∨ a = marked r := List.mem_or_eq_of_mem_set (runs ▸ ha)
  have lift {a} (ha : a ∈ z.runs) : ∃ b ∈ z'.runs, b.sid = a.sid ∧ b.me = a.me ∧ b.st = a.st := by
    rcases mem_set_or (marked r) h.at' ha with y | rfl
    exacts [⟨a, runs ▸ y, rfl, rfl, rfl⟩, ⟨marked a, runs ▸ mem_set_self _ h.at', rfl, rfl, rfl⟩]
  have own : Done z' r.party sid := ⟨marked r, runs ▸ mem_set_self _ h.at', rfl, h.named.2, rfl⟩
  refine ⟨fun a ha => ?_, ?_, fun a ha => ?_, names ▸ R.names, fun a ha s hs c t => ?_, fun a ha d => ?_, fun x hx s i hi => ?_,
    fun a ha => ?_, ⟨fun y hy => ?_, fun a ha o ho => ?_, fun y hy => (R.delivered.2.2 y (dropped ▸ hy)).mark h runs⟩,
    fun a ha => ?_⟩
  · rcases back ha with x | rfl
    exacts [R.honest a x, R.honest r h.mem]
  · rw [runs, List.map_set]
    have : (z.runs.map (·.own)).set run r.own = z.runs.map (·.own) := by
      refine List.ext_getElem? fun k => ?_
      rw [List.getElem?_set]
      split
      · rename_i e; subst e; simp [h.at', (List.getElem?_eq_some_iff.1 h.at').1, (List.getElem?_eq_some_iff.1 h.at').2]
      · rfl
    exact this.symm ▸ R.own
  · rw [names]
    rcases back ha with x | rfl
    exacts [R.named a x, R.named r h.mem]
  · have : ∃ b ∈ z.runs, b.sid = some s ∧ b.me = 1 - a.me ∧ b.st.part.isSome ∧ a.st.theirs <+: b.st.mine := by
      rcases back ha with x | rfl
      exacts [R.faithful a x s hs c t, R.faithful r h.mem s hs c t]
    obtain ⟨b, hb, x, y, w⟩ := this
    obtain ⟨b', hb', e₁, e₂, e₃⟩ := lift hb
    exact ⟨b', hb', e₁ ▸ x, e₂ ▸ y, e₃ ▸ w⟩
  · rcases back ha with x | rfl
    · obtain ⟨u, s, hs, v⟩ := R.done a x d
      exact ⟨u, s, hs, (settled s).2 (.inl v)⟩
    · exact ⟨h.ends.1, sid, h.named.2, (settled _).2 (.inr rfl)⟩
  · rw [names] at hx
    rcases (settled _).1 s with o | o
    · obtain ⟨b, hb, u, v, w⟩ := R.served x hx o i hi
      obtain ⟨b', hb', e₁, e₂, e₃⟩ := lift hb
      exact ⟨b', hb', e₂ ▸ u, e₁ ▸ v, e₃ ▸ w⟩
    · obtain ⟨a, ha, u, v, -, w, -⟩ := h.signers i (by rwa [R.names.2 x hx _ h.name o] at hi)
      exact ⟨a, runs ▸ ha, u, o ▸ v, w⟩
  · rcases back ha with x | rfl
    exacts [R.parts a x, R.parts r h.mem]
  · rcases List.mem_append.1 (kept ▸ hy) with x | x
    · exact (R.delivered.1 y x).mark h runs
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 x; exact own
  · rcases back ha with x | rfl
    exacts [(R.delivered.2.1 a x o ho).mark h runs, (R.delivered.2.1 r h.mem o ho).mark h runs]
  · rcases back ha with x | rfl
    exacts [R.parted a x, R.parted r h.mem]

/-- The records that a batch brings, from the runs of z. -/
structure Made (Y : Scene) (z : Z) (st : MState) (rq : Request) (sid : Sid) (B : BatchRec) (ns : List NRec) (rs : List ARec) :
    Prop where
  batch : B.roles = rq.plan.roles ∧ ∀ i, B.key i = (Y.seed rq.plan.roles (verifierPiece i) sid).batchKey
  lengths : ns.length = rq.plan.fresh ∧ rs.length = rq.plan.attempts.length
  nonces : ∀ j : ℕ, ∀ n ∈ ns[j]?, n.roles = rq.plan.roles ∧ PristineN n ∧
    (∀ J, n.X J = (Y.seed rq.plan.roles J sid).nonce (toCap j)) ∧
    ∀ a ∈ z.runs, a.sid = some sid → Ended a.st.mine → n.g = (Y.inputs a rq sid).gFresh a.st (toCap j)
  attempts : ∀ t : ℕ, ∀ x ∈ rs[t]?, x.batch = B ∧ PristineR x ∧
    x.nonce = (if rq.plan.placeOf t < rq.plan.fresh then st.nonces.length + rq.plan.placeOf t else
      ((rq.plan.oldAt (rq.plan.placeOf t)).bind fun y => z.indexOf (y.1, y.2.val)).getD 0) ∧
    (∀ J, x.P J = (Y.seed rq.plan.roles J sid).attempt (toCap t)) ∧
    (∀ i, x.eta i = (Y.seed rq.plan.roles (pieceOf i) sid).eta (toCap t) ∧
      x.key i = (Y.seed rq.plan.roles (verifierPiece i) sid).attemptKey (toCap t)) ∧
    ∀ a ∈ z.runs, a.sid = some sid → Ended a.st.mine → x.maskedW1 = (Y.inputs a rq sid).w1Hat a.st (toCap t)
  tags : ∀ a ∈ z.runs, a.sid = some sid → ∀ P ∈ a.st.part, ∀ τ ∈ Part.tags gfField etaMac P,
    B.keyTag a.me = τ.1 ∧ ∀ t : ℕ, ∀ x ∈ rs[t]?, x.tag a.me = τ.2 (toCap t)
theorem records_made {w : Z} (R : Runs Y z) (e : w.runs = z.runs) (ix : w.index = z.index) (full : ∀ a ∈ z.runs, Full a)
    (n : (rq, sid) ∈ z.names) (hr : r ∈ z.runs) (s : r.sid = some sid) (d : r.done = true) :
    ∃ B ns rs, records Y.c Y.K.a Y.K.piece (Y.seed rq.plan.roles) rq sid w st =
      (app st [B] ns rs, (List.range rq.plan.fresh).map (st.nonces.length + ·)) ∧ Made Y z st rq sid B ns rs := by
  have party {a} (ha : a ∈ z.runs) (sa : a.sid = some sid) : a.party = rq.plan.roles (roleOf a.me) ∧
      ¬ Y.c.At rq.plan.roles (roleOf a.me) := by
    obtain ⟨u, v, -⟩ := R.honest a ha
    rw [← request_plan (R.request ha sa n)] at u
    exact ⟨u, honest_at.1 (u ▸ v)⟩
  have find {a} (ha : a ∈ z.runs) (sa : a.sid = some sid) :
      w.runs.find? (fun b => b.me = a.me ∧ b.sid = some sid ∧ b.party = rq.plan.roles (roleOf a.me)) = some a := by
    rw [e]
    cases o : z.runs.find? (fun b => b.me = a.me ∧ b.sid = some sid ∧ b.party = rq.plan.roles (roleOf a.me)) with
    | none => exact absurd (List.find?_eq_none.1 o a ha) (by simp [sa, (party ha sa).1])
    | some b =>
      have := List.find?_some o
      simp only [decide_eq_true_eq] at this
      rw [R.unique (List.mem_of_find?_eq_some o) ha this.2.1 sa this.1]
  have kept {i : Signer} {b} {f : ERun → Bool} (o : (w.runs.find? fun a => a.me = i ∧ a.sid = some sid ∧
      a.party = rq.plan.roles (roleOf i)).filter f = some b) : b ∈ z.runs ∧ b.sid = some sid ∧ f b = true := by
    obtain ⟨x, y⟩ := Option.filter_eq_some_iff.1 o
    have := List.find?_some x
    simp only [decide_eq_true_eq] at this
    exact ⟨e ▸ List.mem_of_find?_eq_some x, this.2.1, y⟩
  unfold records
  dsimp only
  split
  · rename_i o
    obtain ⟨o₀, o₁⟩ := orElse_none o
    have f := find hr s
    have g := (party hr s).2
    rcases (by decide : ∀ a : Signer, a = 0 ∨ a = 1) r.me with m | m <;> rw [m] at f g
    · rw [f, Option.filter_some, if_pos (decide_eq_true ⟨g, d⟩)] at o₀; cases o₀
    · rw [f, Option.filter_some, if_pos (decide_eq_true ⟨g, d⟩)] at o₁; cases o₁
  rename_i b o
  obtain ⟨hb, sb, db⟩ : b ∈ z.runs ∧ b.sid = some sid ∧ b.done = true := by
    rcases orElse_some o with x | x <;> obtain ⟨u, v, y⟩ := kept x <;> exact ⟨u, v, (of_decide_eq_true y).2⟩
  have same {a} (ha : a ∈ z.runs) (sa : a.sid = some sid) (ea : Ended a.st.mine) :=
    R.opens full hb ha sb sa n (R.done b hb db).1.1 ea
  refine ⟨_, _, _, rfl, ⟨rfl, fun _ => rfl⟩, by simp only [List.length_map, List.length_range, and_self], fun j x hx => ?_,
    fun t x hx => ?_, fun a ha sa P hP τ hτ => ?_⟩
  · simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    obtain rfl : k = j := by simpa only [List.getElem_range] using (List.getElem?_eq_some_iff.1 hk).2.symm
    exact ⟨rfl, ⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl, fun a ha sa ea => congrFun (same ha sa ea).1 _⟩
  · simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    obtain rfl : k = t := by simpa only [List.getElem_range] using (List.getElem?_eq_some_iff.1 hk).2.symm
    refine ⟨rfl, ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
      fun a ha sa ea => congrFun (same ha sa ea).2 _⟩
    simp only [RState.indexOf, ix]
  · have o : ((w.runs.find? fun b => b.me = a.me ∧ b.sid = some sid ∧ b.party = rq.plan.roles (roleOf a.me)).bind
        (·.st.part)).bind (Part.tags gfField etaMac) = some τ := by
      rw [find ha sa, Option.bind_some, Option.mem_def.1 hP, Option.bind_some, Option.mem_def.1 hτ]
    refine ⟨by simp only [o, if_pos (party ha sa).2], fun t x hx => ?_⟩
    simp only [List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    obtain rfl : k = t := by simpa only [List.getElem_range] using (List.getElem?_eq_some_iff.1 hk).2.symm
    simp only [o, if_pos (party ha sa).2]

end Refine.Nunatak.Whole
