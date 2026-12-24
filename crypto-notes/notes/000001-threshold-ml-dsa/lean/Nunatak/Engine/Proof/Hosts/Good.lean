import Nunatak.Engine.Proof.Hosts.Slips
/-! # The structural invariant of live states

`RState.Good` gathers what holds on every live state of the engine whatever its operations do with values: the names, the
runs and their own bytes, the kept nonces, the bodies that travel between two honest runs, what a run holds once it has a
name or a part, the batches that joined signing and their indices, and the parts that decode. It reads no seed and no value
of a part or a body.

This file proves how `Good` passes through the engine's small changes of state (a slip, a name from the oracle, a new run,
the change of one run). -/
noncomputable section
namespace Nunatak.Engine
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Hosts

section Good
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- **The structural invariant** of live states: the names (`RState.Names`); distinct own bytes; each run is the run of the
honest party in its role with a plan that it took, whose old nonces it kept; the kept nonces (`RState.Kept`); the bodies
between two honest runs (`RState.Bodies`), and a partner run for each run that took a body from an honest signer; a run that
sent a body holds its part, a run with no part has sent and taken nothing and is not done, and a run with no name has no part
and no other bytes; a done run's batch joined signing, and a batch that joined has an index for each of its fresh nonces;
each part that a run holds decodes; and a run with no other bytes has no name. -/
structure RState.Good (c : Corruption) (z : RState F M) : Prop where
  names : z.Names
  own : (z.runs.map (·.own)).Nodup
  honest : ∀ r ∈ z.runs, r.party = r.plan.roles (roleOf r.me) ∧ ¬ c.At r.plan.roles (roleOf r.me) ∧ r.plan.Ok
  taken : ∀ r ∈ z.runs, ∀ o ∈ r.plan.old, ∃ g, (r.party, o.1, o.2.val, r.plan.roles, g) ∈ z.kept
  kept : z.Kept
  bodies : z.Bodies c
  partner : ∀ r ∈ z.runs, ∀ rq sd, r.request = some rq → r.sid = some sd → ¬ c.At rq.plan.roles 1 →
    ¬ c.At rq.plan.roles 2 → r.st.theirs ≠ [] → ∃ r' ∈ z.runs, r'.me ≠ r.me ∧ r'.sid = some sd
  sentPart : ∀ r ∈ z.runs, r.st.mine ≠ [] → r.st.part.isSome
  noPart : ∀ r ∈ z.runs, r.st.part = none → r.st.mine = [] ∧ r.st.theirs = [] ∧ r.done = false
  noName : ∀ r ∈ z.runs, r.sid = none → r.st.part = none ∧ r.other = none
  doneJoined : ∀ r ∈ z.runs, r.done → ∀ sd, r.sid = some sd → sd ∈ z.settled
  settledFull : ∀ sd ∈ z.settled, ∃ x ∈ z.names, x.2 = sd ∧ ∀ k < x.1.plan.fresh, ∃ i, ((sd, k), i) ∈ z.index
  decodes : ∀ r ∈ z.runs, ∀ P, r.st.part = some P → (Part.tags F M P).isSome
  otherName : ∀ r ∈ z.runs, r.other = none → r.sid = none

/-- The empty state is good. -/
theorem RState.good_init (c : Corruption) : (RState.init F M).Good c := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [RState.init, RState.Kept, RState.Bodies]

/-- A state that agrees with a good one on the runs, the names, the kept nonces, the batches that joined and the index, and
has read at least as much, is good. -/
theorem RState.Good.congr {c : Corruption} {z z' : RState F M} (h : z.Good c) (hr : z'.runs = z.runs)
    (hn : z'.names = z.names) (hrd : z.read ⊆ z'.read) (hk : z'.kept = z.kept) (hs : z'.settled = z.settled)
    (hi : z'.index = z.index) : z'.Good c := by
  obtain ⟨⟨n1, n2, n3⟩, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩ := h
  have hf : ∀ sd, z'.firstAt sd = z.firstAt sd := fun sd => by simp only [RState.firstAt, hn]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]; exact n1
  · rw [hn]; intro x hx hok o ho
    obtain ⟨a, b⟩ := n2 x hx hok o ho
    exact ⟨hrd a, fun m => by rw [hf, hf]; exact b m⟩
  · rw [hr, hn]; exact n3
  · rw [hr]; exact own
  · rw [hr]; exact hon
  · rw [hr, hk]; exact tk
  · intro e he; rw [hk] at he
    obtain ⟨rq, h1, h2, h3, r, hr', h4⟩ := kept e he
    exact ⟨rq, hn ▸ h1, h2, h3, r, hr ▸ hr', h4⟩
  · intro r hr' r' hr''; rw [hr] at hr' hr''; exact bod r hr' r' hr''
  · intro r hr'; rw [hr] at hr' ⊢; exact par r hr'
  · rw [hr]; exact sp
  · rw [hr]; exact np
  · rw [hr]; exact nn
  · rw [hr, hs]; exact dj
  · rw [hs, hn, hi]; exact sf
  · rw [hr]; exact dec
  · rw [hr]; exact onm

theorem RState.Good.slip {c : Corruption} {z : RState F M} (h : z.Good c) (k : SlipKind) (b : Prop) : (z.slip k b).Good c := by
  unfold RState.slip; split_ifs
  · exact h.congr rfl rfl (fun _ x => x) rfl rfl rfl
  · exact h
theorem RState.Good.keyCheck {c : Corruption} {z : RState F M} (h : z.Good c) (hid : List B32) : (z.keyCheck hid).Good c :=
  h.slip _ _
theorem RState.Good.known {c : Corruption} {z : RState F M} (h : z.Good c) (c' : Corruption) (rq : Request) (sd : Sid)
    (seed : Piece → Sid → Seed F M) : (z.known c' rq sd seed).Good c := h.congr rfl rfl (fun _ x => x) rfl rfl rfl

@[simp] theorem RState.slip_runs (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).runs = z.runs := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem RState.slip_names (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).names = z.names := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem RState.slip_read (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).read = z.read := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem RState.slip_kept (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).kept = z.kept := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem RState.slip_settled (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).settled = z.settled := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem RState.slip_index (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).index = z.index := by
  unfold RState.slip; split_ifs <;> rfl
@[simp] theorem RState.slip_dealt (z : RState F M) (k : SlipKind) (b : Prop) : (z.slip k b).dealt = z.dealt := by
  unfold RState.slip; split_ifs <;> rfl
/-- A state with a slip noted is not live. -/
theorem RState.live_of_slip {z : RState F M} {k : SlipKind} {b : Prop} (h : (z.slip k b).Live) : ¬ b ∧ z.Live := by
  unfold RState.slip RState.Live at *
  split_ifs at h with hb
  · simp at h
  · exact ⟨hb, h⟩
/-- A state that agrees with a good one on the runs, the kept nonces, the batches that joined and the index, has read at least
as much, has the names as a prefix of its own, and whose names hold, is good. -/
theorem RState.Good.congr' {c : Corruption} {z z' : RState F M} (h : z.Good c) (hN : z'.Names) (hr : z'.runs = z.runs)
    (hn : z.names <+: z'.names) (hk : z'.kept = z.kept) (hs : z'.settled = z.settled)
    (hi : z'.index = z.index) : z'.Good c := by
  obtain ⟨_, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩ := h
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact own
  · rw [hr]; exact hon
  · rw [hr, hk]; exact tk
  · intro e he; rw [hk] at he
    obtain ⟨rq, h1, h2, h3, r, hr', h4⟩ := kept e he
    exact ⟨rq, hn.subset h1, h2, h3, r, hr ▸ hr', h4⟩
  · intro r hr' r' hr''; rw [hr] at hr' hr''; exact bod r hr' r' hr''
  · intro r hr'; rw [hr] at hr' ⊢; exact par r hr'
  · rw [hr]; exact sp
  · rw [hr]; exact np
  · rw [hr]; exact nn
  · rw [hr, hs]; exact dj
  · rw [hs, hi]; intro sd hsd
    obtain ⟨x, hx, h1, h2⟩ := sf sd hsd
    exact ⟨x, hn.subset hx, h1, h2⟩
  · rw [hr]; exact dec
  · rw [hr]; exact onm

/-- **A name from the oracle** keeps a good state good, if no clash is noted. -/
theorem RState.Good.named {c : Corruption} {z : RState F M} (h : z.Good c) (rq : Request) (sd : Sid)
    (hl : (z.named rq sd).Live) : (z.named rq sd).Good c := by
  have hz1 : ∀ z1 : RState F M, z1.Good c → z.read ⊆ z1.read → z1.names = z.names →
      (rq.plan.Ok → ∀ o ∈ rq.plan.old, o.1 ∈ z1.read) → ¬ z1.clash rq sd →
      ({ z1.slip .clash (z1.clash rq sd) with names := z1.names ++ [(rq, sd)] } : RState F M).Good c := by
    intro z1 h1 hrd hn hrq hnc
    have hnc1 : ∀ x ∈ z1.names, x.2 = sd → x.1 = rq := fun x hx e => by
      by_contra ne; exact hnc (.inl ⟨x, hx, e, ne⟩)
    have hnc2 : sd ∈ z1.read → ∃ x ∈ z1.names, x.2 = sd := fun hs => by
      by_contra ne; push_neg at ne; exact hnc (.inr ⟨hs, ne⟩)
    refine (h1.slip .clash _).congr' ⟨?_, ?_, ?_⟩ rfl (by simp only [RState.slip_names]; exact List.prefix_append _ _)
      rfl rfl rfl
    · -- one request for each name
      intro x hx y hy e
      simp only [List.mem_append, List.mem_singleton] at hx hy
      rcases hx with hx | rfl <;> rcases hy with hy | rfl
      · exact h1.names.one x hx y hy e
      · exact hnc1 x hx e
      · exact (hnc1 y hy e.symm).symm
      · rfl
    · -- old names
      have hsd : sd ∈ z1.read → sd ∈ z1.names.map (·.2) := fun hs => by
        obtain ⟨y, hy, e⟩ := hnc2 hs; exact List.mem_map.2 ⟨y, hy, e⟩
      intro x hx hok o ho
      simp only [List.mem_append, List.mem_singleton] at hx
      simp only [RState.firstAt, RState.slip_read, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton]
      rcases hx with hx | rfl
      · obtain ⟨a, b⟩ := h1.names.old x hx hok o ho
        simp only [RState.firstAt] at b
        refine ⟨a, fun m => ?_⟩
        have hx2 : x.2 ∈ z1.names.map (·.2) := List.mem_map_of_mem hx
        have m' : o.1 ∈ z1.names.map (·.2) := by
          rcases m with m | m
          · exact m
          · rw [m] at a ⊢; exact hsd a
        rw [List.idxOf_append_of_mem m', List.idxOf_append_of_mem hx2]; exact b m'
      · refine ⟨hrq hok o ho, fun m => ?_⟩
        by_cases hin : sd ∈ z1.names.map (·.2)
        · obtain ⟨y, hy, e⟩ := List.mem_map.1 hin
          have hyr : y.1 = (rq, sd).1 := hnc1 y hy e
          have m' : o.1 ∈ z1.names.map (·.2) := by
            rcases m with m | m
            · exact m
            · rw [m]; exact hin
          obtain ⟨-, b⟩ := h1.names.old y hy (hyr ▸ hok) o (hyr ▸ ho)
          simp only [RState.firstAt] at b
          rw [List.idxOf_append_of_mem m', List.idxOf_append_of_mem hin, ← e]; exact b m'
        · rw [List.idxOf_append_of_notMem hin]
          rcases m with m | m
          · rw [List.idxOf_append_of_mem m]
            exact Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem m) (Nat.le_add_right _ _)
          · exact absurd (hsd (m ▸ hrq hok o ho)) hin
    · intro r hr sd' hsd
      obtain ⟨rq', h1', h2'⟩ := h1.names.runs r (by simpa using hr) sd' hsd
      exact ⟨rq', h1', List.mem_append_left _ h2'⟩
  unfold RState.named at hl ⊢
  split_ifs with hok
  · refine hz1 _ (h.congr rfl rfl (fun _ x => List.mem_append_left _ x) rfl rfl rfl) (fun _ x => List.mem_append_left _ x) rfl
      (fun _ o ho => List.mem_append_right _ (List.mem_map_of_mem ho)) ?_
    simp only [hok, if_true] at hl
    exact (RState.live_of_slip hl).1
  · refine hz1 _ h (fun _ x => x) rfl (fun h' => absurd h' hok) ?_
    simp only [hok, if_false] at hl
    exact (RState.live_of_slip hl).1
/-- What the structural invariant reads of a run. -/
def Run.shape (r : Run F M) :=
  (r.party, r.me, r.plan, r.own, r.other, r.sid, r.done, r.st.part, r.st.mine, r.st.theirs)

theorem Run.request_eq_of_shape {r r' : Run F M} (h : r.shape = r'.shape) : r.request = r'.request := by
  simp only [Run.shape, Prod.mk.injEq] at h
  obtain ⟨-, h2, h3, h4, h5, -⟩ := h
  simp only [Run.request, h2, h3, h4, h5]

/-- Runs with the same shapes, in the same order, keep the invariant. -/
theorem RState.Good.of_shape {c : Corruption} {z z' : RState F M} (h : z.Good c)
    (hr : z'.runs.map Run.shape = z.runs.map Run.shape) (hn : z'.names = z.names) (hrd : z.read ⊆ z'.read)
    (hk : z'.kept = z.kept) (hs : z'.settled = z.settled) (hi : z'.index = z.index) : z'.Good c := by
  have back : ∀ y ∈ z'.runs, ∃ x ∈ z.runs, x.shape = y.shape := fun y hy => by
    have : y.shape ∈ z.runs.map Run.shape := hr ▸ List.mem_map_of_mem hy
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this; exact ⟨x, hx, e⟩
  have fwd : ∀ x ∈ z.runs, ∃ y ∈ z'.runs, x.shape = y.shape := fun x hx => by
    have : x.shape ∈ z'.runs.map Run.shape := hr.symm ▸ List.mem_map_of_mem hx
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this; exact ⟨y, hy, e.symm⟩
  have hg : z'.Good c := by
    obtain ⟨⟨n1, n2, n3⟩, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩ := h
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hn]; exact n1
    · have hf : ∀ sd, z'.firstAt sd = z.firstAt sd := fun sd => by simp only [RState.firstAt, hn]
      rw [hn]; intro x hx hok o ho
      obtain ⟨a, b⟩ := n2 x hx hok o ho
      exact ⟨hrd a, fun m => by rw [hf, hf]; exact b m⟩
    · intro y hy sd hsd
      obtain ⟨x, hx, e⟩ := back y hy
      have e' := e; simp only [Run.shape, Prod.mk.injEq] at e'
      obtain ⟨rq, h1, h2⟩ := n3 x hx sd (e'.2.2.2.2.2.1 ▸ hsd)
      exact ⟨rq, (Run.request_eq_of_shape e) ▸ h1, hn ▸ h2⟩
    · have : z'.runs.map Run.own = z.runs.map Run.own := by
        have := congrArg (List.map fun s => s.2.2.2.1) hr
        simpa [List.map_map, Function.comp_def, Run.shape] using this
      rw [this]; exact own
    · intro y hy
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, -⟩ := e
      rw [← e1, ← e2, ← e3]; exact hon x hx
    · intro y hy o ho
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      obtain ⟨e1, -, e3, -⟩ := e
      rw [← e1, ← e3, hk]; exact tk x hx o (e3 ▸ ho)
    · intro en he; rw [hk] at he
      obtain ⟨rq, h1, h2, h3, x, hx, h4⟩ := kept en he
      obtain ⟨y, hy, e⟩ := fwd x hx
      simp only [Run.shape, Prod.mk.injEq] at e
      obtain ⟨e1, -, -, -, -, e6, e7, -⟩ := e
      exact ⟨rq, hn ▸ h1, h2, h3, y, hy, e1 ▸ h4.1, e6 ▸ h4.2.1, e7 ▸ h4.2.2⟩
    · intro y hy y' hy' rq sd hrq hsd hsd' hme h1 h2
      obtain ⟨x, hx, e⟩ := back y hy
      obtain ⟨x', hx', e'⟩ := back y' hy'
      have er := Run.request_eq_of_shape e
      simp only [Run.shape, Prod.mk.injEq] at e e'
      rw [← e.2.2.2.2.2.2.2.2.2, ← e'.2.2.2.2.2.2.2.2.1]
      exact bod x hx x' hx' rq sd (er ▸ hrq) (e.2.2.2.2.2.1 ▸ hsd) (e'.2.2.2.2.2.1 ▸ hsd')
        (by rw [e.2.1, e'.2.1]; exact hme) h1 h2
    · intro y hy rq sd hrq hsd h1 h2 hth
      obtain ⟨x, hx, e⟩ := back y hy
      have er := Run.request_eq_of_shape e
      simp only [Run.shape, Prod.mk.injEq] at e
      obtain ⟨x', hx', hme, hsd'⟩ := par x hx rq sd (er ▸ hrq) (e.2.2.2.2.2.1 ▸ hsd) h1 h2
        (e.2.2.2.2.2.2.2.2.2 ▸ hth)
      obtain ⟨y', hy', e'⟩ := fwd x' hx'
      simp only [Run.shape, Prod.mk.injEq] at e'
      exact ⟨y', hy', e'.2.1 ▸ e.2.1 ▸ hme, e'.2.2.2.2.2.1 ▸ hsd'⟩
    · intro y hy hm
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      rw [← e.2.2.2.2.2.2.2.1]; exact sp x hx (e.2.2.2.2.2.2.2.2.1 ▸ hm)
    · intro y hy hp
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      rw [← e.2.2.2.2.2.2.2.2.1, ← e.2.2.2.2.2.2.2.2.2, ← e.2.2.2.2.2.2.1]
      exact np x hx (e.2.2.2.2.2.2.2.1 ▸ hp)
    · intro y hy hn'
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      rw [← e.2.2.2.2.2.2.2.1, ← e.2.2.2.2.1]; exact nn x hx (e.2.2.2.2.2.1 ▸ hn')
    · intro y hy hd sd hsd
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      rw [hs]; exact dj x hx (e.2.2.2.2.2.2.1 ▸ hd) sd (e.2.2.2.2.2.1 ▸ hsd)
    · rw [hs, hn, hi]; exact sf
    · intro y hy P hP
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      exact dec x hx P (e.2.2.2.2.2.2.2.1 ▸ hP)
    · intro y hy ho
      obtain ⟨x, hx, e⟩ := back y hy
      simp only [Run.shape, Prod.mk.injEq] at e
      rw [← e.2.2.2.2.2.1]; exact onm x hx (e.2.2.2.2.1 ▸ ho)
  exact hg

/-- A run that fails keeps the invariant. -/
theorem RState.Good.failRun {c : Corruption} {z : RState F M} (h : z.Good c) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) : (z.failRun i r).Good c := by
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
  have hset : (z.setRun i { r with st := { r.st with failed := true } }).runs.map Run.shape = z.runs.map Run.shape := by
    simp only [RState.setRun, List.map_set]
    have : Run.shape { r with st := { r.st with failed := true } } = (z.runs.map Run.shape)[i]'(by simpa using hlt) := by
      simp [hri, Run.shape]
    rw [this, List.set_getElem_self]
  unfold RState.failRun
  split_ifs
  · exact h.of_shape hset rfl (fun _ x => x) rfl rfl rfl
  · exact h.of_shape hset rfl (fun _ x => x) rfl rfl rfl
theorem Run.request_some {r : Run F M} {rq : Request} (h : r.request = some rq) :
    rq.plan = r.plan ∧ (r.me = 0 → rq.n₁ = r.own) ∧ (r.me ≠ 0 → rq.n₂ = r.own) := by
  unfold Run.request at h
  cases ho : r.other with
  | none => rw [ho] at h; simp at h
  | some o =>
    rw [ho] at h; simp only [Option.map_some, Option.some.injEq] at h
    split_ifs at h with hm <;> subst h <;> simp [hm]

theorem Fin2.eq_of_ne_of_ne {a b c : Fin 2} (h1 : a ≠ c) (h2 : b ≠ c) : a = b := by
  revert h1 h2; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

/-- **At most one run for each name and role.** -/
theorem RState.Good.unique {c : Corruption} {z : RState F M} (h : z.Good c) {r₁ r₂ : Run F M} (h₁ : r₁ ∈ z.runs)
    (h₂ : r₂ ∈ z.runs) (hme : r₁.me = r₂.me) {sd : Sid} (hs₁ : r₁.sid = some sd) (hs₂ : r₂.sid = some sd) : r₁ = r₂ := by
  obtain ⟨rq₁, e₁, n₁⟩ := h.names.runs r₁ h₁ sd hs₁
  obtain ⟨rq₂, e₂, n₂⟩ := h.names.runs r₂ h₂ sd hs₂
  have := h.names.one _ n₁ _ n₂ rfl
  simp only at this; subst this
  obtain ⟨-, a₁, b₁⟩ := Run.request_some e₁
  obtain ⟨-, a₂, b₂⟩ := Run.request_some e₂
  refine List.inj_on_of_nodup_map h.own h₁ h₂ ?_
  by_cases hm : r₁.me = 0
  · rw [← a₁ hm, ← a₂ (hme ▸ hm)]
  · rw [← b₁ hm, ← b₂ (hme ▸ hm)]

/-- **A new run** keeps the invariant: its own bytes are new, it is the honest party's run in its role with a plan that it
took and whose old nonces it kept, it has sent and taken nothing, and if it has a name then it has its other bytes and its
request is under that name. -/
theorem RState.Good.addRun {c : Corruption} {z : RState F M} (h : z.Good c) (nr : Run F M)
    (hown : nr.own ∉ z.runs.map Run.own)
    (hhon : nr.party = nr.plan.roles (roleOf nr.me) ∧ ¬ c.At nr.plan.roles (roleOf nr.me) ∧ nr.plan.Ok)
    (htk : ∀ o ∈ nr.plan.old, ∃ g, (nr.party, o.1, o.2.val, nr.plan.roles, g) ∈ z.kept)
    (hst : nr.st.part = none ∧ nr.st.mine = [] ∧ nr.st.theirs = [] ∧ nr.done = false)
    (hno : nr.sid = none ↔ nr.other = none)
    (hnames : ∀ sd, nr.sid = some sd → ∃ rq, nr.request = some rq ∧ (rq, sd) ∈ z.names) :
    ({ z with runs := z.runs ++ [nr] } : RState F M).Good c := by
  obtain ⟨hpart, hmine, hth, hdone⟩ := hst
  have mem : ∀ y ∈ z.runs ++ [nr], y ∈ z.runs ∨ y = nr := fun y hy => by simpa using hy
  -- a run of the old state never shares a name and a role with the new run
  have sep : ∀ r ∈ z.runs, ∀ sd, r.sid = some sd → nr.sid = some sd → r.me ≠ nr.me := by
    intro r hr sd hs hns hme
    obtain ⟨rq, e, n⟩ := h.names.runs r hr sd hs
    obtain ⟨rq', e', n'⟩ := hnames sd hns
    have := h.names.one _ n _ n' rfl; simp only at this; subst this
    obtain ⟨-, a, b⟩ := Run.request_some e
    obtain ⟨-, a', b'⟩ := Run.request_some e'
    apply hown; refine List.mem_map.2 ⟨r, hr, ?_⟩
    by_cases hm : r.me = 0
    · rw [← a hm, a' (hme ▸ hm)]
    · rw [← b hm, b' (hme ▸ hm)]
  obtain ⟨⟨n1, n2, n3⟩, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩ := h
  refine ⟨⟨n1, n2, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sf, ?_, ?_⟩
  · intro y hy sd hsd
    rcases mem y hy with hy | rfl
    · exact n3 y hy sd hsd
    · exact hnames sd hsd
  · simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨own, List.nodup_singleton _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; rintro rfl; exact hown ha
  · intro y hy; rcases mem y hy with hy | rfl
    · exact hon y hy
    · exact hhon
  · intro y hy; rcases mem y hy with hy | rfl
    · exact tk y hy
    · exact htk
  · intro e he
    obtain ⟨rq, h1, h2, h3, x, hx, h4⟩ := kept e he
    exact ⟨rq, h1, h2, h3, x, List.mem_append_left _ hx, h4⟩
  · intro y hy y' hy' rq sd hrq hsd hsd' hme h1 h2
    rcases mem y hy with hy0 | rfl
    · rcases mem y' hy' with hy1 | rfl
      · exact bod y hy0 y' hy1 rq sd hrq hsd hsd' hme h1 h2
      · -- the new run as the partner: the old run took nothing from an honest signer
        rw [hmine]
        by_contra hne
        have hne' : y.st.theirs ≠ [] := fun e => hne (by rw [e])
        obtain ⟨x, hx, hxme, hxsd⟩ := par y hy0 rq sd hrq hsd h1 h2 hne'
        exact sep x hx sd hxsd hsd' (Fin2.eq_of_ne_of_ne hxme hme)
    · rw [hth]; exact List.nil_prefix
  · intro y hy rq sd hrq hsd h1 h2 hne
    rcases mem y hy with hy | rfl
    · obtain ⟨x, hx, h3, h4⟩ := par y hy rq sd hrq hsd h1 h2 hne
      exact ⟨x, List.mem_append_left _ hx, h3, h4⟩
    · exact absurd hth hne
  · intro y hy hm; rcases mem y hy with hy | rfl
    · exact sp y hy hm
    · exact absurd hmine hm
  · intro y hy hp; rcases mem y hy with hy | rfl
    · exact np y hy hp
    · exact ⟨hmine, hth, hdone⟩
  · intro y hy hs; rcases mem y hy with hy | rfl
    · exact nn y hy hs
    · exact ⟨hpart, hno.1 hs⟩
  · intro y hy hd; rcases mem y hy with hy | rfl
    · exact dj y hy hd
    · simp [hdone] at hd
  · intro y hy P hP; rcases mem y hy with hy | rfl
    · exact dec y hy P hP
    · simp [hpart] at hP
  · intro y hy ho; rcases mem y hy with hy | rfl
    · exact onm y hy ho
    · exact hno.2 ho

theorem List.mem_set_of_ne' {α : Type} {l : List α} {i : ℕ} {r x b : α} (hx : x ∈ l) (hi : l[i]? = some r) (hne : x ≠ r) :
    x ∈ l.set i b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
  have hji : j ≠ i := by rintro rfl; exact hne (Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hi))
  exact List.mem_iff_getElem.2 ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

/-- **A run that gets its name** keeps the invariant, if its request is under that name. -/
theorem RState.Good.nameRun {c : Corruption} {z : RState F M} (h : z.Good c) {i : ℕ} {r : Run F M}
    (hi : z.runs[i]? = some r) (hsd0 : r.sid = none) (n₂ : B32) (sd : Sid)
    (hnames : ∃ rq, ({ r with other := some n₂, sid := some sd } : Run F M).request = some rq ∧ (rq, sd) ∈ z.names) :
    (z.setRun i { r with other := some n₂, sid := some sd }).Good c := by
  set nr : Run F M := { r with other := some n₂, sid := some sd } with hnr
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
  obtain ⟨hpart, hoth⟩ := h.noName r hr hsd0
  obtain ⟨hmine, hth, hdone⟩ := h.noPart r hr hpart
  have mem : ∀ y ∈ (z.setRun i nr).runs, y ∈ z.runs ∨ y = nr := fun y hy => List.mem_or_eq_of_mem_set hy
  have keep : ∀ x ∈ z.runs, x.sid ≠ none → x ∈ (z.setRun i nr).runs := fun x hx hs =>
    List.mem_set_of_ne' hx hi (by rintro rfl; exact hs hsd0)
  have sep : ∀ x ∈ z.runs, x.sid = some sd → x.me ≠ nr.me := by
    intro x hx hs hme
    obtain ⟨rq, e, n⟩ := h.names.runs x hx sd hs
    obtain ⟨rq', e', n'⟩ := hnames
    have := h.names.one _ n _ n' rfl; simp only at this; subst this
    obtain ⟨-, a, b⟩ := Run.request_some e
    obtain ⟨-, a', b'⟩ := Run.request_some e'
    have hown : x.own = r.own := by
      by_cases hm : x.me = 0
      · rw [← a hm, a' (hme ▸ hm)]
      · rw [← b hm, b' (hme ▸ hm)]
    have := List.inj_on_of_nodup_map h.own hx hr hown
    subst this; rw [hsd0] at hs; simp at hs
  obtain ⟨⟨n1, n2, n3⟩, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩ := h
  refine ⟨⟨n1, n2, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sf, ?_, ?_⟩
  · intro y hy sd' hsd'
    rcases mem y hy with hy | rfl
    · exact n3 y hy sd' hsd'
    · simp only [hnr, Option.some.injEq] at hsd'; subst hsd'; exact hnames
  · simp only [RState.setRun, List.map_set]
    have : nr.own = (z.runs.map Run.own)[i]'(by simpa using hlt) := by simp [hri, hnr]
    rw [this, List.set_getElem_self]; exact own
  · intro y hy; rcases mem y hy with hy | rfl
    · exact hon y hy
    · exact hon r hr
  · intro y hy; rcases mem y hy with hy | rfl
    · exact tk y hy
    · exact tk r hr
  · intro e he
    obtain ⟨rq, h1, h2, h3, x, hx, h4⟩ := kept e he
    exact ⟨rq, h1, h2, h3, x, keep x hx (by rw [h4.2.1]; simp), h4⟩
  · intro y hy y' hy' rq sd' hrq hsd hsd' hme h1 h2
    rcases mem y hy with hy0 | rfl
    · rcases mem y' hy' with hy1 | rfl
      · exact bod y hy0 y' hy1 rq sd' hrq hsd hsd' hme h1 h2
      · simp only [hnr, Option.some.injEq] at hsd'; subst hsd'
        show y.st.theirs <+: r.st.mine
        rw [hmine]
        by_contra hne
        have hne' : y.st.theirs ≠ [] := fun e => hne (by rw [e])
        obtain ⟨x, hx, hxme, hxsd⟩ := par y hy0 rq _ hrq hsd h1 h2 hne'
        exact sep x hx hxsd (Fin2.eq_of_ne_of_ne hxme hme)
    · show r.st.theirs <+: _; rw [hth]; exact List.nil_prefix
  · intro y hy rq sd' hrq hsd h1 h2 hne
    rcases mem y hy with hy | rfl
    · obtain ⟨x, hx, h3, h4⟩ := par y hy rq sd' hrq hsd h1 h2 hne
      exact ⟨x, keep x hx (by rw [h4]; simp), h3, h4⟩
    · exact absurd hth hne
  · intro y hy hm; rcases mem y hy with hy | rfl
    · exact sp y hy hm
    · exact absurd hmine hm
  · intro y hy hp; rcases mem y hy with hy | rfl
    · exact np y hy hp
    · exact ⟨hmine, hth, hdone⟩
  · intro y hy hs; rcases mem y hy with hy | rfl
    · exact nn y hy hs
    · simp [hnr] at hs
  · intro y hy hd; rcases mem y hy with hy | rfl
    · exact dj y hy hd
    · simp [hnr, hdone] at hd
  · intro y hy P hP; rcases mem y hy with hy | rfl
    · exact dec y hy P hP
    · simp [hnr, hpart] at hP
  · intro y hy ho; rcases mem y hy with hy | rfl
    · exact onm y hy ho
    · simp [hnr] at ho
theorem List.prefix_concat_of_getElem? {α : Type} {l m : List α} {b : α} (h : l <+: m) (hb : m[l.length]? = some b) :
    l ++ [b] <+: m := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp at hb
  | cons a t =>
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hb
    subst hb; exact ⟨t, by simp⟩

/-- A run of the new list of runs is the changed run, or another run of the old list, with other own bytes. -/
theorem RState.Good.mem_set {c : Corruption} {z : RState F M} (h : z.Good c) {i : ℕ} {r r' y : Run F M}
    (hi : z.runs[i]? = some r) (hy : y ∈ z.runs.set i r') : y = r' ∨ (y ∈ z.runs ∧ y.own ≠ r.own) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  by_cases hji : i = j
  · subst hji; left; simp
  · right
    have hj' : j < z.runs.length := by simpa using hj
    rw [List.getElem_set_ne hji]
    refine ⟨List.getElem_mem hj', fun e => hji ?_⟩
    have hil : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
    have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
    have := List.Nodup.getElem_inj_iff (l := z.runs.map Run.own) h.own (i := j) (j := i)
      (hi := by simpa using hj') (hj := by simpa using hil)
    exact (this.1 (by simp [e, hri])).symm

/-- **One run changes.** Its identity stays, it may take its part (which decodes), it may send more bodies (holding a part), it
may take one more body (from an honest signer only the one that the other run sent next), it stays done once done, and the
nonces that it keeps, the batches that join and their indices are as the invariant wants. Then the invariant holds. -/
theorem RState.Good.updateRun {c : Corruption} {z z' : RState F M} (h : z.Good c) {i : ℕ} {r r' : Run F M}
    (hi : z.runs[i]? = some r) (hrs : z'.runs = z.runs.set i r') (hn : z'.names = z.names) (hrd : z.read ⊆ z'.read)
    (hid : r'.party = r.party ∧ r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ r'.other = r.other ∧ r'.sid = r.sid)
    (hsd : r.sid.isSome)
    (hpart : r'.st.part = r.st.part ∨ (r.st.part = none ∧ ∃ P, r'.st.part = some P ∧ (Part.tags F M P).isSome))
    (hmine : r.st.mine <+: r'.st.mine) (hsent : r'.st.mine ≠ [] → r'.st.part.isSome)
    (hth : r'.st.theirs = r.st.theirs ∨ ∃ b, r'.st.theirs = r.st.theirs ++ [b] ∧
      ∀ rq, r.request = some rq → ¬ c.At rq.plan.roles 1 → ¬ c.At rq.plan.roles 2 →
        ∃ r'' ∈ z.runs, r''.me ≠ r.me ∧ r''.sid = r.sid ∧ r''.st.mine[r.st.theirs.length]? = some b)
    (hnp : r'.st.part = none → r'.st.mine = [] ∧ r'.st.theirs = [] ∧ r'.done = false)
    (hdone : r.done → r'.done) (hkk : z.kept ⊆ z'.kept)
    (hk : ∀ e ∈ z'.kept, e ∈ z.kept ∨ (e.1 = r'.party ∧ r'.sid = some e.2.1 ∧ r'.done ∧
      ∃ rq, r'.request = some rq ∧ e.2.2.2.1 = rq.plan.roles ∧ e.2.2.1 < rq.plan.fresh))
    (hss : z.settled ⊆ z'.settled) (hii : z.index ⊆ z'.index)
    (hsf : ∀ sd ∈ z'.settled, sd ∉ z.settled →
      ∃ x ∈ z.names, x.2 = sd ∧ ∀ k < x.1.plan.fresh, ∃ j, ((sd, k), j) ∈ z'.index)
    (hdj : r'.done → ∀ sd, r'.sid = some sd → sd ∈ z'.settled) : z'.Good c := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hid
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
  have hreq : r'.request = r.request := by simp only [Run.request, e2, e3, e4, e5]
  have mem : ∀ y ∈ z'.runs, y = r' ∨ (y ∈ z.runs ∧ y.own ≠ r.own) := fun y hy => h.mem_set hi (hrs ▸ hy)
  have keep : ∀ x ∈ z.runs, x ≠ r → x ∈ z'.runs := fun x hx hne => hrs ▸ List.mem_set_of_ne' hx hi hne
  have hr' : r' ∈ z'.runs := hrs ▸ List.mem_set hlt r'
  -- a run other than the changed one is not it
  have ne : ∀ y ∈ z.runs, y.own ≠ r.own → y ≠ r := fun y _ h' e => h' (e ▸ rfl)
  obtain ⟨⟨n1, n2, n3⟩, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩ := h
  have hgood : z.Good c := ⟨⟨n1, n2, n3⟩, own, hon, tk, kept, bod, par, sp, np, nn, dj, sf, dec, onm⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn]; exact n1
  · have hf : ∀ sd, z'.firstAt sd = z.firstAt sd := fun sd => by simp only [RState.firstAt, hn]
    rw [hn]; intro x hx hok o ho
    obtain ⟨a, b⟩ := n2 x hx hok o ho
    exact ⟨hrd a, fun m => by rw [hf, hf]; exact b m⟩
  · intro y hy sd hs
    rw [hn]
    rcases mem y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact n3 r hr sd (e6 ▸ hs)
    · exact n3 y hy sd hs
  · rw [hrs, List.map_set]
    have : r'.own = (z.runs.map Run.own)[i]'(by simpa using hlt) := by simp [hri, e4]
    rw [this, List.set_getElem_self]; exact own
  · intro y hy; rcases mem y hy with rfl | ⟨hy, -⟩
    · rw [e1, e2, e3]; exact hon r hr
    · exact hon y hy
  · intro y hy o ho; rcases mem y hy with rfl | ⟨hy, -⟩
    · rw [e3] at ho; rw [e1, e3]; exact (tk r hr o ho).imp fun g hg => hkk hg
    · exact (tk y hy o ho).imp fun g hg => hkk hg
  · intro en he
    rcases hk en he with he | ⟨h1, h2, h3, rq, h4, h5, h6⟩
    · obtain ⟨rq, k1, k2, k3, x, hx, k4⟩ := kept en he
      refine ⟨rq, hn ▸ k1, k2, k3, ?_⟩
      by_cases hxr : x = r
      · subst hxr; exact ⟨r', hr', e1 ▸ k4.1, e6 ▸ k4.2.1, hdone k4.2.2⟩
      · exact ⟨x, keep x hx hxr, k4⟩
    · obtain ⟨rq', k3, k4⟩ := n3 r hr en.2.1 (e6 ▸ h2)
      rw [hreq] at h4; rw [h4] at k3; cases k3
      exact ⟨rq, hn ▸ k4, h5, h6, r', hr', h1.symm, h2, h3⟩
  · -- the bodies between two honest runs
    intro y hy y' hy' rq sd hrq hsd hsd' hme h1 h2
    rcases mem y hy with rfl | ⟨hy0, hyo⟩ <;> rcases mem y' hy' with rfl | ⟨hy1, hyo'⟩
    · exact absurd rfl hme
    · -- the changed run took a body
      rw [hreq] at hrq; rw [e6] at hsd; rw [e2] at hme
      rcases hth with e | ⟨b, eb, hb⟩
      · rw [e]; exact bod r hr y' hy1 rq sd hrq hsd hsd' hme h1 h2
      · obtain ⟨r'', hr'', hme'', hsd'', hget⟩ := hb rq hrq h1 h2
        have : r'' = y' := hgood.unique hr'' hy1 (Fin2.eq_of_ne_of_ne hme'' hme) (hsd''.trans hsd) hsd'
        subst this; rw [eb]
        exact List.prefix_concat_of_getElem? (bod r hr r'' hy1 rq sd hrq hsd hsd' hme h1 h2) hget
    · -- the changed run sent more
      rw [e6] at hsd'; rw [e2] at hme
      exact (bod y hy0 r hr rq sd hrq hsd hsd' hme h1 h2).trans hmine
    · exact bod y hy0 y' hy1 rq sd hrq hsd hsd' hme h1 h2
  · intro y hy rq sd hrq hsd h1 h2 hne
    rcases mem y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at hrq; rw [e6] at hsd
      rcases hth with e | ⟨b, -, hb⟩
      · obtain ⟨x, hx, k1, k2⟩ := par r hr rq sd hrq hsd h1 h2 (e ▸ hne)
        exact ⟨x, keep x hx (fun hxr => k1 (hxr ▸ rfl)), e2 ▸ k1, k2⟩
      · obtain ⟨r'', hr'', k1, k2, -⟩ := hb rq hrq h1 h2
        exact ⟨r'', keep r'' hr'' (fun hxr => k1 (hxr ▸ rfl)), e2 ▸ k1, k2.trans (e6.symm.trans (e6 ▸ hsd))⟩
    · obtain ⟨x, hx, k1, k2⟩ := par y hy rq sd hrq hsd h1 h2 hne
      by_cases hxr : x = r
      · subst hxr; exact ⟨r', hr', e2 ▸ k1, e6 ▸ k2⟩
      · exact ⟨x, keep x hx hxr, k1, k2⟩
  · intro y hy hm; rcases mem y hy with rfl | ⟨hy, -⟩
    · exact hsent hm
    · exact sp y hy hm
  · intro y hy hp; rcases mem y hy with rfl | ⟨hy, -⟩
    · exact hnp hp
    · exact np y hy hp
  · intro y hy hs; rcases mem y hy with rfl | ⟨hy, -⟩
    · rw [e6] at hs; simp [hs] at hsd
    · exact nn y hy hs
  · intro y hy hd sd hs; rcases mem y hy with rfl | ⟨hy, -⟩
    · exact hdj hd sd hs
    · exact hss (dj y hy hd sd hs)
  · intro sd hs
    by_cases hold : sd ∈ z.settled
    · obtain ⟨x, hx, k1, k2⟩ := sf sd hold
      exact ⟨x, hn ▸ hx, k1, fun k hk => (k2 k hk).imp fun j hj => hii hj⟩
    · obtain ⟨x, hx, k1, k2⟩ := hsf sd hs hold
      exact ⟨x, hn ▸ hx, k1, k2⟩
  · intro y hy P hP; rcases mem y hy with rfl | ⟨hy, -⟩
    · rcases hpart with e | ⟨-, Q, hQ, hdec⟩
      · exact dec r hr P (e ▸ hP)
      · rw [hQ] at hP; cases hP; exact hdec
    · exact dec y hy P hP
  · intro y hy ho; rcases mem y hy with rfl | ⟨hy, -⟩
    · rw [e5] at ho; have := onm r hr ho; rw [this] at hsd; simp at hsd
    · exact onm y hy ho
/-- **One run changes, and nothing else.** As `updateRun`, for a change of one run that keeps its done flag and touches no kept
nonce, joined batch or index. -/
theorem RState.Good.setRun' {c : Corruption} {z : RState F M} (h : z.Good c) {i : ℕ} {r r' : Run F M}
    (hi : z.runs[i]? = some r)
    (hid : r'.party = r.party ∧ r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ r'.other = r.other ∧ r'.sid = r.sid)
    (hsd : r.sid.isSome)
    (hpart : r'.st.part = r.st.part ∨ (r.st.part = none ∧ ∃ P, r'.st.part = some P ∧ (Part.tags F M P).isSome))
    (hmine : r.st.mine <+: r'.st.mine) (hsent : r'.st.mine ≠ [] → r'.st.part.isSome)
    (hth : r'.st.theirs = r.st.theirs ∨ ∃ b, r'.st.theirs = r.st.theirs ++ [b] ∧
      ∀ rq, r.request = some rq → ¬ c.At rq.plan.roles 1 → ¬ c.At rq.plan.roles 2 →
        ∃ r'' ∈ z.runs, r''.me ≠ r.me ∧ r''.sid = r.sid ∧ r''.st.mine[r.st.theirs.length]? = some b)
    (hnp : r'.st.part = none → r'.st.mine = [] ∧ r'.st.theirs = [] ∧ r'.done = false)
    (hdone : r'.done = r.done) : (z.setRun i r').Good c := by
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  refine h.updateRun hi rfl rfl (fun _ x => x) hid hsd hpart hmine hsent hth hnp (fun d => hdone ▸ d) (fun _ x => x)
    (fun e he => .inl he) (fun _ x => x) (fun _ x => x) (fun sd hs hn => absurd hs hn) ?_
  intro hd sd hs
  rw [hdone] at hd; rw [hid.2.2.2.2.2] at hs
  exact h.doneJoined r hr hd sd hs
/-! ## The endings of a taken body -/

/-- What taking a body does to a run's exchange: the part stays; the bodies sent only grow; the bodies taken stay or gain the
body; an answer keeps the failure flag and has taken the body; no answer means the run failed. -/
def TakeFacts (st : RunState F M) (b : Body F) (r : Option (Option (Body F) × Bool) × RunState F M) : Prop :=
  r.2.part = st.part ∧ st.mine <+: r.2.mine ∧ (r.2.theirs = st.theirs ∨ r.2.theirs = st.theirs ++ [b]) ∧
    (r.1.isSome → r.2.failed = st.failed ∧ r.2.theirs = st.theirs ++ [b]) ∧ (r.1 = none → r.2.failed = true)

/-- Keeps the fresh nonces of a delivered run under the name `sd`, with the roundings `g`. -/
def RState.keepAt (z : RState F M) (r : Run F M) (sd : Sid) (g : ℕ → Vec 5 (ZMod 8)) : RState F M :=
  { z with kept := z.kept ++ (List.range r.plan.fresh).map fun k => (r.party, sd, k, r.plan.roles, g k) }
theorem RState.keep_eq_keepAt (z : RState F M) (r : Run F M) (I : Inputs F M) :
    z.keep r I = z.keepAt r I.sid fun k => I.gFresh r.st (toCap k) := rfl

/-- The route of a taken body: from an honest other signer, the body that its run sent next. -/
def RState.Route (c : Corruption) (z : RState F M) (r : Run F M) (b : Body F) : Prop :=
  ∀ rq, r.request = some rq → ¬ c.At rq.plan.roles (roleOf (1 - r.me)) →
    ∃ r' ∈ z.runs, r'.me = 1 - r.me ∧ r'.sid = r.sid ∧ r'.st.mine[r.st.theirs.length]? = some b

theorem Fin2.sub_ne (a : Fin 2) : 1 - a ≠ a := by fin_cases a <;> decide
theorem Fin2.roleOf_other {c : Corruption} {roles : Roles} (a : Fin 2) (h1 : ¬ c.At roles 1) (h2 : ¬ c.At roles 2) :
    ¬ c.At roles (roleOf (1 - a)) := by
  fin_cases a
  · first | exact h2 | simpa [roleOf] using h2
  · first | exact h1 | simpa [roleOf] using h1

/-- The premises of a taken body's endings: the run, its name and part, it has not failed and is not done, what taking did
to its exchange, and the route of the body. -/
structure TakeIn (c : Corruption) (z : RState F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M)
    (b : Body F) (out : Option (Option (Body F) × Bool)) (st : RunState F M) : Prop where
  good : z.Good c
  hi : z.runs[i]? = some r
  hrq : r.request = some rq
  hsd : r.sid = some sd
  hP : r.st.part = some P
  hf : r.st.failed = false
  hd : r.done = false
  facts : TakeFacts r.st b (out, st)
  route : z.Route c r b

/-- The run after it took a body. -/
def Run.took (r : Run F M) (st : RunState F M) : Run F M := { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) }

theorem TakeIn.theirs {c : Corruption} {z : RState F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid} {P : Part F M}
    {b : Body F} {out : Option (Option (Body F) × Bool)} {st : RunState F M} (h : TakeIn c z i r rq sd P b out st) :
    (r.took st).st.theirs = r.st.theirs ∨ ∃ b', (r.took st).st.theirs = r.st.theirs ++ [b'] ∧
      ∀ rq, r.request = some rq → ¬ c.At rq.plan.roles 1 → ¬ c.At rq.plan.roles 2 →
        ∃ r'' ∈ z.runs, r''.me ≠ r.me ∧ r''.sid = r.sid ∧ r''.st.mine[r.st.theirs.length]? = some b' := by
  rcases h.facts.2.2.1 with e | e
  · exact .inl e
  · refine .inr ⟨b, e, fun rq' hrq' h1 h2 => ?_⟩
    obtain ⟨r'', hr'', hme, hs, hb⟩ := h.route rq' hrq' (Fin2.roleOf_other _ h1 h2)
    exact ⟨r'', hr'', hme ▸ Fin2.sub_ne _, hs, hb⟩

/-- **A run that took a body and is not done afterwards** keeps the invariant (it may drop its plan's old nonces). -/
theorem TakeIn.good_notDone {c : Corruption} {z : RState F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid}
    {P : Part F M} {b : Body F} {out : Option (Option (Body F) × Bool)} {st : RunState F M}
    (h : TakeIn c z i r rq sd P b out st) (hnd : (r.took st).done = false) (z' : RState F M)
    (hz' : z' = z.setRun i (r.took st) ∨ z' = (z.setRun i (r.took st)).drop r.party r.plan) : z'.Good c := by
  have hpart : st.part = r.st.part := h.facts.1
  have g := h.good.setRun' (r' := r.took st) h.hi ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [h.hsd]) (.inl h.facts.1)
    h.facts.2.1 (fun _ => by simp [Run.took, hpart, h.hP]) h.theirs
    (fun e => by simp [Run.took, hpart, h.hP] at e) (by rw [hnd, h.hd])
  rcases hz' with rfl | rfl
  · exact g
  · exact g.congr rfl rfl (fun _ x => x) rfl rfl rfl
theorem List.mem_zipWith_range {α β : Type} (f : ℕ → α → β) {n k : ℕ} {idx : List α} (hk : k < n)
    (hl : idx.length = n) : f k (idx[k]'(hl ▸ hk)) ∈ (List.range n).zipWith f idx := by
  refine List.mem_iff_getElem.2 ⟨k, by simp [hl, hk], ?_⟩
  rw [List.getElem_zipWith]; simp

/-- A delivered run, after it took a body: it is done, and every honest signer of its batch holds its part and has sent its
end. -/
theorem TakeIn.delivered_ready {c : Corruption} {z : RState F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid}
    {P : Part F M} {b : Body F} {out : Option (Option (Body F) × Bool)} {st : RunState F M}
    (h : TakeIn c z i r rq sd P b out st) (hsome : out.isSome) (hdel : st.delivered) :
    (r.took st).done = true ∧ ∀ j : Signer, ¬ c.At rq.plan.roles (roleOf j) →
      ∃ rr ∈ z.runs.set i (r.took st), rr.me = j ∧ rr.sid = some sd ∧ rr.party = rq.plan.roles (roleOf j) ∧
        rr.st.part.isSome ∧ (rr.st.mine.filterMap (·.fin)) ≠ [] := by
  have hz := h.good
  have hr : r ∈ z.runs := List.mem_of_getElem? h.hi
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 h.hi).1
  have hfail : st.failed = r.st.failed := (h.facts.2.2.2.1 hsome).1
  have hpart : st.part = r.st.part := h.facts.1
  obtain ⟨hplan, -⟩ := Run.request_some h.hrq
  obtain ⟨hparty, hhon, -⟩ := hz.honest r hr
  refine ⟨by simp [Run.took, hdel, hfail, h.hf], fun j hj => ?_⟩
  by_cases hjm : j = r.me
  · subst hjm
    refine ⟨r.took st, List.mem_set hlt _, rfl, h.hsd, by rw [hplan]; exact hparty, by simp [Run.took, hpart, h.hP], hdel.1⟩
  · -- the other signer is honest too: both roles are honest
    have hboth : ¬ c.At rq.plan.roles 1 ∧ ¬ c.At rq.plan.roles 2 := by
      rw [hplan]
      revert hj hhon hjm; rw [hplan]
      generalize r.me = a
      intro hj hhon hjm
      fin_cases a <;> fin_cases j <;> simp_all [roleOf]
    have hne : st.theirs ≠ [] := fun e => hdel.2 (by simp [e])
    obtain ⟨r'', hr'', hme'', hsd'', hpre⟩ : ∃ r'' ∈ z.runs, r''.me ≠ r.me ∧ r''.sid = some sd ∧ st.theirs <+: r''.st.mine := by
      rcases h.facts.2.2.1 with e | e
      · rw [e] at hne ⊢
        obtain ⟨x, hx, k1, k2⟩ := hz.partner r hr rq sd h.hrq h.hsd hboth.1 hboth.2 hne
        exact ⟨x, hx, k1, k2, hz.bodies r hr x hx rq sd h.hrq h.hsd k2 k1 hboth.1 hboth.2⟩
      · obtain ⟨x, hx, k1, k2, k3⟩ := h.route rq h.hrq (Fin2.roleOf_other _ hboth.1 hboth.2)
        have k1' : x.me ≠ r.me := k1 ▸ Fin2.sub_ne _
        have k2' : x.sid = some sd := k2.trans h.hsd
        refine ⟨x, hx, k1', k2', ?_⟩
        rw [e]; exact List.prefix_concat_of_getElem? (hz.bodies r hr x hx rq sd h.hrq h.hsd k2' k1' hboth.1 hboth.2) k3
    have hfin : (r''.st.mine.filterMap (·.fin)) ≠ [] := by
      intro e
      have := (hpre.filterMap (·.fin))
      rw [e] at this
      exact hdel.2 (List.prefix_nil.1 this)
    have hm'' : r''.st.mine ≠ [] := fun e => hfin (by simp [e])
    obtain ⟨rq'', e'', n''⟩ := hz.names.runs r'' hr'' sd hsd''
    obtain ⟨rq0, e0, n0⟩ := hz.names.runs r hr sd h.hsd
    rw [h.hrq] at e0; cases e0
    have := hz.names.one _ n'' _ n0 rfl; simp only at this; subst this
    obtain ⟨hplan'', -⟩ := Run.request_some e''
    have hmej : r''.me = j := Fin2.eq_of_ne_of_ne hme'' hjm
    refine ⟨r'', List.mem_set_of_ne' hr'' h.hi (fun e => hme'' (e ▸ rfl)), hmej, hsd'', ?_, hz.sentPart r'' hr'' hm'', hfin⟩
    rw [(hz.honest r'' hr'').1, ← hplan'', hmej]
/-- **A run delivered by a taken body**, with its fresh nonces kept under any roundings: if the batch is then ready, it joins
with any indices, one for each fresh nonce, and the invariant holds; if not, it had joined already, and the invariant holds. -/
theorem TakeIn.good_delivered {c : Corruption} {z : RState F M} {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid}
    {P : Part F M} {b : Body F} {out : Option (Option (Body F) × Bool)} {st : RunState F M}
    (h : TakeIn c z i r rq sd P b out st) (hsome : out.isSome) (hdel : st.delivered) (g : ℕ → Vec 5 (ZMod 8)) :
    (((z.setRun i (r.took st)).keepAt (r.took st) sd g).ready c rq sd → ∀ idx : List ℕ, idx.length = rq.plan.fresh →
      ((((z.setRun i (r.took st)).keepAt (r.took st) sd g).join rq sd idx).Good c)) ∧
    (¬ ((z.setRun i (r.took st)).keepAt (r.took st) sd g).ready c rq sd →
      ((z.setRun i (r.took st)).keepAt (r.took st) sd g).Good c) := by
  have hz := h.good
  have hr : r ∈ z.runs := List.mem_of_getElem? h.hi
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 h.hi).1
  have hpart : st.part = r.st.part := h.facts.1
  obtain ⟨hdone, hparts⟩ := h.delivered_ready hsome hdel
  obtain ⟨hplan, -⟩ := Run.request_some h.hrq
  have hk : ∀ e ∈ z.kept ++ (List.range (r.took st).plan.fresh).map (fun k => ((r.took st).party, sd, k, (r.took st).plan.roles, g k)),
      e ∈ z.kept ∨ (e.1 = (r.took st).party ∧ (r.took st).sid = some e.2.1 ∧ (r.took st).done ∧
        ∃ rq', (r.took st).request = some rq' ∧ e.2.2.2.1 = rq'.plan.roles ∧ e.2.2.1 < rq'.plan.fresh) := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact .inl he
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
      refine .inr ⟨rfl, h.hsd, hdone, rq, h.hrq, by simp [Run.took, hplan], ?_⟩
      simpa [Run.took, hplan] using hk
  have common := fun (z' : RState F M) (hrs : z'.runs = z.runs.set i (r.took st)) (hn : z'.names = z.names)
      (hkk' : z'.kept = z.kept ++ (List.range (r.took st).plan.fresh).map
        (fun k => ((r.took st).party, sd, k, (r.took st).plan.roles, g k))) =>
    hz.updateRun (z' := z') (r' := r.took st) h.hi hrs hn
  refine ⟨fun hready idx hlen => ?_, fun hnr => ?_⟩
  · refine common _ rfl rfl rfl (fun _ x => x) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [h.hsd]) (.inl h.facts.1)
      h.facts.2.1 (fun _ => by simp [Run.took, hpart, h.hP]) h.theirs (fun e => by simp [Run.took, hpart, h.hP] at e)
      (fun d => by simp [h.hd] at d) (fun _ x => List.mem_append_left _ x) hk (fun _ x => List.mem_append_left _ x)
      (fun _ x => List.mem_append_left _ x) ?_ ?_
    · intro sd' hs' hold
      simp only [RState.join, RState.keepAt, RState.setRun, List.mem_append, List.mem_singleton] at hs'
      rcases hs' with hs' | rfl
      · exact absurd hs' hold
      · obtain ⟨rq0, e0, n0⟩ := hz.names.runs r hr sd' h.hsd
        rw [h.hrq] at e0; cases e0
        refine ⟨(rq, sd'), n0, rfl, fun k hk => ⟨idx[k]'(hlen ▸ hk), ?_⟩⟩
        simp only [RState.join, RState.keepAt, RState.setRun]
        exact List.mem_append_right _ (List.mem_zipWith_range (fun k i => ((sd', k), i)) hk hlen)
    · intro _ sd' hs'
      simp only [Run.took] at hs'; rw [h.hsd] at hs'; cases hs'
      simp [RState.join, RState.keepAt, RState.setRun]
  · refine common _ rfl rfl rfl (fun _ x => x) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [h.hsd]) (.inl h.facts.1)
      h.facts.2.1 (fun _ => by simp [Run.took, hpart, h.hP]) h.theirs (fun e => by simp [Run.took, hpart, h.hP] at e)
      (fun d => by simp [h.hd] at d) (fun _ x => List.mem_append_left _ x) hk (fun _ x => x) (fun _ x => x)
      (fun sd' hs' hold => absurd hs' hold) ?_
    intro _ sd' hs'
    simp only [Run.took] at hs'; rw [h.hsd] at hs'; cases hs'
    -- not ready, though a run is done and every honest signer holds its part and sent its end: it joined already
    by_contra hns
    apply hnr
    refine ⟨hns, ⟨r.took st, List.mem_set hlt _, h.hsd, hdone⟩, hparts⟩
/-- The names and distinct own bytes give at most one run for each name and role. -/
theorem RState.Names.runs_of {c : Corruption} {z : RState F M} (hN : z.Names) (hown : (z.runs.map (·.own)).Nodup)
    (hon : ∀ r ∈ z.runs, r.party = r.plan.roles (roleOf r.me) ∧ ¬ c.At r.plan.roles (roleOf r.me) ∧ r.plan.Ok) :
    z.Runs c := by
  refine ⟨hown, hon, fun i j hi hj sd hsi hsj hme => ?_⟩
  obtain ⟨rq₁, e₁, n₁⟩ := hN.runs _ (List.getElem_mem hi) sd hsi
  obtain ⟨rq₂, e₂, n₂⟩ := hN.runs _ (List.getElem_mem hj) sd hsj
  have := hN.one _ n₁ _ n₂ rfl; simp only at this; subst this
  obtain ⟨-, a₁, b₁⟩ := Run.request_some e₁
  obtain ⟨-, a₂, b₂⟩ := Run.request_some e₂
  have ho : z.runs[i].own = z.runs[j].own := by
    by_cases hm : z.runs[i].me = 0
    · rw [← a₁ hm, ← a₂ (hme ▸ hm)]
    · rw [← b₁ hm, ← b₂ (hme ▸ hm)]
  exact (List.Nodup.getElem_inj_iff (l := z.runs.map (·.own)) hown (hi := by simpa using hi) (hj := by simpa using hj)).1
    (by simpa using ho)

/-- A good state's names and runs hold. -/
theorem RState.Good.namesRuns {c : Corruption} {z : RState F M} (h : z.Good c) : z.Names ∧ z.Runs c :=
  ⟨h.names, h.names.runs_of h.own h.honest⟩

/-- After one run of a good state changes, keeping its identity, the names and runs hold. -/
theorem RState.Good.namesRuns_set {c : Corruption} {z z' : RState F M} (h : z.Good c) {i : ℕ} {r r' : Run F M}
    (hi : z.runs[i]? = some r)
    (hid : r'.party = r.party ∧ r'.me = r.me ∧ r'.plan = r.plan ∧ r'.own = r.own ∧ r'.other = r.other ∧ r'.sid = r.sid)
    (hn : z'.names = z.names) (hrd : z'.read = z.read) (hrs : z'.runs = z.runs.set i r') : z'.Names ∧ z'.Runs c := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hid
  have hr : r ∈ z.runs := List.mem_of_getElem? hi
  have hlt : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
  have hri : z.runs[i] = r := (List.getElem?_eq_some_iff.1 hi).2
  have hreq : r'.request = r.request := by simp only [Run.request, e2, e3, e4, e5]
  have mem : ∀ y ∈ z'.runs, y = r' ∨ y ∈ z.runs := fun y hy => by
    rcases h.mem_set hi (hrs ▸ hy) with e | ⟨e, -⟩
    · exact .inl e
    · exact .inr e
  have hN : z'.Names := by
    refine ⟨hn ▸ h.names.one, ?_, ?_⟩
    · have hf : ∀ sd, z'.firstAt sd = z.firstAt sd := fun sd => by simp only [RState.firstAt, hn]
      rw [hn, hrd]; intro x hx hok o ho
      obtain ⟨a, b⟩ := h.names.old x hx hok o ho
      exact ⟨a, fun m => by rw [hf, hf]; exact b m⟩
    · intro y hy sd hs; rw [hn]
      rcases mem y hy with rfl | hy
      · rw [hreq]; exact h.names.runs r hr sd (e6 ▸ hs)
      · exact h.names.runs y hy sd hs
  refine ⟨hN, hN.runs_of ?_ ?_⟩
  · rw [hrs, List.map_set]
    have : r'.own = (z.runs.map Run.own)[i]'(by simpa using hlt) := by simp [hri, e4]
    rw [this, List.set_getElem_self]; exact h.own
  · intro y hy; rcases mem y hy with rfl | hy
    · rw [e1, e2, e3]; exact h.honest r hr
    · exact h.honest y hy
end Good
end Nunatak.Engine
