-- Counterpart under static corruption: `MoulinMajority.Proof.Redraw.AfterRid`.
import MoulinMajority.Adaptive.Static.Proof.Invariants.Defs
import MoulinMajority.Adaptive.Static.Proof.Invariants.Mate
import MoulinMajority.Adaptive.Static.Proof.Invariants.Run
import MoulinMajority.Adaptive.Static.Proof.PostLocal
import MoulinMajority.Adaptive.Static.Proof.Redraw.Plan
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Later
open Classical Finset Shared.Games Moulin.Proof
open MoulinMajority.Check (back back_cons back_lt back_none)
variable {G : Setup} {ρ : Task G → Plan} {w w' : World G} {d d' : Transcript G} {a b : PrepRun G} {c k : ℕ} {j : Party G}

theorem past_of_rid (h : d.sid.isSome) : d.past ≠ [] := by
  rintro e; simp [Transcript.sid, e] at h
theorem rid_of_past (h : d.past ≠ []) : d.sid.isSome := by
  simp [Transcript.sid, h]
theorem task_of_rid (h : d.sid = d'.sid) (s : d.sid.isSome) : d.task = d'.task := by
  obtain ⟨R, e⟩ := Option.isSome_iff_exists.1 s
  have e' := h ▸ e
  simp only [Transcript.sid, Option.map_eq_some_iff] at e e'
  obtain ⟨_, -, rfl⟩ := e
  obtain ⟨_, -, e'⟩ := e'
  exact (congrArg Prod.fst e').symm
theorem rid_cons (r : Broadcast G) (h : d.past ≠ []) : (⟨d.task, r :: d.past⟩ : Transcript G).sid = d.sid := by
  simp only [Transcript.sid, List.getLast?_cons_of_ne_nil h]
theorem rid_of_index (h : w.index d = some k) : d.sid.isSome := by
  rw [World.index, Option.bind_eq_some_iff] at h
  obtain ⟨_, e, -⟩ := h
  simp [e]
theorem rid_eq_of_index (h : w.index d = some k) (h' : w.index d' = some k) : d.sid = d'.sid := by
  rw [World.index, Option.bind_eq_some_iff] at h h'
  obtain ⟨R, e, h⟩ := h
  obtain ⟨R', e', h'⟩ := h'
  obtain ⟨_, t, -⟩ := List.idxOf?_eq_some_iff.1 h
  obtain ⟨_, t', -⟩ := List.idxOf?_eq_some_iff.1 h'
  rw [e, e', ← t, ← t']
theorem index_lt (h : w.index d = some k) : k < w.tables.length := by
  rw [index_eq, Option.bind_eq_some_iff] at h
  obtain ⟨R, -, h⟩ := h
  exact back_lt h
theorem lookup_of_index {I : SessionId G} (e : d.sid = some I) (h : (w.index d).isSome) : (w.tables.lookup I).isSome := by
  rw [index_eq, e, Option.bind_some, Option.isSome_iff_ne_none, Ne, back_none, not_not] at h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact List.lookup_isSome_iff.2 ⟨y, hy, by simp⟩
theorem fine_of_mem (h : w.Tidy ρ) (ha : a ∈ w.runs) : ∃ c, w.runs[c]? = some a ∧ w.Fine ρ c a :=
  let ⟨c, e⟩ := List.getElem?_of_mem ha; ⟨c, e, h.runs c a e⟩
theorem idle_of_kept (h : w.Fine ρ c a) (kept : a.result.isSome) : a.wait = none := by
  obtain ⟨κ, e⟩ := Option.isSome_iff_exists.1 kept
  rcases t : a.wait with _ | y
  · rfl
  · obtain ⟨s, e'⟩ := h.wait y t
    cases e'.symm.trans ((h.kept κ).1 e)
theorem mate_congr (h : d'.sid = d.sid) : w.peerRun d' = w.peerRun d := by funext j; simp only [World.peerRun, h]

theorem back_suffix {K V : Type} [BEq K] [LawfulBEq K] {l l' : List (K × V)} (h : l <:+ l') {R : K} (e : back l R = some k) : back l' R = some k := by
  obtain ⟨u, rfl⟩ := h
  induction u with
  | nil => exact e
  | cons y u ih => rw [List.cons_append, back_cons, ih]; rfl
theorem lookup_suffix {K V : Type} [BEq K] [LawfulBEq K] {l l' : List (K × V)} (h : l <:+ l') (hn : (l'.map (·.1)).Nodup) {R : K}
    (e : (l.lookup R).isSome) : l'.lookup R = l.lookup R := by
  obtain ⟨u, rfl⟩ := h
  induction u with
  | nil => rfl
  | cons y u ih =>
    rw [List.cons_append, List.map_cons, List.nodup_cons] at hn
    have ne : (R == y.1) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      obtain ⟨z, hz, ez⟩ := List.lookup_isSome_iff.1 e
      exact hn.1 (List.mem_map.2 ⟨z, List.mem_append_right _ hz, (eq_of_beq ez).symm⟩)
    rw [List.cons_append, ← ih hn.2]
    obtain ⟨y₁, y₂⟩ := y
    simp only [List.lookup, ne]
theorem index_grow (g : w.Grows w') (i : w.index d = some k) : w'.index d = some k := by
  rw [index_eq, Option.bind_eq_some_iff] at i ⊢
  obtain ⟨R, t, i⟩ := i
  exact ⟨R, t, back_suffix g.tables i⟩
theorem rid_suffix (ht : d'.task = d.task) (h : d.past <:+ d'.past) (hp : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨u, e⟩ := h
  simp only [Transcript.sid, ← e, List.getLast?_append_of_ne_nil _ hp, ht]
theorem dead_grow (g : w.Grows w') (h : w.Dead k) : w'.Dead k := by
  obtain ⟨a, ha, i, e⟩ := h
  obtain ⟨c, hc⟩ := List.getElem?_of_mem ha
  obtain ⟨b, hb, seat, task, past, -, named, -, -, idle⟩ := g.runs c a hc
  have hp := past_of_rid (rid_of_index i)
  refine ⟨b, List.mem_of_getElem? hb, ?_, ?_⟩
  · rw [index_rid (rid_suffix task past hp)]; exact index_grow g i
  · rcases e with e | e
    · rw [idle (Option.isNone_iff_eq_none.1 e.1)]; exact .inl e
    · rw [task, seat, named hp]; exact .inr e
theorem passed_grow (g : w.Grows w') {I : SessionId G} {v} (e : w.committed.lookup I = some v) : w'.committed.lookup I = some v := by
  obtain ⟨u, h⟩ := g.passed
  rw [← h, List.lookup_append, e]; rfl
def Settled (b : PrepRun G) : Prop := (if b.transcript.task.slots = 0 then 2 else 10) ≤ b.transcript.past.length
theorem Settled.two (h : Settled b) : 2 ≤ b.transcript.past.length := le_trans (by split <;> omega) h
theorem Settled.hands (h : Settled b) (old new : Bool → Party G → Vals) : b.transcript.task.receives b.transcript.past.length old new = old := by
  unfold Settled at h
  split at h
  · rw [Task.hands_plain ‹_›, if_neg (by omega)]
  · funext d j x
    exact hands_keep ‹_› (by rw [place_high (by omega)]; omega) old new j
theorem mate_grow (g : w.Grows w') (h' : w'.Tidy ρ) (e : w.peerRun d j = some b) (set : Settled b) :
    ∃ b', w'.peerRun d j = some b' ∧ (b'.own.1.named = b.own.1.named ∧ b'.own.1.received = b.own.1.received ∧ b'.own.2 = b.own.2) ∧ b'.party = b.party ∧ b'.transcript.sid = b.transcript.sid ∧ b'.transcript.task = b.transcript.task ∧
      2 ≤ b'.transcript.past.length := by
  obtain ⟨mem, seat, some, rid⟩ := mate_spec e
  obtain ⟨c, hc⟩ := List.getElem?_of_mem mem
  have two := set.two
  obtain ⟨b', hb, seat', task, past, -, named, own, -⟩ := g.runs c b hc
  have r := rid_suffix task past (past_of_rid some)
  exact ⟨b', mate_eq h' (List.mem_of_getElem? hb) (seat'.trans seat) (r ▸ some) (r.trans rid), ⟨named (past_of_rid some), g.handed hc hb set, (own two).2⟩,
    seat', r, task,
    two.trans past.length_le⟩

theorem reach_nil {β : Type} {p : Program Affine β} {n seen} {x} (h : reach (G := G) p n seen [] = some (.inl x)) : x.2.2 = [] := by
  cases p <;> simp only [reach, Option.some.injEq, Sum.inl.injEq, reduceCtorEq] at h
  rw [← h]
theorem stage_length {P : Plan} {t : Task G} {γ : List (Got G)} {κ} (h : P.stage t γ = some (.inr κ)) :
    3 ≤ γ.length ∧ (t.receivers = ∅ → 4 ≤ γ.length) := by
  match γ, h with
  | [], h | [_], h => simp [Plan.stage] at h
  | [_, _], h => simp only [Plan.stage, Plan.engineStage] at h; split_ifs at h <;> simp at h
  | [_, _, g], h =>
    refine ⟨le_rfl, fun hn => ?_⟩
    simp only [Plan.stage, hn, if_true, Plan.engineStage] at h
    split_ifs at h
    split at h
    · simp at h
    · simp at h
    · next e => have := reach_nil e; dsimp only at this; subst this; simp [Plan.checkStage] at h
  | _ :: _ :: _ :: _ :: _, _ => simp
theorem packed_done {P : Plan} {i : Party G} {κ} (ok : Ok d.task) (h : (P.party d.task i).after d.gots = .done κ) :
    18 ≤ d.past.length ∧ Goes d.task d.reply 17 ∧ i ∈ d.task.signers ∧ κ = ended d.task d.reply := by
  obtain ⟨s1, s2, s3⟩ := stages G d.task ok P i d rfl
  have go : Goes d.task d.reply (min d.past.length 17) := by
    by_contra e; cases (s3 e).symm.trans h
  have le : 18 ≤ d.past.length := by
    by_contra e
    obtain ⟨k, hk⟩ := (s1 (by omega) (by rwa [min_eq_left (by omega)] at go)).1
    cases hk.symm.trans h
  rw [min_eq_right (by omega)] at go
  have := (s2 le go).1.symm.trans h
  split at this <;> cases this
  exact ⟨le, go, ‹_›, rfl⟩
theorem gots_length (d : Transcript G) : d.gots.length = d.past.length := by simp [Transcript.gots]
theorem upto_length (d : Transcript G) (n : ℕ) : (d.upto n).past.length = min n d.past.length := by
  simp only [Transcript.upto, List.length_drop]; omega
theorem gots_upto (d : Transcript G) (n : ℕ) : (d.upto n).gots = d.gots.take n := by
  simp only [Transcript.gots, Transcript.upto, ← List.map_take, List.take_reverse]
structure Mate (ρ : Task G → Plan) (w : World G) (a : PrepRun G) (κ : PrepResult G) (j : Party G) (b : PrepRun G) : Prop where
  mate : w.peerRun a.transcript j = some b
  locked : b.Locked
  log : b.log.length = a.transcript.past.length
  upto : b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1)
  ends : ∀ r l k s, (steps ρ b).after (b.transcript.upto (a.transcript.past.length - 1)).gots = .send s k →
    k r l = if j ∈ a.transcript.task.signers ∪ a.transcript.task.receivers then .done κ else .fail
  long : 3 ≤ a.transcript.past.length ∧ (a.transcript.task.receivers = ∅ → 4 ≤ a.transcript.past.length) ∧ (a.transcript.task.slots ≠ 0 → 18 ≤ a.transcript.past.length)
  past : a.transcript.past.length - 1 ≤ b.transcript.past.length
theorem kept_long (hG : G.Ok) (f : w.Fine ρ c a) {κ} (kept : a.result = some κ) :
    3 ≤ a.transcript.past.length ∧ (a.transcript.task.receivers = ∅ → 4 ≤ a.transcript.past.length) ∧ (a.transcript.task.slots ≠ 0 → 18 ≤ a.transcript.past.length) := by
  by_cases hk : a.transcript.task.slots = 0
  · have long := stage_length ((member_done hk).1 ((f.kept κ).1 kept))
    rw [gots_length] at long
    exact ⟨long.1, long.2, fun h => absurd hk h⟩
  · have := (packed_done ⟨hG, f.task.1, hk⟩ ((f.kept κ).1 kept)).1
    exact ⟨by omega, fun _ => by omega, fun _ => this⟩
theorem mate_of_passed (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (h : w.Sane ρ) (ha : a ∈ w.runs) {κ} (kept : a.result = some κ)
    (hj : j ∈ a.transcript.task.honest) : ∃ b, Mate ρ w a κ j b := by
  obtain ⟨b, hb, locked, log, upto, ends⟩ := passed G ρ w hG hρ h a ha κ kept j hj
  obtain ⟨c, -, f⟩ := fine_of_mem h.toTidy ha
  refine ⟨b, hb, locked, log, upto, ends, kept_long hG f kept, ?_⟩
  have := congrArg (·.past.length) upto
  simp only [upto_length] at this
  omega
theorem Mate.two {κ} (m : Mate ρ w a κ j b) : 2 ≤ b.transcript.past.length := by have := m.long.1; have := m.past; omega
theorem Mate.task {κ} (m : Mate ρ w a κ j b) : b.transcript.task = a.transcript.task := congrArg (·.task) m.upto
theorem Mate.settled {κ} (m : Mate ρ w a κ j b) : Settled b := by
  have := m.two; have := m.past; have := m.long.2.2
  unfold Settled
  split
  · omega
  · rw [m.task] at *; omega
theorem Mate.near {κ} (m : Mate ρ w a κ j b) (h : w.Tidy ρ) (hn : a.transcript.task.receivers = ∅) {i} (hi : i ∈ a.transcript.task.parties \ G.corrupt) (ne : i ≠ j) :
    ¬ w.KeysDiffer b i := by
  obtain ⟨mem, seat, -, -⟩ := mate_spec m.mate
  obtain ⟨c, hc, f⟩ := fine_of_mem h mem
  by_cases hk : b.transcript.task.slots = 0
  swap
  · have none {z : PrepRun G} (hz : z ∈ w.runs) (e : z.transcript.task = b.transcript.task) {x} (hx : x ∉ G.corrupt) : z.own.1.named x = none := by
      obtain ⟨c', -, fz⟩ := fine_of_mem h hz
      by_contra named
      obtain ⟨S, key, K, k, u, ht⟩ := Task.packed hk
      rcases fz.early.2.2.2 x hx named with t | t | t <;> rw [e, ht] at t <;> simp [Task.receivers] at t
    rintro (t | ⟨z, hz, t⟩)
    · exact t (none mem rfl (mem_sdiff.1 hi).2)
    · exact t (none (mate_spec hz).1 (mate_task hz) (mem_sdiff.1 f.task.2).2)
  have four := m.long.2.1 hn; have past := m.past; have log := m.log
  obtain ⟨r, hr⟩ : ∃ r, b.transcript.past.reverse[2]? = some r := ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)⟩
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[2]? = some y := ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)⟩
  obtain ⟨σ, st, e⟩ := fine_stage h hc hk hy
  have len : (b.transcript.upto 2).gots.length = 2 := by rw [gots_length, upto_length]; omega
  obtain ⟨g₀, g₁, eg⟩ := List.length_eq_two.1 len
  rw [eg, Plan.stage, if_pos (m.task ▸ hn), Plan.engineStage] at st
  cases st
  refine ((f.tested 2 r y hr hy).2 i ?_).1 rfl
  rw [e, Plan.sentAt, m.task, seat]
  exact mem_sdiff.2 ⟨mem_erase.2 ⟨ne, (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩
theorem mate_under (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (h : w.Sane ρ) (ha : a ∈ w.runs) {κ} (kept : a.result = some κ)
    (hb : b ∈ w.runs) (s : b.transcript.sid.isSome) (e : b.transcript.sid = a.transcript.sid) : b.party ∈ a.transcript.task.honest ∧ Mate ρ w a κ b.party b := by
  obtain ⟨c, -, f⟩ := fine_of_mem h.toTidy hb
  have hj : b.party ∈ a.transcript.task.honest := task_of_rid e s ▸ f.task.2
  obtain ⟨b', m⟩ := mate_of_passed passed hG hρ h ha kept hj
  cases m.mate.symm.trans (mate_eq h.toTidy hb rfl s e)
  exact ⟨hj, m⟩
theorem not_dead (passed : AllCommitted) (hG : G.Ok) (hρ : Fitting ρ) (h : w.Sane ρ) (ha : a ∈ w.runs) {κ} (kept : a.result = some κ)
    (i : w.index a.transcript = some k) : ¬ w.Dead k := by
  rintro ⟨b, hb, ib, e⟩
  obtain ⟨-, m⟩ := mate_under passed hG hρ h ha kept hb (rid_of_index ib) (rid_eq_of_index ib i)
  rcases e with e | ⟨hn, j, hj, ne, named⟩
  · exact e.2 m.locked
  · exact m.near h.toTidy (m.task ▸ hn) (m.task ▸ hj) ne (.inl named)
end MoulinMajority.Adaptive.Later
