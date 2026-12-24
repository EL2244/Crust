import MoulinMajority.Adaptive.Proof.WrapPassDefs
/-! # A pass of the commit point: a party outside C can pass on the same reply -/
noncomputable section
namespace MoulinMajority.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common Common.Hop
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {τ : Type} {K : Kit G τ} {g : Oracles} {C F : Finset (Party G)}
variable {z : Stand G} {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G} {κ : PrepResult G} {I : SessionId G}
  {w' : World G} {slots : List ℕ} {h : Held G}

section
variable [Bad] {w : World G} {b : PrepRun G} {cb : ℕ} (hG : G.Ok) (hw : w.TidyF Task.plan) (ha : a ∈ w.runs) (kept : a.result = some κ)
include hG hw ha kept
/-- The message on which the parties of a passed session commit has an empty body. Its echo holds the sender, and is all parties and receivers if the sender is a signer or a receiver. -/
theorem lock_shape (hb : w.runs[cb]? = some b) {y} (bu : b.transcript.upto (a.transcript.past.length - 1) = a.transcript.upto (a.transcript.past.length - 1))
    (hy : b.log.reverse[a.transcript.past.length - 1]? = some y) : ∃ E, y.1 = { echo := E, step := .commit } ∧ b.party ∈ E ∧
      (b.party ∈ a.transcript.task.signers ∪ a.transcript.task.receivers → E = a.transcript.task.parties ∪ a.transcript.task.receivers) := by
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem hw ha
  have bt : b.transcript.task = a.transcript.task := congrArg (·.task) bu
  have mem := (hw.runs cb b hb).task.2
  rw [bt] at mem
  by_cases h0 : a.transcript.task.slots = 0
  · obtain ⟨echo, -, -, hst⟩ := Fallen.lock_at hw hc h0 kept
    obtain ⟨σ, hσ, e⟩ := Fallen.fine_stage hw hb (bt ▸ h0) hy
    rw [bu, bt, hst] at hσ; cases hσ
    have he : echo = _ := stage_lock_echo f.task.1 hst
    exact ⟨echo, e, he ▸ mem, fun _ => he⟩
  · obtain ⟨len, -⟩ := Fallen.at_pass hG hw ha h0 kept
    obtain ⟨-, -, e⟩ := Fallen.fine_sent hG hw hb (bt ▸ h0) hy
    rw [len, Packed.sentAt_lock (by omega), bt] at e
    rw [Task.new_packed h0, union_empty] at mem
    rw [Task.new_packed h0, union_empty, union_empty]
    exact ⟨_, e, Packed.mem_echo _ mem, Packed.echo_keeper⟩
/-- No stream between two parties of a passed session that count as honest is named. -/
theorem unnamed (hb : b ∈ w.runs) (e : b.transcript.sid = a.transcript.sid) (out : b.party ∉ G.corrupt) {j} (hj : j ∈ a.transcript.task.honest)
    (ne : j ≠ b.party) : b.own.1.named j = none := by
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw ha
  have some : b.transcript.sid.isSome := by
    rw [e]; exact Transcript.rid_isSome.2 (List.ne_nil_of_length_pos (by have := (Fallen.kept_long hG f kept).1; omega))
  obtain ⟨hi, m⟩ := Fallen.mate_under hG hw ha kept hb out some e
  have := (hw.keyed hG ha kept b.party hi j hj ne.symm).1
  simpa only [World.sessionView, m.mate, Option.elim] using this
/-- A party that enters, and has not yet passed, waits at the commit echo, and the tags that it needs for the reply r are there. -/
theorem mate_ready (seen : w.Seen) {past} (hp : a.transcript.past = r :: past) (hb : w.runs[cb]? = some b) (e : b.transcript.sid = a.transcript.sid)
    (out : b.party ∉ G.corrupt) (enters : b.party ∈ a.transcript.task.signers ∪ a.transcript.task.receivers) (idle : b.result = none) :
    b.transcript = ⟨a.transcript.task, past⟩ ∧ ∃ k bd, let s : Outgoing G (PartyState G) :=
        { echo := a.transcript.task.parties ∪ a.transcript.task.receivers, step := .commit }
      (steps Task.plan b).after b.transcript.gots = .send s k ∧ b.log.head? = some (s, bd) ∧ (∀ l, k r l = .done κ) ∧
      ∀ j ∈ a.transcript.task.honest, j ≠ a.party → ∃ y ∈ w.tags, y.1 = j ∧ y.2.1 = b.transcript ∧ y.2.2 b.party = r.list j := by
  obtain ⟨c, hc, f⟩ := Fallen.fine_of_mem hw ha
  have long := (Fallen.kept_long hG f kept).1
  have len : a.transcript.past.length = past.length + 1 := by rw [hp]; rfl
  have some : b.transcript.sid.isSome := by rw [e]; exact Transcript.rid_isSome.2 (List.ne_nil_of_length_pos (by omega))
  obtain ⟨hi, m⟩ := Fallen.mate_under hG hw ha kept (List.mem_of_getElem? hb) out some e
  have fb := hw.runs cb b hb
  obtain ⟨y, hy⟩ : ∃ y, b.log.reverse[a.transcript.past.length - 1]? = Option.some y :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse, m.log]; omega)⟩
  obtain ⟨E, eE, -, hE⟩ := lock_shape hG hw ha kept hb m.upto hy
  obtain ⟨-, k, hk⟩ := Fallen.log_flight hw hb hy
  have ends (r l) : k r l = .done κ := (m.ends r l k _ hk).trans (if_pos enters)
  have bl : b.transcript.past.length = a.transcript.past.length - 1 := by
    have h1 := m.past; have h2 := fb.length; have h3 := m.log
    by_contra ne
    have hl : a.transcript.past.length - 1 < b.transcript.gots.length := by rw [Transcript.length_gots]; omega
    have all : b.transcript.gots = b.transcript.gots.take (a.transcript.past.length - 1 + 1) :=
      (List.take_of_length_le (by rw [Transcript.length_gots]; omega)).symm
    rw [Transcript.gots_upto] at hk
    have : (steps Task.plan b).after b.transcript.gots = .done κ := by
      rw [all, List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, PartySteps.after_append, hk, PartySteps.after_fly_cons,
        PartySteps.after_nil, ends]
    cases idle.symm.trans ((fb.kept κ).2 this)
  have up : b.transcript.upto (a.transcript.past.length - 1) = b.transcript := by
    simp only [Transcript.upto, bl, Nat.sub_self, List.drop_zero]
  have ua : a.transcript.upto (a.transcript.past.length - 1) = ⟨a.transcript.task, past⟩ := by
    simp only [Transcript.upto, hp, List.length_cons, Nat.add_sub_cancel, Nat.add_sub_cancel_left, List.drop_succ_cons, List.drop_zero]
  have bt : b.transcript = ⟨a.transcript.task, past⟩ := up.symm.trans (m.upto.trans ua)
  rw [hE enters] at eE
  refine ⟨bt, k, y.2, by rw [← eE, ← up]; rw [up] at hk ⊢; exact hk, ?_, ends r, fun j hj ne => ?_⟩
  · rw [← eE, ← List.getLast?_reverse, List.getLast?_eq_getElem?, List.length_reverse, m.log, hy]
  · obtain ⟨al, -⟩ : a.log.length = a.transcript.past.length ∧ True := by
      have hsl := PartySteps.length_sent_of_done ((f.kept κ).1 kept)
      have hlog : a.log.length = ((steps Task.plan a).sent a.transcript.gots).length := by rw [← f.sent]; simp
      rw [Transcript.length_gots] at hsl
      have := f.length
      exact ⟨by omega, trivial⟩
    obtain ⟨ya, hya⟩ : ∃ y, a.log.reverse[a.transcript.past.length - 1]? = Option.some y :=
      ⟨_, List.getElem?_eq_getElem (by rw [List.length_reverse, al]; omega)⟩
    obtain ⟨Ea, eEa, -, hEa⟩ := lock_shape hG hw ha kept hc rfl hya
    have hr : a.transcript.past.reverse[a.transcript.past.length - 1]? = Option.some r := by
      rw [List.getElem?_reverse (by omega), show a.transcript.past.length - 1 - (a.transcript.past.length - 1) = 0 by omega, hp]; rfl
    obtain ⟨-, x, cx, hx, -, xp, -, xu, y', hy', en⟩ := Fallen.tagged_run hw hc hr hya (j := j) (by
      rw [eEa, hEa (hw.keeper hG ha kept)]
      exact mem_sdiff.2 ⟨mem_erase.2 ⟨ne, (mem_sdiff.1 hj).1⟩, (mem_sdiff.1 hj).2⟩)
    obtain ⟨Ex, eEx, mx, -⟩ := lock_shape hG hw ha kept hx xu hy'
    have body : y'.2 = {} := by
      rw [seen x (List.mem_of_getElem? hx) y' (List.mem_reverse.1 (List.mem_of_getElem? hy')), eEx]
    refine ⟨_, (hw.tags _).2 ⟨x, List.mem_of_getElem? hx, _, y', hy', by rw [eEx]; exact mx, rfl⟩, xp, xu.trans (ua.trans bt.symm), ?_⟩
    rw [← en, body]; rfl
end

theorem helper_veil (w : World G) : helper C (veilW C w) I = helper C w I := by
  simp only [helper, veilW, List.findIdx_map]
  congr 1; funext b; simp
theorem helper_passes (fit : G.Fit) (bears : G.Bears C) (s : z.fallen ⊆ C) (P : Passing z c r p a κ I) (N : Near C z.fallen z.w w' slots)
    (B : Buffer C z.w w' slots h) (new : z.w.committed.lookup I = none) (ha : a.party ∈ C) :
    let c' := helper C { z.w with runs := z.w.runs.set c (passed z.fallen a r p κ) } I
    ∃ b b', z.w.runs[c']? = some b ∧ w'.runs[c']? = some b' ∧ b.party ∉ C ∧ c' ∉ slots ∧ b.transcript = a.transcript ∧
      @World.hears (Bad.of C) G w' c' r blank = some (.inr (.done κ)) := by
  intro c'
  have lead : ∀ t : Task G, t.Ok → ∃ i ∈ t.signers, i ∉ C := fun t ht => by
    let _ := Bad.of C
    obtain ⟨i, hi⟩ := leads_exists (fit.ok bears) ht
    have := Finset.mem_of_min ((min_keepers (fit.ok bears) ht).trans hi)
    rw [corrupt_of] at this
    exact ⟨i, mem_sdiff.1 this⟩
  let _ := Bad.of z.fallen
  set a₂ := passed z.fallen a r p κ with ha₂
  have hG : G.Ok := P.sane.toTidy.ok fit
  have hw : (marked z.w c a₂ I).TidyF Task.plan := P.after.tidy
  have seen : (marked z.w c a₂ I).Seen := P.after.seen
  have lt : c < z.w.runs.length := (List.getElem?_eq_some_iff.1 P.run).1
  have hc₂ : (marked z.w c a₂ I).runs[c]? = some a₂ := List.getElem?_set_self lt
  have mem₂ := List.mem_of_getElem? hc₂
  have kept : a₂.result = some κ := rfl
  have past : a.transcript.past ≠ [] := List.ne_nil_of_length_pos (by have := P.long; omega)
  have sid₂ : a₂.transcript.sid = some I := (Transcript.rid_cons past).trans P.sid
  have task : I.1 = a.transcript.task := by
    have := P.sid
    simp only [Transcript.sid, Option.map_eq_some_iff] at this
    obtain ⟨x, -, e⟩ := this
    rw [← e]
  have honest {j} (hj : j ∈ a.transcript.task.parties ∪ a.transcript.task.receivers) (hC : j ∉ C) : j ∈ a₂.transcript.task.honest :=
    mem_sdiff.2 ⟨hj, by rw [corrupt_of]; exact fun e => hC (s e)⟩
  have other {x : PrepRun G} (hx : x ∈ z.w.runs) (hC : x.party ∉ C) : x ∈ (marked z.w c a₂ I).runs := by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
    have ne : c ≠ n := by rintro rfl; cases P.run.symm.trans hn; exact hC ha
    exact List.mem_of_getElem? ((List.getElem?_set_ne ne).trans hn)
  have fresh {x : PrepRun G} (hx : x ∈ z.w.runs) (e : x.transcript.sid = some I) : x.result = none := by
    by_contra ne
    have := (P.sane.tidy.passed.2 I).2 ⟨x, hx, e, Option.isSome_iff_ne_none.2 ne⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 this
    simpa using List.lookup_eq_none_iff.1 new y hy
  obtain ⟨i, hi, hiC⟩ := lead _ (P.sane.tidy.runs c a P.run).task.1
  obtain ⟨b₀, m₀⟩ := hw.locked hG mem₂ kept (honest (mem_union_left _ (Task.keepers_subset _ hi)) hiC)
  obtain ⟨mem₀, seat₀, -, sid₀⟩ := mate_spec m₀.mate
  have found : c' < (z.w.runs.set c a₂).length := List.findIdx_lt_length_of_exists ⟨b₀, mem₀, by
    simp only [decide_eq_true_eq]; exact ⟨seat₀ ▸ hiC, by rw [seat₀, task]; exact mem_union_left _ hi, sid₀.trans sid₂⟩⟩
  obtain ⟨b, hb₃, out, enters, sid⟩ : ∃ b : PrepRun G, (z.w.runs.set c a₂)[c']? = some b ∧ b.party ∉ C ∧
      b.party ∈ I.1.signers ∪ I.1.receivers ∧ b.transcript.sid = some I :=
    ⟨_, List.getElem?_eq_getElem found, of_decide_eq_true (List.findIdx_getElem (w := found))⟩
  have ne : c ≠ c' := by
    intro e
    rw [← e, List.getElem?_set_self lt] at hb₃
    cases hb₃; exact out ha
  have hb : z.w.runs[c']? = some b := (List.getElem?_set_ne ne).symm.trans hb₃
  have outF : b.party ∉ G.corrupt := by rw [corrupt_of]; exact fun e => out (s e)
  obtain ⟨bt, k, bd, aft, hd, ends, tags⟩ := mate_ready (r := r) (past := a.transcript.past) hG hw mem₂ kept seen rfl (cb := c') hb₃
    (sid.trans sid₂.symm) outF (task ▸ enters) (fresh (List.mem_of_getElem? hb) sid)
  obtain ⟨b', hb'⟩ := N.get hb
  have free : c' ∉ slots := fun hs => by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hs
    obtain ⟨x, x', κ', I', S⟩ := B.slot n c' hn
    cases hb'.symm.trans S.run.2.1
    obtain ⟨y, hy, yk, ys, -⟩ := S.mate
    have e : I' = I := Option.some.inj (S.kept.2.symm.trans ((N.like hb hb' out).2.2.1.trans sid))
    cases yk.symm.trans (fresh hy (e ▸ ys))
  have tw := N.twin hb hb' out free
  have e1 : b'.party = b.party := tw.party
  have e2 : b'.transcript = b.transcript := tw.transcript
  refine ⟨b, b', hb, hb', out, free, bt, (@hears_inr (Bad.of C) G _ _ _ _ _).2 ⟨b', hb',
    (@take_inr (Bad.of C) G _ _ _ _ _ _ _ _ _ _ _).2 ⟨k, _, bd, tw.stays _ k aft rfl, (congrArg List.head? tw.log).trans hd, ?_, (ends _).symm⟩,
    fun e => ?_⟩⟩
  · simp only [Run.Clears, corrupt_of, e1, e2]
    refine ⟨fun e => Bool.noConfusion e.1, fun j hj => ⟨notMem_empty j, fun hC => ?_⟩⟩
    have hh := honest (mem_erase.1 hj).2 hC
    have hbh : b.party ∈ a₂.transcript.task.honest := (Fallen.mate_under hG hw mem₂ kept (List.mem_of_getElem? hb₃) outF (by rw [sid]; rfl)
      (sid.trans sid₂.symm)).1
    obtain ⟨y, hy, t2⟩ := tags j hh fun e => hC (e ▸ ha)
    refine ⟨fun q => ?_, y, ?_, t2⟩
    · rcases (N.differ hC out e1 (by rw [e2]) (by rw [tw.own, freeze_far out hC])).1 q.2 with u | ⟨x, hx, u⟩
      · exact u (unnamed hG hw mem₂ kept (List.mem_of_getElem? hb₃) (sid.trans sid₂.symm) outF hh (mem_erase.1 hj).1)
      · obtain ⟨xm, xp, -, xs⟩ := mate_spec hx
        exact u (unnamed hG hw mem₂ kept (other xm (xp ▸ hC)) (xs.trans (sid.trans sid₂.symm)) (xp ▸ (mem_sdiff.1 hh).2) hbh
          (xp ▸ (mem_erase.1 hj).1.symm))
    · rw [N.tags]; exact List.mem_filter.2 ⟨hy, by simpa [t2.1] using hC⟩
  · rw [e2, bt] at e
    exact absurd (List.length_eq_zero_iff.1 e) past
end MoulinMajority.Adaptive.Wrap
