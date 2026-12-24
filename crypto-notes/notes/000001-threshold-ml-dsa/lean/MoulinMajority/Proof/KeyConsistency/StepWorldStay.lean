import MoulinMajority.Proof.Invariants.Defs
import MoulinMajority.Proof.Invariants.Run
import MoulinMajority.Proof.KeyConsistency.AboveFam
import MoulinMajority.Proof.KeyConsistency.StepWorldFlow
import MoulinMajority.Proof.KeyConsistency.StepWorldMakes
noncomputable section
namespace MoulinMajority.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem lookup_append_left {α β : Type} [BEq α] [LawfulBEq α] (l l' : List (α × β)) {a : α} (h : a ∈ l.map (·.1)) :
    (l ++ l').lookup a = l.lookup a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases e : a = x.1
    · subst e; simp [List.lookup]
    · have : a ∈ l.map (·.1) := by simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left e
      simp only [List.cons_append, List.lookup, ih this]
      try (split <;> simp_all)
theorem lookup_append_right {α β : Type} [BEq α] [LawfulBEq α] (l l' : List (α × β)) {a : α} (h : a ∉ l.map (·.1)) :
    (l ++ l').lookup a = l'.lookup a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e : a ≠ x.1 := fun e => h (by simp [e])
    have : a ∉ l.map (·.1) := fun m => h (by simp only [List.map_cons, List.mem_cons]; exact .inr m)
    simp only [List.cons_append, List.lookup, ih this]
    split <;> simp_all
theorem lookup_suffix {α β : Type} [BEq α] [LawfulBEq α] {l l' : List (α × β)} (h : l <:+ l') (nd : (l'.map (·.1)).Nodup)
    {a : α} (m : a ∈ l.map (·.1)) : l'.lookup a = l.lookup a := by
  obtain ⟨t, rfl⟩ := h
  refine lookup_append_right t l fun m' => ?_
  rw [List.map_append] at nd
  exact List.disjoint_of_nodup_append nd m' m
theorem lookup_prefix {α β : Type} [BEq α] [LawfulBEq α] {l l' : List (α × β)} (h : l <+: l') {a : α} (m : a ∈ l.map (·.1)) :
    l'.lookup a = l.lookup a := by
  obtain ⟨t, rfl⟩ := h
  exact lookup_append_left l t m

theorem kept_long {P : Plan} {t : Task G} {i : Party G} {γ : List (Got G)} {κ : PrepResult G} (h : (P.party t i).after γ = .done κ) :
    3 ≤ γ.length := by
  by_contra hl
  obtain ⟨s, k, e, -⟩ := member_short (P := P) (t := t) (i := i) (γ := γ) (by omega)
  cases h.symm.trans e
theorem rid_stays' {d d' : Transcript G} (t : d'.task = d.task) (h : d.past <:+ d'.past) (n : d.past ≠ []) : d'.sid = d.sid := by
  obtain ⟨pre, e⟩ := h
  obtain ⟨t', p'⟩ := d'
  obtain ⟨t0, p0⟩ := d
  simp only at t e n
  subst t e
  simp [Transcript.sid, List.getLast?_append_of_ne_nil _ n]
theorem upto_length (d : Transcript G) (m : ℕ) : (d.upto m).past.length = min m d.past.length := by
  simp only [Transcript.upto, List.length_drop]; omega

theorem keepAt_grows (passed : AllCommitted) (planned : Planned) (ok : G.Ok) {w w' : World G} (hw : w.Sane Task.plan)
    (hw' : w'.Sane Task.plan) (gr : w.Grows w') {I : SessionId G} (hI : I ∈ w.committed.map (·.1)) (hk : I.1.slots = 0)
    {d : Transcript G} (hd : d.sid = some I) {j : Party G} (hj : j ∈ I.1.parties \ G.corrupt) : w'.keepAt d j = w.keepAt d j := by
  obtain ⟨a, ha, har, hak⟩ := (hw.passed.2 I).1 hI
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hak
  have hIt : I.1 = a.transcript.task := rid_task har
  have hj' : j ∈ (a.transcript.task.parties ∪ a.transcript.task.receivers) \ G.corrupt := by
    rw [← hIt]; exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (Finset.mem_sdiff.1 hj).1, (Finset.mem_sdiff.1 hj).2⟩
  obtain ⟨b, hbm, -, hlen, hup, -⟩ := passed G Task.plan w ok (planned G ok) hw a ha κ hκ j hj'
  obtain ⟨hbr, hbs, hbi, hbd⟩ := mate_spec hbm
  obtain ⟨ca, hca⟩ := List.mem_iff_getElem?.1 ha
  have h3 : 3 ≤ a.transcript.past.length := by
    have := kept_long (((hw.runs ca a hca).kept κ).1 hκ)
    rwa [Transcript.length_gots] at this
  have hb2 : 2 ≤ b.transcript.past.length := by
    have e := congrArg (fun d : Transcript G => d.past.length) hup
    simp only [upto_length] at e
    omega
  obtain ⟨cb, hcb⟩ := List.mem_iff_getElem?.1 hbr
  obtain ⟨b', hb'c, hb's, hb't, hsuf, -, hnamed, hown, -, -⟩ := gr.runs cb b hcb
  have hbne : b.transcript.past ≠ [] := by intro e; rw [e] at hb2; simp at hb2
  have hb'r : b'.transcript.sid = b.transcript.sid := rid_stays' hb't hsuf hbne
  have hb'm : b' ∈ w'.runs := List.mem_of_getElem? hb'c
  have hrid : b.transcript.sid = d.sid := hbd.trans (har.trans hd.symm)
  have hmate' : w'.peerRun d j = some b' :=
    mate_eq hw'.toTidy hb'm (hb's.trans hbs) (by rw [hb'r]; exact hbi) (hb'r.trans hrid)
  have hmate : w.peerRun d j = some b := mate_eq hw.toTidy hbr hbs hbi hrid
  have hT : I ∈ w.tables.map (·.1) := by
    have := ((hw.runs cb b hcb).mate hbne).2
    simp only [World.index, hbd, har, Option.bind_some] at this
    by_contra hn
    have e : (w.tables.reverse.map (·.1)).idxOf? I = none :=
      List.idxOf?_eq_none_iff.2 (by simpa [List.map_reverse] using hn)
    rw [e] at this
    exact absurd this (by simp)
  have hown' : w'.own b' = w.own b := by
    obtain ⟨hh, ho⟩ := hown hb2
    replace hh := hh (by rw [← rid_task (hbd.trans har)]; exact hk)
    simp only [World.own, hnamed hbne, hh, ho, hb'r, hb's, hbd, har, Option.bind_some,
      lookup_suffix gr.tables hw'.tables hT]
  have hholds : w'.holds d j = w.holds d j := by simp only [World.holds, hmate', hmate, Option.elim_some, hown']
  have hfind : ∀ {W : World G}, W.Sane Task.plan → (∃ x ∈ W.runs, x.transcript.sid = d.sid ∧ x.result = some κ) →
      (W.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome).bind (·.result) = some κ := by
    intro W hW ⟨x, hx, hxr, hxk⟩
    cases e : W.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome with
    | none =>
      have := List.find?_eq_none.1 e x hx
      simp [hxr, hxk] at this
    | some y =>
      have hy := List.find?_some e
      have hym := List.mem_of_find?_eq_some e
      simp only [decide_eq_true_eq] at hy
      obtain ⟨κy, hκy⟩ := Option.isSome_iff_exists.1 hy.2
      simp only [Option.bind_some, hκy]
      rw [kept_same passed planned ok hW hym hx (hy.1.trans hxr.symm) (by rw [hy.1, hd]; rfl) hκy hxk]
  have hf : (w.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome).bind (·.result) = some κ :=
    hfind hw ⟨a, ha, har.trans hd.symm, hκ⟩
  have hf' : (w'.runs.find? fun b => b.transcript.sid = d.sid ∧ b.result.isSome).bind (·.result) = some κ := by
    obtain ⟨a'', ha''c, ha''s, ha''t, ha''suf, -, -, -, ha''k, -⟩ := gr.runs ca a hca
    have hane : a.transcript.past ≠ [] := by intro e; rw [e] at h3; simp at h3
    refine hfind hw' ⟨a'', List.mem_of_getElem? ha''c, (rid_stays' ha''t ha''suf hane).trans (har.trans hd.symm), ?_⟩
    rw [ha''k hak, hκ]
  unfold World.keepAt
  rw [hf, hf']
  simp only [Option.elim_some, hholds, hd, Option.bind_some, lookup_prefix gr.passed hI]
end MoulinMajority.Key.SW
