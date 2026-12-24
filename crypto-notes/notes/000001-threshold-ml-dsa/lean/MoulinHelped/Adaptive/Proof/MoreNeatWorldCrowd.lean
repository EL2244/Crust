import MoulinHelped.Adaptive.Proof.MoreNeatBase
import MoulinHelped.Adaptive.Proof.AheadFlow
import MoulinHelped.Adaptive.Static.Proof.Packed.UpAfter
/-! # The sessions that have passed their commit points -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D D' F : Finset (Party G)} {i j : Party G} {Sx Sp : ℕ → ℕ → Prop} {ω ω' ω₁ ω₁' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' z₂ zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l' l₁ l₁' lf : List KeyState} {τ : Calls} {w w₁ : World G} {s s' s₁ : State G}
  {who who₁ whof : Who G} {C C' : Crowd G} {d d' : Transcript G} {t : Turn G} {u : Start G} {Cl Cl' : Transcript G → Prop} {y : Moved G}
  {cs cs₁ : List (Crowd G)} {L L₁ : Links G} {op op₁ : List (Party G × Task G × ℕ)} {a a₁ b : OnlineRun G} {c c' : ℕ}
  {x x' : PrepRun G} {κ κ' : PrepResult G} {no : ℕ} {I : SessionId G × (Party G → OutputShares)}

/-- The parties of session number no, read from a run that has passed. -/
def crowdBy (no : ℕ) (x : PrepRun G) : Crowd G :=
  ⟨no, 0, (x.transcript.upto (x.transcript.past.length - 1)).afterCommit, x.result.elim (fun _ => none) (·.revealed), 0⟩
theorem crowds_get (w : World G) (no : ℕ) : (crowds w)[no]? = w.committed[no]?.map fun I => crowdOf w no I.1 := List.getElem?_mapIdx
theorem crowds_length (w : World G) : (crowds w).length = w.committed.length := List.length_mapIdx
theorem crowdOf_map {φ : PrepRun G → PrepRun G} (e : w₁.runs = w.runs.map φ) (dg : ∀ x, (φ x).transcript = x.transcript) (rs : ∀ x, (φ x).result = x.result)
    (no : ℕ) (J : SessionId G) : crowdOf w₁ no J = crowdOf w no J := by
  unfold crowdOf
  rw [e, List.find?_map]
  have : ((fun a : PrepRun G => decide (a.transcript.sid = some J ∧ a.result.isSome)) ∘ φ) = fun a : PrepRun G => decide (a.transcript.sid = some J ∧ a.result.isSome) := by
    funext x; simp only [Function.comp, dg, rs]
  rw [this]
  cases w.runs.find? fun a : PrepRun G => a.transcript.sid = some J ∧ a.result.isSome with
  | none => rfl
  | some x => simp only [Option.map_some, Option.elim, dg, rs]
theorem crowds_map {φ : PrepRun G → PrepRun G} (e : w₁.runs = w.runs.map φ) (cm : w₁.committed = w.committed)
    (dg : ∀ x, (φ x).transcript = x.transcript) (rs : ∀ x, (φ x).result = x.result) : crowds w₁ = crowds w := by
  unfold crowds
  rw [cm]
  congr 1; funext no J; exact crowdOf_map e dg rs no J.1
theorem upto_tail (h : d.past ≠ []) : d.upto (d.past.length - 1) = ⟨d.task, d.past.tail⟩ := by
  have := List.length_pos_iff.2 h
  rw [Transcript.upto, show d.past.length - (d.past.length - 1) = 1 by omega, List.drop_one]
theorem results_after {O Q β : Type} {R : Q → Type} {U : β → Prop} {b : β} : ∀ (γ : List (Got G)) (p : PartySteps G O Q R β), p.Results U → p.after γ = .done b → U b
  | [], p, h, e => by cases p <;> cases e; exact h
  | r :: γ, .send _ k, h, e => results_after γ (k r.1 r.2) (h _ _) e
  | _ :: _, .done _, h, e => by cases e; exact h
  | _ :: _, .fail, _, e => by cases e
  | _ :: _, .ask _ _, _, e => by cases e
theorem sid_fst {J : SessionId G} (h : d.sid = some J) : J.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
section
variable [Bad] (hG : G.Ok) (hw : w.TidyF Task.plan)
include hG hw
theorem passed_long (hx : x ∈ w.runs) (kept : x.result = some κ) : x.transcript.task.Ok ∧ 3 ≤ x.transcript.past.length ∧
    (x.transcript.task.slots ≠ 0 → 18 ≤ x.transcript.past.length) := by
  obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw hx
  have := Fallen.kept_long hG f kept
  exact ⟨f.task.1, this.1, this.2.2⟩
theorem crowdBy_same (hx : x ∈ w.runs) (kept : x.result = some κ) (hx' : x' ∈ w.runs) (kept' : x'.result = some κ')
    (e : x'.transcript.sid = x.transcript.sid) : crowdBy no x' = crowdBy no x := by
  obtain ⟨rfl, task, tail⟩ := hw.same_pass hG hx kept hx' kept' e
  have l := (passed_long hG hw hx kept).2.1
  have l' := (passed_long hG hw hx' kept').2.1
  rw [crowdBy, crowdBy, upto_tail (List.ne_nil_of_length_pos (by omega)), upto_tail (List.ne_nil_of_length_pos (by omega)), task, tail, kept, kept']
theorem crowd_of_run (hI : w.committed[no]? = some I) (hx : x ∈ w.runs) (kept : x.result = some κ) (sid : x.transcript.sid = some I.1) :
    (crowds w)[no]? = some (crowdBy no x) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true ⟨sid, by rw [kept]; rfl⟩⟩ :
    (w.runs.find? fun a : PrepRun G => a.transcript.sid = some I.1 ∧ a.result.isSome).isSome)
  have found := List.find?_some ha
  obtain ⟨sa, ka⟩ := of_decide_eq_true found
  obtain ⟨κ', ka⟩ := Option.isSome_iff_exists.1 ka
  rw [crowds_get, hI, Option.map_some, crowdOf, ha]
  exact congrArg some (crowdBy_same hG hw hx kept (List.mem_of_find?_eq_some ha) ka (sa.trans sid.symm))
theorem crowd_run (h : (crowds w)[no]? = some C) : ∃ I x κ, w.committed[no]? = some I ∧ x ∈ w.runs ∧ x.result = some κ ∧
    x.transcript.sid = some I.1 ∧ C = crowdBy no x := by
  obtain ⟨I, hI, -⟩ := Option.map_eq_some_iff.1 ((crowds_get w no).symm.trans h)
  obtain ⟨x, hx, sid, kept⟩ := (hw.passed.2 I.1).1 (List.mem_map_of_mem (List.mem_of_getElem? hI))
  obtain ⟨κ, kept⟩ := Option.isSome_iff_exists.1 kept
  exact ⟨I, x, κ, hI, hx, kept, sid, Option.some.inj (h.symm.trans (crowd_of_run hG hw hI hx kept sid))⟩
/-- The transcript after the commit point is the base with one more reply. -/
theorem after_base (hx : x ∈ w.runs) (kept : x.result = some κ) : ∃ r, x.transcript.afterCommit = ⟨(crowdBy no x).t, r :: (crowdBy no x).base.past⟩ ∧
    1 ≤ (crowdBy no x).base.past.length ∧ (x.transcript.task.receivers = ∅ → 4 ≤ (crowdBy no x).base.past.length) := by
  obtain ⟨-, l3, l18⟩ := passed_long hG hw hx kept
  obtain ⟨c, hc⟩ := List.getElem?_of_mem hx
  have four (h0 : x.transcript.task.slots = 0) (hn : x.transcript.task.receivers = ∅) : 4 ≤ x.transcript.past.length - 1 := by
    obtain ⟨echo, -, -, st⟩ := Fallen.lock_at hw hc h0 kept
    have := front_long hn st
    rwa [Transcript.length_gots, Transcript.length_upto (Nat.sub_le _ _)] at this
  simp only [crowdBy, Crowd.t, upto_tail (List.ne_nil_of_length_pos (show 0 < x.transcript.past.length by omega))]
  generalize x.transcript = d at *
  obtain ⟨t, _ | ⟨r, m⟩⟩ := d
  · simp at l3
  simp only [List.length_cons, List.tail_cons, Nat.add_sub_cancel] at *
  refine ⟨r, Transcript.after_cons (d := ⟨t, m⟩) (fun h => by have := l18 h; show 7 ≤ m.length; omega) r, ?_⟩
  by_cases h0 : t.slots = 0
  · rw [Transcript.after_plain (d := ⟨t, m⟩) h0]
    exact ⟨by show 1 ≤ m.length; omega, four h0⟩
  · have := l18 h0
    have e : (⟨t, m⟩ : Transcript G).afterCommit.past.length + 1 = m.length := Transcript.after_length (d := ⟨t, m⟩) h0 (by show 5 ≤ m.length; omega)
    exact ⟨by omega, fun _ => by omega⟩
theorem base_sid (hx : x ∈ w.runs) (kept : x.result = some κ) {J : SessionId G} (sid : x.transcript.sid = some J) : (crowdBy no x).base.sid = some J.after := by
  have l := (passed_long hG hw hx kept).2.1
  exact Transcript.after_rid ((Transcript.rid_upto _ (by omega)).trans sid)
theorem after_inj (hx : x ∈ w.runs) (kept : x.result = some κ) (hx' : x' ∈ w.runs) (kept' : x'.result = some κ') {J J' : SessionId G}
    (sid : x.transcript.sid = some J) (sid' : x'.transcript.sid = some J') (e : J'.after = J.after) : J' = J := by
  have ok := (passed_long hG hw hx kept).1
  have t := sid_fst sid
  have t' := sid_fst sid'
  have sig : J'.1.holders = J.1.holders := by
    have := congrArg (fun K : SessionId G => K.1.parties) e
    simpa only [SessionId.after, Task.after_old] using this
  obtain ⟨i, hi⟩ : (x.transcript.task.holders \ G.corrupt).Nonempty := honest_holder hG ok
  have hi' : i ∈ x'.transcript.task.holders \ G.corrupt := by rwa [← t', sig, t]
  have one {x : PrepRun G} {κ J} (hx : x ∈ w.runs) (kept : x.result = some κ) (sid : x.transcript.sid = some J) (hi : i ∈ x.transcript.task.holders \ G.corrupt) :
      ∃ c m, w.runs[c]? = some m ∧ m.transcript.sid = some J ∧ J.after.2.1 i = some (.inl c) := by
    obtain ⟨m, M⟩ := hw.locked hG hx kept (Later.honest_old (sdiff_subset_sdiff (Task.holders_subset _) subset_rfl hi))
    obtain ⟨mem, seat, -, rid⟩ := mate_spec M.mate
    obtain ⟨c, hc⟩ := List.getElem?_of_mem mem
    have sm := rid.trans sid
    refine ⟨c, m, hc, sm, ?_⟩
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 sm
    have n := (hw.named c m hc).2 r hr
    have tm : m.transcript.task = x.transcript.task := mate_task M.mate
    have s : i ∈ m.transcript.task.holders := tm ▸ (mem_sdiff.1 hi).1
    simp only [SessionId.after, if_pos (mem_union_left _ s), if_pos (mem_union_left _ (Task.holders_subset _ s)), ← n, seat]
  obtain ⟨c, m, hc, sm, n⟩ := one hx kept sid hi
  obtain ⟨c', m', hc', sm', n'⟩ := one hx' kept' sid' hi'
  rw [e, n] at n'
  cases n'
  cases hc.symm.trans hc'
  exact Option.some.inj (sm'.symm.trans sm)
theorem roster_of : Roster w := by
  refine ⟨fun no C h => ?_, fun C hC C' hC' d u u' => ?_⟩
  · obtain ⟨I, x, κ, hI, hx, kept, sid, rfl⟩ := crowd_run hG hw h
    have ok := (passed_long hG hw hx kept).1
    have t : (crowdBy no x).t = x.transcript.task.afterCommit := Transcript.after_t _
    have told : (crowdBy no x).told = κ.revealed := by rw [crowdBy, kept]; rfl
    refine ⟨rfl, t ▸ ok.after hG, Task.holders_plain (t ▸ Task.after_k _), ⟨I, hI, by rw [t, sid_fst sid]⟩, fun k => ?_, fun k e => ?_⟩
    · rw [told, ← Option.isSome_iff_ne_none]
      refine ⟨fun e => ⟨I, hI, x, hx, sid, κ, kept, e⟩, fun ⟨I', hI', a, ha, sa, κ', ka, e⟩ => ?_⟩
      cases hI.symm.trans hI'
      rwa [(hw.same_pass hG hx kept ha ka (sa.trans sid.symm)).1] at e
    · obtain ⟨c, -, f⟩ := Fallen.fine_of_mem hw hx
      exact results_after _ _ (low_party ok x.party) ((f.kept κ).1 kept) k (told ▸ e)
  · obtain ⟨no, h⟩ := List.getElem?_of_mem hC
    obtain ⟨no', h'⟩ := List.getElem?_of_mem hC'
    obtain ⟨I, x, κ, hI, hx, kept, sid, rfl⟩ := crowd_run hG hw h
    obtain ⟨I', x', κ', hI', hx', kept', sid', rfl⟩ := crowd_run hG hw h'
    obtain ⟨-, -, l, -⟩ := after_base (no := no) hG hw hx kept
    obtain ⟨-, -, l', -⟩ := after_base (no := no') hG hw hx' kept'
    have e := (base_sid (no := no') hG hw hx' kept' sid').symm.trans ((u'.rid l').symm.trans ((u.rid l).trans (base_sid hG hw hx kept sid)))
    have same := after_inj hG hw hx kept hx' kept' sid sid' (Option.some.inj e)
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hI
    obtain ⟨lt', rfl⟩ := List.getElem?_eq_some_iff.1 hI'
    obtain rfl : no' = no := (hw.passed.1.getElem_inj_iff (i := no') (j := no) (hi := by simpa using lt') (hj := by simpa using lt)).1 (by simpa using same)
    exact Option.some.inj (h'.symm.trans h)
end
end MoulinHelped.Adaptive.More
