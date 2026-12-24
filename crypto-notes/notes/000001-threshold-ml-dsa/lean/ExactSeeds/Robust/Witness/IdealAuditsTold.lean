import ExactSeeds.Robust.Witness.IdealAuditsPlay
import ExactSeeds.Robust.Witness.IdealPaths
/-! # What an audit tells, and which lists and starts a holder refuses

All claims but one are about short programs among four holders over the true values, with the last holder corrupt. They hold in every
state in which the program can end. The claim on a released attempt takes the steps of the bookkeeping, since a whole run is long. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open ExactSeeds.Proof (leaves_all leaves_mono)
open Protocol (partsOf newOf)
open Completes (ask)
open Audits

/-- Witness: a run of four holders closes at the first Mark on a reply that is not 0. The result of the audit is refused until the
honest holders have accepted the list. It then tells exactly whether there was no error at Fetch and the three replies were true. A
second audit of the list is refused. -/
theorem audit_tells (E : Scene) (L : Lies) (mark : ∀ φ, L.mark φ ≠ 0) :
    E.Ends (auditing E L) (State.start (Held.empty _)) fun o _ => o.2 = (.refused, .truth (L.None o.1), .refused) :=
  ends_auditing L (I := fun _ => True) (leaves_all (fun _ => trivial) _) fun _ _ _ => mark _
/-- Witness: a false reply to Mark alone makes the audit tell False. -/
theorem audit_false (E : Scene) :
    E.Ends (auditing E ⟨id, 0, id, falseMark⟩) (State.start (Held.empty _)) fun o _ => o.2.2.1 = .truth False := by
  have ne (φ) : falseMark φ ≠ 0 ∧ falseMark φ ≠ φ := by
    unfold falseMark; split_ifs with e
    · exact ⟨fun c => by simpa using congrFun₂ c .low 0, fun c => by simpa [e] using congrFun₂ c .kept 0⟩
    · exact ⟨fun c => by simpa using congrFun₂ c .low 0, Ne.symm e⟩
  exact ends_mono (audit_tells E _ fun φ => (ne φ).1) fun o _ e => by rw [e, eq_false fun c : Lies.None _ o.1 => (ne _).2 c.2.2.2]
/-- Contrast: if the low part always overflows its slots, Mark shows a mark for certain, and true replies make the audit tell True.
Such slots exist. -/
theorem audit_true : (∀ E : Scene, (∀ S, E.σ.low.Over S) →
    E.Ends (auditing E ⟨id, 0, id, id⟩) (State.start (Held.empty _)) fun o _ => o.2.2.1 = .truth True) ∧
    ∃ σ : Slots, (four σ).Valid ∧ ∀ S, σ.low.Over S :=
  ⟨fun _ full => ends_mono (ends_auditing _ (overflow_marks full) fun _ s h => h s) fun o _ e => by
      rw [e, eq_true (show Lies.None _ o.1 from ⟨rfl, rfl, rfl, rfl⟩)],
    { design with low := ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩ }, four_valid _, fun _ => trivial⟩
/-- Witness: a holder has closed six attempts at a mark under one online set, and a seventh under another. It takes a list of five. It
refuses a list of six, a repeat, an attempt on a view on which it has not closed, and an attempt under the other set. After the list of
five it refuses one of these again, and takes the sixth. In each refusal the other four tests hold. -/
theorem audit_lists (E : Scene) : E.Ends (listing E) (State.start (Held.empty _)) fun _ s =>
    let first : Fin 4 := 0
    let p := s.party first
    let five := (List.range 5).map (ofSix E)
    let s' := put s first (auditAt p five)
    E.host (.inr (.audit first five)) s = pure (.done, s') ∧
    (let l := (List.range 6).map (ofSix E);
      E.Refuses (.audit first l) s ∧ ¬ Short l ∧ Distinct l ∧ Closed p l ∧ OneSet l ∧ Unheard p l) ∧
    (let l := [ofSix E 0, ofSix E 0];
      E.Refuses (.audit first l) s ∧ Short l ∧ ¬ Distinct l ∧ Closed p l ∧ OneSet l ∧ Unheard p l) ∧
    (let l := [{ ofSix E 0 with view := marked.take 2 }];
      E.Refuses (.audit first l) s ∧ Short l ∧ Distinct l ∧ ¬ Closed p l ∧ OneSet l ∧ Unheard p l) ∧
    (let l := [ofSix E 0, seventh E];
      E.Refuses (.audit first l) s ∧ Short l ∧ Distinct l ∧ Closed p l ∧ ¬ OneSet l ∧ Unheard p l) ∧
    (let l := [ofSix E 0];
      E.Refuses (.audit first l) s' ∧ Short l ∧ Distinct l ∧ Closed (s'.party first) l ∧ OneSet l ∧ ¬ Unheard (s'.party first) l) ∧
    E.Takes (.audit first [ofSix E 5]) s' := by
  refine ends_mono ends_listing fun _ s ⟨a, q⟩ => ?_
  have z : (0 : Fin 4) ≠ 3 := by decide
  have no {s : E.State} {l A B C D F} (h : (Short l ∧ Distinct l ∧ Closed (s.party (0 : Fin 4)) l ∧ OneSet l ∧
      Unheard (s.party (0 : Fin 4)) l → A ∧ B ∧ C ∧ D ∧ F → False)) (k : A ∧ B ∧ C ∧ D ∧ F) :
      E.Refuses (.audit (0 : Fin 4) l) s ∧ A ∧ B ∧ C ∧ D ∧ F := ⟨refuses_audit z fun m => h ((mayAudit_iff ..).1 m) k, k⟩
  have O : (univ : Finset (Fin 4)) ≠ {0, 1, 3} := by decide
  refine ⟨takes_audit z ((mayAudit_iff ..).2 ?_), no (by tauto) ?_, no (by tauto) ?_, no (by tauto) ?_, no (by tauto) ?_,
    no (by tauto) ?_, (congrArg (Leaves _) (takes_audit z ((mayAudit_iff ..).2 ?_))).mpr rfl⟩ <;>
  simp [Short, Distinct, Closed, OneSet, Unheard, a, q, put, auditAt, ofSix, seventh, request, Refusal.name, Request.name, marked,
    List.range_succ, O]
/-- Witness, on the steps of the bookkeeping with Top and `c t₀` at 0: a holder has entered the round of Release on an attempt. The host then
refuses this attempt for an audit on every view, and the other four tests hold. -/
theorem audit_released (σ : Slots) : ∃ (st : State (four σ) Unit) (r : Request (four σ)) (v : List Reply),
    let first : Fin 4 := 0
    Reach ({3} : Finset (Fin 4)) 1 (fun _ _ _ => 0) (fun _ _ => 0) st ∧ HasSent st first r v ∧
    stepAt (fun _ _ _ => 0) r v = .release 0 ∧ ∀ u, let l := [⟨r, u, 0⟩];
      Short l ∧ Distinct l ∧ ¬ Closed (st.party first) l ∧ OneSet l ∧ Unheard (st.party first) l ∧
      ∀ (H : Bytes → Out) (ρ : Rule) (pk : Online.Key) (val : Values Empty (fun _ => Unit) 4 ρ Unit),
        host (four σ) ρ ({3} : Finset (Fin 4)) 1 (fun y => call (R := fun _ : Empty => Unit) y) (LowerBounds.Exact.fixedHash H) pk val
          (.inr (.audit first l)) st = pure (.refused, st) := by
  obtain ⟨s, g, -, a⟩ := Drive.prepared (Γ := four σ) (standard 1) ({3} : Finset (Fin 4)) 1 (fun _ _ _ => 0) (by show 3 ≤ 4; omega) fun _ => []
  have d := Drive.middle_decides (B := (four σ).setting.B) (by simp [Online.Setting.B, Profile.setting]) (e := 0) (by simp)
  have m : (0 : Fin 4) ∈ (univ : Finset (Fin 4)) \ {3} := by decide
  obtain ⟨z, t, e⟩ := Drive.upToRelease (O := univ) g (fun j hj => (a j (mem_sdiff.1 hj).2).can Nat.one_pos) enough trivial
    Nat.one_pos ⟨_, m⟩ d.1 d.2
  have R := t.inside _ m
  have S := a _ (mem_sdiff.1 m).2
  have c (u) : ¬ Closed (z.party (0 : Fin 4)) [⟨Drive.one univ [] 0, u, 0⟩] := by simp [Closed, R.refused, S.refused]
  exact ⟨z, _, _, walk_standard.1 t.good.walk, R.sent List.prefix_rfl, e, fun u => ⟨⟨nofun, by simp⟩, by simp [Distinct], c u,
    by simp [OneSet], by simp [Unheard, R.audits, S.audits],
    fun _ _ _ _ => (audit_answer (mem_sdiff.1 m).2 _).trans (if_neg fun k => c u k.2.2.1)⟩⟩
/-- Witness: after a batch of two attempts and one gate a holder takes the request on the first attempt and the gate. It refuses the
same request with one field changed: the name of a kept part in place of the gate, an attempt that no batch made, two online parties, or
another slot for the gate. It would take the second attempt in place of the first. Once it has started, it refuses the second attempt
on the locked gate, and the first request again. -/
theorem start_names_held (E : Scene) : E.Ends (opening E 2) (State.start (Held.empty _)) fun _ s =>
    let first : Fin 4 := 0
    let r := request E univ [0]
    (s.party first).hold .kept (0, 1) = .bound (0, 1) ∧
    E.Refuses (.start first { r with gates := [(0, 1)] }) s ∧ E.Refuses (.start first { r with attempts := [(0, 2)] }) s ∧
    E.Refuses (.start first { r with O := ({0, 3} : Finset (Fin 4)) }) s ∧ E.Refuses (.start first { r with gateSlot := fun _ => 1 }) s ∧
    E.Takes (.start first { r with attempts := [(0, 1)] }) s ∧
    E.Ends (ask _ _ (.start first r)) s fun o s' => o = .done ∧
      E.Refuses (.start first { r with attempts := [(0, 1)] }) s' ∧ E.Refuses (.start first r) s' := by
  refine ends_mono (ends_opening (I := fun _ => True) (by decide) (leaves_all (fun _ => trivial) _)) ?_
  rintro - s ⟨a, -, h, -, K⟩
  have z : (0 : Fin 4) ≠ 3 := by decide
  have q := a 0 z
  have may (x) (l : x < 2) := host_start K z (mayStart (as := [x]) K (mem_univ _) enough nofun (by simp)
    (by simpa [q, stocked_ready] using Nat.le_of_lt_succ l) (by simp [q, stocked_gate]) (by rw [q]; exact .head _))
  refine ⟨by simp [q, stocked, Local.verdict, joinAt, stock, newOf, partsOf, List.range_succ],
    start_refused (.inl (by simp [q, stocked_gate])),
    start_refused (.inr (.inl ⟨_, .head _, by rw [q, ← Bool.not_eq_true, stocked_ready]; simp⟩)),
    start_refused (.inr (.inr (.inl (by decide : #({0, 3} : Finset (Fin 4)) < 2 * 1 + 1)))),
    start_refused (.inr (.inr (.inr (by simp [request])))), leaves_mono (may 1 (by decide)) fun _ c => c.1,
    ends_ask (leaves_mono (may 0 (by decide)) fun x c => ⟨c.1, ?_, ?_⟩)⟩ <;>
  exact start_refused (.inl ⟨(0, 0), .head _, by simp [c.2.2.1, running, startAt, request]⟩)
end ExactSeeds.Robust.Witness
