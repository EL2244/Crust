import ExactSeeds.Robust.Witness.IdealAudits
import ExactSeeds.Proof.RulesMarks
/-! # Short programs on audits and starts among four holders

The programs run against the parties over the true values, for any hash, test slots, rule, matrix and key. The last holder is
corrupt. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Completes (Driver ask)
namespace Audits
variable (E : Scene)
/-- The host refuses the ask and keeps the state. -/
def Scene.Refuses (x : Ask (four E.σ) E.ρ) (st : E.State) : Prop := E.host (.inr x) st = pure (.refused, st)
/-- The host takes the ask. -/
def Scene.Takes (x : Ask (four E.σ) E.ρ) (st : E.State) : Prop := Leaves (fun r => r.1 = .done) (E.host (.inr x) st)
/-- The request on the empty message, under the online set `O`, for these attempts and the one gate of the batch. -/
def request (O : Finset (Fin 4)) (as : List ℕ) : Request (four E.σ) := ⟨[], O, as.map (0, ·), [(0, 0)], fun _ => 0, fun _ => 0⟩
/-- What the coordinator changes: the reply to Top, the errors at Fetch, and the replies to Shift and Mark on the low part. -/
structure Lies where
  (top : Tops → Tops) (errors : PerSlot (ℕ → Fp)) (shift : PerSlot Fp → PerSlot Fp) (mark : PerSlot (ZMod 2) → PerSlot (ZMod 2))
/-- The values that Top, Shift and Mark on the low part have shown. -/
structure Shown where (w : Tops) (s : PerSlot Fp) (φ : PerSlot (ZMod 2))
/-- The view after the three replies. -/
def Lies.view (L : Lies) (x : Shown) : List Reply :=
  [.tops fun _ => L.top x.w, .shifts fun _ => L.shift x.s, .marks fun _ => L.mark x.φ]
/-- No error, and three true replies. -/
def Lies.None (L : Lies) (x : Shown) : Prop := L.top x.w = x.w ∧ L.errors = 0 ∧ L.shift x.s = x.s ∧ L.mark x.φ = x.φ
/-- A run of all holders on one attempt up to the reply to the first Mark. Then the coordinator asks for the result of an audit,
has the list accepted by the honest holders, asks for the result again, and gives the list to the first holder once more. -/
def auditing (L : Lies) : Driver (four E.σ) E.ρ (Shown × Answer E.ρ × Answer E.ρ × Answer E.ρ) := do
  let r := request E univ [0]
  opening E 1
  three E (.start · r)
  let w := match ← ask _ _ (.top (0, 0)) with | .tops w => w | _ => 0
  three E (.reply · 0 (.tops fun _ => L.top w))
  let s := match ← ask _ _ (.look r [.tops fun _ => L.top w] 0 L.errors) with | .value (.shifts s) => s | _ => 0
  three E (.reply · 0 (.shifts fun _ => L.shift s))
  let φ := match ← ask _ _ (.look r [.tops fun _ => L.top w, .shifts fun _ => L.shift s] 0 0) with
    | .value (.marks φ) => φ | _ => 0
  three E (.reply · 0 (.marks fun _ => L.mark φ))
  let l : List (Refusal (four E.σ)) := [⟨r, L.view ⟨w, s, φ⟩, 0⟩]
  let early ← ask _ _ (.audited univ l)
  three E (.audit · l)
  pure (⟨w, s, φ⟩, early, ← ask _ _ (.audited univ l), ← ask _ _ (.audit 0 l))
/-- The view of a run that closes at the first Mark. -/
def marked : List Reply := [.tops 0, .shifts 0, .marks 1]
/-- The first holder starts its run number `n` and takes these replies. -/
def closing (n : ℕ) (r : Request (four E.σ)) : Driver (four E.σ) E.ρ Unit := do
  let _ ← ask _ _ (.start 0 r)
  let _ ← ask _ _ (.reply 0 n (.tops 0)); let _ ← ask _ _ (.reply 0 n (.shifts 0)); let _ ← ask _ _ (.reply 0 n (.marks 1))
/-- A batch of seven attempts. The first holder closes six at a mark under all four holders, and one under three. -/
def listing : Driver (four E.σ) E.ρ Unit := do
  opening E 7
  closing E 0 (request E univ (List.range 6))
  closing E 1 (request E {0, 1, 3} [6])
/-- The entry of a list for one of the six attempts. -/
def ofSix (a : ℕ) : Refusal (four E.σ) := ⟨request E univ (List.range 6), marked, a⟩
/-- The entry for the seventh attempt. -/
def seventh : Refusal (four E.σ) := ⟨request E {0, 1, 3} [6], marked, 0⟩

variable {E} {st : E.State} {i : Fin 4} {k e l h}
theorem mayStart (K : Kept k e l h st) {O : Finset (Fin 4)} {as} (hi : i ∈ O) (c : 2 * 1 + 1 ≤ #O) (ne : as ≠ []) (nd : as.Nodup)
    (r : ∀ a ∈ as, (st.party i).ready (0, a) = true) (g : (st.party i).hold .gate (0, 0) = .free)
    (m : [] ∈ (st.party i).approves) : MayStart st i (request E O as) := by
  obtain ⟨x, b⟩ := K.batches
  refine ⟨hi, c, by simpa [request] using ne, nd.map fun _ _ e => (Prod.mk.inj e).2, by simp [request], ?_,
    by simpa [request] using r, by simpa [request] using g, fun y hy => ⟨univ, ?_, subset_univ _⟩, trivial, m⟩
  · exact ⟨by simp [request], le_of_eq ((image_const (nonempty_range_iff.2 (by simpa [request] using ne)) _).trans
      (image_const ⟨0, by simp [request]⟩ _).symm).symm⟩
  · have : y.1 = 0 := by simp only [request, List.mem_append, List.mem_map, List.mem_singleton] at hy; grind
    simp [State.preparers, this, b, stock]
theorem ends_replies {I : E.State → Prop} {p r v x s p'} (a : All (running p r v) st) (hI : I st)
    (put : ∀ s j q, I s → I (put s j q)) (hx : x ≠ .pass) (hs : ∀ e, r.step e (v ++ [x]) = s)
    (quiet : s = .shift false ∨ s = .mark false ∨ s = .stop) (e : ∀ e, replyAt (running p r v) p.runs.length r e v x = p') :
    E.Ends (three E (.reply · p.runs.length x)) st fun _ s => I s ∧ All p' s :=
  ends_three a hI fun s j hj hI q => by
    rw [host_reply hj (q ▸ running_at p r v) hx hs quiet, q, e]; exact ⟨put _ _ _ hI, rfl⟩
theorem sent {p r v} (a : All (running p r v) st) : Sent ({3} : Finset (Fin 4)) st r v := fun j _ hj =>
  ⟨⟨r, v, true⟩, by rw [a j fun c => hj (mem_singleton.2 c)]; simp [running], rfl, List.prefix_rfl⟩
/-- The marks that Mark shows on the low part of the first attempt, on the reply `s` to Shift. -/
def marksOf (h : Held E.ρ) (s : PerSlot Fp) : PerSlot (ZMod 2) := onSlots E.σ false fun P j => (h.slots (0, 0) P j).mark (s P j)
theorem takes_audit {l} (hi : i ≠ 3) (m : (st.party i).MayAudit l) :
    E.host (.inr (.audit i l)) st = pure (.done, put st i (auditAt (st.party i) l)) :=
  (audit_answer (honest hi) l).trans (if_pos ((mayAudit_iff ..).1 m))
theorem refuses_audit {l} (hi : i ≠ 3) (m : ¬ (st.party i).MayAudit l) : E.Refuses (.audit i l) st :=
  (audit_answer (honest hi) l).trans (if_neg (mt (mayAudit_iff ..).2 m))
theorem ends_shift {w} (δ) (K : Kept k (fun _ _ => none) l h st)
    (a : Sent ({3} : Finset (Fin 4)) st (request E univ [0]) [.tops w]) :
    E.Ends (ask _ _ (.look (request E univ [0]) [.tops w] 0 δ)) st fun o s => ∃ y, o = .value (.shifts y) ∧ s.party = st.party ∧
      Kept k (update (fun _ _ => none) (0, 0) (update (fun _ => none) false (some δ)))
        ((request E univ [0], [.tops w], 0, .shifts y) :: l) h s := ends_ask <| by
  simp only [Scene.host, host, chal, pure_bind]
  rw [if_pos ⟨enough, a, Nat.one_pos, _, K.owner⟩]
  exact ⟨_, rfl, rfl, K.1, K.2, by rw [K.3]; rfl, by rw [← K.4], K.5⟩
theorem ends_mark {w s} (K : Kept k e l h st) (he : e (0, 0) false ≠ none)
    (a : Sent ({3} : Finset (Fin 4)) st (request E univ [0]) [.tops w, .shifts s]) :
    E.Ends (ask _ _ (.look (request E univ [0]) [.tops w, .shifts s] 0 0)) st fun o t => o = .value (.marks (marksOf h (s 0))) ∧
      t.party = st.party ∧ Kept k e ((request E univ [0], [.tops w, .shifts s], 0, .marks (marksOf h (s 0))) :: l) h t :=
  ends_ask <| by
    simp only [Scene.host, host, chal, pure_bind]
    rw [if_pos ⟨enough, a, Nat.one_pos, _, K.owner⟩, if_pos (by rw [K.3]; exact he), ← K.5]
    exact ⟨rfl, rfl, K.1, K.2, K.3, by rw [← K.4]; rfl, rfl⟩
theorem ends_auditing (L : Lies) {I : Held E.ρ → Prop} (go : Leaves I (E.val.go 0 (stock 1) E.z 0 (Held.empty _)))
    (mark : ∀ h s, I h → L.mark (marksOf h s) ≠ 0) : E.Ends (auditing E L) (State.start (Held.empty _)) fun o _ =>
      o.2 = (.refused, .truth (L.None o.1), .refused) := by
  refine ends_seq (ends_opening (by decide) go) ?_
  rintro - s ⟨a, -, h, hh, K⟩
  let r := request E univ [0]
  let p := stocked E 1
  refine ends_seq (ends_three (p' := running p r []) (I := fun s => Kept 1 (fun _ _ => none) [] h s ∧
    (Quorum ({3} : Finset (Fin 4)) s r → s.settled (0, 0) ≠ none)) a ⟨K, fun q => ?_⟩ fun s j hj K e => ?_) ?_
  · refine absurd (q.trans (card_le_card (t := ({3} : Finset (Fin 4))) fun j hj => by_contra fun c => ?_))
      (by decide : ¬ 2 * 1 + 1 ≤ #({3} : Finset (Fin 4)))
    obtain ⟨x, hx, -⟩ := (mem_filter.1 hj).2.resolve_left c
    rw [a j (mt mem_singleton.2 c)] at hx; cases hx
  · refine leaves_mono (host_start K.1 hj (mayStart K.1 (mem_univ _) enough (by simp) (by simp) ?_ ?_ ?_)) fun x k =>
      ⟨⟨k.2.1, fun q => k.2.2.2 q _ (.head _)⟩, by rw [k.2.2.1, e]⟩ <;> rw [e]
    · simp [stocked_ready]
    · simp [stocked_gate]
    · exact .head _
  rintro - s ⟨⟨K, t⟩, a⟩
  have t : s.settled (0, 0) ≠ none := t (enough.trans (card_le_card fun j hj => mem_filter.2 ⟨hj,
    (Classical.em _).imp_right fun c => (sent a j hj c).imp fun _ x => ⟨x.1, x.2.1⟩⟩))
  refine ends_pure (y := .tops (E.val.top (0, 0) h)) (s := s) (by rw [← K.values]; exact if_pos t) ?_
  generalize hw : E.val.top (0, 0) h = w
  dsimp only
  refine ends_seq (ends_replies (p := p) a K (fun _ _ _ K => K.put _ _) nofun (fun _ => rfl) (.inl rfl)
    fun e => reply_tops p r e _) ?_
  rintro - s ⟨K, a⟩
  refine ends_seq (ends_shift L.errors K (sent a)) ?_
  rintro _ s' ⟨x, rfl, q, K⟩
  dsimp only
  refine ends_seq (ends_replies (p := p) (fun j hj => (congrFun q j).trans (a j hj)) K (fun _ _ _ K => K.put _ _) nofun
    (fun _ => rfl) (.inr (.inl rfl)) fun e => reply_shifts p r e _ _) ?_
  rintro - s ⟨K, a⟩
  refine ends_seq (ends_mark K (by simp) (sent a)) ?_
  rintro _ s' ⟨rfl, q, K⟩
  dsimp only
  have m : ∀ a < r.attempts.length, (fun _ : ℕ => L.mark (marksOf h (L.shift x))) a ≠ 0 := fun _ _ => mark h _ hh
  refine ends_seq (ends_replies (p := p) (fun j hj => (congrFun q j).trans (a j hj)) K (fun _ _ _ K => K.put _ _) nofun
    (fun e => step_marks e _ _ m) (.inr (.inr rfl)) fun e => reply_marks p e _ _ m) ?_
  rintro - s ⟨K, a⟩
  let y : Refusal (four E.σ) := ⟨r, L.view ⟨w, x, marksOf h (L.shift x)⟩, 0⟩
  let p' := closed p r y.view
  refine ends_pure (y := .refused) (s := s) (if_neg fun c => ?_) ?_
  · have := c.2.2 (0 : Fin 4) (mem_univ _) (honest (by decide))
    rw [a 0 (by decide)] at this; cases this
  have may : p'.MayAudit [y] := ⟨nofun, by simp, by simp, fun z hz => by
    cases List.mem_singleton.1 hz; exact ⟨.head _, by simp, nofun⟩⟩
  refine ends_seq (ends_three (p := p') (p' := auditAt p' [y]) a K fun s j hj K e => ?_) ?_
  · rw [takes_audit hj (e ▸ may), e]; exact ⟨K.put _ _, rfl⟩
  rintro - s ⟨K, a⟩
  refine ends_pure (y := .truth (L.None ⟨w, x, marksOf h (L.shift x)⟩)) (s := s) ((if_pos ⟨enough, by simp [r, request],
    fun j _ hj => by rw [a j fun c => hj (mem_singleton.2 c)]; exact .head _⟩).trans ?_) (ends_pure (y := .refused) (s := s) ?_ rfl)
  · refine congrArg (fun P => pure (Answer.truth P, s)) (propext ?_)
    simp only [List.forall_mem_singleton, Refusal.Sound, Lies.view, List.length_cons, List.length_nil, Nat.forall_lt_succ_right]
    simp [Lies.None, Row, K.seen, K.errors, K.values, Refusal.name, Request.name, request, hw, and_assoc]
  · exact refuses_audit (i := 0) (by decide) fun c =>
      (c.2.2.2 y (.head _)).2.2 [y] (by rw [a 0 (by decide)]; exact .head _) (.head _)
theorem ends_closing {r} (K : Kept k e l h st) (m : MayStart st (0 : Fin 4) r) :
    E.Ends (closing E (st.party (0 : Fin 4)).runs.length r) st fun _ s =>
      Kept k e l h s ∧ s.party (0 : Fin 4) = closed (st.party (0 : Fin 4)) r marked := by
  have z : (0 : Fin 4) ≠ 3 := by decide
  have one : ∀ a < r.attempts.length, (1 : ℕ → PerSlot (ZMod 2)) a ≠ 0 := fun _ _ e => one_ne_zero (congrFun₂ e .low 0)
  generalize hp : st.party (0 : Fin 4) = p
  refine ends_seq (P := fun _ s => Kept k e l h s ∧ s.party (0 : Fin 4) = running p r [])
    (ends_ask (leaves_mono (host_start K z m) fun x c => ⟨c.2.1, by rw [c.2.2.1, hp]; rfl⟩)) fun _ s ⟨K, q⟩ => ?_
  refine ends_pure (host_reply z (q ▸ running_at p r _) nofun (fun _ => rfl) (.inl rfl)) ?_
  rw [q, reply_tops]
  refine ends_pure (host_reply z (running_at p r _) nofun (fun _ => rfl) (.inr (.inl rfl))) ?_
  rw [show (put s (0 : Fin 4) (running p r [.tops 0])).party (0 : Fin 4) = running p r [.tops 0] from rfl, reply_shifts]
  refine ends_pure (host_reply z (running_at p r _) nofun (fun e => step_marks e _ _ one) (.inr (.inr rfl))) ?_
  exact ⟨((K.put _ _).put _ _).put _ _, reply_marks p _ _ _ one⟩
theorem ends_listing : E.Ends (listing E) (State.start (Held.empty _)) fun _ s => (s.party (0 : Fin 4)).audits = [] ∧
    (s.party (0 : Fin 4)).refused = seventh E :: (List.range 6).map (ofSix E) := by
  refine ends_seq (ends_opening (I := fun _ => True) (by decide) (leaves_all (fun _ => trivial) _)) ?_
  rintro - s ⟨a, -, h, -, K⟩
  have q := a 0 (by decide)
  have := ends_closing K (mayStart (as := List.range 6) K (mem_univ _) enough (by decide) List.nodup_range
    (fun a c => by rw [q, stocked_ready]; exact ⟨rfl, (List.mem_range.1 c).trans (by decide)⟩) (by simp [q, stocked_gate])
    (by rw [q]; exact .head _))
  rw [q] at this
  refine ends_seq this fun _ s ⟨K, q⟩ => ?_
  have := ends_closing K (mayStart (O := {0, 1, 3}) (as := [6]) K (by decide) (by decide) nofun (by simp)
    (by simp [q, closed, running, startAt, Local.closeRun, Local.close, request, stocked_ready])
    (by simp [q, closed, running, startAt, Local.closeRun, Local.close, request]) (by rw [q]; exact .head _))
  rw [q] at this
  exact ends_mono this fun _ s ⟨_, q⟩ => by rw [q]; exact ⟨rfl, rfl⟩
/-- A reply to Mark that is not 0 and is not the value that Mark has shown. -/
def falseMark (φ : PerSlot (ZMod 2)) : PerSlot (ZMod 2) := if φ = 1 then fun P _ => if P = .low then 1 else 0 else 1
theorem overflow_marks (full : ∀ S, E.σ.low.Over S) :
    Leaves (fun h => ∀ s, marksOf h s ≠ 0) (E.val.go 0 (stock 1) E.z 0 (Held.empty _)) := by
  refine leaves_then fun k => leaves_then fun f => leaves_then fun g => leaves_then fun ω => leaves_then fun ζ s e => ?_
  have := (if_pos ⟨by simp [OnSide], E.σ.low.pos⟩).symm.trans (congrFun₂ e .low 0)
  simp [Held.slots, slotOf, full, ExactSeeds.Proof.mark_idle] at this
end Audits
end ExactSeeds.Robust.Witness
