import ExactSeeds.Robust.Proof.RulesBase
import ExactSeeds.Robust.Statement.Completes
/-! # Refusals of a list for an audit and of a start, on one answer of the host

The first part names the five tests on a list and four tests on a request, and shows that the host refuses if one fails. The second
part holds tools for short programs among four holders, of which the last is corrupt. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open Protocol (Hold Item Batch Val partsOf newOf topsIn)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map)
open Completes (Driver ask)
open LowerBounds.Exact (fixedHash)
namespace Audits

section Tests
variable {Γ : Profile} (p : Local Γ) (l : List (Refusal Γ))
/-- The list has one to five entries. -/
def Short : Prop := l ≠ [] ∧ l.length ≤ 5
/-- No attempt stands twice in the list. -/
def Distinct : Prop := (l.map (·.name)).Nodup
/-- The party has closed each attempt for an audit, on the view that the list gives. -/
def Closed : Prop := ∀ y ∈ l, y ∈ p.refused
/-- All attempts ran under one online set. -/
def OneSet : Prop := ∀ y ∈ l, ∀ y' ∈ l, y'.req.O = y.req.O
/-- The party has audited none of the attempts. -/
def Unheard : Prop := ∀ y ∈ l, ∀ l' ∈ p.audits, y.name ∉ l'.map (·.name)
theorem mayAudit_iff : p.MayAudit l ↔ Short l ∧ Distinct l ∧ Closed p l ∧ OneSet l ∧ Unheard p l :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, fun y k => (h.2.2.2 y k).1, fun y k => (h.2.2.2 y k).2.1, fun y k => (h.2.2.2 y k).2.2⟩,
    fun h => ⟨h.1.1, h.1.2, h.2.1, fun y k => ⟨h.2.2.1 y k, h.2.2.2.1 y k, h.2.2.2.2 y k⟩⟩⟩
end Tests
end Audits
open Audits

section Answers
variable {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {Γ : Profile} {ρ : Rule} {C : Finset (Fin Γ.N)} {cap : ℕ}
  {up : (y : Q₀) → Prog Q R (R₀ y)} {hash : Bytes → Prog Q R Out} {pk : Online.Key} {val : Values Q R Γ.N ρ τ}
  {st : State Γ τ} {i : Fin Γ.N}
/-- One answer of the host: an honest party accepts a list for an audit, and records it, exactly if the five tests hold. Else the
host refuses and the state stays. -/
theorem audit_answer (hi : i ∉ C) (l : List (Refusal Γ)) : host Γ ρ C cap up hash pk val (.inr (.audit i l)) st =
    if Short l ∧ Distinct l ∧ Closed (st.party i) l ∧ OneSet l ∧ Unheard (st.party i) l then
      pure (.done, put st i (auditAt (st.party i) l)) else pure (.refused, st) := by
  simp only [host, ← mayAudit_iff, hi, not_false_eq_true, true_and]; rfl
/-- One answer of the host: a start is refused, in any state, if a gate of the request is not free at the party, or an attempt is not
ready, or fewer than `2f + 1` parties are online, or a gate lies in a slot of no attempt. -/
theorem start_refused {r : Request Γ} (h : (∃ g ∈ r.gates, (st.party i).hold .gate g ≠ .free) ∨
    (∃ a ∈ r.attempts, (st.party i).ready a = false) ∨ #r.O < 2 * Γ.f + 1 ∨
    ¬ (range r.gates.length).image r.gateSlot ⊆ (range r.attempts.length).image r.slot) :
    host Γ ρ C cap up hash pk val (.inr (.start i r)) st = pure (.refused, st) := by
  simp only [host]
  refine if_neg fun ⟨_, _, c, _, _, _, s, a, g, _⟩ => ?_
  rcases h with ⟨x, hx, e⟩ | ⟨x, hx, e⟩ | e | e
  · exact e (g x hx)
  · exact absurd ((a x hx).symm.trans e) nofun
  · omega
  · exact e s.2
end Answers

namespace Audits
/-! ## Replies up to the first Mark -/

section Replies
variable {Γ : Profile} (p : Local Γ) (r : Request Γ)
/-- The memory of a party that has started its run on `r` and taken the replies `v`, before any mark. -/
def running (v : List Reply) : Local Γ := { startAt p r with runs := p.runs ++ [⟨r, v, true⟩] }
/-- The memory of a party that has then closed the run at a mark on each attempt, with the view `v`. -/
def closed (v : List Reply) : Local Γ :=
  { (running p r v).closeRun p.runs.length ⟨r, v, true⟩ with
    refused := (List.range r.attempts.length).map (⟨r, v, ·⟩) ++ p.refused }
variable (e : ℕ → Vec 6 ℤ) (w : ℕ → Tops) (s : ℕ → PerSlot Fp) {φ : ℕ → PerSlot (ZMod 2)}
theorem running_at (v : List Reply) : (running p r v).runs[p.runs.length]? = some ⟨r, v, true⟩ := by simp [running]
theorem reply_tops : replyAt (running p r []) p.runs.length r e [] (.tops w) = running p r [.tops w] := by
  simp [replyAt, running, Request.step, Local.act, Request.Refuses]
  exact fun _ _ => @decide_eq_false _ (_) id
theorem reply_shifts :
    replyAt (running p r [.tops w]) p.runs.length r e [.tops w] (.shifts s) = running p r [.tops w, .shifts s] := by
  simp [replyAt, running, Request.step, Local.act, Request.Refuses]
  exact fun _ _ => @decide_eq_false _ (_) id
variable {r} in
theorem step_marks (h : ∀ a < r.attempts.length, φ a ≠ 0) : r.step e [.tops w, .shifts s, .marks φ] = .stop :=
  if_pos (by simpa [Request.unmarked] using h)
variable {r} in
theorem reply_marks (h : ∀ a < r.attempts.length, φ a ≠ 0) : replyAt (running p r [.tops w, .shifts s]) p.runs.length r e
    [.tops w, .shifts s] (.marks φ) = closed p r [.tops w, .shifts s, .marks φ] := by
  have f : (List.range r.attempts.length).filter (r.Refuses e [.tops w, .shifts s] (.marks φ)) = List.range r.attempts.length :=
    List.filter_eq_self.2 fun a k => by simpa [Request.Refuses, Request.step] using h a (List.mem_range.1 k)
  simp only [replyAt, List.cons_append, List.nil_append, step_marks e w s h, f]
  simp [running, closed, Local.act, Local.closeRun, Local.close, startAt]
end Replies

/-! ## Four holders -/

/-- Four holders, of which one may be corrupt, with any test slots. -/
abbrev four (σ : Slots) : Profile := ⟨4, 1, σ, true, fun _ => True⟩
theorem four_valid (σ : Slots) : (four σ).Valid := ⟨rfl, by show 4 ≤ 255; omega⟩
/-- A hash, test slots, a rule with the adversary's values for a batch, a matrix and a key. -/
structure Scene where (H : Bytes → Out) (σ : Slots) (ρ : Rule) (z : ρ.Z) (a : Rho × Mat) (s : Pair)
variable (E : Scene)
abbrev Scene.pk : Online.Key := (E.a, image E.a.2 E.s)
abbrev Scene.val : Values Empty (fun _ => Unit) 4 E.ρ (Held E.ρ) := trueValues 4 E.ρ E.σ E.a.2 E.s
abbrev Scene.State := Robust.State (four E.σ) (Held E.ρ)
/-- The parties over the true values, with the last holder corrupt and a cap of seven attempts. -/
abbrev Scene.host := Robust.host (four E.σ) E.ρ ({3} : Finset (Fin 4)) 7 (fun y => call (R := fun _ : Empty => Unit) y)
  (fixedHash E.H) E.pk E.val
/-- Each result of the program from the state `st`, with the last state, meets `P`. -/
def Scene.Ends {α : Type} (B : Driver (four E.σ) E.ρ α) (st : E.State) (P : α → E.State → Prop) : Prop :=
  Leaves (fun r => P r.1 r.2) (B.serve E.host st)
/-- The same ask to each of the three honest holders, in turn. -/
def three (x : Fin 4 → Ask (four E.σ) E.ρ) : Driver (four E.σ) E.ρ Unit := do
  let _ ← ask _ _ (x 0); let _ ← ask _ _ (x 1); let _ ← ask _ _ (x 2)
/-- A batch of all four holders with `k` attempts on new parts and one gate. -/
def stock (k : ℕ) : BatchReq 4 := ⟨univ, none, k, k, 1, (List.range k).map fun i => ((0, i), (0, i))⟩
/-- The batch is named and joined, it goes on, the honest holders become ready, and they approve the empty message. -/
def opening (k : ℕ) : Driver (four E.σ) E.ρ Unit := do
  let _ ← ask _ _ (.name (stock k))
  three E (.join · 0)
  let _ ← ask _ _ (.go 0 E.z 0)
  three E (.verdict · 0 true)
  three E (.approve · [])
/-- The memory of a holder at the start. -/
def blank : Local (four E.σ) := ⟨[], fun _ _ => .gone, fun _ => false, fun _ => none, [], [], []⟩
/-- The memory of an honest holder after these asks. -/
def stocked (k : ℕ) : Local (four E.σ) := { (joinAt (blank E) 0 (stock k)).verdict 0 (stock k) true with approves := [[]] }
theorem stocked_ready (k : ℕ) (x : Name) : (stocked E k).ready x = true ↔ x.1 = 0 ∧ x.2 < k := by
  simp [stocked, Local.verdict, joinAt, blank, stock]
theorem stocked_gate (k : ℕ) (x : Name) : (stocked E k).hold .gate x = if x = (0, 0) then .free else .gone := by
  simp [stocked, Local.verdict, joinAt, blank, stock, newOf, partsOf, Prod.ext_iff]
variable {E}
/-- All honest holders have the memory `p`. -/
def All (p : Local (four E.σ)) (st : E.State) : Prop := ∀ j : Fin 4, j ≠ 3 → st.party j = p
/-- The batch has gone on, and the errors, the shown values and the wires are these. -/
structure Kept (k : ℕ) (e : Name → Bool → Option (PerSlot (ℕ → Fp))) (l : List (Request (four E.σ) × List Reply × ℕ × Val))
    (h : Held E.ρ) (st : E.State) : Prop where
  batches : ∃ x, st.batches = [⟨stock k, true, false, x⟩]
  owner : st.owner (0, 0) = some (0, 0)
  errors : st.errors = e
  seen : st.seen = l
  values : st.values = h
variable {α β : Type} {st : E.State} {i : Fin 4} {k e l h}
theorem Kept.put (K : Kept k e l h st) (i p) : Kept k e l h (put st i p) := ⟨K.1, K.2, K.3, K.4, K.5⟩
theorem honest (hi : i ≠ 3) : i ∉ ({3} : Finset (Fin 4)) := mt mem_singleton.1 hi
theorem enough : 2 * 1 + 1 ≤ #(univ : Finset (Fin 4)) := by decide
theorem leaves_and {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ _ ih => exact fun b => ih b (h b) (h' b)
  | ask _ _ ih => exact fun b => ih b (h b) (h' b)
theorem ends_seq {B : Driver (four E.σ) E.ρ α} {f : α → Driver (four E.σ) E.ρ β} {P P'} (h : E.Ends B st P)
    (k : ∀ a s, P a s → E.Ends (f a) s P') : E.Ends (B >>= f) st P' := by
  unfold Scene.Ends; rw [serve_seq]; exact leaves_bind h fun r => k r.1 r.2
theorem ends_mono {B : Driver (four E.σ) E.ρ α} {P P'} (h : E.Ends B st P) (k : ∀ a s, P a s → P' a s) : E.Ends B st P' :=
  leaves_mono h fun r => k r.1 r.2
theorem ends_ask {x} {P : Answer E.ρ → E.State → Prop} (h : Leaves (fun r => P r.1 r.2) (E.host (.inr x) st)) :
    E.Ends (ask _ _ x) st P := (congrArg (Leaves _) (serve_call ..)).mpr h
theorem ends_pure {x} {y : Answer E.ρ} {s} {f : Answer E.ρ → Driver (four E.σ) E.ρ β} {P} (h : E.host (.inr x) st = pure (y, s))
    (k : E.Ends (f y) s P) : E.Ends (ask _ _ x >>= f) st P :=
  ends_seq (P := fun a t => a = y ∧ t = s) (ends_ask (by rw [h]; exact ⟨rfl, rfl⟩)) fun _ _ e => by rw [e.1, e.2]; exact k
theorem ends_three {I : E.State → Prop} {p p'} {x : Fin 4 → _} (a : All p st) (hI : I st)
    (step : ∀ s (j : Fin 4), j ≠ 3 → I s → s.party j = p →
      Leaves (fun r => I r.2 ∧ r.2.party = update s.party j p') (E.host (.inr (x j)) s)) :
    E.Ends (three E x) st fun _ s => I s ∧ All p' s := by
  let P (s : E.State) (j : Fin 4) (_ : Answer E.ρ) (s' : E.State) := I s' ∧ s'.party = update s.party j p'
  refine ends_seq (ends_ask (P := P st 0) (step st 0 (by decide) hI (a 0 (by decide)))) fun _ s₀ ⟨I₀, e₀⟩ => ?_
  refine ends_seq (ends_ask (P := P s₀ 1) (step s₀ 1 (by decide) I₀ (e₀ ▸ a 1 (by decide)))) fun _ s₁ ⟨I₁, e₁⟩ => ?_
  refine ends_seq (ends_ask (P := P s₁ 2) (step s₁ 2 (by decide) I₁ (e₁ ▸ e₀ ▸ a 2 (by decide))))
    fun _ s₂ ⟨I₂, e₂⟩ => ⟨I₂, fun j hj => ?_⟩
  show s₂.party j = p'
  rw [e₂, e₁, e₀]
  rcases (by decide : ∀ j : Fin 4, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2) j hj with rfl | rfl | rfl <;> rfl
/-- After the opening asks the honest holders are stocked, and the wires meet what the batch gives for certain. -/
theorem ends_opening {I : Held E.ρ → Prop} (hk : 0 < k ∧ k ≤ 7) (go : Leaves I (E.val.go 0 (stock k) E.z 0 (Held.empty _))) :
    E.Ends (opening E k) (State.start (Held.empty _)) fun _ s => All (stocked E k) s ∧ s.settled = (fun _ => none) ∧
      ∃ h, I h ∧ Kept k (fun _ _ => none) [] h s := by
  let s₀ : E.State := { State.start (Held.empty _) with batches := [⟨stock k, false, false, false⟩] }
  refine ends_pure (s := s₀) rfl (ends_seq (ends_three (I := fun s => ∃ q, s = { s₀ with party := q }) (p := blank E)
    (p' := joinAt (blank E) 0 (stock k)) (fun _ _ => rfl) ⟨_, rfl⟩ ?_) ?_)
  · rintro _ j hj ⟨q, rfl⟩ (e : q j = _)
    simp only [Scene.host, host, s₀, List.getElem?_cons_zero]
    rw [if_pos ⟨honest hj, mem_univ _, enough, by show (q j).joined 0 = _; rw [e]; rfl, fun x => by
      cases x <;> simp [partsOf, newOf, stock, List.nodup_map_iff_inj_on List.nodup_range]⟩]
    exact ⟨⟨_, rfl⟩, by rw [e]; rfl⟩
  rintro - _ ⟨⟨q, rfl⟩, a⟩
  refine ends_seq (P := fun _ s => s.party = q ∧ s.settled = (fun _ => none) ∧ ∃ h, I h ∧ Kept k (fun _ _ => none) [] h s)
    (ends_ask ?_) fun _ s' ⟨e, t, h, hh, K⟩ => ?_
  · simp only [Scene.host, host, s₀, List.getElem?_cons_zero]
    rw [if_pos ⟨trivial, enough, fun j _ hj => by rw [show q j = _ from a j fun c => hj (mem_singleton.2 c)]; nofun,
      by simpa [State.start, stock] using hk.2, fun _ _ => ⟨le_rfl, by simp⟩⟩]
    refine leaves_bind go fun h hh => ⟨rfl, rfl, h, hh, ⟨_, rfl⟩, ?_, rfl, rfl, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 hk.1
    simp [partsOf, stock, List.range_succ_eq_map]
  let J (s : E.State) := s.settled = (fun _ => none) ∧ Kept k (fun _ _ => none) [] h s
  refine ends_seq (ends_three (I := J) (p' := (joinAt (blank E) 0 (stock k)).verdict 0 (stock k) true)
    (fun j hj => (congrFun e j).trans (a j hj)) ⟨t, K⟩ fun s j hj ⟨t, ⟨x, b⟩, K1, K2, K3, K4⟩ e => ?_) fun _ s ⟨hJ, a⟩ => ?_
  · simp only [Scene.host, host, b, List.getElem?_cons_zero]
    rw [if_pos ⟨honest hj, by rw [e]; rfl, by simp⟩]
    exact ⟨⟨t, ⟨_, rfl⟩, K1, K2, K3, K4⟩, by rw [e]⟩
  exact ends_mono (ends_three (I := J) (p' := stocked E k) a hJ fun s j _ hJ e => ⟨⟨hJ.1, hJ.2.put _ _⟩, by rw [e]; rfl⟩)
    fun _ _ ⟨hJ, a⟩ => ⟨a, hJ.1, h, hh, hJ.2⟩
/-- An honest holder starts a run. If a quorum has then started, its attempts are settled. -/
theorem host_start {r} (K : Kept k e l h st) (hi : i ≠ 3) (m : MayStart st i r) : Leaves (fun x => x.1 = .done ∧
    Kept k e l h x.2 ∧ x.2.party = update st.party i (running (st.party i) r []) ∧
      (Quorum ({3} : Finset (Fin 4)) x.2 r → ∀ a ∈ r.attempts, x.2.settled a ≠ none)) (E.host (.inr (.start i r)) st) := by
  simp only [Scene.host, host]; rw [if_pos ⟨honest hi, m⟩]
  by_cases f : Quorum ({3} : Finset (Fin 4)) (put st i (startAt (st.party i) r)) r
  · refine (congrArg _ (if_pos f)).mpr ?_
    have v : Leaves (fun s => s.values = h) (settle _ _ E.val r (put st i (startAt (st.party i) r))) := by
      have := (K.put i (startAt (st.party i) r)).values
      revert this; unfold settle
      generalize put st i (startAt (st.party i) r) = s
      induction r.attempts generalizing s with
      | nil => exact id
      | cons a as ih =>
        rw [List.foldlM_cons]; split_ifs
        · exact ih { s with settled := update s.settled a (some r.msg), signed := r.msg :: s.signed }
        · exact ih s
    refine leaves_map (leaves_and v (leaves_settle E.val r _)) ?_
    rintro s ⟨v, l, z, -, rfl⟩
    refine ⟨rfl, ⟨K.1, K.2, K.3, K.4, v⟩, rfl, fun _ a ha => ?_⟩
    simp only [settleAll, ha, true_and]
    split_ifs with c
    · nofun
    · exact c
  · exact (congrArg _ (if_neg f)).mpr ⟨rfl, K.put _ _, rfl, fun k => (f k).elim⟩
theorem chal (r : Request (four E.σ)) (v) : challenges (fixedHash E.H) E.pk r v = pure (chalOf E.H E.pk r v.head?) :=
  challenges_eq E.pk (fun _ => rfl) r v
/-- An honest holder takes a reply up to the first Mark. -/
theorem host_reply {r v x n s} (hi : i ≠ 3) (hr : (st.party i).runs[n]? = some ⟨r, v, true⟩) (hx : x ≠ .pass)
    (hs : ∀ e, r.step e (v ++ [x]) = s) (quiet : s = .shift false ∨ s = .mark false ∨ s = .stop) :
    E.host (.inr (.reply i n x)) st =
      pure (.done, put st i (replyAt (st.party i) n r (hintOf E.H E.pk r (v ++ [x]).head?) v x)) := by
  simp only [Scene.host, host, hr, chal, pure_bind, if_neg (honest hi)]
  rw [if_pos (by split <;> simp [hx])]
  simp only [replyAt, hs]
  rcases quiet with rfl | rfl | rfl <;> rfl
end Audits
end ExactSeeds.Robust.Witness
