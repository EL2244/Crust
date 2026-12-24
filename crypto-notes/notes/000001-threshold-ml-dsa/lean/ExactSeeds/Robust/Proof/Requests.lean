import ExactSeeds.Robust.Proof.RulesPlan
/-! # Facts on the requests of runs -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Requests
open Classical Finset Function Common
variable {Γ : Profile} {τ : Type} {P : Request Γ → Prop}

/-- A step changes the record of its own run alone. -/
theorem act_runs (p : Local Γ) (n x s) : ∃ b, (p.act n x s).runs = p.runs.set n { x with live := b } := by
  unfold Local.act
  dsimp only
  split <;> first | exact ⟨x.live, rfl⟩ | exact ⟨false, List.set_set ..⟩
/-- All runs are on requests that meet `P`. -/
def All (P : Request Γ → Prop) (party : Fin Γ.N → Local Γ) : Prop := ∀ j, ∀ x ∈ (party j).runs, P x.req
theorem all_update {party : Fin Γ.N → Local Γ} (h : All P party) (i) {p : Local Γ} (hp : ∀ x ∈ p.runs, P x.req) :
    All P (update party i p) := fun j => by
  by_cases e : j = i
  · rwa [e, update_self]
  · rw [update_of_ne e]; exact h j
theorem all_set {l : List (Run Γ)} (h : ∀ x ∈ l, P x.req) {n : ℕ} {x y : Run Γ} (hx : l[n]? = some x) (e : y.req = x.req) :
    ∀ z ∈ l.set n y, P z.req := fun z hz =>
  (List.mem_or_eq_of_mem_set hz).elim (h z) fun q => q ▸ e ▸ h x (List.mem_of_getElem? hx)
theorem all_start {party : Fin Γ.N → Local Γ} (h : All P party) (i) {r} (hr : P r) : All P (update party i (startAt (party i) r)) :=
  all_update h i fun x hx => (List.mem_append.1 hx).elim (h i x) fun q => List.mem_singleton.1 q ▸ hr
theorem all_reply {party : Fin Γ.N → Local Γ} (h : All P party) (i) {n : ℕ} {r v b} (hr : (party i).runs[n]? = some ⟨r, v, b⟩) (e x) :
    All P (update party i (replyAt (party i) n r e v x)) := all_update h i (by
  obtain ⟨b, q⟩ := act_runs (party i) n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))
  exact (show (replyAt (party i) n r e v x).runs = _ from q) ▸ all_set (h i) hr rfl)
theorem all_restart {party : Fin Γ.N → Local Γ} (h : All P party) (i) : All P (update party i (restartAt (party i))) :=
  all_update h i fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact h i y hy
theorem all_close {party : Fin Γ.N → Local Γ} (h : All P party) (i) {n : ℕ} {x} (hx : (party i).runs[n]? = some x) :
    All P (update party i ((party i).closeRun n x)) := all_update h i (all_set (y := { x with live := false }) (h i) hx rfl)
/-- Each run has `2f + 1` or more online parties. -/
theorem reach_wide {C : Finset (Fin Γ.N)} {cap E} {T : Name → τ → Tops} {st : State Γ τ} (re : Reach C cap E T st) :
    All (fun r => 2 * Γ.f + 1 ≤ #r.O) st.party := by
  induction re with
  | start x => intro _ _ h; simp [State.start] at h
  | step _ n _ ih =>
    cases n with
    | start i r _ m _ => exact all_start ih i m.2.1
    | fire i r _ _ _ m _ _ => exact all_start ih i m.2.1
    | reply i n r v x l gv z hr _ _ _ => exact all_reply ih i hr _ _
    | closeRun i n x hx _ => exact all_close ih i hx
    | restart i => exact all_restart ih i
    | _ => first | exact ih | exact all_update ih _ (ih _)
/-- After a reply the party holds the longer view. -/
theorem reply_sent {st : State Γ τ} {i} {n : ℕ} {r v b} (hr : (st.party i).runs[n]? = some ⟨r, v, b⟩) (e x) :
    HasSent (put st i (replyAt (st.party i) n r e v x)) i r (v ++ [x]) := by
  obtain ⟨b, q⟩ := act_runs (st.party i) n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))
  refine ⟨⟨r, v ++ [x], b⟩, ?_, rfl, List.prefix_rfl⟩
  simp only [put, update_self]
  exact (show (replyAt (st.party i) n r e v x).runs = _ from q) ▸ List.mem_set (List.getElem?_eq_some_iff.1 hr).1 _
theorem tail_mem (r : Request Γ) (w e) {k a g} (as free : List ℕ) (v) (h : r.tail w e as free v = .reveal k a g) : a ∈ as := by
  induction as generalizing free v with
  | nil => cases h
  | cons b more ih =>
    unfold Request.tail at h
    dsimp only at h
    repeat' split at h
    all_goals first | exact List.mem_cons_of_mem _ (ih _ _ h) | (cases h; done) | (cases h; exact List.mem_cons_self)
/-- A check is on an attempt of the request. -/
theorem reveal_lt {r : Request Γ} {e v k a g} (h : r.step e v = .reveal k a g) : a < r.attempts.length := by
  unfold Request.step at h
  split at h
  case h_6 => exact List.mem_range.1 (List.mem_filter.1 (tail_mem r _ _ _ _ _ h)).1
  all_goals first | cases h | (split at h <;> cases h)
end ExactSeeds.Robust.Proof.Requests
