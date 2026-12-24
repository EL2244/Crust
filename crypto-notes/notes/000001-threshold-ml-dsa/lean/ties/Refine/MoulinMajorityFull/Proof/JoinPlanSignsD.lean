import Refine.MoulinMajorityFull.Proof.JoinPlanSignsC
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Send
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {γ δ : Type} {t : MoulinMajority.Task G} {i : Party G} {κ tr f lv : ℕ} {Q : γ → Prop}

theorem goes_inner {l} {g : (ℕ → Vals) → PostCommit G δ} {k : δ → PostCommit G γ}
    (h : ∀ x, Fitted t l → Goes Q t i κ tr f lv (Fitted t l) (g x >>= k)) :
    Goes Q t i κ tr f lv (Fitted t l) (fitted t.parties t.f l >>= g >>= k) := by
  unfold fitted Fitted at *
  cases e : fit G.point t.parties t.f l
  · exact fun _ => nofun
  · rw [e] at h; exact h _ rfl
theorem goes_ite {ok c} [Decidable c] {A B : PostCommit G γ} (a : Goes Q t i κ tr f lv ok A) (b : Goes Q t i κ tr f lv ok B) :
    Goes Q t i κ tr f lv ok (ite c A B) := by split <;> assumption
theorem cut_cat_p (a : ℕ) (x : Vals) : cut (a, 0) (cat (a, 0) x 0) = cat (a, 0) x 0 := by
  funext j; simp only [cut, cat]; split_ifs <;> simp_all
theorem cut_cat_q (a : ℕ) (x : Vals) : cut (0, a) (cat (0, a) x 0) = cat (0, a) x 0 := by
  funext j; simp only [cut, cat]; split_ifs <;> simp_all
theorem cut_byAttempt {l : List ℕ} {a : ℕ} (h : l.length ≤ a) (x : ℕ → ℕ → Moulin.Fp) : cut (a, 0) (ofP (byAttempt l 1 x)) = ofP (byAttempt l 1 x) := by
  funext j; simp only [cut, ofP, byAttempt]; split_ifs <;> simp_all
  rw [List.getElem?_eq_none (by omega)]; rfl
theorem live_le {α : Type} {ts : List ℕ} (h : ts.Nodup) {c : ℕ → Option α} (hc : ∀ τ, 32 ≤ τ → c τ = none) :
    (ts.filter (c · ≠ none)).length ≤ (List.range 32).countP (c · ≠ none) := by
  rw [List.countP_eq_length_filter]
  refine ((h.filter _).subperm fun τ m => ?_).length_le
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at m ⊢
  exact ⟨not_le.1 fun a => m.2 (hc τ a), m.2⟩
theorem per_zero (a : ℕ) : ceilDiv 0 (a + 1) = 0 := by simp [ceilDiv]
theorem goes_map {f : γ → δ} {Q : δ → Prop} {F : PostCommit G γ} : ∀ {n lv ok}, Goes (fun b => Q (f b)) t i κ tr n lv ok F →
    Goes Q t i κ tr n lv ok (f <$> F) := by
  induction F with
  | done | fail => exact id
  | ask x k ih => cases x <;> first | exact id | exact fun g y => ih y (g y) | exact fun g y a => ih y (g y a)
  | send s k ih => exact Or.imp_right fun ⟨a, b, c, e, g⟩ => ⟨a, b, c, e, fun r l => ih r l (g r l)⟩
theorem goes_loading (hi : i ∈ t.parties) (key word told) (ok : Prop) (few : ∀ τ, 32 ≤ τ → told τ = none) :
    Goes (fun y => (∀ τ, 32 ≤ τ → y.image τ = none) ∧ y.key = key) t i 2 0 17 lv ok (openMaskedKey t i key word told) := by
  refine .inr ⟨by decide, fun _ => rfl, nofun, fun a => absurd a (by unfold tested; omega), fun r l => goes_inner fun own _ => ?_⟩
  refine .inr ⟨by decide, fun _ => rfl, nofun, fun _ => ⟨rfl, fun o => ?_⟩, fun r l => ?_⟩
  · show cut (t.groups 2816, 0) (if i ∈ t.parties then _ else 0) = if i ∈ t.parties then _ else 0
    rw [if_pos hi, per_zero]; exact cut_cat_p ..
  · exact goes_inner (g := fun c => pure _) fun c h _ => ⟨.inl ⟨rfl, rfl⟩, h, fun τ a => Option.map_eq_none_iff.2 (few τ a), rfl⟩
theorem goes_signing (hi : i ∈ t.parties) (p : ReadyBatch) {ts : List ℕ} (nd : ts.Nodup) (m : Bytes) (ok : Prop) :
    Goes (fun _ => True) t i 5 ts.length 0 0 ok (signingHere t i p ts m) := by
  have no (f) (h : f ≠ 3 ∧ f ≠ 5) {P : Prop} (a : tested 5 f) : P := absurd a (by unfold tested; omega)
  intro mu
  refine .inr ⟨by decide, fun _ => rfl, fun _ => Nat.zero_le _, no _ (by decide), fun r l => ?_⟩
  refine .inr ⟨by decide, fun _ => rfl, fun _ => Nat.zero_le _, no _ (by decide), fun r l => goes_inner fun own _ => ?_⟩
  refine .inr ⟨by decide, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => ⟨rfl, fun o => ?_⟩, fun r l => ?_⟩
  · show cut (0, t.groups (1536 * ts.length)) (if i ∈ t.parties then _ else 0) = if i ∈ t.parties then _ else 0
    rw [if_pos hi, per_zero]; exact cut_cat_q ..
  refine goes_inner (g := fun c => pure _) fun c h pick hp => ?_
  show Goes _ _ _ _ _ 3 0 _ (ite _ _ _)
  split
  · exact ⟨.inr ⟨rfl, .inl rfl⟩, h, trivial⟩
  have le := List.countP_le_length (p := fun τ => decide ((pick τ).map (·.c) ≠ none)) (l := List.range 32)
  refine .inr ⟨by decide, fun a => absurd ⟨rfl, rfl⟩ a, fun _ => le, no _ (by decide), fun r l => goes_inner (g := fun c => pure _) fun v _ => ?_⟩
  refine .inr ⟨by decide, fun _ => rfl, fun _ => le, fun _ => ⟨rfl, fun o => ?_⟩, fun r l => goes_inner (g := fun c => pure _) fun acc h => ?_⟩
  · show cut (_, 0) (if i ∈ t.parties then _ else 0) = if i ∈ t.parties then _ else 0
    rw [if_pos hi]; exact cut_byAttempt (live_le (c := fun τ => (pick τ).map (·.c)) nd fun τ a => by rw [hp τ a]; rfl) _
  exact goes_ite ⟨.inr ⟨rfl, .inr rfl⟩, h, trivial⟩ (.inl ⟨rfl, rfl, h⟩)
end Refine.MoulinMajorityFull.Send
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Send
variable {G : Setup} (K : Kem) (X : Tables) (d : Duty G) (hG : G.Ok) {r : RunOf G} {l m l'}
include hG
theorem online_plan' {S key} {n : ℕ} (ht : (Task.batch S key n : MoulinMajority.Task G).Ok) (hj : r.party ∈ S) (hk : r.kind = 5) (hf : r.round = 1)
    {H : Here G} (keep : OutputShares) (p : ReadyBatch) {ts : List ℕ} (msg : Bytes) (task : H.l.task = .batch S key n) (seat : H.l.party = r.party)
    (bare : H.bare = false) (start : H.l.start = H.l.n) (low : 3 ≤ H.l.n) (tries : H.l.attempts = ts.length ∧ r.attempts = ts.length)
    (live : H.l.live = 0) (hts : ts ≠ [] ∧ ts.Nodup) {k}
    (e : next X (Run.prog (late K keep (serve d keep) (signingHere H.l.task H.l.party p ts msg)) H) l = .wait m k l') :
    RoundPlan X onlineView d (.batch S key n) r k := by
  have ne : ts.length ≠ 0 := fun a => hts.1 (List.eq_nil_of_length_eq_zero a)
  have R := ran (X := X) (K := K) (κ := 5) (f := 0) (ok := True) hG ht hj d keep ⟨task, seat, bare, tries.1, .inr ⟨rfl, ne, start.symm⟩⟩ l
    (signingHere (.batch S key n) r.party p ts msg) (by rw [live]; exact goes_signing hj p hts.2 msg True)
  rw [task, seat] at e
  rw [bind_pure, e] at R
  obtain ⟨-, -, -, -, H₂, kf, ek, l₂, -, b₂, -, -, w⟩ := R
  refine ⟨Late' (fun _ => True) X K d (.batch S key n) 5, ⟨keep, H₂, kf, ek, ⟨by rw [l₂]; exact task, by rw [l₂]; exact seat,
    b₂.trans bare, .inr hk, fun a => absurd hk a, fun _ => ?_⟩, hj, hk, nofun, ?_⟩, fun r k h => ⟨?_, fun c p φ h₀ hs => ?_⟩⟩
  · rw [l₂, hf]
    exact ⟨by show H.l.n + 1 = H.l.start + 1; omega, by show 3 ≤ H.l.start; omega, le_rfl, tries.1.trans tries.2.symm, tries.2 ▸ ne, nofun⟩
  · rw [hf, show H₂.l.attempts = ts.length by rw [l₂]; exact tries.1]; exact w
  · obtain ⟨_, _, _, -, hS, -⟩ := h; exact hS.kind
  · exact late_turn hG ht (fun _ _ a => a) ⟨nofun, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩ h c p φ h₀ hs
end Refine.MoulinMajorityFull
