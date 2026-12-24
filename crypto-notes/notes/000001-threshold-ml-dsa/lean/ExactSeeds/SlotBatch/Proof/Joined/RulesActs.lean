import ExactSeeds.SlotBatch.Proof.Joined.RulesMinds
/-! # The acts of a party under other numbers of batches -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common
open Protocol (Local Hold Item Run partsOf newOf)
open ExactSeeds.Proof (joinAt startAt approvedAt dropAt restartAt chalOf)

variable {N : ℕ} {φ : ℕ → ℕ} {n : ℕ} {p p' : Local N} (Γ : Profile)

theorem unmarked_onRun (r : RunReq N) (l) : unmarked (onRun φ r) l = unmarked r l := by simp [unmarked, onRun]
theorem short_onRun (r : RunReq N) : Γ.short (onRun φ r) = Γ.short r := by simp [Profile.short, onRun]
theorem step_onRun (r : RunReq N) (e v) : step Γ (onRun φ r) e v = step Γ r e v := by
  unfold step
  simp only [unmarked_onRun, short_onRun]
  simp only [onRun, List.length_map]
theorem chalOf_onRun (H pk) (r : RunReq Γ.N) (o) : chalOf Γ H pk (onRun φ r) o = chalOf Γ H pk r o := by
  unfold chalOf
  simp only [onRun, List.length_map]
theorem partsOf_onBatch (r : BatchReq N) (k : Item) : partsOf (onBatch φ r) k = (partsOf r k).map (onName φ) := by
  cases k <;> simp [partsOf, onBatch, Function.comp_def]
theorem newOf_onBatch (r : BatchReq N) (k : Item) : newOf (onBatch φ r) k = newOf r k := by cases k <;> rfl
theorem parts_below {r : BatchReq N} {b : ℕ} (hr : ∀ y ∈ r.attempts, y.1.1 ≤ b ∧ y.2.1 ≤ b) (k : Item) :
    ∀ x ∈ partsOf r k, x.1 ≤ b := by
  cases k <;> simp only [partsOf, List.mem_map, List.not_mem_nil, false_imp_iff, implies_true]
  · rintro _ ⟨y, hy, rfl⟩; exact (hr y hy).1
  · rintro _ ⟨y, hy, rfl⟩; exact (hr y hy).2

namespace Minds
variable (h : Minds φ n p p')
include h
theorem close {as : List Name} (ha : ∀ x ∈ as, x.1 < n) : Minds φ n (p.close Γ as) (p'.close Γ (as.map (onName φ))) := by
  refine (h.readyIf (v := false) (fun x hx => Apart.mem h.inj ha hx) (fun _ _ _ _ => rfl) fun _ _ _ => rfl).holdIf
    (fun k x hx => h.bound_iff ha hx k) (fun k x _ _ => ?_) (fun b' o k j ⟨a, _, e⟩ => ?_) (fun k x l ⟨a, _, e⟩ => ?_)
    (fun k x a _ e => ?_) fun k x b _ _ e => ?_
  · split_ifs <;> rfl
  · exact nomatch ((h.outside b' o).1 k j).symm.trans e
  · exact nomatch ((h.above x.1 l).1 k x.2).symm.trans e
  · split_ifs at e
  · split_ifs at e
theorem closeRun (m : ℕ) {u : Run N} (hu : ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < n) :
    Minds φ n (p.closeRun Γ m u) (p'.closeRun Γ m { u with req := onRun φ u.req }) := by
  have h1 := h.close Γ fun x hx => hu x (List.mem_append_left _ hx)
  refine (h1.setRun m (u := { u with live := false }) hu).holdIf (fun k x hx => ?_) (fun _ _ _ _ => rfl)
    (fun b' o k j ⟨_, e⟩ => nomatch ((h1.outside b' o).1 k j).symm.trans e)
    (fun k x l ⟨_, e⟩ => nomatch ((h1.above x.1 l).1 k x.2).symm.trans e) (fun _ _ _ _ e => nomatch e) fun _ _ _ _ _ e => nomatch e
  refine and_congr_right fun e => ?_
  subst e
  exact (congrArg (· = Hold.locked m) (h1.hold hx .gate)).to_iff.trans onHold_gate
theorem act (m : ℕ) {u : Run N} (hu : ∀ x ∈ u.req.attempts ++ u.req.gates, x.1 < n) (s : Step) :
    Minds φ n (p.act Γ m u s) (p'.act Γ m { u with req := onRun φ u.req } s) := by
  have h1 := h.setRun m hu
  have ha : ∀ x ∈ u.req.attempts, x.1 < n := fun x hx => hu x (List.mem_append_left _ hx)
  have gate (g : ℕ) := h1.erase (P := fun k y => k = .gate ∧ u.req.gates[g]? = some y)
    (P' := fun k y => k = .gate ∧ (onRun φ u.req).gates[g]? = some y) (d := fun _ _ => inferInstance)
    (d' := fun _ _ => inferInstance) fun k x hx => and_congr_right fun _ => by
      simp only [onRun, List.getElem?_map]
      cases e : u.req.gates[g]? with
      | none => simp
      | some y =>
        simpa using Apart.name h.inj (hu y (List.mem_append_right _ (List.mem_of_getElem? e))) hx
  obtain ⟨r, sent, v, live⟩ := u
  unfold Local.act
  simp only [short_onRun]
  split
  · rename_i ψ
    have e : (unmarked (onRun φ r) [ψ]).filterMap ((onRun φ r).attempts[·]?) =
        ((unmarked r [ψ]).filterMap (r.attempts[·]?)).map (onName φ) := by
      rw [unmarked_onRun, List.map_filterMap]; simp [onRun]
    have hn : ∀ x ∈ (unmarked r [ψ]).filterMap (r.attempts[·]?), x.1 < n := fun x hx => by
      obtain ⟨a, _, ex⟩ := List.mem_filterMap.1 hx
      exact ha x (List.mem_of_getElem? ex)
    rw [e]
    generalize (unmarked r [ψ]).filterMap (r.attempts[·]?) = next at hn
    have f : (onRun φ r).attempts.filter (· ∉ next.map (onName φ)) = (r.attempts.filter (· ∉ next)).map (onName φ) := by
      simp only [onRun, List.filter_map]
      congr 1
      exact List.filter_congr fun x hx => by simp only [Function.comp, Apart.mem h.inj hn (ha x hx)]
    rw [f]
    exact (h1.erase fun k x hx => and_congr_right fun _ => h1.bound_iff hn hx k).close Γ
      fun x hx => ha x (List.mem_filter.1 hx).1
  · split_ifs
    exacts [gate 0, h1]
  · split_ifs
    exacts [h1, gate _]
  · split_ifs
    exacts [gate _, h1]
  · exact h1.closeRun Γ m hu
  · exact h1.closeRun Γ m hu
  · exact h1
theorem verdict {b : ℕ} (hb : b < n) {r : BatchReq N} (hr : ∀ y ∈ r.attempts, y.1.1 ≤ b ∧ y.2.1 ≤ b) (pass : Bool) :
    Minds φ n (p.verdict b r pass) (p'.verdict (φ b) (onBatch φ r) pass) := by
  have hp (k : Item) : ∀ x ∈ partsOf r k, x.1 < n := fun x hx => (parts_below hr k x hx).trans_lt hb
  have same {x : Name} (hx : x.1 < n) : (onName φ x).1 = φ b ↔ x.1 = b := ⟨h.inj _ hx _ hb, fun e => congrArg φ e⟩
  refine ((h.setJoined hb false).readyIf (v := true) (fun x hx => ?_) (fun b' o j c => (o b hb c.2.1.symm).elim)
    fun x l c => (by omega : ¬ x.1 = b) c.2.1 |>.elim).holdIf (fun k x hx => ?_) (fun k x hx _ => ?_) (fun b' o k j c => ?_)
    (fun k x l c => ?_) (fun k x a _ e => ?_) fun k x c _ _ e => ?_
  · rw [same hx]; simp [onBatch, onName]
  · rw [same hx, newOf_onBatch]
    exact or_congr_left (and_congr_right fun hk => h.locked_iff hx hk hb)
  · rw [partsOf_onBatch, Apart.idxOf h.inj (hp k) hx]
    simp only [Apart.mem h.inj (hp k) hx]
    split_ifs <;> rfl
  · rcases c with ⟨_, e⟩ | ⟨e, _⟩
    · exact nomatch ((h.outside b' o).1 k j).symm.trans e
    · exact (o b hb e.symm).elim
  · rcases c with ⟨_, e⟩ | ⟨e, _⟩
    · exact nomatch ((h.above x.1 l).1 k x.2).symm.trans e
    · omega
  · split_ifs at e
    cases e; exact hb
  · split_ifs at e
theorem start {r : RunReq N} (hr : ∀ x ∈ r.attempts ++ r.gates, x.1 < n) :
    Minds φ n (startAt Γ p r) (startAt Γ p' (onRun φ r)) := by
  have hg : ∀ x ∈ r.gates, x.1 < n := fun x hx => hr x (List.mem_append_right _ hx)
  have h1 := h.setRuns (l := p.runs ++ [⟨r, !Γ.approval || r.again, [], true⟩])
    (l' := p'.runs ++ [⟨onRun φ r, !Γ.approval || r.again, [], true⟩]) (by rw [h.runs, List.map_append]; rfl) fun u hu =>
    (List.mem_append.1 hu).elim (h.inside.2.2 u) fun e => List.mem_singleton.1 e ▸ hr
  refine (h1.readyIf (v := false)
    (fun x hx => Apart.mem h.inj (fun x hx => hr x (List.mem_append_left _ hx)) hx) (fun _ _ _ _ => rfl)
    fun _ _ _ => rfl).holdIf (P := fun k x => k = .gate ∧ x ∈ r.gates) (P' := fun k x => k = .gate ∧ x ∈ (onRun φ r).gates)
    (v := fun _ _ => .locked p.runs.length) (fun k x hx => and_congr_right fun _ => Apart.mem h.inj hg hx) (fun k x _ c => ?_)
    (fun b' o k j c => (not_mem_outside hg o c.2).elim) (fun k x l c => absurd (hg x c.2) (by omega))
    (fun _ _ _ _ e => by cases e) fun _ _ _ hk c _ => (hk c.1).elim
  rw [c.1, h.runs, List.length_map]; rfl
theorem approved (m : ℕ) {r : RunReq N} (hr : ∀ x ∈ r.attempts ++ r.gates, x.1 < n) (v : List Reply) :
    Minds φ n (approvedAt p m r v) (approvedAt p' m (onRun φ r) v) := (h.setRun m (u := ⟨r, true, v, true⟩) hr).addToken _
theorem drop (k : Item) {x : Name} (hx : x.1 < n) : Minds φ n (dropAt p k x) (dropAt p' k (onName φ x)) := by
  have e (q : Local N) (y : Name) : dropAt q k y = { q with hold := fun k' z => if k' = k ∧ z = y then .gone else q.hold k' z } := by
    simp only [dropAt, Local.mk.injEq, and_true, true_and]
    funext k' z
    by_cases c : k' = k
    · subst c; simp [update_apply]
    · simp [c]
  rw [e, e]
  exact h.erase fun _ y hy => and_congr_right fun _ => Apart.name h.inj hy hx
theorem restart : Minds φ n (restartAt p) (restartAt p') where
  inj := h.inj
  approves := h.approves
  tokens := rfl
  runs := by simp only [restartAt, h.runs, List.map_map]; rfl
  within b l := ⟨fun _ _ => rfl, fun _ => rfl, congrArg (Option.map _) (h.within b l).2.2.1,
    fun e => (h.within b l).2.2.2 (Option.map_eq_none_iff.1 e)⟩
  outside b' o := ⟨fun _ _ => rfl, fun _ => rfl, congrArg (Option.map _) (h.outside b' o).2.2⟩
  above b l := ⟨fun _ _ => rfl, fun _ => rfl, congrArg (Option.map _) (h.above b l).2.2⟩
  inside := ⟨fun _ _ _ e => (nomatch e), fun _ _ _ _ e => (nomatch e), fun u hu => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu; exact h.inside.2.2 y hy⟩
theorem join (hn : ∀ b < n, φ b ≠ φ n) {r : BatchReq N} (hr : ∀ y ∈ r.attempts, y.1.1 ≤ n ∧ y.2.1 ≤ n) :
    Minds φ (n + 1) (joinAt p n r) (joinAt p' (φ n) (onBatch φ r)) := by
  have inj : Apart φ (n + 1) := fun b l c l' e => by
    rcases (Nat.lt_succ_iff_lt_or_eq.1 l) with l | rfl <;> rcases (Nat.lt_succ_iff_lt_or_eq.1 l') with l' | rfl
    exacts [h.inj _ l _ l' e, (hn _ l e).elim, (hn _ l' e.symm).elim, rfl]
  have hp (k : Item) : ∀ x ∈ partsOf r k, x.1 < n + 1 := fun x hx => Nat.lt_succ_of_le (parts_below hr k x hx)
  have h1 : Minds φ (n + 1) { p with joined := update p.joined n (some true) }
      { p' with joined := update p'.joined (φ n) (some true) } :=
    { inj := inj, approves := h.approves, tokens := h.tokens, runs := h.runs
      within := fun b l => by
        rcases (Nat.lt_succ_iff_lt_or_eq.1 l) with l | rfl
        · refine ⟨(h.within b l).1, (h.within b l).2.1, ?_⟩
          simpa [update_of_ne l.ne, update_of_ne (hn b l)] using (h.within b l).2.2
        · refine ⟨fun k j => ?_, fun j => ?_, by simp⟩
          · exact ((h.outside _ hn).1 k j).trans (by rw [(h.above b le_rfl).1 k j]; rfl)
          · exact ((h.outside _ hn).2.1 j).trans ((h.above b le_rfl).2.1 j).symm
      outside := fun b' o =>
        have o' := h.outside b' fun b l => o b (by omega)
        ⟨o'.1, o'.2.1, (update_of_ne (o n (by omega)).symm _ _).trans o'.2.2⟩
      above := fun b l =>
        have o' := h.above b (by omega)
        ⟨o'.1, o'.2.1, (update_of_ne (by omega) _ _).trans o'.2.2⟩
      inside := ⟨fun k x a e => (h.inside.1 k x a e).trans n.lt_succ_self,
        fun k x b hk e => (h.inside.2.1 k x b hk e).trans n.lt_succ_self,
        fun u hu x hx => (h.inside.2.2 u hu x hx).trans n.lt_succ_self⟩ }
  refine h1.holdIf (fun k x hx => ?_) (fun k x _ c => ?_) (fun b' o k j c => ?_) (fun k x l c => absurd (hp k x c.1) (by omega))
    (fun _ _ _ _ e => nomatch e) fun _ _ _ _ _ e => by cases e; omega
  · rw [partsOf_onBatch, inj.mem (hp k) hx]
    exact and_congr_right fun _ => not_congr ⟨inj _ hx _ n.lt_succ_self, fun e => congrArg φ e⟩
  · cases k
    exacts [rfl, rfl, nomatch c.1]
  · rw [partsOf_onBatch] at c
    exact (not_mem_outside (hp k) o c.1).elim
end Minds
end ExactSeeds.SlotBatch.Joined.Proof
