import ExactSeeds.SlotBatch.Proof.Joined.RelRules
import ExactSeeds.Proof.RulesGrow
import ExactSeeds.Proof.RulesStep
/-! # How the rules on items and runs move the memory of one party -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open Protocol (Local Run MayStart MayJoin partsOf)
open ExactSeeds.Proof (leaves_all leaves_bind leaves_then leaves_mono leaves_map leaves_settle act_cases act_joined stepAt hintOf
  chalOf challenges_eq startAt joinAt dropAt restartAt approvedAt)

section Fades
variable {Γ : Profile} (E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ)
/-- The run is closed if it has sent Release. -/
def Quiet (u : Run Γ.N) : Prop := u.live = true → ∀ b, stepAt Γ E u.req u.view ≠ .release b
/-- The memory `p'` holds no new item, ready attempt, wait or run. Closed runs stay as they are. -/
structure Fades (p p' : Local Γ.N) : Prop where
  hold : ∀ k x, p'.hold k x ≠ .gone → p.hold k x ≠ .gone
  ready : ∀ a, p'.ready a = true → p.ready a = true
  joined : ∀ b, p'.joined b = some true → p.joined b = some true
  length : p'.runs.length = p.runs.length
  runs : ∀ (n : ℕ) u', p'.runs[n]? = some u' → ∃ u, p.runs[n]? = some u ∧ u'.req = u.req ∧ (u.live = false → u' = u) ∧
    (Quiet E u → Quiet E u')
  sent : ∀ u' ∈ p'.runs, u'.sent = false → ∃ u ∈ p.runs, u.sent = false
  stays : ∀ (n : ℕ) u u', p.runs[n]? = some u → p'.runs[n]? = some u' → u.sent = true → u'.sent = true
variable {E} {p p' p'' : Local Γ.N}
theorem Fades.same (hold : ∀ k x, p'.hold k x ≠ .gone → p.hold k x ≠ .gone) (ready : ∀ a, p'.ready a = true → p.ready a = true)
    (joined : p'.joined = p.joined) (runs : p'.runs = p.runs) : Fades E p p' :=
  ⟨hold, ready, fun _ h => joined ▸ h, by rw [runs], fun _ u h => ⟨u, runs ▸ h, rfl, fun _ => rfl, id⟩,
    fun u h e => ⟨u, runs ▸ h, e⟩, fun _ _ _ h h' e => Option.some.inj ((runs ▸ h').symm.trans h) ▸ e⟩
theorem Fades.refl (p : Local Γ.N) : Fades E p p := .same (fun _ _ => id) (fun _ => id) rfl rfl
theorem Fades.trans (h : Fades E p p') (h' : Fades E p' p'') : Fades E p p'' :=
  ⟨fun k x a => h.hold k x (h'.hold k x a), fun a b => h.ready a (h'.ready a b), fun a b => h.joined a (h'.joined a b),
    h'.length.trans h.length, fun n u'' a =>
    let ⟨u', b, e', d', q'⟩ := h'.runs n u'' a
    let ⟨u, c, e, d, q⟩ := h.runs n u' b
    ⟨u, c, e'.trans e, fun l => (d' (d l ▸ l)).trans (d l), q' ∘ q⟩,
    fun u a b => let ⟨u', c, d⟩ := h'.sent u a b; h.sent u' c d,
    fun n _ u'' a b c => let ⟨u', d, _⟩ := h'.runs n u'' b; h'.stays n u' u'' d b (h.stays n _ u' a d c)⟩
/-- One live run gets a new record. -/
theorem Fades.set {n : ℕ} {u u' : Run Γ.N} (hold : ∀ k x, p'.hold k x ≠ .gone → p.hold k x ≠ .gone)
    (ready : ∀ a, p'.ready a = true → p.ready a = true) (joined : p'.joined = p.joined) (runs : p'.runs = p.runs.set n u')
    (old : p.runs[n]? = some u) (live : u.live = true) (req : u'.req = u.req) (quiet : Quiet E u → Quiet E u')
    (sent : u'.sent = false → u.sent = false := by simp) : Fades E p p' := by
  refine ⟨hold, ready, fun _ h => joined ▸ h, by rw [runs, List.length_set], fun m w h => ?_, fun w h e =>
    (List.mem_or_eq_of_mem_set (show w ∈ p.runs.set n u' from runs ▸ h)).elim (⟨w, ·, e⟩) fun k =>
      ⟨u, List.mem_of_getElem? old, sent (k ▸ e)⟩, fun m w w' h h' e => ?_⟩
  · rw [runs, List.getElem?_set] at h
    split_ifs at h with e l
    · subst e; cases h; exact ⟨u, old, req, fun d => by simp [live] at d, quiet⟩
    · exact ⟨w, h, rfl, fun _ => rfl, id⟩
  · rw [runs, List.getElem?_set] at h'
    split_ifs at h' with c l
    · subst c; cases h'; cases old.symm.trans h
      exact Bool.eq_true_of_not_eq_false fun k => by simp [sent k] at e
    · cases h.symm.trans h'; exact e
theorem close_hold (p : Local Γ.N) (as k x) (h : (p.close Γ as).hold k x ≠ .gone) : p.hold k x ≠ .gone := by
  simp only [Local.close] at h
  split_ifs at h with c
  · obtain ⟨a, -, e⟩ := c; simp [e]
  · exact (h rfl).elim
  · exact h
theorem close_ready (p : Local Γ.N) (as a) (h : (p.close Γ as).ready a = true) : p.ready a = true := by
  simp only [Local.close] at h
  split_ifs at h
  exact h
theorem closeRun_hold (p : Local Γ.N) (n u k x) (h : (p.closeRun Γ n u).hold k x ≠ .gone) : p.hold k x ≠ .gone := by
  refine close_hold p u.req.attempts k x ?_
  simp only [Local.closeRun] at h
  split_ifs at h with c
  · simp [c.2]
  · exact h
theorem fades_close (p : Local Γ.N) (as) : Fades E p (p.close Γ as) := .same (close_hold p as) (close_ready p as) rfl rfl
theorem fades_drop (p : Local Γ.N) (k x) : Fades E p (dropAt p k x) := by
  refine .same (fun k' y h e => h ?_) (fun _ => id) rfl rfl
  by_cases c : k' = k
  · subst c
    by_cases d : y = x
    · subst d; simp [dropAt]
    · simp [dropAt, update_of_ne d, e]
  · simp [dropAt, update_of_ne c, e]
theorem fades_closeRun {n u} (old : p.runs[n]? = some u) (live : u.live = true) : Fades E p (p.closeRun Γ n u) :=
  .set (closeRun_hold p n u) (close_ready p _) rfl rfl old live rfl fun _ l => by simp at l
theorem fades_restart (p : Local Γ.N) : Fades E p (restartAt p) := by
  refine ⟨fun _ _ h => (h rfl).elim, fun _ h => by simp [restartAt] at h, fun b h => by simp [restartAt] at h,
    by simp [restartAt], fun n u h => ?_, fun u h e => let ⟨w, hw, k⟩ := List.mem_map.1 h; ⟨w, hw, by rw [← e, ← k]⟩,
    fun n u u' h h' e => ?_⟩
  · simp only [restartAt, List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact ⟨w, hw, rfl, fun d => by rw [← d], fun _ l => by simp at l⟩
  · simp only [restartAt, List.getElem?_map, h, Option.map_some, Option.some.injEq] at h'
    exact h' ▸ e
theorem fades_act {n r v x} (old : p.runs[n]? = some ⟨r, true, v, true⟩) :
    Fades E p (p.act Γ n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x]))) := by
  rcases act_cases Γ p n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x])) with
    ⟨_, _, _, s, -, e⟩ | ⟨_, s, e⟩ | ⟨-, _, -, e⟩ | ⟨e, -⟩
  · rw [e]
    refine .set (fun k y h => ?_) (fun a h => close_ready _ _ a h) rfl rfl old rfl rfl fun _ _ b => by simp [s]
    have := close_hold _ _ k y h
    simp only [ExactSeeds.Proof.spendKept] at this
    split_ifs at this
    exacts [(this rfl).elim, this]
  · rw [e]
    refine .set (fun k y h => ?_) (fun _ => id) rfl rfl old rfl rfl fun _ _ b c => ?_
    · simp only [ExactSeeds.Proof.spendGate] at h
      split_ifs at h
      exacts [(h rfl).elim, h]
    · simp only [] at c
      rw [c] at s; simp [ExactSeeds.Proof.Spends] at s
  · rw [e]
    exact .set (fun k y h => closeRun_hold (ExactSeeds.Proof.setRun p n _) n _ k y h) (fun a h => close_ready _ _ a h) rfl
      (List.set_set ..) old rfl rfl fun _ l => by simp at l
  · refine .set (u' := ⟨r, true, v ++ [x], true⟩) (by rw [e]; exact fun _ _ => id) (by rw [e]; exact fun _ => id)
      (act_joined ..) (by rw [e]; rfl) old rfl rfl fun _ _ b c => ?_
    simp only [] at c
    rw [c] at e
    have l := (List.getElem?_eq_some_iff.1 old).1
    have := congrArg (fun q : Local Γ.N => q.runs[n]?) e
    simp [Local.act, Local.closeRun, Local.close, ExactSeeds.Proof.setRun, l] at this
theorem Fades.upd {q : Local Γ.N} {i : Fin Γ.N} (h : Fades E p q) : Fades E p (update (fun _ => p) i q i) := by
  rwa [update_self]
end Fades

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {H : Bytes → Out} {C : Finset G.H} {a : Rho × Mat} {s : Pair} {i : G.H}
  {reqs : List (BatchReq Γ.N)} {p : Local Γ.N}
variable (reqs p) in
/-- The state on which a party applies the rules. -/
def alone : Protocol.State Γ.N (Held noRule) :=
  { Protocol.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p }
variable (H a s) in
/-- `c t₀` from the request and the first reply. -/
abbrev hints : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ := hintOf Γ H (a, image a.2 s)

theorem rules_close (x : Name) :
    rules (J := J) H C a s i reqs (.closeAttempt i x) p = pure (if p.ready x then (.done, p.close Γ [x]) else (.refused, p)) := by
  simp only [rules, memory, Protocol.host]
  split_ifs <;> simp
theorem rules_drop (k x) : rules (J := J) H C a s i reqs (.drop i k x) p =
    pure (if p.hold k x = .free then (.done, dropAt p k x) else (.refused, p)) := by
  simp only [rules, memory, Protocol.host]
  split_ifs <;> simp [dropAt]
theorem rules_verdict {b r} (pass : Bool) (h : reqs[b]? = some r) : rules (J := J) H C a s i reqs (.verdict i b pass) p =
    pure (if i ∉ C ∧ p.joined b = some true then (.done, p.verdict b r pass) else (.refused, p)) := by
  simp only [rules, memory, Protocol.host, List.getElem?_map, h, Option.map_some]
  by_cases c : i ∉ C ∧ p.joined b = some true
  · rw [if_pos c, if_pos ⟨c.1, c.2, by simp⟩]; simp
  · rw [if_neg c, if_neg fun d => c ⟨d.1, d.2.1⟩]; simp
theorem rules_join (r : BatchReq Γ.N) : rules (J := J) H C a s i (reqs ++ [r]) (.join i reqs.length) p =
    pure (if i ∉ C ∧ MayJoin Γ (alone (reqs ++ [r]) p) i reqs.length r then (.done, joinAt p reqs.length r) else (.refused, p)) := by
  simp only [rules, memory, Protocol.host, List.getElem?_map, List.getElem?_concat_length, Option.map_some]
  unfold alone
  split_ifs <;> simp [joinAt]
theorem rules_start (r : RunReq Γ.N) : Leaves (fun y => (y.1 = .done ∧ i ∉ C ∧ MayStart Γ (alone reqs p) i r ∧ y.2 = startAt Γ p r) ∨
    (y.1 = .refused ∧ y.2 = p)) (rules (J := J) H C a s i reqs (.start i r) p) := by
  simp only [rules, memory]
  by_cases c : i ∉ C ∧ MayStart Γ (alone reqs p) i r
  · refine (congrArg (fun q => Leaves _ (_ <$> q)) (if_pos c)).mpr ?_
    refine leaves_map (P := fun y => y.1 = .done ∧ y.2.party i = startAt Γ p r) ?_ fun y h => .inl ⟨h.1, c.1, c.2, h.2⟩
    refine (Classical.em _).elim (fun d => (congrArg _ (if_pos d)).mpr ?_) fun d => (congrArg _ (if_neg d)).mpr ?_
    · refine leaves_map (leaves_settle Γ _ r _) ?_
      rintro _ ⟨l, z, -, rfl⟩
      exact ⟨rfl, by simp [startAt, ExactSeeds.Proof.settleAll]⟩
    · exact ⟨rfl, by simp [startAt]⟩
  · exact (congrArg (fun q => Leaves _ (_ <$> q)) (if_neg c)).mpr (.inr ⟨rfl, rfl⟩)
/-- The asks that make nothing new. -/
def Mild (i : G.H) : Protocol.Ask Γ.N noRule → Prop
  | .approve j _ | .approved j _ | .reply j .. | .closeRun j _ | .closeAttempt j _ | .drop j .. | .restart j => j = i
  | _ => False
theorem rules_fades {x} (m : Mild i x) : Leaves (fun y => Fades (hints H a s) p y.2) (rules (J := J) H C a s i reqs x p) := by
  cases x <;> simp only [Mild] at m <;> subst m
  case approve => exact Fades.upd (.same (fun _ _ => id) (fun _ => id) rfl rfl)
  case approved n =>
    simp only [rules, memory]; split
    · rename_i r v hr
      have f : Fades (hints H a s) p (approvedAt p n r v) := .set (fun _ _ => id) (fun _ => id) rfl rfl hr rfl rfl id
      refine leaves_map ?_ fun y h => h
      refine (Classical.em _).elim (fun d => (congrArg _ (if_pos d)).mpr ?_) fun d => (congrArg _ (if_neg d)).mpr f.upd
      refine leaves_map (leaves_settle Γ _ r _) ?_
      rintro _ ⟨l, z, -, rfl⟩
      exact f.upd
    · exact Fades.refl p
  case reply n x =>
    simp only [rules, memory]; split
    · rename_i r v hr
      rw [challenges_eq (H := H) (hH := fun _ => rfl), pure_bind]
      refine leaves_map ?_ fun y h => h
      split
      · exact leaves_then fun _ => (fades_act hr).upd
      · exact (fades_act hr).upd
    · exact Fades.refl p
  case closeRun n =>
    simp only [rules, memory, Protocol.host]; split
    · rename_i u hu
      split_ifs with l
      · exact (fades_closeRun hu l).upd
      · exact Fades.refl p
    · exact Fades.refl p
  case closeAttempt x => rw [rules_close]; split_ifs; exacts [fades_close p _, Fades.refl p]
  case drop k x => rw [rules_drop]; split_ifs; exacts [fades_drop p k x, Fades.refl p]
  case restart => exact (fades_restart p).upd
end ExactSeeds.SlotBatch.Joined.Proof
