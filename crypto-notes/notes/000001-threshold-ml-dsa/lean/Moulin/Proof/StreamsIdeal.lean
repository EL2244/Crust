import Moulin.Statement.Streams
/-! # Mask streams: what the ideal game gives -/
noncomputable section
namespace Moulin.Streams
open Classical Common Finset Function
variable {n N : ℕ}

/-! ## Hidden -/
def Ideal.bare (t : Ideal n N) : Ideal n N := { t with x := 0 }
/-- No attempt is open, and no party sent before its attempt was loaded. -/
def Ideal.Closed (t : Ideal n N) : Prop := ∀ a, ¬ (t.p a).Opened ∧ ((t.p a).first = none → (t.p a).loaded = none ∧ ∀ i, (t.p a).sent i = none)
theorem closed_update {t : Ideal n N} (h : t.Closed) (a : Fin n) {r : Record N}
    (hr : ¬ r.Opened ∧ (r.first = none → r.loaded = none ∧ ∀ i, r.sent i = none)) (b : Fin n) :
    ¬ (update t.p a r b).Opened ∧ ((update t.p a r b).first = none → (update t.p a r b).loaded = none ∧ ∀ i, (update t.p a r b).sent i = none) := by
  by_cases e : b = a
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h b
theorem shut_closed (φ) (c : Call n N) {t : Ideal n N} (h : t.Closed) : ∀ r ∈ (shut φ c t).support, r.2.Closed := by
  intro r hr
  cases c with
  | mask x => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  | gate y => obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
  | load a size H x =>
    simp only [shut, simulate] at hr
    split_ifs at hr with c
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine closed_update h a ⟨fun ⟨⟨i, hi⟩, d, o⟩ => ?_, nofun⟩
      obtain ⟨k, e⟩ := o i hi
      exact nomatch (((h a).2 c.1).2 i).symm.trans e
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | loaded a dw l =>
    simp only [shut, simulate] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    dsimp only; split_ifs with c
    · obtain ⟨-, f, hf, -⟩ := c
      exact closed_update h a ⟨(h a).1, fun e => nomatch e.symm.trans hf⟩
    · exact h
  | send a i d k =>
    simp only [shut, simulate] at hr
    split_ifs at hr with o s
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine closed_update h a ⟨o, fun e => ?_⟩
      have := s.2.1; rw [((h a).2 e).1] at this; cases this
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | check a i s =>
    simp only [shut, simulate] at hr
    cases e : ((t.p a).loaded.filter fun _ => ((t.p a).sent i).isSome) <;> rw [e] at hr
    · cases (PMF.mem_support_pure_iff ..).1 hr; exact h
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h
theorem shut_same (φ ψ) (c : Call n N) {t : Ideal n N} (x' : Fin n → Fin N → Digits) (h : t.Closed) :
    (shut φ c t).map (fun r => (r.1, r.2.bare)) = (shut ψ c { t with x := x' }).map (fun r => (r.1, r.2.bare)) := by
  have s1 (a) : t.sum a = none := if_neg (h a).1
  have s2 (a) : ({ t with x := x' } : Ideal n N).sum a = none := if_neg (h a).1
  cases c with
  | mask x => simp only [shut, simulate, s1, s2, PMF.map_comp]; rfl
  | gate y => simp only [shut, simulate, PMF.map_comp]; rfl
  | load a size H x => simp only [shut, simulate]; split_ifs <;> simp only [PMF.map_comp, PMF.pure_map] <;> rfl
  | loaded a dw l => simp only [shut, simulate, PMF.pure_map]; split_ifs <;> rfl
  | send a i d k => simp only [shut, simulate]; split_ifs <;> simp only [PMF.map_comp, PMF.pure_map] <;> rfl
  | check a i s =>
    simp only [shut, simulate, s1, s2]
    cases ((t.p a).loaded.filter fun _ => ((t.p a).sent i).isSome) <;> simp only [Option.elim, PMF.map_comp, PMF.pure_map] <;> rfl
theorem shut_run {α : Type} (A : Prog (Call n N) Call.Reply α) : ∀ (φ ψ) (t : Ideal n N) (x'), t.Closed →
    (lawWith (shut φ) A t).map Prod.fst = (lawWith (shut ψ) A { t with x := x' }).map Prod.fst := by
  induction A with
  | ret a => intro φ ψ t x' _; simp [lawWith, PMF.pure_map]
  | draw p k ih => intro φ ψ t x' h; simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b φ ψ t x' h)
  | ask c k ih =>
    intro φ ψ t x' h
    simp only [lawWith, PMF.map_bind]
    have l (χ) (u : Ideal n N) (hu : u.Closed) : ((shut χ c u).bind fun r => (lawWith (shut χ) (k r.1) r.2).map Prod.fst) =
        ((shut χ c u).map fun r => (r.1, r.2.bare)).bind fun r => (lawWith (shut id) (k r.1) r.2).map Prod.fst := by
      rw [PMF.bind_map]
      refine PMF.ext fun b => tsum_congr fun r => ?_
      by_cases hr : r ∈ (shut χ c u).support
      · exact congrArg (fun w : PMF α => _ * w b) (ih r.1 χ id r.2 0 (shut_closed χ c hu r hr))
      · rw [(PMF.apply_eq_zero_iff ..).2 hr, zero_mul, zero_mul]
    rw [l φ t h, l ψ { t with x := x' } h, shut_same φ ψ c x' h]
theorem hidden : Hidden := fun _ _ _ A φ ψ => shut_run A φ ψ .start 0 fun _ =>
  ⟨fun h => not_nonempty_empty h.1, fun _ => ⟨rfl, fun _ => rfl⟩⟩

/-! ## One output -/
/-- Each listed output belongs to a loaded attempt and is its sum. -/
def Listed (t : Ideal n N × List (Fin n × Digits)) : Prop := (∀ a, (t.1.p a).loaded.isSome → (t.1.p a).first.isSome) ∧
  ∀ e ∈ t.2, (t.1.p e.1).loaded.isSome ∧ e.2 = ∑ i ∈ (t.1.p e.1).H, t.1.x e.1 i + t.1.rest e.1
theorem logged_listed (c : Call n N) {t} (h : Listed t) : ∀ r ∈ (logged c t).support, Listed r.2 := by
  intro r hr
  obtain ⟨t, log⟩ := t
  cases c <;> obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr <;> simp only [simulate] at hu
  case mask => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact h
  case gate => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu; exact h
  case load a size H x =>
    split_ifs at hu with c
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      refine ⟨fun b hb => ?_, fun e he => ?_⟩
      · by_cases k : b = a
        · subst k; simp only [update_self]; rfl
        · simp only [update_of_ne k] at hb ⊢; exact h.1 b hb
      · have k : e.1 ≠ a := fun k => by have := h.1 _ (h.2 e he).1; rw [k, show (t.p a).first = none from c.1] at this; cases this
        simp only [update_of_ne k]; exact h.2 e he
    · cases (PMF.mem_support_pure_iff ..).1 hu; exact h
  case loaded a dw l =>
    cases (PMF.mem_support_pure_iff ..).1 hu
    dsimp only; split_ifs with c
    · obtain ⟨c, f, hf, -⟩ := c
      refine ⟨fun b hb => ?_, fun e he => ?_⟩
      · by_cases k : b = a
        · subst k; simp only [update_self]; exact Option.isSome_of_mem hf
        · simp only [update_of_ne k] at hb ⊢; exact h.1 b hb
      · have k : e.1 ≠ a := fun k => by have := (h.2 e he).1; rw [k, show (t.p a).loaded = none from c] at this; cases this
        simp only [update_of_ne k]; exact h.2 e he
    · exact h
  case send a i d k =>
    split_ifs at hu with c
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      refine ⟨fun b hb => ?_, fun e he => ?_⟩
      · by_cases k : b = a
        · subst k; simp only [update_self] at hb ⊢; exact h.1 b hb
        · simp only [update_of_ne k] at hb ⊢; exact h.1 b hb
      · by_cases k : e.1 = a
        · subst k; simp only [update_self]; exact h.2 e he
        · simp only [update_of_ne k]; exact h.2 e he
    · cases (PMF.mem_support_pure_iff ..).1 hu; exact h
  case check a i s =>
    rcases c : ((t.p a).loaded.filter fun _ => ((t.p a).sent i).isSome) with _ | l <;> rw [c] at hu
    · cases (PMF.mem_support_pure_iff ..).1 hu; exact h
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
      refine ⟨h.1, fun e he => (List.mem_append.1 he).elim (fun he => ?_) (h.2 e)⟩
      simp only [Ideal.sum] at he
      split_ifs at he <;> simp only [Option.map_some, Option.map_none, Option.toList_some, Option.toList_none, List.mem_singleton,
        List.not_mem_nil] at he
      subst he
      exact ⟨by rw [show (t.p a).loaded = some l from (Option.filter_eq_some_iff.1 c).1]; rfl, rfl⟩
theorem logged_run {α : Type} (A : Prog (Call n N) Call.Reply α) : ∀ t, Listed t → ∀ r ∈ (lawWith logged A t).support, Listed r.2 := by
  induction A with
  | ret a => intro t h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact h
  | draw p k ih => intro t h r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b t h r hr
  | ask c k ih =>
    intro t h r hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih u.1 u.2 (logged_listed c h u hu) r hr
theorem oneOutput : OneOutput := fun _ _ _ A r hr e he => ((logged_run A (.start, []) ⟨nofun, nofun⟩ r hr).2 e he).2
end Moulin.Streams
