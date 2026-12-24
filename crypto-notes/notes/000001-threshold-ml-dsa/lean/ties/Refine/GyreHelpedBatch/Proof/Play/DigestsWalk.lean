import Refine.GyreHelpedBatch.Proof.SoundWalk
/-! # Views as walks under any coins, and what follows an echo or a coin -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open Rust (le)

section Shape
variable {κ : ℕ} {S α β : Type}
/-- The echo before the degree test's coin. -/
def Sealing (c : Plan κ S α) : Prop := ∃ k, c = .echo (.coin .degree k) ∧ ∀ r, ∃ v f, k r = .list v f
/-- What follows an echo or a coin. The echo before a take is the first one: `s` says whether an echo has passed. -/
def Next' (s : Bool) : Plan κ S α → Prop
  | .echo k => (∃ v f, k = .list v f) ∨ (∃ a, k = .pass a) ∨ Sealing (.echo k) ∨ (s = false ∧ ∃ v f, k = .take (.echo (.list v f)))
  | .coin t k => ∀ r, k r = .stop ∨ (∃ v f, k r = .list v f) ∨ (∃ v f, k r = .show v f) ∨ ((∃ i, t = .coin i) ∧ Sealing (k r))
  | _ => True
inductive Always : Bool → Plan κ S α → Prop
  | stop {s} : Always s .stop
  | step {s} {c : Plan κ S α} : Next' s c → (∀ e, Always (s || e matches .echoed) (c.after e)) → Always s c
theorem Always.run {s} {c : Plan κ S α} (h : Always s c) (V : List (Input κ)) : Next' (s || V.any (· matches .echoed)) (c.run V) := by
  induction h generalizing V with
  | stop => rw [Shape.run_stop]; trivial
  | step hc _ ih => cases V with
    | nil => rw [List.any_nil, Bool.or_false]; exact hc
    | cons e V => rw [List.any_cons, ← Bool.or_assoc]; exact ih e V
variable {s : Bool}
theorem Always.pass (a : α) : Always s (.pass a : Plan κ S α) := .step trivial fun _ => .stop
theorem Always.deal {r n : ℕ} {k : Plan κ S α} (h : Always s k) : Always s (.deal r n k) :=
  .step trivial fun e => by cases e <;> first | exact .stop | simpa [Plan.after] using h
theorem Always.echo {k : Plan κ S α} (h0 : Next' s (.echo k)) (h : Always true k) : Always s (.echo k) :=
  .step h0 fun e => by cases e <;> first | exact .stop | simpa [Plan.after] using h
theorem Always.take {k : Plan κ S α} (h : Always s k) : Always s (.take k) :=
  .step trivial fun e => by cases e <;> first | exact .stop | simpa [Plan.after] using h
theorem Always.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h0 : Next' s (.coin t k)) (h : ∀ r, Always s (k r)) : Always s (.coin t k) :=
  .step h0 fun e => by cases e <;> first | exact .stop | simpa [Plan.after] using h _
theorem Always.shows {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, Always s (k o)) : Always s (.show v k) :=
  .step trivial fun e => by
    cases e <;> simp only [Plan.after, Bool.or_false] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem Always.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, Always s (k ps)) : Always s (.list v k) :=
  .step trivial fun e => by
    cases e <;> simp only [Plan.after, Bool.or_false] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
/-- What a coin of the check leads to. -/
def Onward (c : Plan κ S α) : Prop := (c = .stop ∨ (∃ v f, c = .show v f) ∨ Sealing c) ∧ Always true c
omit [AddCommGroup S] [Module Fq S] in
theorem Always.toss {i} {k : Ext Fq → Plan κ S α} (h : ∀ r, Onward (k r)) : Always true (.coin (.coin i) k) :=
  .coin (fun r => (h r).1.imp_right fun x => .inr (x.imp_right fun y => ⟨⟨i, rfl⟩, y⟩)) fun r => (h r).2
theorem onward_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) (hk : ∀ i r u v z, Onward (k i r u v z)) :
    Onward (GyreHelped.Engine.fold g pub τ' f K lo a b i len u v z k) := by
  unfold GyreHelped.Engine.fold coinPlan
  refine ⟨.inr (.inl ⟨_, _, rfl⟩), .shows fun o => .echo (.inl ⟨_, _, rfl⟩) <| .list fun _ => .toss fun r => ?_⟩
  split_ifs
  exacts [⟨.inl rfl, .stop⟩, hk _ _ _ _ _]
theorem onward_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) (hl : ∀ i F G H, Onward (last i F G H))
    (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) : Onward (foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z with
  | zero => exact ⟨.inl rfl, .stop⟩
  | succ fuel ih =>
    unfold foldsTo
    split_ifs
    · exact onward_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ih _ _ _ _ _ _
    · exact onward_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hl _ _ _ _
theorem always_check (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (a : α) :
    Always false (check g pub n τ τ' log (.pass a)) := by
  simp only [check_to]
  unfold checkTo coinPlan
  dsimp only
  split_ifs
  · exact .stop
  · refine .deal <| .echo (.inr (.inr (.inr ⟨rfl, _, _, rfl⟩))) <| .take <| .echo (.inl ⟨_, _, rfl⟩) <| .list fun _ => .toss fun _ =>
      onward_folds g pub _ _ (fun _ _ _ _ => ?_) _ _ _ _ _ _ _
    refine ⟨.inr (.inr ⟨_, rfl, fun _ => ⟨_, _, rfl⟩⟩), .echo (.inr (.inr (.inl ⟨_, rfl, fun _ => ⟨_, _, rfl⟩⟩))) <|
      .coin (fun _ => .inr (.inl ⟨_, _, rfl⟩)) fun δ => .list fun ps => ?_⟩
    split_ifs
    exacts [.echo (.inr (.inl ⟨_, rfl⟩)) (.pass a), .stop]
theorem always_batch (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) : Always false (batch g pub n nC τ τ' c) := by
  have plan (c : Circ g.κ S α) (log) : Always false (c.plan (fun a log => check g pub n τ τ' log (.pass a)) log) := by
    induction c generalizing log with
    | ret a => exact always_check g pub n τ τ' log a
    | ask v c ih => exact .shows fun o => ih o _
  unfold batch
  split_ifs
  · exact .stop
  · exact .deal <| .take <| plan c []
end Shape

/-! ## Walks -/

variable {g : Geometry} {S β : Type} (K : Plan g.κ S β) (cf : List (Input g.κ) → Tag → Ext Fq)
/-- One step on a view and the broadcasts that are left, with coins from `cf`. -/
def pace (s : List (Input g.κ) × List Bytes) : List (Input g.κ) × List Bytes := match K.run s.1, s.2 with
  | .deal .., _ => (s.1 ++ [.dealt], s.2)
  | .take _, _ => (s.1 ++ [.taken], s.2)
  | .echo _, _ => (s.1 ++ [.echoed], s.2)
  | .coin t _, _ => (s.1 ++ [.coin (cf s.1 t)], s.2)
  | .show v _, b :: r => match readLanes g.κ v.length b with
    | some o => (s.1 ++ [.shown o], r)
    | none => s
  | .list v _, b :: r => match readLists g.M v.length b with
    | some L => (s.1 ++ [.listed (polysOf g.M v.length L)], r)
    | none => s
  | _, _ => s
/-- The broadcasts `bs` lead to the view `V`. -/
def Leads (bs : List Bytes) (V : List (Input g.κ)) : Prop := ∀ r, (pace K cf)^[V.length] ([], bs ++ r) = (V, r)
variable {K cf} {V V' : List (Input g.κ)} {b : Bytes} {bs bs' r : List Bytes}
theorem Leads.nil : Leads K cf [] [] := fun _ => rfl
theorem Leads.snoc {e} (h : Leads K cf bs V) (h' : ∀ r, pace K cf (V, bs' ++ r) = (V ++ [e], r)) : Leads K cf (bs ++ bs') (V ++ [e]) :=
  fun r => by rw [List.length_append, List.length_singleton, iterate_succ_apply', List.append_assoc, h, h']
theorem Leads.silent {e} (h : Leads K cf bs V) (h' : ∀ r, pace K cf (V, r) = (V ++ [e], r)) : Leads K cf bs (V ++ [e]) := by
  simpa using h.snoc (bs' := []) h'
theorem pace_deal {a c k} (h : K.run V = .deal a c k) (r) : pace K cf (V, r) = (V ++ [.dealt], r) := by simp only [pace, h]
theorem pace_take {k} (h : K.run V = .take k) (r) : pace K cf (V, r) = (V ++ [.taken], r) := by simp only [pace, h]
theorem pace_echo {k} (h : K.run V = .echo k) (r) : pace K cf (V, r) = (V ++ [.echoed], r) := by simp only [pace, h]
theorem pace_coin {t k} (h : K.run V = .coin t k) (r) : pace K cf (V, r) = (V ++ [.coin (cf V t)], r) := by simp only [pace, h]
theorem pace_shown {v k o} (h : K.run V = .show v k) (ho : readLanes g.κ v.length b = some o) (r) :
    pace K cf (V, [b] ++ r) = (V ++ [.shown o], r) := by simp only [pace, h, List.singleton_append, ho]
theorem pace_listed {v k L} (h : K.run V = .list v k) (ho : readLists g.M v.length b = some L) (r) :
    pace K cf (V, [b] ++ r) = (V ++ [.listed (polysOf g.M v.length L)], r) := by simp only [pace, h, List.singleton_append, ho]
/-- The walk from `V` to `V'` reads no broadcast. -/
def Silent (K : Plan g.κ S β) (cf : List (Input g.κ) → Tag → Ext Fq) (V V' : List (Input g.κ)) : Prop := ∃ m, (pace K cf)^[m] (V, []) = (V', [])
theorem Leads.along (h : Leads K cf bs V) (h' : Leads K cf bs V') (hl : V.length ≤ V'.length) : Silent K cf V V' :=
  ⟨V'.length - V.length, by rw [← h, ← iterate_add_apply, Nat.sub_add_cancel hl, h']⟩
theorem Silent.next {W} (h : Silent K cf V V') (e : pace K cf (V, []) = (W, [])) : V = V' ∨ Silent K cf W V' := by
  obtain ⟨_ | m, h⟩ := h
  · exact .inl (Prod.mk.inj h).1
  · exact .inr ⟨m, by rwa [iterate_succ_apply, e] at h⟩
theorem Silent.stuck (h : Silent K cf V V') (e : K.run V = .stop ∨ (∃ v f, K.run V = .list v f) ∨ (∃ v f, K.run V = .show v f) ∨
    ∃ a, K.run V = .pass a) : V = V' := by
  obtain ⟨m, h⟩ := h
  rw [iterate_fixed (by rcases e with e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;> simp only [pace, e])] at h
  exact (Prod.mk.inj h).1
/-- From the echo before the degree test a silent walk meets that echo, the coin and a list. -/
theorem Silent.sealing (h : Silent K cf V V') (s : Sealing (K.run V)) :
    V = V' ∨ (∃ k, K.run V' = .coin .degree k) ∨ ∃ v f, K.run V' = .list v f := by
  obtain ⟨k, e, hk⟩ := s
  have h1 : K.run (V ++ [.echoed]) = .coin .degree k := by rw [run_snoc, e]; rfl
  rcases h.next (pace_echo e _) with h | h
  · exact .inl h
  rcases h.next (pace_coin h1 _) with rfl | h
  · exact .inr (.inl ⟨k, h1⟩)
  obtain ⟨v, f, hk⟩ := hk (cf (V ++ [.echoed]) .degree)
  have h2 : K.run (V ++ [.echoed] ++ [.coin (cf (V ++ [.echoed]) .degree)]) = .list v f := by rw [run_snoc, h1, ← hk]; rfl
  exact .inr (.inr ⟨v, f, h.stuck (.inr (.inl ⟨v, f, h2⟩)) ▸ h2⟩)
theorem echo_same (ok : Always false K) {k k'} (hw : Silent K cf V V') (h : K.run V = .echo k) (h' : K.run V' = .echo k')
    (hs : le 4 (stg V (.echo k)) = le 4 (stg V' (.echo k'))) : V = V' := by
  have ok := ok.run V
  have h1 : K.run (V ++ [.echoed]) = k := by rw [run_snoc, h]; rfl
  rw [h] at ok
  rcases ok with ⟨v, f, rfl⟩ | ⟨a, rfl⟩ | s | ⟨none, v, f, rfl⟩
  · refine (hw.next (pace_echo h _)).elim id fun w => ?_
    rw [← w.stuck (.inr (.inl ⟨_, _, h1⟩)), h1] at h'; cases h'
  · refine (hw.next (pace_echo h _)).elim id fun w => ?_
    rw [← w.stuck (.inr (.inr (.inr ⟨_, h1⟩))), h1] at h'; cases h'
  · rcases hw.sealing (h ▸ s) with e | ⟨_, e⟩ | ⟨_, _, e⟩
    · exact e
    all_goals cases e.symm.trans h'
  refine (hw.next (pace_echo h _)).elim id fun w => ?_
  rcases w.next (pace_take h1 _) with rfl | w
  · cases h1.symm.trans h'
  have h2 : K.run (V ++ [.echoed] ++ [.taken]) = .echo (.list v f) := by rw [run_snoc, h1]; rfl
  rcases w.next (pace_echo h2 _) with rfl | w
  · obtain rfl : .list v f = k' := Plan.echo.inj (h2.symm.trans h')
    have z : echoes V = 0 := by
      rw [echoes, List.countP_eq_zero]
      intro a ha
      have := List.any_eq_false.1 ((Bool.false_or _).symm.trans none) a ha
      cases a <;> simp at this ⊢
    have e : echoes (V ++ [.echoed] ++ [.taken]) = 1 := by
      rw [echoes, List.countP_append, List.countP_append, ← echoes, z]; rfl
    simp only [stg, e, if_true] at hs
    exact absurd hs (by decide)
  have h3 : K.run (V ++ [.echoed] ++ [.taken] ++ [.echoed]) = .list v f := by rw [run_snoc, h2]; rfl
  rw [← w.stuck (.inr (.inl ⟨_, _, h3⟩)), h3] at h'; cases h'
theorem coin_same (ok : Always false K) {t k t' k'} (hw : Silent K cf V V') (h : K.run V = .coin t k) (h' : K.run V' = .coin t' k')
    (hs : (∃ i, t = .coin i) → t' ≠ .degree) : V = V' := by
  have ok := ok.run V
  rw [h] at ok
  refine (hw.next (pace_coin h _)).elim id fun w => ?_
  have h1 : K.run (V ++ [.coin (cf V t)]) = k (cf V t) := by rw [run_snoc, h]; rfl
  rcases ok (cf V t) with e | ⟨_, _, e⟩ | ⟨_, _, e⟩ | ⟨i, s⟩
  · rw [← w.stuck (.inl (h1.trans e)), h1, e] at h'; cases h'
  · rw [← w.stuck (.inr (.inl ⟨_, _, h1.trans e⟩)), h1, e] at h'; cases h'
  · rw [← w.stuck (.inr (.inr (.inl ⟨_, _, h1.trans e⟩))), h1, e] at h'; cases h'
  rcases w.sealing (h1 ▸ s) with rfl | ⟨_, e⟩ | ⟨_, _, e⟩
  · obtain ⟨_, e, -⟩ := s
    rw [h1, e] at h'; cases h'
  · cases e.symm.trans h'; exact absurd rfl (hs i)
  · cases e.symm.trans h'
end Refine.GyreHelpedBatch.Play
