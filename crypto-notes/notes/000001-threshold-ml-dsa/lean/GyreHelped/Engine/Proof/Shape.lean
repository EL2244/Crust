import GyreHelped.Engine.Statement.Game
import GyreHelped.Engine.Proof.Check.Bounded
/-! # The shape of a batch's plan

Every run of a batch that passes ends with the last opening: an echo, the degree test's coin, the list of the last opening and the
last echo (`batch_pass`). No list or coin comes before the batch's second take, the check's (`batch_takes`), and every list opens at
degree `D₀` (`batch_list_degree`). -/
noncomputable section
namespace GyreHelped.Engine.Shape
open Classical Finset Function Common Polynomial

section Runs
variable {κ : ℕ} {S α : Type}

theorem run_cons (c : Plan κ S α) (e : Input κ) (V : List (Input κ)) : c.run (e :: V) = (c.after e).run V := rfl
theorem run_append (c : Plan κ S α) (V W : List (Input κ)) : c.run (V ++ W) = (c.run V).run W := List.foldl_append
theorem run_stop (V : List (Input κ)) : (Plan.stop : Plan κ S α).run V = .stop := by
  induction V with
  | nil => rfl
  | cons e V ih => exact ih
/-- A pass takes no further input. -/
theorem run_pass {a b : α} {V : List (Input κ)} (h : (Plan.pass a : Plan κ S α).run V = .pass b) : V = [] ∧ a = b := by
  cases V with
  | nil => exact ⟨rfl, Plan.pass.inj h⟩
  | cons e V => exact absurd (h.symm.trans (run_stop V)) (by simp)

/-- Every path from the plan to a pass goes through a node that meets `T`. -/
inductive Thru (T : Plan κ S α → Prop) : Plan κ S α → Prop
  | here {c : Plan κ S α} : T c → Thru T c
  | stop : Thru T .stop
  | step {c : Plan κ S α} : ¬ c.Passed → (∀ e, Thru T (c.after e)) → Thru T c
variable {T : Plan κ S α → Prop}
theorem Thru.split {c : Plan κ S α} (h : Thru T c) {V : List (Input κ)} {a : α} (hV : c.run V = .pass a) :
    ∃ V₁ V₂, V = V₁ ++ V₂ ∧ T (c.run V₁) := by
  induction h generalizing V with
  | here hc => exact ⟨[], V, rfl, hc⟩
  | stop => exact absurd (hV.symm.trans (run_stop V)) (by simp)
  | @step c hc _ ih =>
    cases V with
    | nil => exact absurd (by rw [show c = .pass a from hV]; trivial) hc
    | cons e V =>
      obtain ⟨V₁, V₂, rfl, hT⟩ := ih e hV
      exact ⟨e :: V₁, V₂, rfl, hT⟩
theorem Thru.deal {r n : ℕ} {k : Plan κ S α} (h : Thru T k) : Thru T (.deal r n k) :=
  .step id fun e => by cases e <;> first | exact h | exact .stop
theorem Thru.echo {k : Plan κ S α} (h : Thru T k) : Thru T (.echo k) :=
  .step id fun e => by cases e <;> first | exact h | exact .stop
theorem Thru.take {k : Plan κ S α} (h : Thru T k) : Thru T (.take k) :=
  .step id fun e => by cases e <;> first | exact h | exact .stop
theorem Thru.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h : ∀ r, Thru T (k r)) : Thru T (.coin t k) :=
  .step id fun e => by cases e <;> first | exact h _ | exact .stop
theorem Thru.shows {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, Thru T (k o)) : Thru T (.show v k) :=
  .step id fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem Thru.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, Thru T (k ps)) : Thru T (.list v k) :=
  .step id fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])

/-- The node is a list or a coin. -/
def Opening : Plan κ S α → Prop | .list .. => True | .coin .. => True | _ => False
/-- No list and no coin comes before `m` more takes. -/
inductive Waits : ℕ → Plan κ S α → Prop
  | zero (c : Plan κ S α) : Waits 0 c
  | stop (m : ℕ) : Waits m .stop
  | step {m : ℕ} {c : Plan κ S α} : ¬ Opening c → Waits m (c.after .taken) →
      (∀ e, e ≠ .taken → Waits (m + 1) (c.after e)) → Waits (m + 1) c
theorem takesIn_cons (e : Input κ) (V : List (Input κ)) :
    takesIn (e :: V) = takesIn V + if e = .taken then 1 else 0 := by
  cases e <;> simp [takesIn]
theorem Waits.takes {m : ℕ} {c : Plan κ S α} (h : Waits m c) {V : List (Input κ)} (hV : Opening (c.run V)) :
    m ≤ takesIn V := by
  induction h generalizing V with
  | zero => exact Nat.zero_le _
  | stop => rw [run_stop] at hV; exact hV.elim
  | step hc _ _ ih ih' =>
    cases V with
    | nil => exact absurd hV hc
    | cons e V =>
      rw [takesIn_cons]
      split_ifs with he
      · subst he; exact Nat.succ_le_succ (ih hV)
      · exact ih' e he hV
theorem Waits.deal {m r n : ℕ} {k : Plan κ S α} (h : Waits (m + 1) k) : Waits (m + 1) (.deal r n k) :=
  .step id (.stop _) fun e _ => by cases e <;> first | exact h | exact .stop _
theorem Waits.echo {m : ℕ} {k : Plan κ S α} (h : Waits (m + 1) k) : Waits (m + 1) (.echo k) :=
  .step id (.stop _) fun e _ => by cases e <;> first | exact h | exact .stop _
theorem Waits.take {m : ℕ} {k : Plan κ S α} (h : Waits m k) : Waits (m + 1) (.take k) :=
  .step id h fun e he => by cases e <;> first | exact absurd rfl he | exact .stop _
theorem Waits.shows {m : ℕ} {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, Waits (m + 1) (k o)) :
    Waits (m + 1) (.show v k) :=
  .step id (.stop _) fun e _ => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop _ | (split_ifs; exacts [h _, .stop _])

/-- The node, if it is a list, opens each value at degree `d`; and it is no sealed list. -/
def AtDegree (d : ℕ) : Plan κ S α → Prop | .list v _ => ∀ x ∈ v, x.2 = d | .sealed .. => False | _ => True
/-- Every node that the plan reaches meets `AtDegree d`. -/
inductive Always (d : ℕ) : Plan κ S α → Prop
  | stop : Always d .stop
  | step {c : Plan κ S α} : AtDegree d c → (∀ e, Always d (c.after e)) → Always d c
theorem Always.run {d : ℕ} {c : Plan κ S α} (h : Always d c) (V : List (Input κ)) : AtDegree d (c.run V) := by
  induction h generalizing V with
  | stop => rw [run_stop]; trivial
  | step hc _ ih =>
    cases V with
    | nil => exact hc
    | cons e V => exact ih e V
section
variable {d : ℕ}
theorem Always.pass (a : α) : Always d (.pass a : Plan κ S α) := .step trivial fun _ => .stop
theorem Always.deal {r n : ℕ} {k : Plan κ S α} (h : Always d k) : Always d (.deal r n k) :=
  .step trivial fun e => by cases e <;> first | exact h | exact .stop
theorem Always.echo {k : Plan κ S α} (h : Always d k) : Always d (.echo k) :=
  .step trivial fun e => by cases e <;> first | exact h | exact .stop
theorem Always.take {k : Plan κ S α} (h : Always d k) : Always d (.take k) :=
  .step trivial fun e => by cases e <;> first | exact h | exact .stop
theorem Always.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h : ∀ r, Always d (k r)) : Always d (.coin t k) :=
  .step trivial fun e => by cases e <;> first | exact h _ | exact .stop
theorem Always.shows {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, Always d (k o)) :
    Always d (.show v k) :=
  .step trivial fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem Always.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (hv : ∀ x ∈ v, x.2 = d) (h : ∀ ps, Always d (k ps)) :
    Always d (.list v k) :=
  .step hv fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
end
end Runs

section Batch
variable {S α β : Type} [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)

theorem thru_fold {T : Plan g.κ S α → Prop} (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) (hk : ∀ i r u v z, Thru T (k i r u v z)) :
    Thru T (fold g pub τ' f K lo a b i len u v z k) := by
  unfold fold coinPlan
  refine .shows fun o => .echo <| .list fun _ => .coin fun r => ?_
  split_ifs
  exacts [.stop, hk _ _ _ _ _]
theorem thru_folds {T : Plan g.κ S α → Prop} (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α)
    (hl : ∀ i F G H, Thru T (last i F G H)) (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) :
    Thru T (foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z with
  | zero => exact .stop
  | succ fuel ih =>
    unfold foldsTo
    split_ifs
    · exact thru_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ih _ _ _ _ _ _
    · exact thru_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hl _ _ _ _
theorem thru_check {T : Plan g.κ S α → Prop} (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    (hl : ∀ i F G H, T (lastOpen g n τ τ' i F G H k)) : Thru T (check g pub n τ τ' log k) := by
  simp only [check_to]
  unfold checkTo coinPlan
  dsimp only
  split_ifs
  · exact .stop
  · exact .deal <| .echo <| .take <| .echo <| .list fun _ => .coin fun _ =>
      thru_folds g pub _ _ (fun _ _ _ _ => .here (hl _ _ _ _)) _ _ _ _ _ _ _
theorem thru_plan {κ : ℕ} {T : Plan κ S β → Prop} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β)
    (hk : ∀ a log, Thru T (k a log)) (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) : Thru T (c.plan k log) := by
  induction c generalizing log with
  | ret a => exact hk a log
  | ask v c ih => exact .shows fun o => ih o _
theorem waits_plan {κ m : ℕ} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β)
    (hk : ∀ a log, Waits (m + 1) (k a log)) (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) :
    Waits (m + 1) (c.plan k log) := by
  induction c generalizing log with
  | ret a => exact hk a log
  | ask v c ih => exact .shows fun o => ih o _

theorem always_coinPlan (τ' : ℕ → S) (i : ℕ) (t : Tag) (k : Ext Fq → Plan g.κ S α) (hk : ∀ r, Always g.D₀ (k r)) :
    Always g.D₀ (coinPlan g τ' i t k) :=
  .list (fun x hx => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; rfl) fun _ => .coin hk
theorem always_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) (hk : ∀ i r u v z, Always g.D₀ (k i r u v z)) :
    Always g.D₀ (fold g pub τ' f K lo a b i len u v z k) := by
  unfold fold
  refine .shows fun o => .echo <| always_coinPlan g _ _ _ _ fun r => ?_
  split_ifs
  exacts [.stop, hk _ _ _ _ _]
theorem always_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α)
    (hl : ∀ i F G H, Always g.D₀ (last i F G H)) (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) :
    Always g.D₀ (foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z with
  | zero => exact .stop
  | succ fuel ih =>
    unfold foldsTo
    split_ifs
    · exact always_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ih _ _ _ _ _ _
    · exact always_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hl _ _ _ _
theorem always_check (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) (hk : Always g.D₀ k) :
    Always g.D₀ (check g pub n τ τ' log k) := by
  simp only [check_to]
  unfold checkTo
  dsimp only
  split_ifs
  · exact .stop
  · refine .deal <| .echo <| .take <| .echo <| always_coinPlan g _ _ _ _ fun _ =>
      always_folds g pub _ _ (fun _ _ _ _ => ?_) _ _ _ _ _ _ _
    refine .echo <| .coin fun δ => .list (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl) fun ps => ?_
    split_ifs
    exacts [.echo hk, .stop]
theorem always_plan {κ d : ℕ} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β)
    (hk : ∀ a log, Always d (k a log)) (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) : Always d (c.plan k log) := by
  induction c generalizing log with
  | ret a => exact hk a log
  | ask v c ih => exact .shows fun o => ih o _

/-- The only inputs that take the last opening to its pass. -/
theorem lastOpen_pass {n : ℕ} {τ τ' : ℕ → S} {i : ℕ} {F G H : Ext S} {a b : α} {V : List (Input g.κ)}
    (h : (lastOpen g n τ τ' i F G H (.pass a)).run V = .pass b) :
    a = b ∧ ∃ δ ps, V = [.echoed, .coin δ, .listed ps, .echoed] ∧
      (lastOpen g n τ τ' i F G H (.pass a)).run [.echoed, .coin δ, .listed ps] = .echo (.pass a) := by
  have stop : ∀ W : List (Input g.κ), (Plan.stop : Plan g.κ S α).run W ≠ .pass b := fun W => by rw [run_stop]; simp
  unfold lastOpen at h ⊢
  rcases V with _ | ⟨e₁, V⟩
  · cases h
  cases e₁ <;> try exact absurd h (stop V)
  rcases V with _ | ⟨e₂, V⟩
  · cases h
  cases e₂ <;> try exact absurd h (stop V)
  rename_i δ
  rcases V with _ | ⟨e₃, V⟩
  · cases h
  cases e₃ <;> try exact absurd h (stop V)
  rename_i ps
  simp only [run_cons, Plan.after] at h
  split_ifs at h with h1 h2
  · rcases V with _ | ⟨e₄, V⟩
    · cases h
    cases e₄ <;> try exact absurd h (stop V)
    obtain ⟨rfl, rfl⟩ := run_pass (V := V) h
    refine ⟨rfl, δ, ps, rfl, ?_⟩
    simp only [run_cons, Plan.after, if_pos h1, if_pos h2]
    rfl
  · exact absurd h (stop V)
  · exact absurd h (stop V)

variable (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α)
/-- **A passing run of a batch ends with the last opening**: after some inputs `V₀` the plan stands at the last opening, and the
rest is its echo, the degree test's coin, the list and the last echo. -/
theorem batch_pass {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    ∃ V₀ δ ps i F G H, V = V₀ ++ [.echoed, .coin δ, .listed ps, .echoed] ∧
      (batch g pub n nC τ τ' c).run V₀ = lastOpen g n τ τ' i F G H (.pass a) ∧
      (batch g pub n nC τ τ' c).run (V₀ ++ [.echoed, .coin δ, .listed ps]) = .echo (.pass a) := by
  have ht : Thru (fun x => ∃ i F G H a', x = lastOpen g n τ τ' i F G H (.pass a')) (batch g pub n nC τ τ' c) := by
    unfold batch
    split_ifs
    · exact .stop
    · exact .deal <| .take <| thru_plan _ (fun a' _ => thru_check g pub _ _ _ _ _ fun i F G H => ⟨i, F, G, H, a', rfl⟩) _ _
  obtain ⟨V₀, V₂, rfl, i, F, G, H, a', hx⟩ := ht.split h
  rw [run_append, hx] at h
  obtain ⟨rfl, δ, ps, rfl, he⟩ := lastOpen_pass g h
  exact ⟨V₀, δ, ps, i, F, G, H, rfl, hx, by rw [run_append, hx, he]⟩
/-- (S1) The last input of a passing run is the last echo. -/
theorem batch_pass_echo {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    ∃ V', V = V' ++ [.echoed] ∧ (batch g pub n nC τ τ' c).run V' = .echo (.pass a) := by
  obtain ⟨V₀, δ, ps, -, -, -, -, rfl, -, he⟩ := batch_pass g pub n nC τ τ' c h
  exact ⟨_, by simp, he⟩
/-- (S2) A passing run holds the degree test: its coin, and then the list of the last opening, whose last sixteen values are the
mask plus the combination of the program's `n` random sharings, just before the last echo. -/
theorem batch_pass_degree {V : List (Input g.κ)} {a : α} (h : (batch g pub n nC τ τ' c).run V = .pass a) :
    ∃ V₁ δ ps i, ∃ F G H : Ext S, V = V₁ ++ [.coin δ, .listed ps, .echoed] ∧
      (∃ k, (batch g pub n nC τ τ' c).run V₁ = .coin .degree k) ∧
      ∃ k, (batch g pub n nC τ τ' c).run (V₁ ++ [.coin δ]) =
        .list ((List.ofFn F ++ List.ofFn G ++ List.ofFn H ++ List.ofFn (combine (Ext.read τ' i) τ n δ)).map (·, g.D₀)) k := by
  obtain ⟨V₀, δ, ps, i, F, G, H, rfl, hx, -⟩ := batch_pass g pub n nC τ τ' c h
  refine ⟨V₀ ++ [.echoed], δ, ps, i, F, G, H, by simp, ?_, ?_⟩
  · rw [run_append, hx]; exact ⟨_, rfl⟩
  · rw [List.append_assoc, run_append, hx]; exact ⟨_, rfl⟩
/-- (S3) A list or a coin of a batch comes after both its takes, on any inputs. -/
theorem batch_takes {V : List (Input g.κ)} (h : Opening ((batch g pub n nC τ τ' c).run V)) : 2 ≤ takesIn V := by
  refine Waits.takes ?_ h
  unfold batch
  split_ifs
  · exact .stop _
  · refine .deal <| .take <| waits_plan _ (fun a log => ?_) _ _
    simp only [check_to]
    unfold checkTo
    dsimp only
    split_ifs
    · exact .stop _
    · exact .deal <| .echo <| .take <| .zero _
theorem batch_list_takes {V : List (Input g.κ)} {v : List (S × ℕ)} {k : List Fq[X] → Plan g.κ S α}
    (h : (batch g pub n nC τ τ' c).run V = .list v k) : 2 ≤ takesIn V :=
  batch_takes g pub n nC τ τ' c (by rw [h]; trivial)
theorem batch_coin_takes {V : List (Input g.κ)} {t : Tag} {k : Ext Fq → Plan g.κ S α}
    (h : (batch g pub n nC τ τ' c).run V = .coin t k) : 2 ≤ takesIn V :=
  batch_takes g pub n nC τ τ' c (by rw [h]; trivial)
theorem batch_atDegree (V : List (Input g.κ)) : AtDegree g.D₀ ((batch g pub n nC τ τ' c).run V) := by
  refine Always.run ?_ V
  unfold batch
  split_ifs
  · exact .stop
  · exact .deal <| .take <| always_plan _ (fun a _ => always_check g pub _ _ _ _ _ (.pass a)) _ _
/-- (S5) Every list of a batch opens each value at degree `D₀`, on any inputs. -/
theorem batch_list_degree {V : List (Input g.κ)} {v : List (S × ℕ)} {k : List Fq[X] → Plan g.κ S α}
    (h : (batch g pub n nC τ τ' c).run V = .list v k) : ∀ x ∈ v, x.2 = g.D₀ := by
  have := batch_atDegree g pub n nC τ τ' c V
  rwa [h] at this
/-- A batch has no sealed list. -/
theorem batch_not_sealed {V : List (Input g.κ)} {v : List (S × ℕ)} {k : List Fq[X] → Plan g.κ S α} :
    (batch g pub n nC τ τ' c).run V ≠ .sealed v k := fun h => by
  have := batch_atDegree g pub n nC τ τ' c V
  rwa [h] at this
end Batch
end GyreHelped.Engine.Shape
