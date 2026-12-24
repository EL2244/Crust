import GyreHelped.Engine.Proof.Hide.Runs
/-! # Takes and covers along a check

The check takes its dealing once, before any of its shows, and takes nothing after. So at a show of the check the inputs
hold exactly one take, and the covers used are those since it. -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial

variable {κ : ℕ} {S α : Type}

theorem takeWhile_append_of_mem {A : Type} (p : A → Bool) (l₂ : List A) :
    ∀ l₁ : List A, (∃ x ∈ l₁, p x = false) → (l₁ ++ l₂).takeWhile p = l₁.takeWhile p
  | [], h => by simp at h
  | a :: l₁, h => by
    cases ha : p a with
    | false => simp [List.takeWhile_cons, ha]
    | true =>
      obtain ⟨x, hx, hpx⟩ := h
      have hx' : x ∈ l₁ := by
        rcases List.mem_cons.1 hx with rfl | hx'
        · rw [ha] at hpx; exact absurd hpx (by simp)
        · exact hx'
      simp [List.takeWhile_cons, ha, takeWhile_append_of_mem p l₂ l₁ ⟨x, hx', hpx⟩]

/-- After a take, the covers used are counted from that take on. -/
theorem coversUsed_append_of_taken (A B : List (Input κ)) (h : Input.taken ∈ B) : coversUsed (A ++ B) = coversUsed B := by
  unfold coversUsed
  rw [List.reverse_append, takeWhile_append_of_mem _ _ _ ⟨.taken, List.mem_reverse.2 h, rfl⟩]

theorem takesIn_append (A B : List (Input κ)) : takesIn (A ++ B) = takesIn A + takesIn B := by
  simp [takesIn]

/-- No take node is reachable from the plan: a take stops it wherever it stands. -/
inductive NoTake : Plan κ S α → Prop
  | stop : NoTake .stop
  | step {c : Plan κ S α} : c.after .taken = .stop → (∀ e, NoTake (c.after e)) → NoTake c

/-- Inputs along which a plan with no take node has not stopped hold no take. -/
theorem NoTake.takes {c : Plan κ S α} (h : NoTake c) {V : List (Input κ)} (hV : c.run V ≠ .stop) : takesIn V = 0 := by
  induction h generalizing V with
  | stop => exact absurd (Plan.run_stop V) hV
  | @step c hc _ ih =>
    cases V with
    | nil => rfl
    | cons e V =>
      have h' : (c.after e).run V ≠ .stop := hV
      have ht := ih e h'
      cases e with
      | taken => rw [hc] at h'; exact absurd (Plan.run_stop V) h'
      | _ => simpa [takesIn] using ht

theorem NoTake.pass (a : α) : NoTake (.pass a : Plan κ S α) :=
  .step rfl fun e => by cases e <;> exact .stop
theorem NoTake.echo {k : Plan κ S α} (h : NoTake k) : NoTake (.echo k) :=
  .step rfl fun e => by cases e <;> first | exact h | exact .stop
theorem NoTake.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h : ∀ r, NoTake (k r)) : NoTake (.coin t k) :=
  .step rfl fun e => by cases e <;> first | exact h _ | exact .stop
theorem NoTake.shows {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, NoTake (k o)) :
    NoTake (.show v k) :=
  .step rfl fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem NoTake.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, NoTake (k ps)) : NoTake (.list v k) :=
  .step rfl fun e => by
    cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)

theorem noTake_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) (hk : ∀ i r u v z, NoTake (k i r u v z)) :
    NoTake (fold g pub τ' f K lo a b i len u v z k) := by
  unfold fold coinPlan
  refine .shows fun o => .echo <| .list fun _ => .coin fun r => ?_
  split_ifs
  exacts [.stop, hk _ _ _ _ _]

theorem noTake_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) (hl : ∀ i F G H, NoTake (last i F G H))
    (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) : NoTake (foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z with
  | zero => exact .stop
  | succ fuel ih =>
    unfold foldsTo
    split_ifs
    · exact noTake_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ih _ _ _ _ _ _
    · exact noTake_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hl _ _ _ _

theorem noTake_lastOpen (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) (hk : NoTake k) :
    NoTake (lastOpen g n τ τ' i F G H k) := by
  unfold lastOpen
  refine .echo <| .coin fun δ => .list fun ps => ?_
  split_ifs
  exacts [.echo hk, .stop]

/-- A plan that deals, echoes and takes, and then takes no more, holds exactly one take in its inputs at each show. -/
theorem show_takes_of_noTake {r c : ℕ} {k₀ : Plan κ S α} (hk : NoTake k₀) {W : List (Input κ)} {v : List (Show S)}
    {k : List (Fin κ → Fq) → Plan κ S α} (h : (Plan.deal r c (.echo (.take k₀))).run W = .show v k) :
    takesIn W = 1 ∧ Input.taken ∈ W := by
  rcases W with _ | ⟨e₁, W⟩
  · cases h
  cases e₁ <;> simp only [Plan.run_cons, Plan.after, Plan.run_stop, reduceCtorEq] at h
  rcases W with _ | ⟨e₂, W⟩
  · cases h
  cases e₂ <;> simp only [Plan.run_cons, Plan.after, Plan.run_stop, reduceCtorEq] at h
  rcases W with _ | ⟨e₃, W⟩
  · cases h
  cases e₃ <;> simp only [Plan.run_cons, Plan.after, Plan.run_stop, reduceCtorEq] at h
  have h0 := hk.takes (V := W) (by rw [h]; simp)
  refine ⟨?_, by simp⟩
  simpa [takesIn] using h0

/-- At a show of the check, its inputs hold exactly one take. -/
theorem check_show_takes (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (a : α) {W : List (Input g.κ)}
    {v : List (Show S)} {k : List (Fin g.κ → Fq) → Plan g.κ S α} (h : (check g pub n τ τ' log (.pass a)).run W = .show v k) :
    takesIn W = 1 ∧ Input.taken ∈ W := by
  simp only [check_to] at h
  unfold checkTo at h
  dsimp only at h
  split_ifs at h
  · rw [Plan.run_stop] at h; cases h
  · refine show_takes_of_noTake ?_ h
    unfold coinPlan
    exact .echo <| .list fun _ => .coin fun _ =>
      noTake_folds g pub _ _ (fun _ _ _ _ => noTake_lastOpen g _ _ _ _ _ _ _ _ (.pass a)) _ _ _ _ _ _ _

end GyreHelped.Engine.Hide
