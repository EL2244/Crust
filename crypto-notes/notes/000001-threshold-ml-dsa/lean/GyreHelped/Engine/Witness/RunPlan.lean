import GyreHelped.Engine.Proof.Check.Complete
import GyreHelped.Engine.Proof.Shape
/-! # Honest paths of a plan

In the clear on lanes, an honest path of a plan opens each show to its values, each list and sealed list to the polynomials of
degree below `κ` through its lanes, and reads one value `c₀` at every coin. `Ends c₀ c a` says that this path of the plan `c`
ends in a pass with `a`, and that each list on it may hold such polynomials. A batch within the caps ends so, with the result
of its circuit run in the clear, when `c₀` is off the nodes of the folds (`ends_batch`, from `Check.complete`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Function Common Polynomial
set_option linter.constructorNameAsVariable false

variable {κ : ℕ} {α β : Type}

/-- The honest path of the plan ends in a pass with the value. -/
inductive Ends (c₀ : Ext Fq) : Plan κ (Fin κ → Fq) α → α → Prop
  | pass (a : α) : Ends c₀ (.pass a) a
  | deal {r n : ℕ} {k : Plan κ (Fin κ → Fq) α} {a : α} : Ends c₀ k a → Ends c₀ (.deal r n k) a
  | shows {v : List (Show (Fin κ → Fq))} {k : List (Fin κ → Fq) → Plan κ (Fin κ → Fq) α} {a : α} :
      Ends c₀ (k (v.map Show.value)) a → Ends c₀ (.show v k) a
  | echo {k : Plan κ (Fin κ → Fq) α} {a : α} : Ends c₀ k a → Ends c₀ (.echo k) a
  | take {k : Plan κ (Fin κ → Fq) α} {a : α} : Ends c₀ k a → Ends c₀ (.take k) a
  | list {v : List ((Fin κ → Fq) × ℕ)} {k : List Fq[X] → Plan κ (Fin κ → Fq) α} {a : α} :
      (∀ y ∈ v, κ - 1 ≤ y.2) → Ends c₀ (k (lanePolys v)) a → Ends c₀ (.list v k) a
  | coin {t : Tag} {k : Ext Fq → Plan κ (Fin κ → Fq) α} {a : α} : Ends c₀ (k c₀) a → Ends c₀ (.coin t k) a
  | sealed {v : List ((Fin κ → Fq) × ℕ)} {k : List Fq[X] → Plan κ (Fin κ → Fq) α} {a : α} :
      (∀ y ∈ v, κ - 1 ≤ y.2) → Ends c₀ (k (lanePolys v)) a → Ends c₀ (.sealed v k) a

variable {c₀ : Ext Fq}

theorem Ends.bind {c : Plan κ (Fin κ → Fq) α} {a : α} (h : Ends c₀ c a) {k : α → Plan κ (Fin κ → Fq) β} {b : β}
    (hk : Ends c₀ (k a) b) : Ends c₀ (c.bind k) b := by
  induction h with
  | pass a => exact hk
  | deal _ ih => exact .deal (ih hk)
  | shows _ ih => exact .shows (ih hk)
  | echo _ ih => exact .echo (ih hk)
  | take _ ih => exact .take (ih hk)
  | list hv _ ih => exact .list hv (ih hk)
  | coin _ ih => exact .coin (ih hk)
  | sealed hv _ ih => exact .sealed hv (ih hk)

/-- The inputs of the honest path, to its pass or its stop. -/
def walk (c₀ : Ext Fq) : Plan κ (Fin κ → Fq) α → List (Input κ)
  | .deal _ _ k => .dealt :: walk c₀ k
  | .show v k => .shown (v.map Show.value) :: walk c₀ (k (v.map Show.value))
  | .echo k => .echoed :: walk c₀ k
  | .take k => .taken :: walk c₀ k
  | .list v k => .listed (lanePolys v) :: walk c₀ (k (lanePolys v))
  | .coin _ k => .coin c₀ :: walk c₀ (k c₀)
  | .sealed v k => .sealed (lanePolys v) :: walk c₀ (k (lanePolys v))
  | .pass _ => []
  | .stop => []

theorem lanePolys_length (v : List ((Fin κ → Fq) × ℕ)) : (lanePolys v).length = v.length := by simp [lanePolys]

theorem walk_honest (hκ : κ ≤ q) (c : Plan κ (Fin κ → Fq) α) : Honest c (walk c₀ c) := by
  induction c with
  | deal r n k ih => exact honest_cons trivial ih
  | «show» v k ih => exact honest_cons rfl (by simpa using ih _)
  | echo k ih => exact honest_cons trivial ih
  | take k ih => exact honest_cons trivial ih
  | list v k ih => exact honest_cons (lanesOf_lanePolys hκ v) (by simpa [lanePolys_length] using ih _)
  | coin t k ih => exact honest_cons trivial (ih _)
  | sealed v k ih => exact honest_cons (lanesOf_lanePolys hκ v) (by simpa [lanePolys_length] using ih _)
  | pass a => exact honest_nil _
  | stop => exact honest_nil _

theorem walk_coins (c : Plan κ (Fin κ → Fq) α) : ∀ r, Input.coin r ∈ walk c₀ c → r = c₀ := by
  induction c with
  | coin t k ih =>
    intro r hr
    rcases List.mem_cons.1 hr with h | h
    · exact Input.coin.inj h
    · exact ih _ r h
  | pass a => simp [walk]
  | stop => simp [walk]
  | deal r n k ih => simpa [walk] using ih
  | echo k ih => simpa [walk] using ih
  | take k ih => simpa [walk] using ih
  | «show» v k ih => simpa [walk] using ih _
  | list v k ih => simpa [walk] using ih _
  | sealed v k ih => simpa [walk] using ih _

theorem ends_of_walk {d : ℕ} (hd : κ - 1 ≤ d) (c : Plan κ (Fin κ → Fq) α) (hs : ¬ (c.run (walk c₀ c)).Stopped)
    (hv : ∀ V, Shape.AtDegree d (c.run V)) : ∃ a, Ends c₀ c a := by
  induction c with
  | pass a => exact ⟨a, .pass a⟩
  | stop => exact (hs trivial).elim
  | deal r n k ih => exact (ih hs fun V => hv (.dealt :: V)).imp fun _ => .deal
  | echo k ih => exact (ih hs fun V => hv (.echoed :: V)).imp fun _ => .echo
  | take k ih => exact (ih hs fun V => hv (.taken :: V)).imp fun _ => .take
  | coin t k ih => exact (ih c₀ hs fun V => hv (.coin c₀ :: V)).imp fun _ => .coin
  | «show» v k ih =>
    refine (ih (v.map Show.value) (by simpa [walk] using hs) fun V => ?_).imp fun _ => .shows
    simpa using hv (.shown (v.map Show.value) :: V)
  | list v k ih =>
    refine (ih (lanePolys v) (by simpa [walk, lanePolys_length] using hs) fun V => ?_).imp
      fun _ => .list fun y hy => (hv [] y hy).symm ▸ hd
    simpa [lanePolys_length] using hv (.listed (lanePolys v) :: V)
  | sealed v k ih => exact (hv []).elim

/-! ## The value of a batch -/

section Check
variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] (Fin g.κ → Fq)) {a : α}

theorem ends_coinPlan {τ' : ℕ → Fin g.κ → Fq} {i : ℕ} {t : Tag} {k : Ext Fq → Plan g.κ (Fin g.κ → Fq) α}
    (h : Ends c₀ (coinPlan g τ' i t k) a) : Ends c₀ (k c₀) a := by
  unfold coinPlan at h
  cases h with | list _ h => cases h with | coin h => exact h

theorem ends_ite {P : Prop} [Decidable P] {k : Plan κ (Fin κ → Fq) α} (h : Ends c₀ (if P then .stop else k) a) : Ends c₀ k a := by
  split_ifs at h
  · cases h
  · exact h

theorem ends_fold {τ' : ℕ → Fin g.κ → Fq} {f K lo : ℕ} {x y : Ext (Fin g.κ → Fq)} {i len : ℕ} {u v : ℕ → Ext (Fin g.κ → Fq)}
    {z : Ext (Fin g.κ → Fq)}
    {k : ℕ → Ext Fq → (ℕ → Ext (Fin g.κ → Fq)) → (ℕ → Ext (Fin g.κ → Fq)) → Ext (Fin g.κ → Fq) → Plan g.κ (Fin g.κ → Fq) α}
    (h : Ends c₀ (fold g pub τ' f K lo x y i len u v z k) a) : ∃ i' r F G H, Ends c₀ (k i' r F G H) a := by
  unfold fold at h
  cases h with | shows h =>
  cases h with | echo h =>
  exact ⟨_, _, _, _, _, ends_ite (ends_coinPlan g h)⟩

theorem ends_folds {τ' : ℕ → Fin g.κ → Fq}
    {last : ℕ → Ext (Fin g.κ → Fq) → Ext (Fin g.κ → Fq) → Ext (Fin g.κ → Fq) → Plan g.κ (Fin g.κ → Fq) α} :
    ∀ fuel f i len u v z, Ends c₀ (foldsTo g pub τ' last fuel f i len u v z) a → ∃ i F G H, Ends c₀ (last i F G H) a
  | 0, _, _, _, _, _, _, h => by cases h
  | fuel + 1, f, i, len, u, v, z, h => by
    simp only [foldsTo] at h
    split_ifs at h
    · obtain ⟨_, _, _, _, _, h⟩ := ends_fold g pub h
      exact ends_folds fuel _ _ _ _ _ _ h
    · obtain ⟨_, _, _, _, _, h⟩ := ends_fold g pub h
      exact ⟨_, _, _, _, h⟩

theorem ends_check {n : ℕ} {τ τ' : ℕ → Fin g.κ → Fq} {log : List (Show (Fin g.κ → Fq) × (Fin g.κ → Fq))}
    {k : Plan g.κ (Fin g.κ → Fq) α} (h : Ends c₀ (check g pub n τ τ' log k) a) : Ends c₀ k a := by
  simp only [check_to] at h
  unfold checkTo at h
  have h := ends_ite h
  cases h with | deal h =>
  cases h with | echo h =>
  cases h with | take h =>
  cases h with | echo h =>
  obtain ⟨i, F, G, H, h⟩ := ends_folds g pub _ _ _ _ _ _ _ (ends_coinPlan g h)
  unfold lastOpen at h
  cases h with | echo h =>
  cases h with | coin h =>
  cases h with | list _ h =>
  beta_reduce at h
  split_ifs at h
  · cases h with | echo h => exact h
  · cases h

theorem ends_circ {K : β → List (Show (Fin κ → Fq) × (Fin κ → Fq)) → Plan κ (Fin κ → Fq) α} :
    ∀ (c : Circ κ (Fin κ → Fq) β) log, Ends c₀ (c.plan K log) a → ∃ log', Ends c₀ (K c.run.2 log') a
  | .ret _, log, h => ⟨log, h⟩
  | .ask v c, log, h => by
    cases h with | shows h => exact ends_circ (c _) _ h

/-- **A batch ends.** Within the caps, with a coin off the nodes of the folds, the honest path of a batch ends in a pass with the
result of its circuit run in the clear. -/
theorem ends_batch (hκ : g.κ ≤ q) (hc : ∀ j : ℕ, j ≤ 32 → c₀ ≠ Ext.of (j : Fq)) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq)
    (c : Circ g.κ (Fin g.κ → Fq) α) (h0 : n + nC ≤ 2 ^ 24) (h1 : n + c.log.length ≤ 2 ^ 24)
    (h2 : (c.log.map (·.pairs.length)).sum ≤ 16 ^ 8) : Ends c₀ (batch g LinearMap.id n nC τ τ' c) c.run.2 := by
  have hs := (Check.complete g n nC τ τ' c h0 h1 h2).1 (walk c₀ _) (walk_honest hκ _)
    fun r hr => walk_coins _ r hr ▸ hc
  obtain ⟨a, ha⟩ := ends_of_walk (d := g.D₀) (by unfold Geometry.D₀; omega) _ hs (Shape.batch_atDegree g _ n nC τ τ' c)
  have ha' := ha
  unfold batch at ha'
  have ha' := ends_ite ha'
  cases ha' with | deal ha' =>
  cases ha' with | take ha' =>
  obtain ⟨log, h⟩ := ends_circ c _ ha'
  cases ends_check g _ h
  exact ha
end Check

/-- A coin off the nodes: `Z`, which is no element of `ℤ/q`. -/
def offNode : Ext Fq := fun k => if k = 1 then 1 else 0
theorem offNode_ne (j : ℕ) (_ : j ≤ 32) : offNode ≠ Ext.of (j : Fq) := fun h => by
  simpa [offNode, Ext.of] using congrFun h 1
end GyreHelped.Engine.Witness
