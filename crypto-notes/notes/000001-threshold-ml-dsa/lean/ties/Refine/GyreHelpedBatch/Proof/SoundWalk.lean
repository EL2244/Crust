import Refine.GyreHelpedBatch.Statement.Sound
import GyreHelped.Engine.Proof.Shape
import GyreHelped.Engine.Proof.PlanMap
/-! # Views as walks on a skeleton

The shape of a plan, the name of the batch and the broadcasts fix a helper's view up to its length, and the stage of an echo
fixes the length. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Classical Finset Function Common Polynomial Refine.GyreHelped _root_.GyreHelped.Engine
open List (ofFn)

/-! ## What follows an echo -/

section Shape
variable {κ : ℕ} {S α β : Type}
/-- After an echo comes a list, the pass, a coin and a list, or a take, an echo and a list. -/
def EchoOk : Plan κ S α → Prop
  | .echo k => (∃ v k', k = .list v k') ∨ (∃ a, k = .pass a) ∨ (∃ t k', k = .coin t k' ∧ ∀ r, ∃ v k'', k' r = .list v k'') ∨
      ∃ v k', k = .take (.echo (.list v k'))
  | _ => True
inductive Ever : Plan κ S α → Prop
  | stop : Ever .stop
  | step {c : Plan κ S α} : EchoOk c → (∀ e, Ever (c.after e)) → Ever c
theorem Ever.run {c : Plan κ S α} (h : Ever c) (V : List (Input κ)) : EchoOk (c.run V) := by
  induction h generalizing V with
  | stop => rw [Shape.run_stop]; trivial
  | step hc _ ih => cases V with
    | nil => exact hc
    | cons e V => exact ih e V
theorem Ever.pass (a : α) : Ever (.pass a : Plan κ S α) := .step trivial fun _ => .stop
theorem Ever.deal {r n : ℕ} {k : Plan κ S α} (h : Ever k) : Ever (.deal r n k) :=
  .step trivial fun e => by cases e <;> first | exact h | exact .stop
theorem Ever.echo {k : Plan κ S α} (h0 : EchoOk (.echo k)) (h : Ever k) : Ever (.echo k) :=
  .step h0 fun e => by cases e <;> first | exact h | exact .stop
theorem Ever.take {k : Plan κ S α} (h : Ever k) : Ever (.take k) :=
  .step trivial fun e => by cases e <;> first | exact h | exact .stop
theorem Ever.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h : ∀ r, Ever (k r)) : Ever (.coin t k) :=
  .step trivial fun e => by cases e <;> first | exact h _ | exact .stop
theorem Ever.shows {v : List (Show S)} {k : List (Fin κ → Fq) → Plan κ S α} (h : ∀ o, Ever (k o)) : Ever (.show v k) :=
  .step trivial fun e => by cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])
theorem Ever.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, Ever (k ps)) : Ever (.list v k) :=
  .step trivial fun e => by cases e <;> simp only [Plan.after] <;> first | exact .stop | (split_ifs; exacts [h _, .stop])

variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S)
theorem ever_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α) (hk : ∀ i r u v z, Ever (k i r u v z)) :
    Ever (GyreHelped.Engine.fold g pub τ' f K lo a b i len u v z k) := by
  unfold GyreHelped.Engine.fold coinPlan
  refine .shows fun o => .echo (.inl ⟨_, _, rfl⟩) <| .list fun _ => .coin fun r => ?_
  split_ifs
  exacts [.stop, hk _ _ _ _ _]
theorem ever_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α) (hl : ∀ i F G H, Ever (last i F G H))
    (fuel f i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) : Ever (foldsTo g pub τ' last fuel f i len u v z) := by
  induction fuel generalizing f i len u v z with
  | zero => exact .stop
  | succ fuel ih =>
    unfold foldsTo
    split_ifs
    · exact ever_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => ih _ _ _ _ _ _
    · exact ever_fold g pub _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => hl _ _ _ _
theorem ever_check (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (a : α) : Ever (check g pub n τ τ' log (.pass a)) := by
  simp only [check_to]
  unfold checkTo coinPlan
  dsimp only
  split_ifs
  · exact .stop
  · refine .deal <| .echo (.inr (.inr (.inr ⟨_, _, rfl⟩))) <| .take <| .echo (.inl ⟨_, _, rfl⟩) <| .list fun _ => .coin fun _ =>
      ever_folds g pub _ _ (fun _ _ _ _ => ?_) _ _ _ _ _ _ _
    refine .echo (.inr (.inr (.inl ⟨_, _, rfl, fun _ => ⟨_, _, rfl⟩⟩))) <| .coin fun δ => .list fun ps => ?_
    split_ifs
    exacts [.echo (.inr (.inl ⟨_, rfl⟩)) (.pass a), .stop]
omit [AddCommGroup S] [Module Fq S] in
theorem ever_plan (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) (hk : ∀ a log, Ever (k a log)) (c : Circ κ S α)
    (log : List (Show S × (Fin κ → Fq))) : Ever (c.plan k log) := by
  induction c generalizing log with
  | ret a => exact hk a log
  | ask v c ih => exact .shows fun o => ih o _
theorem ever_batch (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) : Ever (batch g pub n nC τ τ' c) := by
  unfold batch
  split_ifs
  · exact .stop
  · exact .deal <| .take <| ever_plan _ (fun a _ => ever_check g pub _ _ _ _ a) _ _
end Shape

/-! ## Walks -/

variable (O : Oracles) {g : Geometry} {S S' α β : Type} (K : Plan g.κ S β)
def nextDg (d b : Bytes) : Bytes := ofFn (O.digest (label "common") [d, b])
def coinAt (d : Bytes) (V : List (Input g.κ)) : Tag → Ext Fq := (⟨.running, [], d, V, [], [], 0⟩ : Helper g).coin O
theorem coin_eq (y : Helper g) (t : Tag) : y.coin O t = coinAt O y.dg y.view t := by cases t <;> rfl
/-- A view, a digest and the broadcasts that are left. -/
abbrev Spot (g : Geometry) := List (Input g.κ) × Bytes × List Bytes
def walk (s : Spot g) : Spot g := match K.run s.1, s.2.2 with
  | .deal .., _ => (s.1 ++ [.dealt], s.2)
  | .take _, _ => (s.1 ++ [.taken], s.2)
  | .echo _, _ => (s.1 ++ [.echoed], s.2)
  | .coin t _, _ => (s.1 ++ [.coin (coinAt O s.2.1 s.1 t)], s.2)
  | .show v _, b :: r => match readLanes g.κ v.length b with
    | some o => (s.1 ++ [.shown o], nextDg O s.2.1 b, r)
    | none => s
  | .list v _, b :: r => match readLists g.M v.length b with
    | some L => (s.1 ++ [.listed (polysOf g.M v.length L)], nextDg O s.2.1 b, r)
    | none => s
  | _, _ => s
/-- From the view `V` and digest `d`, the broadcasts `bs` lead to `V'` and `d'`. -/
def Treks (V : List (Input g.κ)) (d : Bytes) (bs : List Bytes) (V' : List (Input g.κ)) (d' : Bytes) : Prop :=
  ∃ n, V'.length = V.length + n ∧ ∀ r, (walk O K)^[n] (V, d, bs ++ r) = (V', d', r)
variable {O K} {V V' V'' : List (Input g.κ)} {d d' d'' b : Bytes} {bs bs' r : List Bytes}
theorem Treks.refl : Treks O K V d [] V d := ⟨0, rfl, fun _ => rfl⟩
theorem Treks.trans (h : Treks O K V d bs V' d') (h' : Treks O K V' d' bs' V'' d'') : Treks O K V d (bs ++ bs') V'' d'' := by
  obtain ⟨n, e, h⟩ := h
  obtain ⟨m, e', h'⟩ := h'
  exact ⟨m + n, by omega, fun r => by rw [iterate_add_apply, List.append_assoc, h, h']⟩
theorem walk_deal {a c k} (h : K.run V = .deal a c k) : walk O K (V, d, r) = (V ++ [.dealt], d, r) := by simp only [walk, h]
theorem walk_take {k} (h : K.run V = .take k) : walk O K (V, d, r) = (V ++ [.taken], d, r) := by simp only [walk, h]
theorem walk_echo {k} (h : K.run V = .echo k) : walk O K (V, d, r) = (V ++ [.echoed], d, r) := by simp only [walk, h]
theorem walk_coin {t k} (h : K.run V = .coin t k) : walk O K (V, d, r) = (V ++ [.coin (coinAt O d V t)], d, r) := by
  simp only [walk, h]
theorem walk_list_nil {v k} (h : K.run V = .list v k) : walk O K (V, d, []) = (V, d, []) := by simp only [walk, h]
theorem walk_pass {a} (h : K.run V = .pass a) : walk O K (V, d, r) = (V, d, r) := by simp only [walk, h]
theorem Treks.one {e} (h : ∀ r, walk O K (V, d, bs ++ r) = (V ++ [e], d', r)) : Treks O K V d bs (V ++ [e]) d' := ⟨1, by simp, h⟩
theorem Treks.shown {v k o} (h : K.run V = .show v k) (ho : readLanes g.κ v.length b = some o) :
    Treks O K V d [b] (V ++ [.shown o]) (nextDg O d b) := .one fun r => by simp only [walk, h, List.singleton_append, ho]
theorem Treks.listed {v k L} (h : K.run V = .list v k) (ho : readLists g.M v.length b = some L) :
    Treks O K V d [b] (V ++ [.listed (polysOf g.M v.length L)]) (nextDg O d b) :=
  .one fun r => by simp only [walk, h, List.singleton_append, ho]

/-- Two views after the same broadcasts lie on one walk. -/
theorem Treks.along (h : Treks O K [] d bs V d') (h' : Treks O K [] d bs V' d'') (hl : V.length ≤ V'.length) :
    ∃ m, (walk O K)^[m] (V, d', []) = (V', d'', []) := by
  obtain ⟨n, e, h⟩ := h
  obtain ⟨m, e', h'⟩ := h'
  simp only [List.length_nil, zero_add] at e e'
  exact ⟨m - n, by rw [← h, ← iterate_add_apply, Nat.sub_add_cancel (by omega), h']⟩

def echoes (V : List (Input g.κ)) : ℕ := V.countP (· matches .echoed)
/-- The stage of an echo on any plan. -/
def stg (V : List (Input g.κ)) : Plan g.κ S β → ℕ
  | .echo (.take _) => 0
  | .echo (.pass _) => 2 ^ 32 - 1
  | .echo (.coin ..) => 2 ^ 32 - 2
  | _ => if echoes V = 1 then 2 ^ 32 - 3 else echoes V - 1
theorem stg_map (y : Helper g) (f : Fq → S) (h : α → β) (k : Plan g.κ Fq α) :
    y.echoStage (.echo k) = stg y.view (.echo (k.map f h)) := by cases k <;> rfl

theorem run_snoc (e : Input g.κ) : K.run (V ++ [e]) = (K.run V).after e := Shape.run_append K V [e]
/-- With no broadcast between them, two echoes of one stage stand at one view. -/
theorem echo_unique {m k k'} (hw : (walk O K)^[m] (V, d, []) = (V', d', [])) (h : K.run V = .echo k) (h' : K.run V' = .echo k')
    (hs : stg V (.echo k) = stg V' (.echo k')) (ok : EchoOk (K.run V)) : V = V' := by
  have stuck {W : List (Input g.κ)} {m} (hW : walk O K (W, d, []) = (W, d, [])) (hm : (walk O K)^[m] (W, d, []) = (V', d', [])) :
      K.run W = .echo k' := by
    rw [iterate_fixed hW] at hm
    rw [(Prod.mk.inj hm).1, h']
  rcases m with _ | m
  · exact (Prod.mk.inj hw).1
  exfalso
  rw [iterate_succ_apply, walk_echo h] at hw
  have h1 : K.run (V ++ [.echoed]) = k := by rw [run_snoc, h]; rfl
  rw [h] at ok
  rcases ok with ⟨v, c, rfl⟩ | ⟨a, rfl⟩ | ⟨t, c, rfl, hc⟩ | ⟨v, c, rfl⟩
  · cases h1.symm.trans (stuck (walk_list_nil h1) hw)
  · cases h1.symm.trans (stuck (walk_pass h1) hw)
  · rcases m with _ | m
    · rw [← (Prod.mk.inj hw).1, h1] at h'; cases h'
    rw [iterate_succ_apply, walk_coin h1] at hw
    obtain ⟨v, c', hc⟩ := hc (coinAt O d (V ++ [.echoed]) t)
    have h2 : K.run (V ++ [.echoed] ++ [.coin (coinAt O d (V ++ [.echoed]) t)]) = .list v c' := by rw [run_snoc, h1, ← hc]; rfl
    cases h2.symm.trans (stuck (walk_list_nil h2) hw)
  · rcases m with _ | m
    · rw [← (Prod.mk.inj hw).1, h1] at h'; cases h'
    rw [iterate_succ_apply, walk_take h1] at hw
    have h2 : K.run (V ++ [.echoed] ++ [.taken]) = .echo (.list v c) := by rw [run_snoc, h1]; rfl
    rcases m with _ | m
    · obtain rfl : V ++ [.echoed] ++ [.taken] = V' := (Prod.mk.inj hw).1
      obtain rfl : .list v c = k' := Plan.echo.inj (h2.symm.trans h')
      have e : 1 ≤ echoes (V ++ [.echoed] ++ [.taken]) := by simp [echoes, List.countP_append]
      simp only [stg] at hs
      split_ifs at hs <;> omega
    rw [iterate_succ_apply, walk_echo h2] at hw
    have h3 : K.run (V ++ [.echoed] ++ [.taken] ++ [.echoed]) = .list v c := by rw [run_snoc, h2]; rfl
    cases h3.symm.trans (stuck (walk_list_nil h3) hw)
/-- From the last echo a walk goes no further than the pass. -/
theorem Treks.last {a} (hw : Treks O K V d bs V' d') (h : K.run V = .echo (.pass a)) : V' = V ∨ V' = V ++ [.echoed] := by
  obtain ⟨m, -, hw⟩ := hw
  have hw := hw []
  rcases m with _ | m
  · exact .inl (Prod.mk.inj hw).1.symm
  rw [iterate_succ_apply, walk_echo h, iterate_fixed (walk_pass (a := a) (by rw [run_snoc, h]; rfl))] at hw
  exact .inr (Prod.mk.inj hw).1.symm

/-! ## Chains of digests -/

/-- The digest `d` after the broadcasts `bs`, from a name of a batch, on inputs that `H` lists. -/
inductive Chain (O : Oracles) (H : Bytes × List Bytes → Prop) : List Bytes → Bytes → Prop
  | start {x : List Bytes} : H (label "batch", x) → Chain O H [] (ofFn (O.digest (label "batch") x))
  | next {bs : List Bytes} {d b : Bytes} : Chain O H bs d → H (label "common", [d, b]) → Chain O H (bs ++ [b]) (nextDg O d b)
theorem Chain.unique {H : Bytes × List Bytes → Prop} (hH : ∀ x y, H x → H y → O.digest x.1 x.2 = O.digest y.1 y.2 → x = y) (h : Chain O H bs d)
    (h' : Chain O H bs' d') (e : d = d') : bs = bs' := by
  have ne : label "batch" ≠ label "common" := by decide
  induction h generalizing bs' d' with
  | start hx => cases h' with
    | start _ => rfl
    | next _ hy => exact absurd (Prod.mk.inj (hH _ _ hx hy (List.ofFn_injective e))).1 ne
  | next _ hx ih => cases h' with
    | start hy => exact absurd (Prod.mk.inj (hH _ _ hy hx (List.ofFn_injective e.symm))).1 ne
    | next c hy =>
      have := (Prod.mk.inj (hH _ _ hx hy (List.ofFn_injective e))).2
      simp only [List.cons.injEq, and_true] at this
      rw [ih c this.1, this.2]
end Refine.GyreHelpedBatch
