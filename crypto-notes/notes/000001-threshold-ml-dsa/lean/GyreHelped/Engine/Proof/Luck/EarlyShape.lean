import GyreHelped.Engine.Proof.Luck.Path
import GyreHelped.Engine.Statement.Game
/-! # What comes before a coin

Every coin of a batch or of a key generation follows an echo and a list, the coin's opening; the degree test's coin follows the
last fold's opening, its coin and one more echo. Before that first echo comes the lanes of a round of shows, a take, or a coin
with the list after it (the last opening of batch 1, before the coin of the test of form). -/
noncomputable section
namespace GyreHelped.Engine.Luck
open Classical Common Polynomial

variable {κ : ℕ} {S α β : Type}

/-- What comes before the echo that frees a coin's opening: the lanes of shows, a take, or a coin and a list. -/
def Head (W : List (Input κ)) : Prop :=
  (∃ W₁ o, W = W₁ ++ [.shown o]) ∨ (∃ W₁, W = W₁ ++ [.taken]) ∨ ∃ W₁ δ l, W = W₁ ++ [.coin δ, .listed l]
/-- What follows the opening before a coin of the tag: nothing, or for the degree test a coin and an echo. -/
def Tail (t : Tag) (U : List (Input κ)) : Prop := if t = .degree then ∃ ρ, U = [.coin ρ, .echoed] else U = []
/-- The inputs before a coin of the tag. -/
def Pre (V : List (Input κ)) (t : Tag) : Prop := ∃ W ps U, Head W ∧ V = W ++ [.echoed, .listed ps] ++ U ∧ Tail t U

/-- After the inputs `W`, every coin of the plan is led as `Pre` says, and each pass meets `Q`. -/
def Led (Q : α → List (Input κ) → Prop) : Plan κ S α → List (Input κ) → Prop
  | .deal _ _ k, W => Led Q k (W ++ [.dealt])
  | .show _ k, W => ∀ o, Led Q (k o) (W ++ [.shown o])
  | .echo k, W => Led Q k (W ++ [.echoed])
  | .take k, W => Led Q k (W ++ [.taken])
  | .list _ k, W => ∀ ps, Led Q (k ps) (W ++ [.listed ps])
  | .coin t k, W => Pre W t ∧ ∀ r, Led Q (k r) (W ++ [.coin r])
  | .sealed _ k, W => ∀ ps, Led Q (k ps) (W ++ [.sealed ps])
  | .pass a, W => Q a W
  | .stop, _ => True

variable {Q : α → List (Input κ) → Prop}
theorem Led.after {c : Plan κ S α} {W : List (Input κ)} (h : Led Q c W) (e : Input κ) : Led Q (c.after e) (W ++ [e]) := by
  cases c <;> cases e <;> simp only [Plan.after] <;> first
    | exact trivial | exact h | exact h.2 _ | (split_ifs; exacts [h _, trivial])
theorem Led.run {c : Plan κ S α} {W : List (Input κ)} (h : Led Q c W) (V : List (Input κ)) : Led Q (c.run V) (W ++ V) := by
  induction V generalizing c W with
  | nil => simpa using h
  | cons e V ih => simpa using ih (h.after e)
theorem Led.pre {c : Plan κ S α} (h : Led Q c []) {V : List (Input κ)} {t : Tag} {k : Ext Fq → Plan κ S α}
    (hV : c.run V = .coin t k) : Pre V t := by
  have := h.run V
  rw [hV] at this
  simpa using this.1
theorem Led.bind {Q' : β → List (Input κ) → Prop} {k : α → Plan κ S β} (hk : ∀ a W, Q a W → Led Q' (k a) W)
    {c : Plan κ S α} {W : List (Input κ)} (h : Led Q c W) : Led Q' (c.bind k) W := by
  induction c generalizing W with
  | deal _ _ _ ih => exact ih h
  | «show» _ _ ih => exact fun o => ih o (h o)
  | echo _ ih => exact ih h
  | take _ ih => exact ih h
  | list _ _ ih => exact fun ps => ih ps (h ps)
  | coin _ _ ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | sealed _ _ ih => exact fun ps => ih ps (h ps)
  | pass a => exact hk a W h
  | stop => trivial
theorem led_ite {c : Prop} [Decidable c] {k : Plan κ S α} {W : List (Input κ)} (h : Led Q k W) :
    Led Q (if c then .stop else k) W := by split_ifs; exacts [trivial, h]
theorem led_ite' {c : Prop} [Decidable c] {k : Plan κ S α} {W : List (Input κ)} (h : Led Q k W) :
    Led Q (if c then k else .stop) W := by split_ifs; exacts [h, trivial]

section Batch
variable [AddCommGroup S] [Module Fq S] (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) {Q : α → List (Input g.κ) → Prop}
/-- After a fold's coin. -/
def Folded (W : List (Input κ)) : Prop := ∃ W₁ o ps ρ, W = W₁ ++ [.shown o, .echoed, .listed ps, .coin ρ]
/-- After the last echo of a batch. -/
def Closed (W : List (Input κ)) : Prop := ∃ W₁ δ l, W = W₁ ++ [.coin δ, .listed l, .echoed]

theorem led_fold (τ' : ℕ → S) (f K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α)
    (hk : ∀ i r F G H W, Folded W → Led Q (k i r F G H) W) (W : List (Input g.κ)) :
    Led Q (fold g pub τ' f K lo a b i len u v z k) W := fun o ps =>
  ⟨⟨W ++ [.shown o], ps, [], .inl ⟨W, o, rfl⟩, by simp, by simp [Tail]⟩,
    fun r => led_ite (hk _ _ _ _ _ _ ⟨W, o, ps, r, by simp⟩)⟩
theorem led_folds (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α)
    (hl : ∀ i F G H W, Folded W → Led Q (last i F G H) W) :
    ∀ fuel f i len u v z W, Led Q (foldsTo g pub τ' last fuel f i len u v z) W
  | 0, _, _, _, _, _, _, _ => trivial
  | fuel + 1, f, i, len, u, v, z, W => by
    simp only [foldsTo]
    split_ifs
    · exact led_fold g pub τ' _ _ _ _ _ _ _ _ _ _ _ (fun i' _ F G H W' _ => led_folds τ' last hl fuel _ _ _ _ _ _ W') W
    · exact led_fold g pub τ' _ _ _ _ _ _ _ _ _ _ _ (fun i' _ F G H W' hW => hl _ _ _ _ W' hW) W
theorem led_lastOpen (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) (hk : ∀ W, Closed W → Led Q k W)
    {W : List (Input g.κ)} (hW : Folded W) : Led Q (lastOpen g n τ τ' i F G H k) W := by
  obtain ⟨W₁, o, ps, ρ, rfl⟩ := hW
  exact ⟨⟨W₁ ++ [.shown o], ps, [.coin ρ, .echoed], .inl ⟨W₁, o, rfl⟩, by simp, by simp [Tail]⟩,
    fun δ l => led_ite' (hk _ ⟨W₁ ++ [.shown o, .echoed, .listed ps, .coin ρ, .echoed], δ, l, by simp⟩)⟩
theorem led_check (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α)
    (hk : ∀ W, Closed W → Led Q k W) (W : List (Input g.κ)) : Led Q (check g pub n τ τ' log k) W := by
  rw [check_to]
  exact led_ite fun ps => ⟨⟨W ++ [.dealt, .echoed, .taken], ps, [], .inr (.inl ⟨W ++ [.dealt, .echoed], by simp⟩), by simp,
    by simp [Tail]⟩, fun _ => led_folds g pub τ' _ (fun i F G H _ hW => led_lastOpen g n τ τ' i F G H k hk hW) _ _ _ _ _ _ _ _⟩
theorem led_circ {κ : ℕ} {Q : β → List (Input κ) → Prop} (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β)
    (hk : ∀ a log W, Led Q (k a log) W) : ∀ (c : Circ κ S α) log W, Led Q (c.plan k log) W
  | .ret a, log, W => hk a log W
  | .ask _ c, _, _ => fun o => led_circ k hk (c o) _ _
theorem led_batch (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) (W : List (Input g.κ)) :
    Led (fun _ => Closed) (batch g pub n nC τ τ' c) W :=
  led_ite (led_circ _ (fun a log W => led_check (Q := fun _ => Closed) g pub n τ τ' log (.pass a) (fun _ h => h) W) c _ _)
end Batch

section Key
variable [AddCommGroup S] [Module Fq S] {L : Layer.LockField} (sl : Key.Slots L) (N M h : ℕ) (levels : List ℕ)
  (expandA : Rho → Mat) (pub : (Fin 1 → Fq) →ₗ[Fq] S) (F : Key.Forms S N M L.ℓ sl.d)
theorem led_rest (τ₂ τ₂' : ℕ → S) (o : Option (Key.Out1 S)) {W : List (Input 1)} (hW : Closed W) :
    Led (fun _ _ => True) (Key.rest sl N M h levels expandA pub F τ₂ τ₂' o) W := by
  obtain ⟨W₁, δ, l, rfl⟩ := hW
  cases o with
  | none => trivial
  | some o =>
    refine fun ps => ⟨⟨W₁ ++ [.coin δ, .listed l], ps, [], .inr (.inr ⟨W₁, δ, l, rfl⟩), by simp, by simp [Tail]⟩,
      fun r ps' => led_ite' fun pr => led_ite' fun pt => ?_⟩
    refine Led.bind (Q := fun _ => Closed) (fun _ _ _ => ?_) (led_batch (Key.geo M h) pub _ _ _ _ _ _)
    exact trivial
theorem led_key (τ₁ τ₁' τ₂ τ₂' : ℕ → S) (W : List (Input 1)) :
    Led (fun _ _ => True) (Key.plan sl N M h levels expandA pub F τ₁ τ₁' τ₂ τ₂') W :=
  Led.bind (fun o _ hW => led_rest sl N M h levels expandA pub F τ₂ τ₂' o hW) (led_batch (Key.geo M h) pub _ _ _ _ _ _)
end Key

section Procs
variable {p : Setup} {L : Layer.LockField} (expandA : Rho → Mat) (sl : Key.Slots L) (ω : Table p L)
/-- The inputs before a coin of a signing batch. -/
theorem signAt_pre (x : Proc p p.κ) {V : List (Input p.κ)} {t : Tag} {k} (h : x.signAt expandA ω V = .coin t k) : Pre V t := by
  refine Led.pre (Q := fun _ => Closed) (c := x.signPlan expandA ω V) ?_ h
  unfold Proc.signPlan
  split
  · dsimp only
    generalize x.task.val * Circuit.size p.κ = n
    generalize x.task.val * Circuit.shows p.κ = nC
    exact led_batch p.toGeometry _ n nC _ _ _ _
  · trivial
/-- The inputs before a coin of a key generation. -/
theorem keyAt_pre (x : Proc p 1) {V : List (Input 1)} {t : Tag} {k} (h : x.keyAt expandA sl ω V = .coin t k) : Pre V t := by
  refine Led.pre (Q := fun _ _ => True) (c := x.keyPlan expandA sl ω V) ?_ h
  unfold Proc.keyPlan
  split
  · exact led_key sl _ _ _ _ expandA _ _ _ _ _ _ _
  · trivial
end Procs
end GyreHelped.Engine.Luck
