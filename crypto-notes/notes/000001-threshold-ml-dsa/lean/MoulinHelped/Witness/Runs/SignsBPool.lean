import MoulinHelped.Witness.Runs.ReadyAll
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def DoneAll (P : β → Prop) : PartySteps G O Q R β → Prop
  | .done b => P b
  | .fail => True
  | .send _ k => ∀ r l, DoneAll P (k r l)
  | .ask _ k => ∀ y, DoneAll P (k y)

theorem DoneAll.bind {P : β → Prop} (p : PartySteps G O Q R α) {f : α → PartySteps G O Q R β} (hf : ∀ a, DoneAll P (f a)) :
    DoneAll P (p.bind f) := by
  induction p with
  | done a => exact hf a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l
  | ask x k ih => exact fun y => ih y

theorem DoneAll.bind' {P : β → Prop} {P' : α → Prop} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (hp : DoneAll P' p)
    (hf : ∀ a, P' a → DoneAll P (f a)) : DoneAll P (p.bind f) := by
  induction p with
  | done a => exact hf a hp
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (hp r l)
  | ask x k ih => exact fun y => ih y (hp y)

theorem DoneAll.served (g : Oracles) {P : β → Prop} : ∀ p : PostCommit G β, DoneAll P p → DoneAll P (servedLog g p).2
  | .ask (.matrix rho) k, h => DoneAll.served g (k (g (Ora.a rho))) (h _)
  | .ask (.weights rid ω) k, h => DoneAll.served g (k (g (Ora.tie rid ω))) (h _)
  | .ask (.store _ _) k, h => DoneAll.served g (k ()) (h _)
  | .ask (.report _) k, h => DoneAll.served g (k ()) (h _)
  | .ask (.spend _ _ _) _, h => h
  | .ask (.offsets _ _ _ _) _, h => h
  | .done _, h => h
  | .fail, h => h
  | .send _ _, h => h

variable (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem DoneAll.late_at {P : Option ReadyBatch → Prop} (h : ∀ j, DoneAll P (q₀ j)) : ∀ n j, DoneAll P (lateAt g t S own q₀ n j).2
  | 0, j => DoneAll.served g _ (h j)
  | n + 1, j => by
    have ih := DoneAll.late_at h n j
    show DoneAll P (match (lateAt g t S own q₀ n j).2 with
      | PartySteps.send _ k => servedLog g (k (lateView t S own fun i => (lateAt g t S own q₀ n i).2).broadcast
          (lateGot t S own (fun i => (lateAt g t S own q₀ n i).2) j))
      | p => ([], p)).2
    generalize (lateAt g t S own q₀ n j).2 = q at ih ⊢
    cases q with
    | send f k => exact DoneAll.served g _ (ih _ _)
    | done b => exact ih
    | fail => exact ih
    | ask x k => exact ih

theorem loading_key (j : Party G) (key : KeyInfo) (word : MoulinMajority.Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    DoneAll (fun b => ∀ p, b = some p → p.key = key) (some <$> openMaskedKey t j key word told : PostCommit G (Option ReadyBatch)) := by
  show DoneAll _ ((openMaskedKey t j key word told).bind _)
  refine DoneAll.bind' (P' := fun b : ReadyBatch => b.key = key) ?_ fun b hb p hp => by cases hp; exact hb
  unfold openMaskedKey
  refine DoneAll.bind _ fun x => ?_
  obtain ⟨d, _⟩ := x
  exact fun _ => rfl

theorem pool_key (g : Oracles) (key : KeyInfo) (T' : Table (trio 1)) (δ' : Row → ℕ → Pair) (r' : ℕ → Broadcast (trio 1)) (N' : ℕ)
    (κ' : Party (trio 1) → PrepResult (trio 1)) (P : List (SessionId (trio 1) × (Party (trio 1) → OutputShares))) (s₀ : State (trio 1)) (M' : ℕ)
    (j : Party (trio 1)) (p : ReadyBatch)
    (h : lq g (tb key) univ (keepB T' δ' r' univ key 4 P (N' - 1) κ' s₀)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j) M' j = .done (some p)) : p.key = key := by
  have hd := DoneAll.late_at g (tb key) univ (keepB T' δ' r' univ key 4 P (N' - 1) κ' s₀)
    (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j)
    (P := fun b => ∀ p, b = some p → p.key = key) (fun j => loading_key _ _ _ _ _) M' j
  have : (lateAt g (tb key) univ (keepB T' δ' r' univ key 4 P (N' - 1) κ' s₀)
      (fun j => batchQ (tb key) key (D (tb key) T' δ' r' N') (κ' j).revealed j) M' j).2 = .done (some p) := h
  rw [this] at hd
  exact hd p rfl

end MoulinHelped.Witness
