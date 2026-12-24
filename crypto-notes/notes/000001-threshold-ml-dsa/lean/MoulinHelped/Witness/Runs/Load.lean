import MoulinHelped.Witness.Runs.KeyValKinds
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Dones (P : β → Prop) : PostCommit G β → Prop
  | .done b => P b
  | .fail => True
  | .send _ k => ∀ r l, Dones P (k r l)
  | .ask _ k => ∀ y, Dones P (k y)

theorem Dones.map {P : β → Prop} (f : α → β) (hf : ∀ a, P (f a)) : ∀ p : PostCommit G α, Dones P (f <$> p)
  | .done a => hf a
  | .fail => trivial
  | .send _ k => fun r l => Dones.map f hf (k r l)
  | .ask _ k => fun y => Dones.map f hf (k y)

variable (t : Task G) (i : Party G) (g : Oracles)

theorem everyL_loading (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) :
    EveryL (Calm1L t) Served (openMaskedKey t i key word told) := by
  unfold openMaskedKey
  refine EveryL.bind (everyL_spread t i _ _ _ _) fun y => ?_
  obtain ⟨d, _⟩ := y
  exact EveryL.bind (EveryL.ask trivial) fun _ => trivial

theorem kinds_loading (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Fp)) :
    Kinds [(t.parties, true), (t.parties, false)] (openMaskedKey t i key word told) := by
  unfold openMaskedKey
  refine Kinds.bind_eq (kinds_spread t i _ _ _ _) (ks' := []) (fun y => ?_) rfl
  obtain ⟨d, _⟩ := y
  exact Kinds.bind_eq (Kinds.ask _) (fun _ => Kinds.pure _) rfl

theorem dones_servedLog {P : β → Prop} (p : PostCommit G β) (h : Dones P p) : Dones P (servedLog g p).2 := by
  induction p with
  | done _ => exact h
  | fail => exact h
  | send m k _ => exact h
  | ask x k ih =>
    cases x with
    | matrix rho => exact ih _ (h _)
    | weights rid ω => exact ih _ (h _)
    | store key sh => exact ih _ (h _)
    | report key => exact ih _ (h _)
    | spend key A m => exact h
    | offsets r A mu wt => exact h

variable (S : Finset (Party G)) (own : Party G → OutputShares) (q₀ : Party G → PostCommit G (Option ReadyBatch))

theorem lateAt_everyQ (hq : ∀ j, EveryL (Calm1L t) Served (q₀ j)) :
    ∀ n j, EveryL (Calm1L t) Served (lq g t S own q₀ n j) ∧ ∀ x k, lq g t S own q₀ n j ≠ .ask x k
  | 0, j => servedLog_every t g _ (hq j)
  | n + 1, j => by
    have ih : EveryL (Calm1L t) Served (lateAt g t S own q₀ n j).2 ∧ ∀ x k, (lateAt g t S own q₀ n j).2 ≠ .ask x k :=
      lateAt_everyQ hq n j
    show EveryL (Calm1L t) Served (lateAt g t S own q₀ (n + 1) j).2 ∧ ∀ x k, (lateAt g t S own q₀ (n + 1) j).2 ≠ .ask x k
    simp only [lateAt]
    generalize hq' : (lateAt g t S own q₀ n j).2 = q at ih
    cases q with
    | send m k => exact servedLog_every t g _ (ih.1.2 _ _)
    | done b => exact ⟨trivial, fun _ _ h => by cases h⟩
    | fail => exact ⟨trivial, fun _ _ h => by cases h⟩
    | ask x k => exact absurd rfl (ih.2 x k)

theorem kinds_lqQ (ks : List (Finset (Party G) × Bool)) (hq : ∀ j, EveryL (Calm1L t) Served (q₀ j))
    (hk : ∀ j, Kinds ks (q₀ j)) : ∀ n j, Kinds (ks.drop n) (lq g t S own q₀ n j)
  | 0, j => kinds_servedLog g _ (hk j)
  | n + 1, j => by
    have ih : Kinds (ks.drop n) (lateAt g t S own q₀ n j).2 := kinds_lqQ ks hq hk n j
    have hna : ∀ x k, (lateAt g t S own q₀ n j).2 ≠ .ask x k := (lateAt_everyQ t g S own q₀ hq n j).2
    show Kinds _ (lateAt g t S own q₀ (n + 1) j).2
    simp only [lateAt]
    generalize hq' : (lateAt g t S own q₀ n j).2 = q at ih hna
    cases q with
    | send m k =>
      obtain ⟨e, s, ks', hks, -, -, hk'⟩ := ih
      have : ks.drop (n + 1) = ks' := by rw [← List.drop_drop, hks]; rfl
      rw [this]; exact kinds_servedLog g _ (hk' _ _)
    | done b =>
      have h0 : ks.drop n = [] := ih
      show ks.drop (n + 1) = []
      rw [← List.drop_drop, h0]; rfl
    | fail => trivial
    | ask x k => exact absurd rfl (hna x k)

theorem dones_lq {P : Option ReadyBatch → Prop} (hd : ∀ j, Dones P (q₀ j)) : ∀ n j, Dones P (lq g t S own q₀ n j)
  | 0, j => dones_servedLog g _ (hd j)
  | n + 1, j => by
    have ih : Dones P (lateAt g t S own q₀ n j).2 := dones_lq hd n j
    show Dones P (lateAt g t S own q₀ (n + 1) j).2
    simp only [lateAt]
    generalize hq' : (lateAt g t S own q₀ n j).2 = q at ih
    cases q with
    | send m k => exact dones_servedLog g _ (ih _ _)
    | done b => exact ih
    | fail => trivial
    | ask x k => trivial
end MoulinHelped.Witness
