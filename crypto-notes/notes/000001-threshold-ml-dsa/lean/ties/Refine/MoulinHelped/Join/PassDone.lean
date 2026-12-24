import MoulinHelped.Proof.Game.Field.Small
import MoulinHelped.Proof.LinkShape
open MoulinMajority MoulinHelped MoulinHelped.Packed
noncomputable section
namespace MoulinHelped.Linking.Core.Reaching
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q α β γ : Type} {R : Q → Type} {t : Task G} {i : Party G}

inductive Reach (n : ℕ) (fin : List (Broadcast G) → β → Prop) : PartySteps G O Q R β → List (Broadcast G) → Prop
  | done {b past} : fin past b → Reach n fin (.done b) past
  | fail {past} : past.length ≠ n → Reach n fin .fail past
  | fly {m k past} : past.length < n → (past.length + 1 = n → m.lists = false) → (∀ r l, Reach n fin (k r l) (r :: past)) →
      Reach n fin (.send m k) past
  | ask {x k past} : (∀ y, Reach n fin (k y) past) → Reach n fin (.ask x k) past
variable {n : ℕ} {past : List (Broadcast G)} {fin : List (Broadcast G) → β → Prop}
theorem reach_bind {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β}
    (h : Reach n (fun now a => Reach n fin (f a) now) p past) : Reach n fin (p >>= f) past := by
  show Reach n fin (p.bind f) past
  induction h with
  | done u => exact u
  | fail u => exact .fail u
  | fly u v _ ih => exact .fly u v ih
  | ask _ ih => exact .ask ih
theorem reach_require {c : Prop} {f : Unit → PartySteps G O Q R β} (hd : past.length ≠ n) (h : c → Reach n fin (f ()) past) :
    Reach n fin (require c >>= f) past := by
  unfold require; split_ifs with u
  exacts [h u, .fail hd]
theorem reach_require_of {c : Prop} {f : Unit → PartySteps G O Q R β} (hc : c) (h : Reach n fin (f ()) past) :
    Reach n fin (require c >>= f) past := by
  unfold require; rw [if_pos hc]; exact h
theorem reach_last {c : Prop} {fin : List (Broadcast G) → Unit → Prop} (hd : past.length ≠ n) (h : fin past ()) :
    Reach (O := O) (Q := Q) (R := R) n fin (require c) past := by
  unfold require; split_ifs
  exacts [.done h, .fail hd]
theorem reach_fitted {s d l} {f : (ℕ → Vals) → PartySteps G O Q R β} (hd : past.length ≠ n) (h : ∀ v, Reach n fin (f v) past) :
    Reach n fin (fitted s d l >>= f) past := by
  unfold fitted; cases fit G.point s d l
  exacts [.fail hd, h _]
theorem reach_flight {m : Outgoing G O} {f : Broadcast G × (Party G → Vals) → PartySteps G O Q R β} (hd : past.length < n)
    (hl : past.length + 1 = n → m.lists = false)
    (h : ∀ r l, Reach n fin (f (r, l)) (r :: past)) : Reach n fin (exchange m >>= f) past := .fly hd hl h
theorem reach_listing {s echo x step} {f : (Party G → Vals) → PartySteps G O Q R β} (hd : past.length + 1 < n)
    (h : ∀ r l, Reach n fin (f l) (r :: past)) : Reach n fin (listing i s echo x step >>= f) past :=
  .fly (by omega) (fun e => absurd e (by omega)) h
theorem reach_coin {x} {f : _ → PreCommit G γ} {fin : List (Broadcast G) → γ → Prop} (hd : past.length + 1 < n)
    (h : ∀ r v, Reach n fin (f v) (r :: past)) : Reach n fin (openCoin t i x >>= f) past :=
  reach_bind (reach_listing hd fun r _ => reach_fitted (by simp; omega) fun _ => .done (h r _))
theorem reach_summingK {k R σ x x' m} {f : _ → PreCommit G γ} {fin : List (Broadcast G) → γ → Prop} (hd : past.length + 1 < n)
    (h : ∀ r v, Reach n fin (f v) (r :: past)) : Reach n fin (Packed.foldRound t i k R σ x x' m >>= f) past :=
  reach_bind (reach_flight (by omega) (fun e => absurd e (by omega)) fun r _ => .done (h r _))
theorem reach_packed {r₃ : Broadcast G} {f : (ℕ → Option β) × List SlotRelation × Vals → PreCommit G γ}
    {fin : List (Broadcast G) → γ → Prop} (p : Program Affine β) :
    ∀ (past : List (Broadcast G)) k seen u, past.length + 1 = k → 4 ≤ k ∧ k ≤ 11 →
    (∀ x now, now.length = 11 → Reach 18 fin (f x) now) → Reach 18 fin (openings t i r₃ p k seen u >>= f) past := by
  induction p with
  | done b => exact fun past k _ _ hn h11 _ => .fail (by omega)
  | fail => exact fun past k _ _ hn h11 _ => .fail (by omega)
  | step cl k' ih =>
    intro past k seen u hn h11 e
    rw [openings]
    by_cases c : k < 11
    · rw [if_pos c]
      exact .fly (by omega) (fun _ => by omega) fun r l => ih _ (r :: past) _ _ _ (by simp [hn]) (by omega) e
    · rw [if_neg c]
      refine .fly (by omega) (fun _ => by omega) fun r l => ?_
      dsimp only; split
      exacts [e _ _ (by simp; omega), .fail (by simp; omega)]
theorem reach_checkK {l l'} {f : Unit → PreCommit G γ} {fin : List (Broadcast G) → γ → Prop} (hd : past.length + 6 < n)
    (h : ∀ now, now.length = past.length + 6 → Reach n fin (f ()) now) : Reach n fin (check t i l l' >>= f) past := by
  refine reach_bind ?_
  unfold check
  refine reach_listing (by omega) fun _ _ => reach_fitted (by simp; omega) fun _ => reach_require (by simp; omega) fun _ => ?_
  refine reach_summingK (by simp; omega) fun _ _ => reach_coin (by simp; omega) fun _ _ => ?_
  refine reach_summingK (by simp; omega) fun _ _ => reach_coin (by simp; omega) fun _ _ => reach_require (by simp; omega) fun _ => ?_
  refine reach_listing (by simp; omega) fun _ _ => reach_fitted (by simp; omega) fun _ => reach_fitted (by simp; omega) fun _ => ?_
  exact reach_last (by simp; omega) (h _ (by simp))
theorem reach_engine (hkeep : i ∈ t.holders) (h : past.length = 1) :
    Reach 18 (fun _ _ => True) (engine t i) past := by
  unfold engine
  refine reach_flight (by omega) (fun _ => by omega) fun r₂ _ => ?_
  refine reach_flight (by simp [h]) (fun _ => by simp [h] at *) fun r _ => ?_
  refine reach_require (by simp [h]) fun _ => reach_packed _ _ 4 _ _ (by simp [h]) (by omega) fun x now e => ?_
  exact reach_checkK (by omega) fun now' a => reach_flight (by omega) (fun _ => rfl) fun _ _ => reach_require_of hkeep (.done trivial)
theorem reach_member (hk : t.slots ≠ 0) (hkeep : i ∈ t.holders) : Reach 18 (fun _ _ => True) (t.plan.party t i) [] := by
  unfold Plan.party
  refine reach_flight (by simp) (fun _ => rfl) fun r₁ _ => ?_
  rw [if_pos hk]
  exact reach_engine hkeep (by simp)
end MoulinHelped.Linking.Core.Reaching

namespace Refine.Helped
open MoulinHelped.Linking.Core.Reaching
variable {G : Setup} {γ : Type}

def PassDone (n : ℕ) : PreCommit G γ → List (Broadcast G) → Prop
  | .send m k, past => past.length < n ∧ (past.length + 1 = n → m.lists = false ∧ ∀ r l, ∃ b, k r l = .done b) ∧
      ∀ r l, PassDone n (k r l) (r :: past)
  | _, _ => True
theorem passDone_of_reach {n : ℕ} {fin : List (Broadcast G) → γ → Prop} {f : PreCommit G γ} {past : List (Broadcast G)}
    (h : Reach n fin f past) : PassDone n f past := by
  induction h with
  | done _ => trivial
  | fail _ => trivial
  | @fly m k past hlt hl hk ih =>
    refine ⟨hlt, fun e => ⟨hl e, fun r l => ?_⟩, ih⟩
    have h1 := hk r l
    rcases hc : k r l with b | _ | ⟨m', k'⟩ | ⟨x, k'⟩
    · exact ⟨b, rfl⟩
    · rw [hc] at h1
      match h1 with
      | .fail u => exact absurd (by simp; omega) u
    · rw [hc] at h1
      match h1 with
      | .fly u _ _ => simp at u; omega
    · exact x.elim
  | @ask x _ _ _ _ => exact x.elim
theorem passDone_member {t : MoulinHelped.Task G} {i : Party G} (hk : t.slots ≠ 0) (hkeep : i ∈ t.holders) :
    PassDone (Linking.passAt t) (t.plan.party t i) [] := by
  rw [Linking.passAt_packed hk]
  exact passDone_of_reach (reach_member hk hkeep)
theorem PassDone.next {n : ℕ} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G γ} {past : List (Broadcast G)} (h : PassDone n (.send m k) past) (r l) :
    PassDone n (k r l) (r :: past) := h.2.2 r l
theorem PassDone.at_pass {n : ℕ} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G γ} {past : List (Broadcast G)} (h : PassDone n (.send m k) past)
    (e : past.length + 1 = n) (r l) : ∃ b, k r l = .done b := (h.2.1 e).2 r l
theorem PassDone.lists {n : ℕ} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → Vals) → PreCommit G γ} {past : List (Broadcast G)}
    (h : PassDone n (.send m k) past) (e : past.length + 1 = n) : m.lists = false := (h.2.1 e).1
end Refine.Helped
