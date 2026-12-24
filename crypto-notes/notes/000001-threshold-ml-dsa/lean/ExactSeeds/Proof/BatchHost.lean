import ExactSeeds.Statement.Rounds
import Common.Tools.Law
/-! # The parties under a change of the state behind the values -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset Function Common ExactSeeds.Protocol

variable {N : ℕ} {τ τ' : Type}
/-- The state with a map on what stands behind the values. -/
def lifted (f : τ → τ') (st : State N τ) : State N τ' :=
  ⟨st.batches, st.count, st.owner, st.party, st.settled, st.errors, st.seen, st.signed, st.given, f st.values⟩
/-- The ask lets a batch go on. -/
def IsGo {ρ : Rule} : Ask N ρ → Prop | .go .. => True | _ => False

variable {Q₀ Q : Type} {R₀ : Q₀ → Type} {R : Q → Type} {Γ : Profile} {ρ : Rule}
/-- All values but those of a new batch commute with the map. -/
structure Along (f : τ → τ') (v : Values Q R Γ.N ρ τ) (v' : Values Q R Γ.N ρ τ') : Prop where
  spoil : ∀ b r y, v'.spoil b r (f y) = Prod.map id f <$> v.spoil b r y
  settle : ∀ a m y, v'.settle a m (f y) = f <$> v.settle a m y
  top : ∀ a y, v'.top a (f y) = v.top a y
  shift : ∀ a s c δ y, v'.shift a s c δ (f y) = Prod.map id f <$> v.shift a s c δ y
  mark : ∀ a s w c x y, v'.mark a s w c x (f y) = Prod.map id f <$> v.mark a s w c x y
  low : ∀ a g w c y, v'.low a g w c (f y) = Prod.map id f <$> v.low a g w c y
  band : ∀ a g D y, v'.band a g D (f y) = v.band a g D y
  release : ∀ a c y, v'.release a c (f y) = Prod.map id f <$> v.release a c y

section
variable {f : τ → τ'} {v : Values Q R Γ.N ρ τ} {v' : Values Q R Γ.N ρ τ'} (h : Along f v v')
include h
theorem settle_over (r : RunReq Γ.N) (st : State Γ.N τ) : settle Γ ρ v' r (lifted f st) = lifted f <$> settle Γ ρ v r st := by
  unfold settle
  induction r.attempts generalizing st with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldlM_cons, map_bind, ← ih]
    by_cases c : st.settled a = none
    · rw [if_pos c, if_pos (show (lifted f st).settled a = none from c)]
      simp only [lifted, h.settle, bind_map_left, bind_assoc, pure_bind]
    · rw [if_neg c, if_neg (show ¬ (lifted f st).settled a = none from c)]
      rfl
theorem host_over (C : Finset (Fin Γ.N)) (cap : ℕ) (up : (y : Q₀) → Prog Q R (R₀ y)) (hash : Bytes → Prog Q R Out)
    (pk : Online.Key) {x : Ask Γ.N ρ} (hx : ¬ IsGo x) (st : State Γ.N τ) :
    host Γ ρ C cap up hash pk v' (.inr x) (lifted f st) = Prod.map id (lifted f) <$> host Γ ρ C cap up hash pk v (.inr x) st := by
  cases x with
  | go => exact (hx trivial).elim
  | approve | name | restart => rfl
  | join i b | verdict i b p =>
    simp only [host, show (lifted f st).batches = st.batches from rfl]
    split
    · rw [apply_ite (Functor.map _)]; rfl
    · rfl
  | spoil b =>
    simp only [host, show (lifted f st).batches = st.batches from rfl]
    split
    · simp only [lifted, h.spoil, bind_map_left, map_bind, map_pure]; rfl
    · rfl
  | start i r =>
    simp only [host]
    rw [apply_ite (Functor.map _), apply_ite (Functor.map _)]
    refine if_congr Iff.rfl (if_congr Iff.rfl ?_ rfl) rfl
    rw [Functor.map_map]
    exact (congrArg _ (settle_over h r { st with party := _ })).trans (Functor.map_map ..)
  | approved i n =>
    simp only [host, show (lifted f st).party = st.party from rfl]
    split
    · rw [apply_ite (Functor.map _)]
      refine if_congr Iff.rfl ?_ rfl
      rw [Functor.map_map]
      exact (congrArg _ (settle_over h _ { st with party := _ })).trans (Functor.map_map ..)
    · rfl
  | top a =>
    simp only [host]
    rw [apply_ite (Functor.map _), ← h.top]; rfl
  | look r w a e =>
    simp only [host]
    rw [apply_ite (Functor.map _)]
    refine if_congr Iff.rfl ?_ rfl
    rw [map_bind]
    refine congrArg _ (funext fun c => ?_)
    split
    all_goals simp only [apply_ite (Functor.map _), lifted, h.shift, h.mark, bind_map_left, map_bind, map_pure]
    all_goals rfl
  | reply i n y =>
    simp only [host, show (lifted f st).party = st.party from rfl]
    split
    · rw [apply_ite (Functor.map _)]
      refine if_congr Iff.rfl rfl ?_
      rw [map_bind]
      refine congrArg _ (funext fun c => ?_)
      rw [apply_ite (Functor.map _)]
      refine if_congr (by simp only [lifted, h.top]; rfl) ?_ rfl
      split
      all_goals simp only [lifted, h.low, h.band, h.release, bind_map_left, map_bind, map_pure]
      all_goals rfl
    · rfl
  | closeRun i n =>
    simp only [host, show (lifted f st).party = st.party from rfl]
    split
    · rw [apply_ite (Functor.map _)]; rfl
    · rfl
  | closeAttempt | drop =>
    simp only [host]
    rw [apply_ite (Functor.map _)]; rfl
end

/-! ## The requests of batches -/

theorem leaves_seq {α β : Type} {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (hp : Leaves P p)
    (hk : ∀ a, P a → Leaves P' (k a)) : Leaves P' (p >>= k) := by
  induction p with
  | ret a => exact hk a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem leaves_true {α : Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_any {α β : Type} {P' : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (hk : ∀ a, Leaves P' (k a)) :
    Leaves P' (p >>= k) := leaves_seq (leaves_true p) fun a _ => hk a
theorem leaves_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if c then p else p') := by split <;> assumption
theorem leaves_settle (v : Values Q R Γ.N ρ τ) (r : RunReq Γ.N) (st : State Γ.N τ) :
    Leaves (fun s => s.batches = st.batches) (settle Γ ρ v r st) := by
  unfold settle
  induction r.attempts generalizing st with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldlM_cons]
    refine leaves_seq (P := fun s : State Γ.N τ => s.batches = st.batches) (leaves_ite (leaves_any _ fun _ => ?_) ?_) fun s e => ?_
    exacts [rfl, rfl, e ▸ ih s]
/-- The requests in order. -/
def reqs (st : State N τ) : List (BatchReq N) := st.batches.map (·.req)
theorem map_set {l : List (Protocol.Batch N)} {b : ℕ} {B B' : Protocol.Batch N} (h : l[b]? = some B) (e : B'.req = B.req) :
    (l.set b B').map (·.req) = l.map (·.req) := by
  rw [List.map_set, e]
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  rw [List.getElem_set]
  split_ifs with c
  · subst c; simp
  · rfl
/-- The requests after an ask. -/
def grown (l : List (BatchReq N)) : Ask N ρ → List (BatchReq N) | .name r => l ++ [r] | _ => l
theorem host_reqs (v : Values Q R Γ.N ρ τ) (C : Finset (Fin Γ.N)) (cap : ℕ) (up : (y : Q₀) → Prog Q R (R₀ y))
    (hash : Bytes → Prog Q R Out) (pk : Online.Key) {x : Ask Γ.N ρ} (hx : ¬ IsGo x) (st : State Γ.N τ) :
    Leaves (fun r => reqs r.2 = grown (reqs st) x) (host Γ ρ C cap up hash pk v (.inr x) st) := by
  cases x with
  | go => exact (hx trivial).elim
  | approve | restart => rfl
  | name => exact List.map_append
  | join i b | closeRun i b =>
    simp only [host]
    split
    exacts [leaves_ite rfl rfl, rfl]
  | verdict i b p =>
    simp only [host]
    split
    next B h => exact leaves_ite (map_set h rfl) rfl
    rfl
  | spoil b =>
    simp only [host]
    split
    next r h => exact leaves_any _ fun _ => map_set h rfl
    rfl
  | start i r =>
    exact leaves_ite (leaves_ite (leaves_seq (leaves_settle v r _) fun s e => congrArg (List.map _) e) rfl) rfl
  | approved i n =>
    simp only [host]
    split
    exacts [leaves_ite (leaves_seq (leaves_settle v _ _) fun s e => congrArg (List.map _) e) rfl, rfl]
  | top | closeAttempt | drop => exact leaves_ite rfl rfl
  | look r w a e =>
    refine leaves_ite (leaves_any _ fun c => ?_) rfl
    dsimp only
    split
    all_goals try split_ifs
    all_goals first | exact leaves_any _ fun _ => rfl | rfl
  | reply i n y =>
    simp only [host]
    split
    · refine leaves_ite rfl (leaves_any _ fun c => leaves_ite ?_ rfl)
      split
      all_goals first | exact leaves_any _ fun _ => rfl | rfl
    · rfl
end ExactSeeds.Proof.Batch
