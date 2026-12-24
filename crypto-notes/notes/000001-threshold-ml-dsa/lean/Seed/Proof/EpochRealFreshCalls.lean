import Seed.Proof.EpochRealFreshDraws
import Common.Tools.Calls
/-! # The calls that the outer and the middle layer make -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim
variable {w : World} {Q ι α β : Type} {A : Q → Type} {o : Q → Bool}

theorem bind_zero {p : Prog Q A α} {f : α → Prog Q A β} (hp : p.Calls o 0) (hf : ∀ a, (f a).Calls o 0) :
    (p >>= f).Calls o 0 := .bind_le hp hf le_rfl
theorem mapM_zero {f : ι → Prog Q A β} (h : ∀ i, (f i).Calls o 0) (l : List ι) : (l.mapM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact .bind_le (h a) (fun _ => .bind_le ih (fun _ => .pure _ 0) le_rfl) le_rfl
theorem forM_zero {f : ι → Prog Q A Unit} {l : List ι} (h : ∀ i ∈ l, (f i).Calls o 0) : (l.forM f).Calls o 0 := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact .bind_le (h a List.mem_cons_self) (fun _ => ih fun i hi => h i (List.mem_cons_of_mem _ hi)) le_rfl
theorem gather_zero {T d} {g : Zp → Prog Q A β} (h : ∀ j, (g j).Calls o 0) : (gather T d g).Calls o 0 :=
  (mapM_zero (fun j => (h j).map) _).map
theorem leaves_bind {P : β → Prop} (p : Prog Q A α) {f : α → Prog Q A β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih

/-- A mark on inner calls that may fall on tests of tails, the start, rounds, oracles and the sender alone. -/
structure Mark (oi : w.Inner → Bool) : Prop where
  seed : ∀ y, isTest y = false → oi (.seed y) = false
  corrupt : ∀ j, oi (.keys (.act (.corrupt j))) = false
  erase : ∀ j, oi (.keys (.act (.erase j))) = false
  fix : ∀ t, oi (.keys (.act (.fix t))) = false
  sign : ∀ π m c, oi (.sign π m c) = false
  secret : ∀ π, oi (.secret π) = false
variable {oi : w.Inner → Bool} (hm : Mark oi)
include hm
theorem standing_zero (r : w.Run) : (standing r).Calls oi 0 :=
  gather_zero fun _ => (Prog.Calls.call_zero (hm.seed _ rfl) 0).map
theorem follow_zero (r : w.Run) : (follow r).Calls oi 0 := by
  refine .bind_le (standing_zero hm r) (fun a => forM_zero fun x hx => Prog.Calls.map (.call_zero ?_ 0)) le_rfl
  simp only [List.mem_append, List.mem_map] at hx
  rcases hx with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩
  exacts [hm.corrupt j, hm.erase j, hm.corrupt j]
theorem listed_zero (r : w.Run) : (listed r).Calls oi 0 := gather_zero fun j => by
  split
  · exact (Prog.Calls.call_zero (hm.seed _ rfl) 0).map
  all_goals trivial
theorem signPost_zero (r : w.Run) (j y c) : (signPost r j y c).Calls oi 0 := by
  unfold signPost
  split
  · exact .call_zero (hm.seed _ rfl) 0
  · exact (Prog.Calls.call_zero (hm.sign _ _ _) 0).map
  · trivial
theorem front_calls {o : w.Call → Bool} (hr : ∀ j y y' s c, oi (.keys (.act (.round j y'))) → o (.round j y s c))
    (hl : ∀ y, oi (.keys y) → (∀ a, y ≠ .act a) → o (.look y)) (hs : ∀ y, oi (.seal y) → o (.seal y)) (x : w.Call) (s)
    (h : s.1 ≠ none ∨ (∀ r u, x ≠ .start r u) ∨ ((∀ y, oi (.seed y) = false) ∧ ∀ r u a, oi (.begin r u a) = false)) :
    (front x s).Calls oi (o x).toNat := by
  have one : ∀ u v, (oi u → o v) → (ask u).Calls oi (o v).toNat := fun u v a =>
    (Prog.Calls.call u).mono (by cases e : oi u; simp; simp [a e])
  obtain ⟨s, n⟩ := s
  cases x with
  | seed y =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    rw [front]
    split_ifs with c
    · trivial
    refine bind_zero (.call_zero (hm.seed y ?_) 0) fun _ => bind_zero ?_ fun _ => trivial
    · unfold isTest
      split
      exacts [absurd trivial c, rfl]
    · cases s
      exacts [trivial, follow_zero hm _]
  | start r u =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    rw [front]
    split_ifs with c
    · trivial
    obtain ⟨h1, h2⟩ := (h.resolve_left fun d => c (.inl d)).resolve_left fun d => d r u rfl
    refine .bind_le (standing_zero hm r) (fun a => .ite trivial (.bind_le (.call_zero (h1 _) 0) (fun _ => .ite trivial
      (.bind_le (forM_zero fun _ _ => (Prog.Calls.call_zero (h1 _) 0).map) (fun _ => .bind_le (.call_zero (h2 _ _ _) 0)
        (fun _ => .bind_le (b := 0) (follow_zero hm r) (fun _ => trivial) le_rfl) le_rfl) le_rfl)) le_rfl)) le_rfl
  | round j y sg c =>
    cases s with
    | none => trivial
    | some r =>
      refine .bind_le (listed_zero hm r) (fun vk => .bind_le (b := 0) (one _ _ (hr j y _ sg c))
        (fun a => .bind_le (a := 0) (b := 0) ?_ (fun _ => trivial) le_rfl) le_rfl) (by simp)
      cases a.join.join
      exacts [trivial, signPost_zero hm _ _ _ _]
  | fix t sg =>
    cases s with
    | none => trivial
    | some r =>
      refine Prog.Calls.mono ?_ (Nat.zero_le _)
      refine bind_zero (gather_zero fun _ => .call_zero (hm.seed _ rfl) 0) fun _ => bind_zero
        (gather_zero fun _ => .call_zero (hm.seed _ rfl) 0) fun _ => ?_
      dsimp only
      exact .ite (.bind_le (b := 0) (Prog.Calls.call_zero (hm.fix _) 0).map (fun _ => trivial) le_rfl) trivial
  | look y =>
    cases y
    case act => trivial
    all_goals exact (one _ _ fun a => hl _ a fun _ e => by cases e).map
  | phaseSeed π =>
    refine Prog.Calls.mono ?_ (Nat.zero_le _)
    exact bind_zero (.call_zero (hm.seed _ rfl) 0) fun _ => .ite (Prog.Calls.call_zero (hm.secret _) 0).map trivial
  | «seal» y => exact (one _ _ (hs y)).map
omit hm
theorem front_leaves (x : w.Call) (s) (h : s.1 ≠ none ∨ ∀ r u, x ≠ .start r u) :
    Leaves (fun a => a.2.1 = s.1) (front x s) := by
  obtain ⟨s, n⟩ := s
  cases x with
  | seed y =>
    rw [front]
    split_ifs
    exacts [rfl, leaves_bind _ fun _ => leaves_bind _ fun _ => rfl]
  | start r u => rw [front, if_pos (.inl (h.resolve_right fun d => d r u rfl))]; rfl
  | round j y sg c =>
    cases s
    exacts [rfl, leaves_bind _ fun _ => leaves_bind _ fun _ => leaves_bind _ fun _ => rfl]
  | fix t sg =>
    cases s
    · rfl
    refine leaves_bind _ fun _ => leaves_bind _ fun _ => ?_
    dsimp only
    split_ifs
    exacts [leaves_bind _ fun _ => rfl, rfl]
  | look y =>
    cases y
    case act => rfl
    all_goals exact leaves_bind _ fun _ => rfl
  | phaseSeed π =>
    refine leaves_bind _ fun _ => ?_
    dsimp only
    split_ifs
    exacts [leaves_bind _ fun _ => rfl, rfl]
  | «seal» y => exact leaves_bind _ fun _ => rfl

/-- Tests of tails and the start of the phase. -/
def loud : w.Inner → Bool | .seed y => isTest y | .begin .. => true | _ => false
theorem mark_loud : Mark (w := w) loud := ⟨fun _ h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
  fun _ => rfl⟩
theorem front_quiet (x : w.Call) (s) (h : s.1 ≠ none ∨ ∀ r u, x ≠ .start r u) : (front x s).Calls loud 0 :=
  front_calls mark_loud (o := fun _ => false) (fun _ _ _ _ _ => id) (fun _ a _ => a) (fun _ => id) x s
    (h.imp_right .inl)
theorem calls_leaves {P : α → Prop} {p : Prog Q A α} {f : α → Prog Q A β} (hp : p.Calls o 0) (hP : Leaves P p)
    (hf : ∀ a, P a → (f a).Calls o 0) : (p.bind f).Calls o 0 := by
  induction p with
  | ret a => exact hf a hP
  | draw q k ih => exact fun b => ih b (hp b) (hP b)
  | ask x k ih => exact ⟨hp.1, fun r => by simpa using ih r (by simpa using hp.2 r) (hP r)⟩
theorem rest_quiet (𝒜 : Prog w.Call Call.Reply α) (s : Option w.Run × Bool) (h : s.1 ≠ none) :
    (𝒜.serve front s).Calls loud 0 := by
  induction 𝒜 generalizing s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b s h
  | ask x k ih => exact calls_leaves (front_quiet x s (.inl h)) (front_leaves x s (.inl h)) fun a e => ih _ _ (e ▸ h)
end Seed.EpochReal.World
