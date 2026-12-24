import Aggregate.Unregistered.Proof.Key.BlockSys

namespace Aggregate.Circuit.Unregistered.Lp

open Aggregate.Circuit

attribute [local irreducible] draw

set_option linter.auxLemma false

def kept (seed : List Octet) (m : ℕ) : List ℕ := (List.range m).filterMap (draw seed)
def rf (seed : List Octet) (m : ℕ) : ℕ := refs (fun a => (draw seed a).isNone) m

variable (seed : List Octet)

theorem kept_some {m c : ℕ} (h : draw seed m = some c) :
    kept seed (m + 1) = kept seed m ++ [c] ∧ rf seed (m + 1) = rf seed m := by
  simp [kept, rf, refs, List.range_succ, List.filterMap_append, List.filter_append, h]

theorem kept_none {m : ℕ} (h : draw seed m = none) :
    kept seed (m + 1) = kept seed m ∧ rf seed (m + 1) = rf seed m + 1 := by
  simp [kept, rf, refs, List.range_succ, List.filterMap_append, List.filter_append, h]

theorem turns : ∀ m, (kept seed m).length + rf seed m = m
  | 0 => rfl
  | m + 1 => by
      have ih := turns m
      cases h : draw seed m with
      | none => obtain ⟨a, b⟩ := kept_none seed h; rw [a, b]; omega
      | some c => obtain ⟨a, b⟩ := kept_some seed h; rw [a, b, List.length_append, List.length_singleton]; omega

theorem step (m : ℕ) : kept seed m <+: kept seed (m + 1) ∧ (kept seed (m + 1)).length ≤ (kept seed m).length + 1 ∧
    rf seed m ≤ rf seed (m + 1) ∧ rf seed (m + 1) ≤ rf seed m + 1 := by
  cases h : draw seed m with
  | none => obtain ⟨a, b⟩ := kept_none seed h; rw [a, b]; exact ⟨List.prefix_refl _, by omega, by omega, by omega⟩
  | some c =>
    obtain ⟨a, b⟩ := kept_some seed h
    rw [a, b, List.length_append, List.length_singleton]
    exact ⟨List.prefix_append _ _, by omega, by omega, by omega⟩

theorem mono (m : ℕ) : ∀ k, kept seed m <+: kept seed (m + k) ∧ rf seed m ≤ rf seed (m + k) ∧
    rf seed (m + k) ≤ rf seed m + k
  | 0 => ⟨List.prefix_refl _, le_rfl, le_rfl⟩
  | k + 1 => by
      obtain ⟨a, b, c⟩ := mono m k
      obtain ⟨a', -, b', c'⟩ := step seed (m + k)
      exact ⟨a.trans a', b.trans b', by rw [← Nat.add_assoc]; omega⟩

def stepF (f : ℕ → Option ℕ) (x : ℕ) (g : Nat.below (motive := fun _ => List ℕ → ℕ → Option (List ℕ × ℕ)) x)
    (a : List ℕ) (n : ℕ) : Option (List ℕ × ℕ) :=
  rejLoop.match_3
    (fun x _ _ => Nat.below (motive := fun _ => List ℕ → ℕ → Option (List ℕ × ℕ)) x → Option (List ℕ × ℕ)) x a n
    (fun a n _ => if a.length < 256 then none else some (a, n))
    (fun _ a n x =>
      if a.length < 256 then
        rejLoop.match_1 (fun _ => Option (List ℕ × ℕ)) (f (a.length + n)) (fun c => x.1 (a ++ [c]) n) fun _ =>
          x.1 a (n + 1)
      else some (a, n))
    g

def loopF (f : ℕ → Option ℕ) (x : ℕ) (a : List ℕ) (n : ℕ) : Option (List ℕ × ℕ) :=
  Nat.brecOn (motive := fun _ => List ℕ → ℕ → Option (List ℕ × ℕ)) x (stepF f) a n

theorem step_eq : rejLoop._f seed = stepF (draw seed) := by
  delta rejLoop._f
  generalize draw seed = f
  as_aux_lemma => rfl

theorem loop_eq : rejLoop seed = loopF (draw seed) := by
  have h : rejLoop seed = fun x a n =>
      Nat.brecOn (motive := fun _ => List ℕ → ℕ → Option (List ℕ × ℕ)) x (rejLoop._f seed) a n := by
    delta rejLoop
    rfl
  rw [h, step_eq]
  rfl

theorem loopF_succ (f : ℕ → Option ℕ) (fuel : ℕ) (a : List ℕ) (n : ℕ) :
    loopF f (fuel + 1) a n = if a.length < 256 then
      (f (a.length + n)).elim (loopF f fuel a (n + 1)) (fun c => loopF f fuel (a ++ [c]) n) else some (a, n) := by
  show (if a.length < 256 then rejLoop.match_1 (fun _ => Option (List ℕ × ℕ)) (f (a.length + n))
    (fun c => loopF f fuel (a ++ [c]) n) (fun _ => loopF f fuel a (n + 1)) else some (a, n)) = _
  cases f (a.length + n) <;> rfl

theorem loop_zero (a : List ℕ) (n : ℕ) :
    rejLoop seed 0 a n = if a.length < 256 then none else some (a, n) := rfl

theorem loop_succ (fuel : ℕ) (a : List ℕ) (n : ℕ) :
    rejLoop seed (fuel + 1) a n = if a.length < 256 then
      (draw seed (a.length + n)).elim (rejLoop seed fuel a (n + 1)) (fun c => rejLoop seed fuel (a ++ [c]) n)
      else some (a, n) := by
  rw [loop_eq]
  exact loopF_succ _ _ _ _

theorem turn (fuel i : ℕ) (h : (kept seed i).length < 256) :
    rejLoop seed (fuel + 1) (kept seed i) (rf seed i) = rejLoop seed fuel (kept seed (i + 1)) (rf seed (i + 1)) := by
  rw [loop_succ, if_pos h, turns]
  cases hd : draw seed i with
  | none => obtain ⟨a, b⟩ := kept_none seed hd; rw [a, b, Option.elim_none]
  | some c => obtain ⟨a, b⟩ := kept_some seed hd; rw [a, b, Option.elim_some]

theorem stop (fuel : ℕ) (a : List ℕ) (n : ℕ) (h : ¬ a.length < 256) : rejLoop seed fuel a n = some (a, n) := by
  cases fuel
  · rw [loop_zero, if_neg h]
  · rw [loop_succ, if_neg h]

theorem result : ∀ (fuel i : ℕ) (a : List ℕ) (n : ℕ), (kept seed i).length ≤ 256 →
    rejLoop seed fuel (kept seed i) (rf seed i) = some (a, n) →
    ∃ m, i ≤ m ∧ a = kept seed m ∧ n = rf seed m ∧ (kept seed m).length = 256 ∧
      ∀ m', i ≤ m' → m' < m → (kept seed m').length < 256 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i a n hi h
    by_cases hl : (kept seed i).length < 256
    · rw [loop_zero, if_pos hl] at h; cases h
    · rw [stop seed _ _ _ hl] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨i, le_rfl, rfl, rfl, by omega, fun m' h1 h2 => by omega⟩
  | succ fuel ih =>
    intro i a n hi h
    by_cases hl : (kept seed i).length < 256
    · rw [turn seed _ _ hl] at h
      obtain ⟨m, h1, h2, h3, h4, h5⟩ := ih (i + 1) a n (by have := (step seed i).2.1; omega) h
      refine ⟨m, by omega, h2, h3, h4, fun m' g1 g2 => ?_⟩
      rcases Nat.eq_or_lt_of_le g1 with rfl | g
      · exact hl
      · exact h5 m' g g2
    · rw [stop seed _ _ _ hl] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨i, le_rfl, rfl, rfl, by omega, fun m' h1 h2 => by omega⟩

theorem ends : ∀ (fuel i : ℕ), 256 ≤ (kept seed (i + fuel)).length →
    ∃ a n, rejLoop seed fuel (kept seed i) (rf seed i) = some (a, n) := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact ⟨_, _, stop seed _ _ _ (by rw [Nat.add_zero] at h; omega)⟩
  | succ fuel ih =>
    intro i h
    by_cases hl : (kept seed i).length < 256
    · rw [turn seed _ _ hl]
      exact ih (i + 1) (by rwa [Nat.add_right_comm, Nat.add_assoc])
    · exact ⟨_, _, stop seed _ _ _ hl⟩

theorem rej_spec {a : List ℕ} {n : ℕ} (h : RejNTTPoly seed a n) :
    ∃ m, a = kept seed m ∧ n = rf seed m ∧ (kept seed m).length = 256 ∧ ∀ m' < m, (kept seed m').length < 256 := by
  obtain ⟨fuel, hf⟩ := h
  obtain ⟨m, -, h2, h3, h4, h5⟩ := result seed fuel 0 a n (by simp [kept]) hf
  exact ⟨m, h2, h3, h4, fun m' g => h5 m' (Nat.zero_le _) g⟩

theorem rej_of {M : ℕ} (h : 256 ≤ (kept seed M).length) :
    ∃ m ≤ M, RejNTTPoly seed (kept seed m) (rf seed m) ∧ (kept seed m).length = 256 := by
  obtain ⟨a, n, hf⟩ := ends seed M 0 (by rwa [Nat.zero_add])
  have hr : RejNTTPoly seed a n := ⟨M, hf⟩
  obtain ⟨m, rfl, rfl, h4, h5⟩ := rej_spec seed hr
  refine ⟨m, ?_, hr, h4⟩
  by_contra g
  have := h5 M (by omega)
  omega

theorem rej_one : RejOne := by
  intro seed a n a' n' h h'
  obtain ⟨m, rfl, rfl, h4, h5⟩ := rej_spec seed h
  obtain ⟨m', rfl, rfl, g4, g5⟩ := rej_spec seed h'
  rcases Nat.lt_trichotomy m m' with g | rfl | g
  · have := g5 m g; omega
  · exact ⟨rfl, rfl⟩
  · have := h5 m' g; omega

end Aggregate.Circuit.Unregistered.Lp

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Lp

theorem loop_facts : LoopFacts := by
  refine ⟨rej_one, fun seed h => ?_, fun seed a n h hn => ?_⟩
  · have h' : rf seed 280 ≤ 24 := h
    have ht := turns seed 280
    obtain ⟨m, g, hr, hl⟩ := rej_of seed (show 256 ≤ (kept seed 280).length by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le g
    obtain ⟨hp, hle, -⟩ := mono seed m k
    rw [← hk] at hp hle
    refine ⟨rf seed m, by omega, ?_⟩
    have e : (kept seed 280).take 256 = kept seed m := by
      rw [← hl]; exact (List.prefix_iff_eq_take.1 hp).symm
    show RejNTTPoly seed ((kept seed 280).take 256) _
    rwa [e]
  · obtain ⟨m, rfl, rfl, h4, -⟩ := rej_spec seed h
    have ht := turns seed m
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m ≤ 280 by omega)
    have := (mono seed m k).2.2
    rw [← hk] at this
    show rf seed 280 ≤ 24
    omega

end Aggregate.Circuit.Unregistered
