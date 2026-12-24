import LowerBounds.Copies.Statement.Net
/-! # Proof of the merging lemma and of the independence of twin runs -/
noncomputable section
namespace LowerBounds.Copies
open Classical Function

section Lump
variable {α β γ δ : Type}

/-- Two distributions with the same image under a projection give the same result when the continuations read only
the projection. -/
theorem bind_of_map_eq {p p' : PMF α} {f : α → β} {F F' : α → PMF γ} (hp : p.map f = p'.map f)
    (hF : ∀ x y, f x = f y → F x = F' y) : p.bind F = p'.bind F' := by
  by_cases hα : Nonempty α
  swap
  · exact absurd ⟨p.support_nonempty.some⟩ hα
  obtain ⟨a0⟩ := hα
  let G : β → PMF γ := fun z => if h : ∃ y, f y = z then F' h.choose else F' a0
  have h1 : ∀ x, F x = G (f x) := fun x => by
    have h : ∃ y, f y = f x := ⟨x, rfl⟩
    simp only [G, dif_pos h]; exact hF _ _ h.choose_spec.symm
  have h2 : ∀ y, F' y = G (f y) := fun y => by rw [← h1 y]; exact (hF y y rfl).symm
  calc p.bind F = (p.map f).bind G := by rw [PMF.bind_map]; exact congrArg _ (funext h1)
    _ = p'.bind F' := by rw [hp, PMF.bind_map]; exact congrArg _ (funext h2).symm
end Lump

variable {ι W St In Out : Type} (N : Net ι St In Out) (π : Worlds ι W)

theorem Worlds.split_le {i j : ι} {s t : ℕ} (hst : s ≤ t) (h : π.world t i = π.world t j) :
    π.world s i = π.world s j := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih (π.split _ _ _ h)

namespace Net
open Worlds
theorem heard_length (i : ι) (h : List Out) : (π.heard N.who i h).length = h.length := by simp [heard]

theorem heard_congr {i j : ι} {h : List Out} (hw : π.world h.length i = π.world h.length j) :
    π.heard N.who i h = π.heard N.who j h := by
  unfold heard
  apply List.ext_getElem (by simp)
  intro t h1 h2
  have ht : t ≤ h.length := by simp at h1; omega
  simp [π.split_le ht hw]

theorem heard_snoc (i : ι) (h : List Out) (o : Out) : π.heard N.who i (h ++ [o]) =
    π.heard N.who i h ++ [if π.world h.length (N.who h.length) = π.world h.length i then some o else none] := by
  simp [heard, List.mapIdx_append]

theorem length_of_view {i : ι} {x y : Config ι St Out} (h : π.view N.who i x = π.view N.who i y) :
    x.2.length = y.2.length := by
  have := congrArg (fun v => v.2.length) h
  simpa [view, heard_length] using this

/-- The next view, from the present view and the result of the step. -/
def next (i : ι) (t : ℕ) (v : (ι → Option St) × List (Option Out)) (r : Option (St × Out)) :
    (ι → Option St) × List (Option Out) :=
  (fun j => if π.world (t + 1) j = π.world (t + 1) i then
      (if j = N.who t then r.map Prod.fst else v.1 j) else none, v.2 ++ [r.map Prod.snd])

theorem view_step (i : ι) (x : Config ι St Out) (r : St × Out) :
    π.view N.who i (update x.1 (N.who x.2.length) r.1, x.2 ++ [r.2]) = N.next π i x.2.length (π.view N.who i x)
      (if π.world x.2.length (N.who x.2.length) = π.world x.2.length i then some r else none) := by
  refine Prod.ext ?_ ?_
  · funext j
    simp only [view, next, List.length_append, List.length_singleton]
    by_cases hj : π.world (x.2.length + 1) j = π.world (x.2.length + 1) i
    · have hj' := π.split _ _ _ hj
      by_cases hw : j = N.who x.2.length
      · subst hw; simp [hj, hj']
      · simp [hj, hj', hw]
    · simp [hj]
  · simp only [view, next, heard_snoc]
    split_ifs <;> simp

/-- The image of one step in the view of `i`, when the process that steps lies outside the world of `i`. -/
theorem tick_out (A : List Out → In) (i : ι) (x : Config ι St Out)
    (hw : ¬ π.world x.2.length (N.who x.2.length) = π.world x.2.length i) :
    (N.tick A x).map (π.view N.who i) = PMF.pure (N.next π i x.2.length (π.view N.who i x) none) := by
  unfold tick
  rw [PMF.map_comp]
  have : (π.view N.who i ∘ fun r : St × Out => (update x.1 (N.who x.2.length) r.1, x.2 ++ [r.2])) =
      Function.const _ (N.next π i x.2.length (π.view N.who i x) none) := by
    funext r; simp only [comp, const, view_step, if_neg hw]
  rw [this, PMF.map_const]

theorem tick_in (A : List Out → In) (i : ι) (x : Config ι St Out)
    (hw : π.world x.2.length (N.who x.2.length) = π.world x.2.length i) :
    (N.tick A x).map (π.view N.who i) = (N.step x.2.length (x.1 (N.who x.2.length)) (A x.2)).map
      fun r => N.next π i x.2.length (π.view N.who i x) (some r) := by
  unfold tick
  rw [PMF.map_comp]
  congr 1
  funext r; simp only [comp, view_step, if_pos hw]

variable (B : W → List (Option Out) → In) (quiet : In)

theorem tick_view {i : ι} {x y : Config ι St Out} (h : π.view N.who i x = π.view N.who i y) :
    (N.tick (π.merged N.who B) x).map (π.view N.who i) = (N.tick (π.alone N.who B quiet i) y).map (π.view N.who i) := by
  have hl := N.length_of_view π h
  by_cases hw : π.world x.2.length (N.who x.2.length) = π.world x.2.length i
  · have hw' : π.world y.2.length (N.who y.2.length) = π.world y.2.length i := hl ▸ hw
    rw [tick_in N π _ i x hw, tick_in N π _ i y hw', h]
    have hs : x.1 (N.who x.2.length) = y.1 (N.who y.2.length) := by
      have := congrFun (congrArg Prod.fst h) (N.who x.2.length)
      simp only [view, ← hl, if_pos hw] at this
      rw [← hl]; exact Option.some.inj this
    have hi : π.merged N.who B x.2 = π.alone N.who B quiet i y.2 := by
      have h2 : π.heard N.who i x.2 = π.heard N.who i y.2 := congrArg Prod.snd h
      unfold merged alone
      rw [if_pos hw', N.heard_congr π hw, h2, hw, hl]
    rw [hs, hi, hl]
  · have hw' : ¬ π.world y.2.length (N.who y.2.length) = π.world y.2.length i := hl ▸ hw
    rw [tick_out N π _ i x hw, tick_out N π _ i y hw', h, hl]

theorem run_view (i : ι) : ∀ (n : ℕ) (x y : Config ι St Out), π.view N.who i x = π.view N.who i y →
    (N.run (π.merged N.who B) n x).map (π.view N.who i) = (N.run (π.alone N.who B quiet i) n y).map (π.view N.who i)
  | 0, x, y, h => by simp [run, PMF.pure_map, h]
  | n + 1, x, y, h => by
    simp only [run, PMF.map_bind]
    exact bind_of_map_eq (N.tick_view π B quiet h) fun x' y' h' => run_view i n x' y' h'

/-- The future of a world in the merged run depends on its present view alone. -/
theorem run_view_merged (quiet : In) (i : ι) (n : ℕ) {x y : Config ι St Out} (h : π.view N.who i x = π.view N.who i y) :
    (N.run (π.merged N.who B) n x).map (π.view N.who i) = (N.run (π.merged N.who B) n y).map (π.view N.who i) := by
  rw [N.run_view π B quiet i n x y h, N.run_view π B quiet i n y y rfl]

theorem run_pair (quiet : In) {i j : ι} (hij : ∀ t, π.world t i ≠ π.world t j) : ∀ (n : ℕ) (x : Config ι St Out),
    (N.run (π.merged N.who B) n x).map (fun x => (π.view N.who i x, π.view N.who j x)) =
      both ((N.run (π.merged N.who B) n x).map (π.view N.who i)) ((N.run (π.merged N.who B) n x).map (π.view N.who j))
  | 0, x => by simp [run, both, PMF.pure_map]
  | n + 1, x => by
    simp only [run, PMF.map_bind, run_pair quiet hij n]
    unfold tick
    simp only [PMF.bind_map]
    set p := N.step x.2.length (x.1 (N.who x.2.length)) (π.merged N.who B x.2)
    obtain ⟨r0⟩ : Nonempty (St × Out) := ⟨p.support_nonempty.some⟩
    let g : St × Out → Config ι St Out := fun r => (update x.1 (N.who x.2.length) r.1, x.2 ++ [r.2])
    have const : ∀ k : ι, ¬ π.world x.2.length (N.who x.2.length) = π.world x.2.length k → ∀ r,
        (N.run (π.merged N.who B) n (g r)).map (π.view N.who k) = (N.run (π.merged N.who B) n (g r0)).map (π.view N.who k) :=
      fun k hk r => N.run_view_merged π B quiet k n (by simp only [g, view_step, if_neg hk])
    by_cases hw : π.world x.2.length (N.who x.2.length) = π.world x.2.length j
    · have hi : ¬ π.world x.2.length (N.who x.2.length) = π.world x.2.length i := fun h => hij _ (h.symm.trans hw)
      have e := const i hi
      change (p.bind fun r => both ((N.run (π.merged N.who B) n (g r)).map _) ((N.run (π.merged N.who B) n (g r)).map _)) =
        both (p.bind fun r => (N.run (π.merged N.who B) n (g r)).map _) (p.bind fun r => (N.run (π.merged N.who B) n (g r)).map _)
      simp only [e, PMF.bind_const, both, PMF.map_bind]
      exact PMF.bind_comm _ _ _
    · have e := const j hw
      change (p.bind fun r => both ((N.run (π.merged N.who B) n (g r)).map _) ((N.run (π.merged N.who B) n (g r)).map _)) =
        both (p.bind fun r => (N.run (π.merged N.who B) n (g r)).map _) (p.bind fun r => (N.run (π.merged N.who B) n (g r)).map _)
      simp only [e, PMF.bind_const, both, PMF.bind_bind]
end Net

theorem independent : Independent := fun _ _ _ _ _ N π B quiet b n i j h => by
  rw [N.run_pair π B quiet (fun t ht => h (π.split_le (Nat.zero_le t) ht)) n, N.run_view π B quiet i n _ _ rfl,
    N.run_view π B quiet j n _ _ rfl]

theorem merging : Merging := fun _ _ _ _ _ N π B quiet _ n i => N.run_view π B quiet i n _ _ rfl
end LowerBounds.Copies
