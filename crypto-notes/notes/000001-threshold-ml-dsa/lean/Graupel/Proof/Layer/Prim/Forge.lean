import Graupel.Proof.Layer.Box.Spec
import Graupel.Proof.Layer.Prim.Law
open Common.Hop
noncomputable section
namespace Graupel.Proof.Hops.Tool.Hyb
open Classical Function Common
open scoped ENNReal
variable {ι : Type} [Fintype ι] (L : Scheme) (i : ι)
abbrev Claimed (ι : Type) := Option (ι × Signed × L.Sig)
def signing (c : ι × Signed × Key) (s : (ι → Key) × List Signed) : PMF (Option L.Sig × (ι → Key) × List Signed) :=
  let y := L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
  .pure (y, s.1, if c.1 = i ∧ y.isSome then c.2.1 :: s.2 else s.2)
def wonAt (a : Claimed L ι) (s : (ι → Key) × List Signed) : ℝ≥0∞ :=
  indB (decide (∃ y ∈ a, y.1 = i ∧ L.verify (L.gen (s.1 i)).1 y.2.1.1 y.2.1.2 y.2.2 ∧ y.2.1 ∉ s.2))
def forged (B : (ι → L.VK) → Prog (ι × Signed × Key) (Signing L ι) (Claimed L ι)) : ℝ≥0∞ :=
  avg (unif (ι → Key)) fun x => val (signing L i) (wonAt L i) (B fun j => (L.gen (x j)).1) (x, [])
def signHost (c : ι × Signed × Key) (x : ι → Key) :
    Prog ((Signed × Key) ⊕ Empty) (Two (fun _ => Option L.Sig) Nothing) (Option L.Sig × (ι → Key)) := (toSigner L i).host c x
theorem signHost_eq (c : ι × Signed × Key) (x : ι → Key) : signHost L i c x =
    if c.1 = i then .ask (.inl c.2) fun y => .ret (y, x) else .ret (L.sign (L.gen (x c.1)).2 c.2.1.1 c.2.1.2 c.2.2, x) := rfl
theorem euf_toSigner (B : (ι → L.VK) → Prog (ι × Signed × Key) (Signing L ι) (Claimed L ι)) :
    euf L ((toSigner L i).run B) = (forged L i B).toReal := by
  rw [euf, odds_val, val_bind, val_sample, forged, ← avg_update i]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  simp only [val_bind, val_pure]
  refine (val_serve _ _ _ _).trans <| (val_aside ..).trans <| (val_bind ..).trans <| (val_map ..).trans <|
    (val_sample ..).trans <| congrArg _ <| funext fun x => (val_bind ..).trans ?_
  have vk : update (fun j => (L.gen (x j)).1) i (L.gen k).1 = fun j => (L.gen (update x i k j)).1 := by
    funext j; by_cases e : j = i
    · subst e; simp
    · simp [e]
  rw [← vk]
  refine Eq.trans (congrArg (val _ · _ _) (funext₂ fun r t => (val_pure ..).trans ?_))
    (val_project (h := signHost L i) (h' := signing L i) (fun x (t : List Signed × Tab Nothing) => (update x i k, t.1)) (fun c x t G => ?_) (wonAt L i) _ x _)
  · obtain ⟨_ | ⟨j, y⟩, x⟩ := r
    · simp [wonAt]
    · by_cases e : j = i
      · simp [wonAt, e]; erw [update_self]
      · simp [wonAt, e]
  · rw [signHost_eq]
    by_cases e : c.1 = i
    · rw [if_pos e]; refine (val_ask ..).trans ?_; simp [signing, e, both, avg_pure]
      exact (avg_map ..).trans ((avg_pure ..).trans (val_ret ..))
    · rw [if_neg e]; refine (val_ret ..).trans ?_; simp [signing, e, avg_pure]
def logOf (l : List (ι × Signed)) : List Signed := (l.filter (·.1 = i)).map (·.2)
theorem forges (fixes : Fixes) : Forges := fun L ι _ B => by
  simp only [euf_toSigner]
  have fin (i : ι) : forged L i B ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => val_le_one _ _ (fun _ _ => ind_le _) _ _)
  rw [← ENNReal.toReal_sum fun i _ => fin i, forging, chance_on fixes, play, val_bind, val_map, val_sample]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => fin i) ?_
  simp only [forged, ← avg_sum]
  refine avg_mono _ fun x => ?_
  simp only [val_bind, val_pure]
  have one (i : ι) := val_project (g := tab (Z := Empty) (V := Nothing) fun e => e.elim) (R := Signing L ι)
    (h := fun c (s : (ι → Key) × List (ι × Signed)) => let y := L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
      pure (y, s.1, if y.isSome then (c.1, c.2.1) :: s.2 else s.2))
    (h' := signing L i) (fun s _ => (s.1, logOf i s.2)) (fun c s t G => by
      simp only [val_pure, signing, avg_pure]
      by_cases e : c.1 = i <;> cases (L.sign (L.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2) <;> simp [logOf, e])
    (wonAt L i) (B fun j => (L.gen (x j)).1) (x, []) fun _ => none
  refine le_trans ?_ (le_of_eq (Finset.sum_congr rfl fun i _ => one i))
  simp only [val, ← avg_sum, logOf]
  refine avg_mono _ fun ⟨⟨a, s⟩, _⟩ => ?_
  dsimp only
  by_cases w : ∃ y ∈ a, L.verify (L.gen (s.1 y.1)).1 y.2.1.1 y.2.1.2 y.2.2 ∧ (y.1, y.2.1) ∉ s.2
  · obtain ⟨y, hy, v, n⟩ := w
    refine (ind_le _).trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ y.1)))
    have : ∃ z ∈ a, z.1 = y.1 ∧ L.verify (L.gen (s.1 y.1)).1 z.2.1.1 z.2.1.2 z.2.2 ∧
        z.2.1 ∉ (s.2.filter (·.1 = y.1)).map (·.2) := ⟨y, hy, rfl, v, fun m => n (by
      obtain ⟨⟨j, u⟩, hj, e⟩ := List.mem_map.1 m
      obtain ⟨hj, e'⟩ := List.mem_filter.1 hj
      obtain rfl : j = y.1 := by simpa using e'
      exact e ▸ hj)⟩
    simp only [wonAt, decide_eq_true this, indB, if_true]
  · simp only [decide_eq_false w, indB]; exact zero_le
end Graupel.Proof.Hops.Tool.Hyb
