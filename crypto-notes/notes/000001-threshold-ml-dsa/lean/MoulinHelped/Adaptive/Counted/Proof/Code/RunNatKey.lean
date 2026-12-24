-- Counterpart under static corruption: `MoulinHelped.Proof.Game.Run.NatKey`.
import MoulinHelped.Adaptive.Counted.Proof.Code.Base
import MoulinHelped.Adaptive.Counted.Proof.Code.RunNatBatch
import MoulinHelped.Proof.Game.Run.NatKey
open Moulin
namespace MoulinHelped.Adaptive
attribute [local instance] Bad.none
open Finset Shared.Games Moulin.Proof
attribute [local irreducible] Program.Maps
variable {S T : Type} [AddCommGroup S] [Module Fp S] [One S] [AddCommGroup T] [Module Fp T] [One T] (g : S →ₗ[Fp] T)

omit [One S] [One T] in
theorem map_val (x : Num S) : (x.map g).val = g x.val := by simp [Num.val, Num.map, map_sum]

omit [One S] [One T] in
theorem maps_gram (r : Row) (s : ℕ → S) :
    (gram r s).Maps g (fun a b => b = ((fun i => g (a.1 i)), g a.2)) (gram r fun i => g (s i)) := by
  unfold gram
  refine maps_bind g (fun h h' hh => ?_) _ _ (maps_masked g true 128 _ 0 _ 0 ?_ fun _ => by simp)
  · obtain rfl : h' = fun i => g (h i) := funext hh
    refine maps_bind g (fun x x' hx => maps_pure g ?_) _ _ (maps_masked g false 1 _ 0 _ 0 ?_ fun _ => by simp)
    · rw [hx 0]; congr 1; funext i; simp [map_below, intt, map_sum]
    · simp [Function.comp_def, map_below, intt, map_sum]
  · simp [Function.comp_def, map_slot]

omit [One S] [One T] in
theorem maps_gram' (r : Row) (s : ℕ → S) (s' : ℕ → T) (hs : ∀ i, s' i = g (s i)) :
    (gram r s).Maps g (fun a b => b = ((fun i => g (a.1 i)), g a.2)) (gram r s') := by
  obtain rfl : s' = fun i => g (s i) := funext hs
  exact maps_gram g r s

theorem maps_keyTest (hg : g 1 = 1) (r : Row) (c : ℕ → Num S) (x : ℕ → S) :
    (keyTest r c x).Maps g (fun a b => ∀ i, b i = g (a i)) (keyTest r (fun i => (c i).map g) fun i => g (x i)) := by
  unfold keyTest
  refine maps_bind g (fun o o' ho => ?_) _ _ (maps_tell g 2 [] _ [] _ rfl fun i => by simp [map_val])
  subst ho
  refine maps_bind g (fun l l' hl => ?_) _ _ (maps_all g (R := fun a b => ∀ j, b j = pmap g (a j))
    (by simp [pmap, Prod.zero_eq_mk]) _ _ (fun n => ?_) 4)
  · obtain rfl : l' = fun n j => pmap g (l n j) := funext fun n => funext (hl n)
    refine maps_masked g true 2 _ _ _ _ ?_ fun i => ?_
    · simp [pmap, Function.comp_def]
    · simp only [pmap, map_add, map_sub]
      split_ifs <;> simp [hg]
  · rw [segments_map g hg]
    refine maps_map g (fun a b hab j => ?_) (maps_rounds g 4 _)
    subst hab
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases a[j]? <;> simp [pmap, Prod.zero_eq_mk]

theorem maps_keyTest' (hg : g 1 = 1) (r : Row) (c : ℕ → Num S) (c' : ℕ → Num T) (hc : ∀ i, c' i = (c i).map g)
    (x : ℕ → S) (x' : ℕ → T) (hx : ∀ i, x' i = g (x i)) :
    (keyTest r c x).Maps g (fun a b => ∀ i, b i = g (a i)) (keyTest r c' x') := by
  obtain rfl : c' = fun i => (c i).map g := funext hc
  obtain rfl : x' = fun i => g (x i) := funext hx
  exact maps_keyTest g hg r c x

omit [One S] [One T] in
theorem maps_trits (n : ℕ) (a : ℕ → S) (a' : ℕ → T) (ha : ∀ i, a' i = g (a i)) :
    (trits n a).Maps g (fun t t' => ∀ i, t' i = g (t i)) (trits n a') := by
  obtain rfl : a' = fun i => g (a i) := funext ha
  unfold trits
  refine maps_bind g (fun sq sq' hs => ?_) _ _ (maps_masked g false n _ 0 _ 0 (by simp [Function.comp_def]) fun _ => by simp)
  obtain rfl : sq' = fun i => g (sq i) := funext hs
  refine maps_bind g (fun y y' hy => ?_) _ _ (maps_tell g n _ 0 _ 0 (by simp [Function.comp_def]) fun _ => by simp)
  subst hy
  exact maps_bind g (fun _ _ _ => maps_pure g fun i => by simp [map_below]) _ _ (maps_need g _)

attribute [local irreducible] trits in
theorem maps_making (hg : g 1 = 1) (r : Row) (kept e : ℕ → S) :
    (keygenProgram r kept e).Maps g (fun o o' => Outputs.map g o = o') (keygenProgram r (fun i => g (kept i)) fun i => g (e i)) := by
  unfold keygenProgram
  refine maps_bind g (fun z z' hz => ?_) _ _ (maps_par g _ _ _ _
    (maps_bind g (fun t t' ht => maps_par g _ _ _ _ (maps_masked g true 4352 [] _ [] _ rfl fun i => ?_)
      (maps_gram' g r _ _ fun i => by simp [ht])) _ _ (maps_trits g 5632 _ _ fun _ => rfl))
    (maps_all g (R := fun a b => b.1 = (fun j => g (a.1 j)) ∧ b.2 = a.2) (by simp; rfl) _ _ (fun c => ?_) 6))
  · obtain ⟨⟨tied, gm, x1⟩, gates⟩ := z
    obtain ⟨⟨tied', gm', x1'⟩, gates'⟩ := z'
    dsimp only at hz
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hz
    obtain rfl : tied' = fun i => g (tied i) := funext h₁
    simp only [Prod.mk.injEq] at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    have hgates : gates' = fun c => ((fun j => g ((gates c).1 j)), (gates c).2) := funext fun c => by
      obtain ⟨h₄, h₅⟩ := h₃ c; exact Prod.ext h₄ h₅
    subst hgates
    dsimp only
    refine maps_bind g (fun _ _ _ => ?_) _ _ (maps_need g _)
    refine maps_bind g (fun bits bits' hb => ?_) _ _ (maps_keyTest' g hg r _ _ (fun i => ?_) _ _ (fun i => ?_))
    · obtain rfl : bits' = fun i => g (bits i) := funext hb
      refine maps_pure g ?_
      simp only [Outputs.map]
      congr 1
      funext x k
      cases x
      case key => dsimp only; split_ifs <;> rfl
      all_goals (simp [map_below, after]) <;> rfl
    · simp only [Num.map, after, map_bit g hg]; rfl
    · split_ifs <;> simp
  · by_cases h : i < 2816
    · simp [h, ht]
    · simp [h, map_sum, map_bit g hg]
  · refine maps_bind g (fun p p' hp => ?_) _ _ (maps_paired g 22 _ _ fun _ => map_bit g hg _ |>.symm)
    obtain rfl : p' = fun j => g (p j) := funext hp
    refine maps_bind g (fun a b hab => ?_) _ _ (maps_less' g hg _ _ ?_ P)
    · subst hab
      exact maps_bind g (fun y y' hy => maps_pure g ⟨rfl, by rw [hy]⟩) _ _ (maps_good g 1 _ _ fun _ => rfl)
    · simp only [Num.map, after, map_bit g hg]; rfl

theorem natural : Natural := by
  intro S T _ _ _ _ _ _ g hg r kept e K live
  exact ⟨maps_batching g hg r kept e K live, maps_making g hg r kept e⟩
end MoulinHelped.Adaptive
