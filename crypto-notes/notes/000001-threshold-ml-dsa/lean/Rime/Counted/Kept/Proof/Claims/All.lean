import Rime.Counted.Kept.Proof.Claims.Narrow
import Rime.Counted.Kept.Proof.Plan
import Rime.Counted.Proof.Claims.All
open _root_.Cost Rime.Model
noncomputable section
set_option exponentiation.threshold 1100
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Kept
open Classical Finset Common Cost.Val Rime.Keygen Rime.Counted
open Rime
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {D : Val → PMF ℤ} {c : Row → ℕ → ℕ → ℕ}

theorem five (H : Hyps x D) (P : Parts c) : ∃ F : Family x Reduction, ∀ y A, Brief x A → let T (i) := ownSteps x y (c x.ρ i)
    AllFast x D y c T A F ∧ (held x A).Le (advantages x D y Sum.isLeft T A F) := by
  obtain ⟨u, h⟩ := P x D H
  choose U hU using u
  have : Nonempty Reduction := ⟨U true ⟨_, H.fit.honest⟩⟩
  have k (r) (hr : r < x.W.qG) (j) (hj : j < x.ρ.n ^ 2) (n) (hn : n < x.W.qRun) := (h r hr).1 j hj ⟨n, hn⟩
  choose K hK using k
  have p (r) (hr : r < x.W.qG) := (h r hr).2.1
  have l (r) (hr : r < x.W.qG) := (h r hr).2.2.1
  have s (r) (hr : r < x.W.qG) := (h r hr).2.2.2
  choose! P hP using p
  choose! L hL using l
  choose! S hS using s
  refine ⟨⟨fun use j => U use (if g : Honest (G := x.G) j then ⟨j, g⟩ else ⟨_, H.fit.honest⟩),
    fun r j n => if g : r < x.W.qG ∧ j < x.ρ.n ^ 2 ∧ n < x.W.qRun then K r g.1 j g.2.1 n g.2.2 else this.some, P, L, S⟩,
    fun y A pre => ⟨⟨fun use j => (hU use _ y A pre).1, fun r hr => ⟨fun j hj n hn => ?_, fun j => (hP r hr j y A pre).1,
      (hL r hr y A pre).1, (hS r hr y A pre).1⟩⟩, fun use j (g : Honest (G := x.G) j) => ?_, fun r hr j hj n hn => ?_,
      fun r hr j => ?_, fun r hr => ⟨abs_nonneg _, ?_⟩, fun r hr => ?_⟩⟩
  · simp only [dif_pos (show _ ∧ _ ∧ _ from ⟨hr, hj, hn⟩)]; exact (hK r hr j hj n hn y A pre).1
  · simp only [held, advantages, dif_pos g]; exact plain_near H (hU use _ y A pre).2
  · simp only [held, advantages, dif_pos (show _ ∧ _ ∧ _ from ⟨hr, hj, hn⟩), dif_pos hn]
    exact (cca_near H tiny (by positivity) (hK r hr j hj n hn y A pre).2).trans_eq (by norm_num)
  · simp only [held, advantages]
    exact (held_near H tiny (by positivity) (Laws.held_counters (x := x) H.row _ r j) ((hP r hr j y A pre).2 () (by decide))).trans_eq (by norm_num)
  · simp only [held, advantages]
    exact (mlwe_near (slack ..) (by positivity) (hL r hr y A pre).2 _).trans_eq (by ring)
  · have := target_near (slack ..) (by positivity) (hS r hr y A pre).2
    have p : (0 : ℝ) ≤ x.ε * ownSteps x y (c x.ρ 4) := by positivity
    simp only [held, advantages]
    linarith
variable {h : Fin x.ρ.n} {y : Prices} {A : Adversary x}
theorem chained_at {i j C E T ans φ a g q n n' s} : Chained (x.at h) i j C E T ans φ a g q n n' s = Chained x i j C E T ans φ a g q n n' s := rfl
section
variable {i T : ℕ} {c : ℕ → ℕ} {M : Reduction} {I' Q' α' : Type} {R' : Q' → Type} [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)] [Cost.Data α']
  [Nonempty α'] {below : Q' → Bool}
theorem Fast.at (f : Fast (x.at h) D y i c T (atParty x h A) M I' R' α' below) : Fast x D y i c T A M I' R' α' below := by
  obtain ⟨φ, Φ, C, s, t, p⟩ := f
  have r := renames x h true
  have k (z) : kind (x.at h) (toParty x h z) = kind x z := by rcases z with (z | z) | z <;> rfl
  simp only [Copies, env_at, lends_at, chained_at] at t
  refine ⟨φ, Φ, C, s, (r.costs (I := Keys x.ρ x.W) (A := A) (fun s u => ?_) t).1, r.pointwise (E := library x D y i) p⟩
  refine ⟨r.quick (fun z => by rw [k, r.call]) u.1, ⟨u.2.1.1, u.2.1.2.1, fun z o l => ?_⟩, u.2.2⟩
  exact r.call z ▸ u.2.1.2.2 (toParty x h z) (by rwa [left_toParty]) (by rwa [r.call])
end
theorem allFast_at {T} {F : Family (x.at h) Reduction} (f : AllFast (x.at h) D y c T (atParty x h A) F) : AllFast x D y c T A F.back :=
  ⟨fun use j => (f.1 use j).at, fun r hr => let g := f.2 r hr
    ⟨fun j hj m hm => (g.1 j hj m hm).at, fun j => (g.2.1 j).at, g.2.2.1.at, g.2.2.2.at⟩⟩
theorem seats (H : Hyps x D) (P : Parts c) : ∃ F : Fin x.ρ.n → Family x Reduction,
    ∀ y A, Brief x A → let T (i) := ownSteps x y (c x.ρ i); (∀ h, AllFast x D y c T A (F h)) ∧
      ∀ h ∉ x.W.C, ∀ a b e k v, Bound.Choice.Ok ⟨a, b, x.tries⟩ → Tests.Ok e x.ρ → Counts.Under k x.W → Pos v → Fresh v →
        v.Bounds Sum.isLeft A →
        (Shake.game e (x.at h).C (x.at h).S k False x.weak).chance (atParty x h A) ≤ bound x (advantages x D y Sum.isLeft T A (F h)) a b v := by
  choose F hF using fun h (g : h ∉ x.W.C) => five (H.at g) P
  refine ⟨fun h => if g : h ∉ x.W.C then (F h g).back else (F _ H.fit.honest).back, fun y A p => ?_⟩
  have one (h g) := hF h g y _ (p.at (h := h))
  refine ⟨fun h => ?_, fun h g a b e k v ok eo u pos f gv => ?_⟩
  · dsimp only
    split_ifs with g
    exacts [allFast_at (one _ _).1, allFast_at (one _ _).1]
  · dsimp only
    rw [dif_pos g]
    refine (game_le (H.at g) ok eo u pos f (Moves.named_bounds _ _ _ (left_toParty x h) _ v gv)
      (Moves.named_sends _ _ _ (left_toParty x h) _ _ p.1) (one h g).2).trans ?_
    rw [side_back]
    exact side_le H.row ok (Counted.allFast_at (b := true) H (one h g).1.narrow).2 pos f
theorem claims_of (P : Parts c) : Unforgeable c := by
  intro x D row ok short fit floor samples caps
  obtain ⟨F, hF⟩ := seats ⟨row, ok, short, fit, floor, samples, caps⟩ P
  refine ⟨F, fun y A p => ⟨(hF y A p).1, fun a b e k ok eo u => against fun v pos f g => ?_⟩⟩
  have one (j hj) := (hF y A p).2 j hj a b e k v ok eo u pos f g
  refine ⟨?_, (union_le A).trans (sum_le_sum fun j hj => one j (mem_sdiff.1 hj).2)⟩
  exact (congrArg _ (atParty_self x A)).ge.trans (one x.W.h fit.honest)
end Rime.Counted.Kept
