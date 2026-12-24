import Seed.Statement.EpochPrinted
import Seed.Proof.EpochReal
import Seed.Proof.KeyLayout
/-! # The epoch on the list of the specification -/
noncomputable section
namespace Seed.EpochReal.World
open Classical Common Seed.Keys Seed.Phase
variable {v : World} {n : ℕ} {b : v.NumberedCore n} (h : Laid (printed n v.f) v.keys.kem b)
  (a : KeyV (Fin n) → Zp) (τ : Fin n × Fin 205 → Zp)

theorem flatMap_filter {α β : Type} (p : α → Bool) (g g' : α → List β) (e : ∀ x, g' x = if p x then g x else []) :
    ∀ l : List α, (l.filter p).flatMap g = l.flatMap g'
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, List.flatMap_cons, e, ← flatMap_filter p g g' e l]
    split_ifs <;> rfl
include h
theorem squares_laid : (⟨b, ∅, 0, ∅⟩ : Game ..).squaresOf a =
    Function.extend (printedSquares n v.f) (fun q => a (q.1, .inl q.2) ^ 2) 0 := funext fun s => by
  by_cases e : ∃ q, printedSquares n v.f q = s
  · obtain ⟨q, rfl⟩ := e
    rw [(printedSquares n v.f).injective.extend_apply]
    exact (congrFun (Keyish.squares (w := (⟨b, ∅, 0, ∅⟩ : Game ..)) h.keyish a q.1) q.2).trans (sq _).symm
  · rw [Function.extend_apply' _ _ _ e, Game.squaresOf, h.square,
      Function.extend_apply' (f := (printed n v.f).sq) _ _ _ e]
    rfl
theorem lists_iff (t : v.Root) : Lists b a τ t ↔
    let y := (⟨b, ∅, 0, ∅⟩ : Game ..).squaresOf a; let ω l := a (b.base.digit l)
    t = b.base.root y ω (b.base.lin y ω (a, τ) + b.base.const y ω) := by
  have g := fun u => Keyish.gives (w := (⟨b, ∅, 0, ∅⟩ : Game ..)) h.keyish a τ u
  have hd := h.holds (printed_reads n v.f)
  rw [Lists, ← squares_laid h]
  dsimp only at g ⊢
  generalize (⟨b, ∅, 0, ∅⟩ : Game ..).squaresOf a = y at g ⊢
  have e : b.base.lin y (fun l => a (b.base.digit l)) (a, τ) + b.base.const y (fun l => a (b.base.digit l)) =
      cut (trueList (v := v) a τ) := by
    rw [h.const, h.lin]
    refine congrArg cut (flatMap_filter _ _ _ (fun u => ?_) _)
    obtain ⟨g1, g2⟩ := g u
    rw [trueEntry]
    cases hs : secret (valsOf a u).1 with
    | none => exact (if_neg fun c => by simpa [hs] using g1.1 (of_decide_eq_true c)).symm
    | some x =>
      refine Eq.trans ?_ (if_pos (decide_eq_true (g1.2 (by rw [hs]; rfl)))).symm
      rw [g2 x hs]
      exact List.append_nil _
  rw [e, show (fun l => a (b.base.digit l)) = fun l => a (l.1, .inr l.2) by rw [h.digit]]
  refine and_iff_left fun u z hz => ?_
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hz
  rw [← e, hd _ _ _ u ((g u).1.2 (by rw [hx]; rfl))]
  exact (g u).2 x hx
omit h
theorem printedClaim (b : v.NumberedCore n) (row digest) : PrintedClaim b row digest := fun h => by
  have e : ∀ d σ, KeysOpen.FalseKeys (numbered b row digest).kem d σ ↔ Unlisted b row digest σ := fun d σ =>
    exists_congr fun θ => and_congr_right fun _ => exists_congr fun t => and_congr_right fun _ => not_congr <|
      exists_congr fun a => and_congr_right fun _ => (lists_iff h a _ t).symm
  refine ⟨claim _, e, fun N B B' L ε η η' γ c ok 𝒜 k hk =>
    le_of_eq_of_le ?_ (claim _ N B B' L ε η η' γ c ok 𝒜 k hk).2.2.2⟩
  exact congrArg (play true 𝒜) (funext fun _ => funext fun d => funext fun σ => propext (e d.1 σ.2).symm)
end Seed.EpochReal.World
