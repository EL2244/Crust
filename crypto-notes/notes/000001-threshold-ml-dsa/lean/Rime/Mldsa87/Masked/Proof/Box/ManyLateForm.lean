import Rime.Mldsa87.Masked.Proof.Box.ManyLateSign
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Core.Many
open Rime.Mldsa87.Constants (wide onCoset)
open Rime.Mldsa87.MaskedForm.Constants (flagLaw acceptCut)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {G : Bytes → Out} {κ κ' : Type} {m : ℕ} {i : Fin ρ.n}
theorem fixed_sample {β : Type} (p : PMF β) : fixed (V := fun _ : Bytes => Out) G (sample p) = p := PMF.bind_pure p
def fill (s : Many.State ρ W κ) (v : List κ') (t : Cover) : Many.State ρ W κ' := ⟨s.k, s.asked, s.img, s.shares, s.lost, v, t⟩
def pickOf (k : Start) (key : Vec 8 Fq) (mu : Dig) (off : Masked.Wraps ρ) (w : Fin ρ.K → Vec 8 Fq) (o : Fin ρ.K → Fin 8 → Out)
    (j : Fin ρ.K) : Option Pick := pickOn k.g ρ.hidden key mu (cellsAt k.A ρ.t ρ.hidden (off j) (w j)) (o j)
def wrote (k : Start) (t : Cover) (mu : Dig) (off : Masked.Wraps ρ) (w : Fin ρ.K → Vec 8 Fq) (o : Fin ρ.K → Fin 8 → Out) : Cover :=
  t.puts (fun j => points mu (cellsAt k.A ρ.t ρ.hidden (off j) (w j))) o
def highs (w : Fin ρ.K → Vec 8 Fq) : Option (Fin ρ.K → High) := some fun k => cellOf (w k)
section
variable {r : Many.State ρ W (Box ρ W)} {b : Box ρ W} {off : Masked.Wraps ρ}
theorem held_idle (h : r.img = none ∨ ∀ b ∈ r.contents[m]?, ¬ (¬ r.lost ∧ i ∈ b.honest ∧ b.x i = none)) :
    Many.held C' .fresh (.bind m i off) r = pure (none, r) := by
  rcases hi : r.img with _ | img
  · simp only [Many.held, hi]
  rcases hb : r.contents[m]? with _ | b
  · simp only [Many.held, hi, hb]
  · simp only [Many.held, hi, hb, if_neg (h.resolve_left (by simp [hi]) b hb)]
theorem held_bind {img} (hi : r.img = some img) (hb : r.contents[m]? = some b) (h : ¬ r.lost ∧ i ∈ b.honest ∧ b.x i = none) (F) :
    mean (fixed G (Many.held C' .fresh (.bind m i off) r)) F = mean (each ρ.K fun _ => law ρ) fun x =>
      if ¬ b.spoilt ∧ ∀ j ∈ b.honest, ((put b i x).x j).isSome then mean (unif (Fin ρ.K → Fin 8 → Out)) fun o =>
        F (highs (imgs r.k.A x), fill r (r.contents.set m { put b i x with picks := some (pickOf r.k (∑ C, img C) b.mu off (imgs r.k.A x) o) })
          (wrote r.k r.set b.mu off (imgs r.k.A x) o))
      else F (highs (imgs r.k.A x), fill r (r.contents.set m (put b i x)) r.set) := by
  simp only [Many.held, hi, hb, if_pos h, reduceCtorEq, if_false, if_true]
  rw [fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun x _ => ?_
  by_cases e : ¬ b.spoilt ∧ ∀ j ∈ b.honest, ((put b i x).x j).isSome
  · rw [if_pos e, if_pos (by exact e), fixed_bind, fixed_sample, mean_bind]
    refine mean_congr _ fun o _ => ?_
    rw [fixed_pure, mean_pure, fill, hi]; rfl
  · rw [if_neg e, if_neg (by exact e), fixed_pure, mean_pure, fill, hi]; rfl
theorem held_skip {c₀} (h : ∀ b ∈ r.contents[m]?, b.x i = none ∨ r.shares i = none ∨ (b.flags i).isSome) :
    Many.held C' .fresh (.sign m i c₀) r = pure (none, r) := by
  rcases hb : r.contents[m]? with _ | b
  · simp only [Many.held, hb]
  have := h b hb
  rcases hx : b.x i with _ | x <;> rcases hE : r.shares i with _ | E <;> rcases hf : b.flags i with _ | f <;>
    simp only [Many.held, hb, hx, hE, hf]
  simp [hx, hE, hf] at this
theorem held_open {c₀ x E} (hb : r.contents[m]? = some b) (hx : b.x i = some x) (hE : r.shares i = some E) (hf : b.flags i = none)
    (hp : b.picks = none) (F) : let f (u : Coins ρ) (k) := (steered c₀ k).any fun ch => acceptCut ρ ch (shareOf E i b.S) (x k) (u k)
    mean (fixed G (Many.held C' .fresh (.sign m i c₀) r)) F = mean (unif (Coins ρ)) fun u =>
      F (some fun k => (none, f u k, none), fill r (r.contents.set m (mark b i (f u))) r.set) := by
  simp only [Many.held, hb, hx, hE, hf, hp]
  rw [fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun u _ => ?_
  simp only [fixed_pure, mean_pure, fill, mark, hp, Option.elim, Option.bind, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
theorem held_done {c₀ x E p} (hb : r.contents[m]? = some b) (hx : b.x i = some x) (hE : r.shares i = some E) (hf : b.flags i = none)
    (hp : b.picks = some p) (F) : let f (u : Coins ρ) (k) := ((p k).map (·.c)).any fun ch => acceptCut ρ ch (shareAt r.shares b i) (x k) (u k)
    mean (fixed G (Many.held C' .fresh (.sign m i c₀) r)) F = mean (unif (Coins ρ)) fun u =>
      F (some (shown r.shares (mark b i (f u)) p (f u)), fill r (r.contents.set m (mark b i (f u))) r.set) := by
  simp only [Many.held, hb, hx, hE, hf, hp]
  rw [fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun u _ => ?_
  simp only [fixed_pure, mean_pure, fill, mark, hp, Option.elim, Option.bind, Option.isSome_some, true_and, shareAt, hE, Option.getD_some]
  rfl
end
section
variable {r : Many.State ρ W (Content ρ W)} {b : Content ρ W} {off : Masked.Wraps ρ}
theorem staged_idle (h : r.img = none ∨ ∀ b ∈ r.contents[m]?, ¬ (¬ r.lost ∧ i ∈ b.honest ∧ b.w i = none)) :
    staged C' .real (.bind m i off) r = pure (none, r) := by
  rcases hi : r.img with _ | img
  · simp only [staged, hi]
  rcases hb : r.contents[m]? with _ | b
  · simp only [staged, hi, hb]
  · simp only [staged, hi, hb, if_neg (h.resolve_left (by simp [hi]) b hb)]
theorem staged_bind {img} (hi : r.img = some img) (hb : r.contents[m]? = some b) (h : ¬ r.lost ∧ i ∈ b.honest ∧ b.w i = none) (F) :
    mean (fixed G (staged C' .real (.bind m i off) r)) F = mean (each ρ.K fun _ => (law ρ).map (image r.k.A)) fun w =>
      if ¬ b.spoilt ∧ ∀ j ∈ b.honest, ((putW b i w).w j).isSome then mean (unif (Fin ρ.K → Fin 8 → Out)) fun o =>
        mean (each ρ.K fun k => (pickOf r.k (∑ C, img C) b.mu off w o k).elim (pure (none, [], none)) fun p => (some p, ·) <$>
          planLaw (ρ := ρ) .real r.k.A p.c (fun j => shareOf ((r.shares (b.member j)).getD 0) (b.member j) b.S)
            fun j => ((putW b i w).w (b.member j)).elim 0 (· k)) fun plan =>
          F (highs w, fill r (r.contents.set m (pin (putW b i w) plan)) (wrote r.k r.set b.mu off w o))
      else F (highs w, fill r (r.contents.set m (putW b i w)) r.set) := by
  simp only [staged, hi, hb, if_pos h, if_true]
  rw [fixed_bind, fixed_sample, mean_bind]
  refine mean_congr _ fun w _ => ?_
  by_cases e : ¬ b.spoilt ∧ ∀ j ∈ b.honest, ((putW b i w).w j).isSome
  · rw [if_pos e, if_pos (by exact e), fixed_bind, fixed_sample, mean_bind]
    refine mean_congr _ fun o _ => ?_
    rw [fixed_bind, fixed_sample, mean_bind]
    refine mean_congr _ fun p _ => ?_
    rw [fixed_pure, mean_pure, fill, hi]; rfl
  · rw [if_neg e, if_neg (by exact e), fixed_pure, mean_pure, fill, hi]; rfl
theorem staged_skip {c₀} (h : ∀ b ∈ r.contents[m]?, b.w i = none ∨ r.shares i = none ∨ i ∈ b.signed) :
    staged C' .real (.sign m i c₀) r = pure (none, r) := by
  rcases hb : r.contents[m]? with _ | b
  · simp only [staged, hb]
  have := h b hb
  rcases hx : b.w i with _ | x <;> rcases hE : r.shares i with _ | E <;> by_cases hf : i ∈ b.signed <;>
    simp only [staged, hb, hx, hE, hf, decide_true, decide_false]
  simp [hx, hE, hf] at this
theorem staged_open {c₀ w E} (hb : r.contents[m]? = some b) (hx : b.w i = some w) (hE : r.shares i = some E) (hf : i ∉ b.signed)
    (hp : b.plan = none) (F) : mean (fixed G (staged C' .real (.sign m i c₀) r)) F =
    mean (each ρ.K fun k => (steered c₀ k).elim (pure false) fun ch => flag (ρ := ρ) .real r.k.A ch (shareOf E i b.S) (w k)) fun f =>
      F (some fun k => (none, f k, none), fill r (r.contents.set m (markW b i)) r.set) := by
  simp only [staged, hb, hx, hE, hf, hp, decide_false, fixed_map, fixed_sample, mean_map, fill, markW]
theorem staged_done {c₀ w E} (hb : r.contents[m]? = some b) (hx : b.w i = some w) (hE : r.shares i = some E) (hf : i ∉ b.signed)
    (hp : b.plan.isSome) (F) : mean (fixed G (staged C' .real (.sign m i c₀) r)) F =
      F (some (shownW (markW b i) (b.plan.getD fun _ => (none, [], none)) i), fill r (r.contents.set m (markW b i)) r.set) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hp
  simp only [staged, hb, hx, hE, hf, hp, decide_false, fixed_map, fixed_pure, mean_map, mean_pure, fill, markW, Option.getD_some]
  rfl
end
end Rime.Mldsa87.MaskedForm.Core.Late
