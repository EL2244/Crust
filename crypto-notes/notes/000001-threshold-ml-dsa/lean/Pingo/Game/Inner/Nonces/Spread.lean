import Pingo.Game.Inner.Base
import Pingo.Game.Inner.Kernel
import Common.Tools.Product
import Common.Tools.Same

/-! # Pingo: independent draws on the secrets of attempts

The secrets of the attempts are cells of the state. `St.spread` moves each cell by a kernel of its own. It composes cell by cell,
and it commutes with a program that neither reads nor writes the cells that it moves. -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common Common.Subgaussian
variable {Γ : Family}

theorem pi_one {ι X : Type} [Fintype ι] [DecidableEq ι] (c : ι → X) (i : ι) (q : PMF X) :
    pi (update (fun k => PMF.pure (c k)) i q) = q.map (update c i) := by
  ext z
  rw [pi_apply, PMF.map_apply, tsum_eq_single (z i) fun a ha => by rw [if_neg fun h => ha (by simp [h])],
    Fintype.prod_eq_mul_prod_compl i, update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one fun k hk => ?_, mul_one]
    have ne : k ≠ i := by simpa using hk
    rw [update_of_ne ne, h, update_of_ne ne, PMF.pure_apply, if_pos rfl]
  · obtain ⟨k, hk⟩ := ne_iff.1 h
    have ne : k ≠ i := fun e => hk (by rw [e, update_self])
    rw [update_of_ne ne] at hk
    rw [Finset.prod_eq_zero (i := k) (by simpa using ne) (by rw [update_of_ne ne, PMF.pure_apply, if_neg hk]), mul_zero]

/-- The name of an attempt of one signer. -/
abbrev Idx (Γ : Family) := Dig × Serial × Serial × Place Γ
abbrev Kers (Γ : Family) := Idx Γ → Option (Late Γ) → PMF (Option (Late Γ))
namespace St
def cell (s : St Γ) (i : Idx Γ) : Option (Late Γ) := s.late i.1 i.2.1 i.2.2.1 i.2.2.2
def fill (s : St Γ) (f : Idx Γ → Option (Late Γ)) : St Γ := { s with late := fun p b k j => f (p, b, k, j) }
/-- Each cell moves by its kernel. -/
def spread (d : Kers Γ) (s : St Γ) : PMF (St Γ) := (pi fun i => d i (s.cell i)).map s.fill
/-- The cells in `P` are taken from `f`. -/
def mix (P : Idx Γ → Prop) (f : Idx Γ → Option (Late Γ)) (s : St Γ) : St Γ := s.fill fun i => if P i then f i else s.cell i
theorem fill_cell (s : St Γ) : s.fill s.cell = s := rfl
theorem cell_fill (s : St Γ) (f) : (s.fill f).cell = f := rfl
theorem fill_fill (s : St Γ) (f g) : (s.fill f).fill g = s.fill g := rfl
theorem mix_cell (P) (s : St Γ) : s.mix P s.cell = s := by simp only [mix, ite_self, fill_cell]
theorem spread_bind (d d' : Kers Γ) (s : St Γ) :
    (s.spread d).bind (spread d') = s.spread fun i x => (d i x).bind (d' i) := by
  simp only [spread, PMF.bind_map, pi_bind, PMF.map_bind]; rfl
theorem spread_pure (s : St Γ) : s.spread (fun _ => PMF.pure) = .pure s := by
  simp only [spread, pi_pure, PMF.pure_map]; rfl
theorem spread_one (s : St Γ) (i : Idx Γ) (q : Option (Late Γ) → PMF (Option (Late Γ))) :
    s.spread (update (fun _ => PMF.pure) i q) = (q (s.cell i)).map fun x => s.fill (update s.cell i x) := by
  have e : (fun k => update (fun _ => PMF.pure) i q k (s.cell k)) = update (fun k => PMF.pure (s.cell k)) i (q (s.cell i)) := by
    funext k; by_cases h : k = i
    · subst h; simp only [update_self]
    · simp only [update_of_ne h]
  rw [spread, e, pi_one, PMF.map_comp]; rfl
theorem spread_mix {d : Kers Γ} {P : Idx Γ → Prop} (off : ∀ i, ¬ P i → d i = PMF.pure) (s t : St Γ) :
    (t.mix P s.cell).spread d = (pi fun i => d i (s.cell i)).map (t.mix P ·) := by
  have e : (fun i => d i ((t.mix P s.cell).cell i)) = fun i => (d i (s.cell i)).map fun x => if P i then x else t.cell i := by
    funext i; by_cases h : P i
    · simp only [mix, cell_fill, if_pos h]; exact (PMF.map_id _).symm
    · simp only [mix, cell_fill, if_neg h, off i h, PMF.pure_map]
  rw [spread, e, pi_map, PMF.map_comp]; rfl
end St

variable {Q α : Type} {R : Q → Type}
/-- The program neither reads nor writes the cells in `P`. -/
def Blind (P : Idx Γ → Prop) (p : St Γ → Prog Q R (α × St Γ)) : Prop :=
  ∀ s f, p (s.mix P f) = (fun r => (r.1, r.2.mix P f)) <$> p s
theorem Blind.comm {P : Idx Γ → Prop} {p : St Γ → Prog Q R (α × St Γ)} (b : Blind P p) {d : Kers Γ}
    (off : ∀ i, ¬ P i → d i = PMF.pure) (s : St Γ) :
    (sample (s.spread d) >>= p).Same (p s >>= fun r => (r.1, ·) <$> sample (r.2.spread d)) := fun _ h t => by
  have e := b s s.cell
  rw [St.mix_cell] at e
  refine ext_mean fun φ => ?_
  conv_rhs => rw [e]
  conv_lhs => rw [← St.mix_cell P s, St.spread_mix off]
  simp only [mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_map, St.spread_mix off, b s]
  exact mean_comm ..
end Pingo.Game
