import LargeTables.Proof.Honest.Defs
import SeedEngine.Proof.Sharing

/-! # An honest batch: the values in the rounds of the check -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped TensorProduct
namespace Setting
variable {G : Setting} {ρ : G.Rg}
theorem sum_pads {β : Type} [AddCommGroup β] (π : Sym2 G.H → β) : ∑ j, padded j π = 0 := by
  have : ∑ j, padded j π = ∑ x : G.H × G.H, if x.2 ≠ x.1 then signed x.1 x.2 (π s(x.1, x.2)) else 0 := by
    rw [Fintype.sum_prod_type]; simp only [padded, ← sum_filter, filter_ne']
  rw [this]
  refine sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ h e => h (if_neg (by simpa using congrArg Prod.fst e))) (fun _ _ => mem_univ _) fun _ _ => rfl
  obtain ⟨a, b⟩ := x
  rcases lt_trichotomy a b with h | h | h
  · simp [signed, h, h.ne, h.ne', h.not_gt, Sym2.eq_swap]
  · simp [h]
  · simp [signed, h, h.ne, h.ne', h.not_gt, Sym2.eq_swap]
namespace Program
variable {P : G.Program} {v : G.Seen}
theorem folded_append (y : G.Pts) (l : G.Seen) {i : ℕ} (hi : i < v.length) : P.folded ρ y (v ++ l) i = P.folded ρ y v i := by
  induction i with
  | zero => simp only [folded, Seen.coins, List.getElem?_append_left hi]
  | succ i ih => simp only [folded, Seen.coins, List.getElem?_append_left hi, ih (by omega)]
theorem error_append (w : G.Slotted) (l : G.Seen) {i : ℕ} (hi : i < v.length) : P.error w (v ++ l) ρ i = P.error w v ρ i := by
  simp only [error, folded_append _ l hi]
theorem trueLevel_append (w : G.Slotted) (l : G.Seen) {i : ℕ} (hi : i < v.length) (m) : P.trueLevel w (v ++ l) ρ i m = P.trueLevel w v ρ i m := by
  simp only [trueLevel, folded_append _ l hi]
theorem trueOpen_append (w : G.Slotted) (l : G.Seen) (hi : (P.blocks ρ).length < v.length) (s) : P.trueOpen w (v ++ l) ρ s = P.trueOpen w v ρ s := by
  simp only [trueOpen, final, folded_append _ l hi]
theorem length_le_height (hρ : ρ ∈ P.rings) : (P.blocks ρ).length ≤ P.height := le_sup (f := fun ρ => (P.blocks ρ).length) hρ
theorem Good.height_le (g : P.Good) : P.height ≤ G.top := Finset.sup_le fun ρ hρ => (g.checks ρ hρ).2.1
/-- With a blind in its domain and a true reply to Open, S is the blind times the error. -/
theorem blindSum_true {w : G.Slotted} {o} (a : Fin (G.kind ρ).ℓ → G.V ρ) (hb : ∀ s t, w s ρ (.blind t) = algebraMap _ (G.P ρ) (a t))
    (ho : ∀ s, o ρ s = P.trueOpen w v ρ s) : P.blindSum w v o ρ = (∑ t, a t • (G.kind ρ).coords t) * P.error w v ρ (P.blocks ρ).length := by
  simp only [blindSum, blindAt, hb, ho, Kind.join_algebraMap, Kind.T_left, error, List.drop_length, List.prod_nil, range_one, sum_singleton, mul_sum,
    map_sub, Kind.T_eps_left, trueOpen, final, mul_comm ((P.folded ρ _ v _).Y 0)]
end Program

namespace Fixed
variable {F : G.Fixed} {sl : G.H → G.Pts}
theorem Alg.checked (ok : F.Ok) (h : F.Alg F.P.depth sl) : Fit F.P.Checked univ (F.pts sl) (through univ (F.pts sl)) :=
  Fit.through (fun ρ x hx => h.fits ρ x hx.1) (by have := ok.ok.two_lt; omega)
theorem rowRound_le (ok : F.Ok) (z : G.Row ρ) : F.rowRound z ≤ F.P.depth := by
  cases z with
  | value v => simp only [rowRound]; cases F.P.value ρ v; exacts [Nat.zero_le _, ok.good.round_le _]
  | guard x i => exact ok.good.slice_le x
  | further _ => exact le_rfl
  | _ => exact ok.good.liftRound_le _
theorem Alg.error_zero (ok : F.Ok) (h : F.Alg F.P.depth sl) (hρ : ρ ∈ F.P.rings) (v : G.Seen) : F.P.error (through univ (F.pts sl)) v ρ 0 = 0 := by
  simp [Program.error_zero (ok.good.checks ρ hρ).2.2.2.1, h.rows ρ _ (rowRound_le ok _)]
theorem Alg.blind (ok : F.Ok) (h : F.Alg F.P.depth sl) (hρ : ρ ∈ F.P.rings) :
    ∃ a : Fin (G.kind ρ).ℓ → G.V ρ, ∀ s t, through univ (F.pts sl) s ρ (.blind t) = algebraMap _ (G.P ρ) (a t) := by
  have d := ok.good.depth; have p := (ok.ok.shapes ρ).2
  choose a ha using fun t => (p.2 _).1 (h.shaped ρ (.blind t) (by simp [Program.slice, hρ]) (by simp only [Program.slice, hρ, if_true]; omega)).2
  exact ⟨a, fun s t => by rw [← ha t s]; exact (Ring.Shape.values_on (G.plain ρ) _ _ (by rw [p.1]; exact mem_univ s)).symm⟩
/-- The list of y fits the degree f'. -/
theorem Alg.form (ok : F.Ok) (h : F.Alg F.P.depth sl) (c : G.Coins) (l : G.H) (hρ : ρ ∈ F.P.rings) :
    listAt ρ G.f' (fun j => F.P.formPoint j (F.pts sl j) c) ((G.kind ρ).pts.x l) = F.P.formPoint l (F.pts sl l) c ρ := by
  obtain ⟨m, hm⟩ := Program.form_fits (P := F.P) (S := univ) (fun x hx => (h.shaped ρ x hx (ok.good.slice_le x)).1) c
  simp only [listAt, Algebra.smul_def]
  exact hm.point (subset_univ _) (by rw [ok.ok.shown.2]; omega) (mem_univ l)
/-- The list of μ_* fits the degree f. -/
theorem Alg.last (ok : F.Ok) (h : F.Alg F.P.depth sl) (hρ : ρ ∈ F.P.rings) : ∃ m, (G.kind ρ).Has (G.kind ρ).up univ G.f (fun j => F.P.lastPoint (F.pts sl j) ρ) m ∧
    m G.base = (G.kind ρ).glue (through univ (F.pts sl) G.base ρ <| .last ·) := by
  have d := ok.good.depth; have two := ok.ok.two_lt; have := G.f_le
  simp only [Program.lastPoint, hρ, if_true]
  refine ⟨_, Kind.has_glue fun t => Ring.Fits.has ?_ (by omega), rfl⟩
  simpa [Program.held, Ring.Shape.deg] using (h.shaped ρ (.last t) (by simp [Program.slice, hρ]) (by simp only [Program.slice, hρ, if_true]; omega)).1
/-- The reply to Open is true. -/
theorem Alg.opened (ok : F.Ok) (h : F.Alg F.P.depth sl) (hρ : ρ ∈ F.P.rings) (v : G.Seen) (s : G.σ) :
    ∑ l, (G.kind ρ).right (weight ρ l s) * (F.P.openTerm (F.pts sl l) v (F.drafts l) ρ + (G.kind ρ).join ((F.c l).2.1 ρ <| .opened ·)) =
      F.P.trueOpen (through univ (F.pts sl)) v ρ s := by
  have z := (ok.words ρ).2.2.2.2.2 hρ
  have e : ∑ l, (G.kind ρ).right (weight ρ l s) * (G.kind ρ).join (fun t => (F.drafts l - F.c l).2.1 ρ (.opened t)) = 0 := by
    simp only [← Kind.join_mul]
    simp only [Kind.join]
    rw [sum_comm]
    exact sum_eq_zero fun t _ => by rw [← TensorProduct.tmul_sum]; exact (congrArg _ (z t s)).trans (TensorProduct.tmul_zero ..)
  rw [← Program.open_sum ok.ok ok.good hρ (h.checked ok) v s, ← sub_zero (∑ _, _ * (F.P.final ρ _ v).Y 0), ← e, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [Program.openTerm, hρ, if_true, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply, Kind.join_sub]; ring
end Fixed
end Setting
end LargeTables
