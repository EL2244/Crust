import Graupel.Keygen.Links.Witness.CorruptRun
/-! # The full tapes give draws of 0, and the other values of a run may be drawn first -/
noncomputable section
namespace Graupel.Keygen.Links.Corrupt
open Classical Finset Function Common Common.Threshold Whole Relay Planting
open Tapes (even unif_eq)
open Whole.Control (rate Sizes)
open Whole.Relay (mem_honest)
open Whole.Relay.Rates (still still_own)
open _root_.Graupel.Keygen.Links.Control (full)
open scoped ENNReal
attribute [local irreducible] rowsUnderSk rowsUnderOk places group Group.read phi

/-! ## Draws of 0 -/
theorem scan_full (s K) : scan s K (fun _ => 255) = 0 := by
  have x : ∑ i : Fin 16, (255 : Fin 256).val * 256 ^ i.val = 256 ^ 16 - 1 := by decide +kernel
  have one := Proof.Games.Engine.one_le_Z (s := s) (K := K)
  have low : 256 ^ 16 - 2 * tableEntry s K 16 1 ≠ 0 := fun e => by
    have := (Proof.Games.Engine.zero_mem (s := s) (K := K) (n := 16)).1
    rw [e, Nat.cast_zero, zero_div] at this
    exact this.not_gt (by positivity)
  have none : #{k ∈ Icc 1 K | (256 ^ 16 - 1) / 2 < tableEntry s K 16 k} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun k h => by
    have := Proof.Games.Engine.c_anti (s := s) (K := K) (n := 16) (mem_Icc.1 h).1; omega)
  simp only [scan, x, none, Nat.cast_zero, neg_zero, ite_self]
theorem chained_full (i named) : chained i named (fun _ _ => 255) = 0 := sum_eq_zero fun _ _ => (congrArg _ (scan_full ..)).trans (mul_zero _)
theorem draw_full : { masks full.1 with e := errors full.2.1 } = still := by
  simp only [masks, full, chained_full, ite_self]
  exact congrArg (Draw.mk 0 0 0 0 0 0) (funext₃ fun _ _ _ => by simp only [errors, chained_full, scan_full, ite_self]; rfl)
theorem still_shown (bits) : still.projected bits = 0 := funext₂ fun b r => by
  have zero (j) : (group b).elim (tie still.gamma (autoOf still.mask)) (fun g => flat (still.e g)) j = 0 := by
    cases group b
    · have γ : still.gamma = 0 := funext fun k => still_own (.gamma k)
      have a : autoOf still.mask = 0 := rfl
      simp [γ, a, tie, Checks.padded]
    · rfl
  exact (congrArg₂ (· + ·) (sum_eq_zero fun j _ => (congrArg _ (zero j)).trans (mul_zero _)) (sum_eq_zero fun _ _ => mul_zero _)).trans (add_zero 0)
variable {T N : ℕ} {C : Finset Party}
/-- Uploaders that draw 0 add nothing to the sums. -/
theorem sizes_all {κ f f' P} (e : ∀ i, f' i = if i ∈ C then still else f i) (h : Sizes T N C κ f P) : Sizes T N ∅ κ f' P := by
  have sum {M : Type} [AddCommMonoid M] (φ : Draw → M) (z : φ still = 0) :
      ∑ i ∈ honest N ∅ with i.val < T, φ (f' i) = ∑ i ∈ honest N C with i.val < T, φ (f i) := by
    refine (sum_subset (filter_subset_filter _ fun i m => mem_all.2 (mem_honest.1 m).1) fun i m n => ?_).symm.trans
      (sum_congr rfl fun i m => by rw [e, if_neg (mem_honest.1 (mem_filter.1 m).1).2])
    rw [e, if_pos (by_contra fun c => n (mem_filter.2 ⟨mem_honest.2 ⟨mem_all.1 (mem_filter.1 m).1, c⟩, (mem_filter.1 m).2⟩)), z]
  have mask (p) := sum (·.mask p) rfl
  have own (x) := sum (·.own (.bare x)) (still_own x)
  have shown (b) := sum (·.projected P.bits b) (congrFun (still_shown _) b)
  unfold Sizes at h ⊢
  simp only [mask, own, shown]
  refine ⟨h.1, fun i m => ?_, h.2.2⟩
  rw [e]
  split_ifs with c
  · rw [still_shown]; exact fun _ _ => ⟨neg_nonpos.2 (by positivity), by show (0 : ℤ) < _; positivity⟩
  · exact h.2.1 i (mem_filter.2 ⟨mem_honest.2 ⟨mem_all.1 (mem_filter.1 m).1, c⟩, (mem_filter.1 m).2⟩)

/-! ## The values of a run -/
variable {Λ : Tools} (T N C)
local instance : Finite Coins := inferInstance
/-- The tapes a, with full tapes for the corrupt parties. -/
def filled (a : Party → Coins) (i : Party) : Coins := if i ∈ C then full else a i
def seed (x : Relay.Seed) : Relay.Seed := ⟨x.d, filled C x.a, filled C x.b, x.y⟩
def dealing (d : Whole.Drawn) (a : Party → Coins) : Λ.Hist := dealtOn T N default [] d (fun i => masks (filled C a i).1) (d.coin 0)
def tapes (d : Whole.Drawn) (a b : Party → Coins) : Tab (Spots.Ans (Λ := Λ)) := plant (errorAt (dealing T N C d a)) b (plant maskAt a fun _ => none)
def table (x : Relay.Seed) : Tab (Spots.Ans (Λ := Λ)) := showing (tapes T N C x.d x.a x.b) x.pub
def walk (x : Relay.Seed) (g : (z : Spots Λ) → z.Ans) : Walk Λ :=
  { (seed C x).walk T N (mixed C g) (fun _ => False) True with held := handed N C 0 x.d.whole }
def Good (x : Relay.Seed) : Prop := x.d.made.bit = 1 ∧ Sizes T N C x.d.made x.draws x.pub
variable {T N C}
theorem Good.sizes {x : Relay.Seed} (h : Good T N C x) : Sizes T N ∅ x.d.made (seed C x).draws x.pub := by
  refine sizes_all (fun i => ?_) h.2
  have e (a b) (ea : filled C x.a i = a) (eb : filled C x.b i = b) : (seed C x).draws i = { masks a.1 with e := errors b.2.1 } :=
    congrArg₂ (fun a b : Coins => { masks a.1 with e := errors b.2.1 }) ea eb
  split_ifs with c
  exacts [(e _ _ (if_pos c) (if_pos c)).trans draw_full, e _ _ (if_neg c) (if_neg c)]
theorem rate_eq : .ofReal (rate T N C (·.bit = 1)) = overSeeds fun x => ind (Good T N C x) := by
  refine Eq.trans ?_ (congrArg (mean Whole.Drawn.law) (funext fun d => (Tapes.mean_draws fun f => mean Planting.answers fun y =>
    ind (d.made.bit = 1 ∧ Sizes T N C d.made f (withCoins d.coin y))).symm))
  rw [rate, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true]
  simp only [Whole.Drawn.law, Planting.answers, withCoins, mean_bind', mean_pure', mean_const]
  exact congrArg _ (funext fun _ => mean_comm ..)
theorem tapes_free (d a b) {z : Spots Λ} (h : ∀ y, .inr (.inr y) ≠ z) : tapes T N C d a b z = none :=
  (plant_other fun _ => h _).trans (plant_other fun _ => h _)
theorem worth_seeds (p : Whole.Drawn → Base Λ Prop) :
    (mean Whole.Drawn.law fun d => Relay.worth Relay.law (p d) fun _ => none) = overSeeds fun x => Relay.worth Relay.law (p x.d) (table T N C x) := by
  refine congrArg _ (funext fun d => ?_)
  rw [even_each]
  refine (worth_each Relay.law _ (even Coins) maskAt_inj (fun _ => id) (fun _ _ => congrArg (mean · _) (unif_eq _)) fun _ => rfl).trans
    (congrArg _ (funext fun a => ?_))
  refine (worth_each Relay.law _ (even Coins) (errorAt_inj (dealing T N C d a)) (fun _ => id)
    (fun _ _ => congrArg (mean · _) (unif_eq _)) fun _ => plant_other fun _ => maskAt_ne _ _ _).trans (congrArg _ (funext fun b => ?_))
  exact worth_showing _ (fun _ => tapes_free d a b fun _ => nofun) d.coin
theorem tied (x : Relay.Seed) (fit : Whole.Relay.Fit T N C) {g : (z : Spots Λ) → z.Ans} (h : Relay.Agrees g (table T N C x)) : (walk T N C x g).Tied := by
  have tape : Relay.Agrees g (tapes T N C x.d x.a x.b) := fun z v m => h z v <| by
    rcases z with z | z
    · rw [tapes_free _ _ _ fun _ e => by cases e] at m; cases m
    · simpa [table, showing] using m
  have e := tape.plant (errorAt_inj _) fun _ => plant_other fun _ => maskAt_ne _ _ _
  have m := (e.2.plant maskAt_inj fun _ => rfl).1
  refine ⟨(Nat.zero_le _).trans_lt fit.few, fit.room, fit.most, fun i j _ _ y => ?_, ?_,
    fun i _ => congrArg (fun c : Coins => masks c.1) (if_congr .rfl rfl (m i)), fun i _ => ?_, ?_, rfl⟩
  · rw [Store.str, min_comm, max_comm]; rfl
  · show ∑ j with j.val < N, handed N C 0 x.d.whole j = x.d.whole
    simp only [handed, Pi.zero_apply, sum_const_zero, sub_zero, sum_ite_eq', mem_filter, mem_univ, true_and, if_pos (mem_honest.1 fit.lead_mem).1]
  · have own (f : Draw) (e) : ({ f with e := e } : Draw).own = f.own := rfl
    have same : (walk T N C x g).dealt = dealing T N C x.d x.a := by
      simp only [Walk.dealt, dealtOn, dealing, walk, seed, Seed.walk, Seed.draws, own]; rfl
    rw [same]; exact congrArg (fun c : Coins => errors c.2.1) (if_congr .rfl rfl (e.1 i))
  · have : Whole.Relay.Gives (fun z => g (.inl (.inl z))) x.pub := by constructor <;> apply h <;> simp [table, showing, update_of_ne]
    exact this
end Graupel.Keygen.Links.Corrupt
