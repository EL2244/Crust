import Nunatak.Proof.Adder.Correct
import Nunatak.Proof.Adder.Triangle
/-! # What each evaluator receives

Each bit that an evaluator receives under a mask is its own seed bit, which it lacks, plus a value that reads only seed bits
of earlier steps. So, slot after slot, the uniform seed makes it uniform (`unif_map_tri`). The top bits that an evaluator
receives are the output plus its own share, and its own share is fixed by what it received before. -/
noncomputable section
namespace Nunatak.Adder
open Classical Common Finset Function

/-- The place of a slot, and 0 for the products of the first digit. -/
def Slot.place {n : ℕ} : Slot n → ℕ
  | .carry i => i
  | .first _ => 0
  | .mask i => i
  | .prod i => i

section Local
variable (S : Shape) (r : ℕ → Bit)

theorem a_congr {L L' : Local S.n} {p i : ℕ} (ho : L.own = L'.own) (hh : ∀ l, Slot.place l < p → L.half l = L'.half l)
    (hi : i < p) : L.a i = L'.a i := by
  simp only [Local.a, carryAt, ho]
  split
  · rename_i h; rw [hh _ (by simp only [Slot.place]; omega)]
  · rfl

theorem maskAt_congr {f f' : Slot S.n → Bit} {p q : ℕ} (hh : ∀ l, Slot.place l < p → f l = f' l) (hq : q < p) :
    maskAt f q = maskAt f' q := by
  unfold maskAt; split
  · rw [hh _ (by simp only [Slot.place]; omega)]
  · rfl

theorem prodAt_congr {f f' : Slot S.n → Bit} {p q : ℕ} (hh : ∀ l, Slot.place l < p → f l = f' l) (hq : q < p) :
    prodAt f q = prodAt f' q := by
  unfold prodAt; split
  · rw [hh _ (by simp only [Slot.place]; omega)]
  · rfl

theorem firstDigit_congr {L L' : Local S.n} (hw : S.w = 2 ∨ S.w = 3) (ho : L.own = L'.own)
    (hh : ∀ l, Slot.place l < S.w → L.half l = L'.half l) : L.firstDigit r S.w = L'.firstDigit r S.w := by
  have h0 : ∀ j, L.half (.first j) = L'.half (.first j) := fun j => hh _ (by simp only [Slot.place]; omega)
  have ha : ∀ i, i < S.w → L.a i = L'.a i := fun i hi => a_congr S ho hh hi
  unfold Local.firstDigit
  split
  · rw [ha 0 (by omega), ha 1 (by omega), h0]
  · rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), h0, h0, h0, h0]

/-- The shares of the carry into place `p` read the evaluators' halves only at slots of earlier places. -/
theorem shares_local (hw : S.w = 2 ∨ S.w = 3) (L₁ L₂ L₁' L₂' : Local S.n) (ho₁ : L₁.own = L₁'.own)
    (ho₂ : L₂.own = L₂'.own) (h1 : L₁.one = L₁'.one) (h2 : L₂.one = L₂'.one) :
    ∀ p, S.w ≤ p → (∀ l, Slot.place l < p → L₁.half l = L₁'.half l ∧ L₂.half l = L₂'.half l) →
      shares S r L₁ L₂ p = shares S r L₁' L₂' p := by
  intro p hwp
  induction p, hwp using Nat.le_induction with
  | base =>
    intro hh
    rw [shares_low S r L₁ L₂ le_rfl, shares_low S r L₁' L₂' le_rfl,
      firstDigit_congr S r hw ho₁ fun l hl => (hh l hl).1, firstDigit_congr S r hw ho₂ fun l hl => (hh l hl).2]
  | succ p hwp ih =>
    intro hh
    have hh₁ : ∀ l, Slot.place l < p + 1 → L₁.half l = L₁'.half l := fun l hl => (hh l hl).1
    have hh₂ : ∀ l, Slot.place l < p + 1 → L₂.half l = L₂'.half l := fun l hl => (hh l hl).2
    have e := ih fun l hl => hh l (by omega)
    by_cases hpb : p < S.b
    · rw [shares_step S r L₁ L₂ hwp hpb, shares_step S r L₁' L₂' hwp hpb, e,
        maskAt_congr S hh₁ (Nat.lt_succ_self p), maskAt_congr S hh₂ (Nat.lt_succ_self p)]
      simp only [Local.step, a_congr S ho₁ hh₁ (Nat.lt_succ_self p), a_congr S ho₂ hh₂ (Nat.lt_succ_self p),
        maskAt_congr S hh₁ (Nat.lt_succ_self p), maskAt_congr S hh₂ (Nat.lt_succ_self p),
        prodAt_congr S hh₁ (Nat.lt_succ_self p), prodAt_congr S hh₂ (Nat.lt_succ_self p), h1, h2]
    · rw [shares_top S r L₁ L₂ hwp (by omega), shares_top S r L₁' L₂' hwp (by omega), e]
      simp only [Local.top, Local.topCarry, a_congr S ho₁ hh₁ (Nat.lt_succ_self p),
        a_congr S ho₂ hh₂ (Nat.lt_succ_self p), h1, h2]

/-- The second evaluator's shares are fixed by its own values, the first evaluator's bits in the steps, and the sum bits. -/
theorem shares_snd_eq (L₁ L₁' L₂ : Local S.n) :
    ∀ p, S.w ≤ p →
      (∀ q, S.w ≤ q → q < S.b → q < p →
        (shares S r L₁ L₂ q).1 + maskAt L₁.half q = (shares S r L₁' L₂ q).1 + maskAt L₁'.half q) →
      (∀ q, S.b ≤ q → q < p →
        L₁.top r q (shares S r L₁ L₂ q).1 + L₂.top r q (shares S r L₁ L₂ q).2 =
          L₁'.top r q (shares S r L₁' L₂ q).1 + L₂.top r q (shares S r L₁' L₂ q).2) →
      (shares S r L₁ L₂ p).2 = (shares S r L₁' L₂ p).2 := by
  intro p hwp
  induction p, hwp using Nat.le_induction with
  | base => intro _ _; rw [shares_low S r L₁ L₂ le_rfl, shares_low S r L₁' L₂ le_rfl]
  | succ p hwp ih =>
    intro hi hii
    have e := ih (fun q a b c => hi q a b (by omega)) (fun q a b => hii q a (by omega))
    by_cases hpb : p < S.b
    · rw [shares_step S r L₁ L₂ hwp hpb, shares_step S r L₁' L₂ hwp hpb]
      dsimp only
      rw [hi p hwp hpb (Nat.lt_succ_self p), e]
    · rw [shares_top S r L₁ L₂ hwp (by omega), shares_top S r L₁' L₂ hwp (by omega)]
      dsimp only
      rw [hii p (by omega) (Nat.lt_succ_self p), e]

/-- The first evaluator's shares are fixed by its own values, the second evaluator's bits in the steps, and the sum bits. -/
theorem shares_fst_eq (L₁ L₂ L₂' : Local S.n) :
    ∀ p, S.w ≤ p →
      (∀ q, S.w ≤ q → q < S.b → q < p →
        (shares S r L₁ L₂ q).2 + maskAt L₂.half q = (shares S r L₁ L₂' q).2 + maskAt L₂'.half q) →
      (∀ q, S.b ≤ q → q < p →
        L₁.top r q (shares S r L₁ L₂ q).1 + L₂.top r q (shares S r L₁ L₂ q).2 =
          L₁.top r q (shares S r L₁ L₂' q).1 + L₂'.top r q (shares S r L₁ L₂' q).2) →
      (shares S r L₁ L₂ p).1 = (shares S r L₁ L₂' p).1 := by
  intro p hwp
  induction p, hwp using Nat.le_induction with
  | base => intro _ _; rw [shares_low S r L₁ L₂ le_rfl, shares_low S r L₁ L₂' le_rfl]
  | succ p hwp ih =>
    intro hi hii
    have e := ih (fun q a b c => hi q a b (by omega)) (fun q a b => hii q a (by omega))
    by_cases hpb : p < S.b
    · rw [shares_step S r L₁ L₂ hwp hpb, shares_step S r L₁ L₂' hwp hpb]
      dsimp only
      rw [hi p hwp hpb (Nat.lt_succ_self p), e]
    · rw [shares_top S r L₁ L₂ hwp (by omega), shares_top S r L₁ L₂' hwp (by omega)]
      dsimp only
      rw [hii p (by omega) (Nat.lt_succ_self p), e]
end Local

section Pads
variable (S : Shape) (iA iB iC : ℕ)

/-- The time of a slot for seed `A`: the carry, mask and product of place `i` come in turn, after the first digit. -/
def timeA {n : ℕ} : Slot n → ℕ
  | .carry i => 3 * i
  | .first _ => 0
  | .mask i => 3 * i + 1
  | .prod i => 3 * i + 2

/-- What the second evaluator receives adds to each bit `u` of seed `A`: the dealt value, or the first evaluator's share of
the carry into a step. -/
def padA (sB : Seed S.n) (l : Slot S.n) (u : Seed S.n) : Bit :=
  if Dealt S l then dealtValue (aBits iA iB) (carries (bit iA) (bit iB)) (fun i => maskAt u i + maskAt sB i) l
  else match l with
    | .mask p => if S.w ≤ p.val ∧ p.val < S.b then
        (shares S (bit (iC + 1)) (L₁Of S iA u) (L₂Of S iA iB u sB) p).1 else 0
    | _ => 0

/-- The time of a slot for seed `B`: only its masks are read, in the order of their places. -/
def timeB {n : ℕ} : Slot n → ℕ
  | .mask i => i
  | _ => 0

/-- What the first evaluator receives adds to each mask bit `u` of seed `B`: the second evaluator's share of the carry. -/
def padB (sA : Seed S.n) (l : Slot S.n) (u : Seed S.n) : Bit :=
  match l with
  | .mask p => if S.w ≤ p.val ∧ p.val < S.b then
      (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB sA u) p).2 else 0
  | _ => 0

theorem maskAt_of_lt {f : Slot S.n → Bit} {i : ℕ} (h : i < S.n) : maskAt f i = f (.mask ⟨i, h⟩) := by
  simp only [maskAt, dif_pos h]

theorem toE₂Of_congr (sB u u' : Seed S.n) (l : Slot S.n) (hl : u l = u' l)
    (hm : ∀ i : Fin S.n, l = .prod i → u (.mask i) = u' (.mask i)) :
    toE₂Of S iA iB u sB l = toE₂Of S iA iB u' sB l := by
  unfold toE₂Of
  split
  · rw [hl]; congr 1
    cases l with
    | prod i => simp only [dealtValue, maskAt_of_lt S i.2, hm i rfl]
    | _ => rfl
  · rfl

theorem toE₂Of_congrB (sA u u' : Seed S.n) (l : Slot S.n)
    (hm : ∀ i : Fin S.n, l = .prod i → u (.mask i) = u' (.mask i)) :
    toE₂Of S iA iB sA u l = toE₂Of S iA iB sA u' l := by
  unfold toE₂Of
  split
  · congr 1
    cases l with
    | prod i => simp only [dealtValue, maskAt_of_lt S i.2, hm i rfl]
    | _ => rfl
  · rfl

theorem padA_local (hS : S.Ok) (sB : Seed S.n) :
    ∀ j u u', (∀ i, timeA i < timeA j → u i = u' i) → padA S iA iB iC sB j u = padA S iA iB iC sB j u' := by
  intro j u u' h
  cases j with
  | carry i => rfl
  | first j => rfl
  | prod i =>
    simp only [padA, dealtValue, maskAt_of_lt S i.2, h (.mask i) (by simp only [timeA]; omega)]
  | mask p =>
    simp only [padA]
    rw [if_neg (show ¬ Dealt S (.mask p) from id), if_neg (show ¬ Dealt S (.mask p) from id)]
    split
    · rename_i hp
      congr 1
      refine shares_local S _ hS.1 (L₁Of S iA u) (L₂Of S iA iB u sB) (L₁Of S iA u') (L₂Of S iA iB u' sB)
        rfl rfl rfl rfl p (by omega) fun l hl => ?_
      have hu : ∀ l : Slot S.n, Slot.place l < p → u l = u' l := fun l hl' =>
        h l (by cases l <;> simp only [timeA, Slot.place] at hl' ⊢ <;> omega)
      refine ⟨hu l hl, ?_⟩
      cases l with
      | mask i => rfl
      | prod i =>
        exact toE₂Of_congr S iA iB sB u u' _ (hu _ hl) fun i' hi' => by
          rw [← Slot.prod.inj hi']; exact h (.mask i) (by simp only [timeA, Slot.place] at hl ⊢; omega)
      | carry i => exact toE₂Of_congr S iA iB sB u u' _ (hu _ hl) fun _ h' => by cases h'
      | first j => exact toE₂Of_congr S iA iB sB u u' _ (hu _ hl) fun _ h' => by cases h'
    · rfl

theorem padB_local (hS : S.Ok) (sA : Seed S.n) :
    ∀ j u u', (∀ i, timeB i < timeB j → u i = u' i) → padB S iA iB iC sA j u = padB S iA iB iC sA j u' := by
  intro j u u' h
  cases j with
  | mask p =>
    simp only [padB]
    split
    · rename_i hp
      congr 1
      refine shares_local S _ hS.1 (L₁Of S iA sA) (L₂Of S iA iB sA u) (L₁Of S iA sA) (L₂Of S iA iB sA u')
        rfl rfl rfl rfl p (by omega) fun l hl => ⟨rfl, ?_⟩
      cases l with
      | mask i => exact h (.mask i) (by simp only [timeB, Slot.place] at hl ⊢; omega)
      | prod i =>
        exact toE₂Of_congrB S iA iB sA u u' _ fun i' hi' => by
          rw [← Slot.prod.inj hi']; exact h (.mask i) (by simp only [timeB, Slot.place] at hl ⊢; omega)
      | carry i => exact toE₂Of_congrB S iA iB sA u u' _ fun _ h' => by cases h'
      | first j => exact toE₂Of_congrB S iA iB sA u u' _ fun _ h' => by cases h'
    · rfl
  | carry i => rfl
  | first j => rfl
  | prod i => rfl
end Pads

section Views
variable (S : Shape) (iA iB iC : ℕ)

theorem masked₂_eq (sB u : Seed S.n) : (run S iA iB iC u sB).masked₂ S = fresh₂ S (tri (padA S iA iB iC sB) u) := by
  simp only [Run.masked₂, fresh₂]
  refine Prod.ext (funext fun l => ?_) (funext fun p => ?_)
  · dsimp only
    rw [run_dealer]
    by_cases h : Dealt S l
    · rw [toE₂Of_dealt S iA iB u sB h, if_pos h]
      simp only [tri, padA, if_pos h]
      ring
    · simp only [toE₂Of, if_neg h]
  · dsimp only
    by_cases hpb : p.val < S.b
    · rw [if_pos hpb, run_fromE₁]
      by_cases hwp : S.w ≤ p.val
      · simp only [Local.sends]
        rw [if_pos ⟨hwp, hpb⟩, if_pos ⟨hwp, hpb⟩]
        simp only [tri, padA]
        rw [if_neg (show ¬ Dealt S (.mask p) from id)]
        simp only [if_pos (And.intro hwp hpb), L₁Of]
        rw [maskAt_of_lt S p.2]
        ring
      · simp only [Local.sends]
        rw [if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega), if_neg (show ¬ S.b ≤ p.val by omega),
          if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega)]
    · rw [if_neg hpb, if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega)]

theorem masked₁_eq (sA u : Seed S.n) : (run S iA iB iC sA u).masked₁ S = fresh₁ S (tri (padB S iA iB iC sA) u) := by
  funext p
  simp only [Run.masked₁, fresh₁]
  by_cases hpb : p.val < S.b
  · rw [if_pos hpb, run_fromE₂]
    by_cases hwp : S.w ≤ p.val
    · simp only [Local.sends]
      rw [if_pos ⟨hwp, hpb⟩, if_pos ⟨hwp, hpb⟩]
      simp only [tri, padB, if_pos (And.intro hwp hpb)]
      rw [maskAt_L₂, maskAt_of_lt S p.2]
      ring
    · simp only [Local.sends]
      rw [if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega), if_neg (show ¬ S.b ≤ p.val by omega),
        if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega)]
  · rw [if_neg hpb, if_neg (show ¬ (S.w ≤ p.val ∧ p.val < S.b) by omega)]
end Views

theorem fresh : Fresh := by
  intro S iA iB iC hS
  refine ⟨fun sB => ?_, fun sA => ?_⟩
  · have e : (fun sA => (run S iA iB iC sA sB).masked₂ S) = fresh₂ S ∘ tri (padA S iA iB iC sB) :=
      funext fun u => masked₂_eq S iA iB iC sB u
    rw [e, ← PMF.map_comp, unif_map_tri timeA _ (padA_local S iA iB iC hS sB)]
  · have e : (fun sB => (run S iA iB iC sA sB).masked₁ S) = fresh₁ S ∘ tri (padB S iA iB iC sA) :=
      funext fun u => masked₁_eq S iA iB iC sA u
    rw [e, ← PMF.map_comp, unif_map_tri timeB _ (padB_local S iA iB iC hS sA)]

theorem fromE₁_eq {n : ℕ} (ρ : Run n) (p : Fin n) : ρ.fromE₁ p = ρ.out p + ρ.fromE₂ p := by
  rw [Run.out, add_assoc, two_eq_zero, add_zero]

theorem fromE₂_eq {n : ℕ} (ρ : Run n) (p : Fin n) : ρ.fromE₂ p = ρ.out p + ρ.fromE₁ p := by
  rw [Run.out, add_comm (ρ.fromE₁ p), add_assoc, two_eq_zero, add_zero]

/-- The second evaluator: two values of `I_A` with the same output, and a seed `A` moved by a bijection, give the same view. -/
theorem hides₂ (S : Shape) (iC : ℕ) (hS : S.Ok) (iA iA' iB : ℕ) (sB : Seed S.n)
    (hout : ∀ p, S.b ≤ p → p < S.n → bit (iA + iB + iC + 1) p = bit (iA' + iB + iC + 1) p) :
    (unif (Seed S.n)).map (fun sA => ((run S iA iB iC sA sB).dealer, (run S iA iB iC sA sB).fromE₁)) =
      (unif (Seed S.n)).map (fun sA => ((run S iA' iB iC sA sB).dealer, (run S iA' iB iC sA sB).fromE₁)) := by
  let e := triEquiv timeA (padA S iA iB iC sB) (padA_local S iA iB iC hS sB)
  let e' := triEquiv timeA (padA S iA' iB iC sB) (padA_local S iA' iB iC hS sB)
  conv_rhs => rw [← unif_map_equiv (e.trans e'.symm), PMF.map_comp]
  congr 1
  funext u
  let u' := (e.trans e'.symm) u
  show ((run S iA iB iC u sB).dealer, (run S iA iB iC u sB).fromE₁) =
    ((run S iA' iB iC u' sB).dealer, (run S iA' iB iC u' sB).fromE₁)
  have hu : tri (padA S iA' iB iC sB) u' = tri (padA S iA iB iC sB) u := by
    show e' (e'.symm (e u)) = e u
    rw [Equiv.apply_symm_apply]
  have hm : (run S iA' iB iC u' sB).masked₂ S = (run S iA iB iC u sB).masked₂ S := by
    rw [masked₂_eq, masked₂_eq, hu]
  have hd : (run S iA' iB iC u' sB).dealer = (run S iA iB iC u sB).dealer := congrArg Prod.fst hm
  have hlow : ∀ p : Fin S.n, p.val < S.b → (run S iA' iB iC u' sB).fromE₁ p = (run S iA iB iC u sB).fromE₁ p := by
    intro p hp
    have := congrFun (congrArg Prod.snd hm) p
    simp only [Run.masked₂, if_pos hp] at this
    exact this
  have hL₂ : L₂Of S iA' iB u' sB = L₂Of S iA iB u sB := by
    have h' : toE₂Of S iA' iB u' sB = toE₂Of S iA iB u sB := hd
    simp only [L₂Of, h']
  have hO : ∀ q : Fin S.n, S.b ≤ q.val → (run S iA' iB iC u' sB).out q = (run S iA iB iC u sB).out q := fun q hq => by
    rw [correct S iA' iB iC u' sB hS q hq, correct S iA iB iC u sB hS q hq, hout q hq q.2]
  have hc₂ : ∀ p, S.w ≤ p → p ≤ S.n → (shares S (bit (iC + 1)) (L₁Of S iA' u') (L₂Of S iA' iB u' sB) p).2 =
      (shares S (bit (iC + 1)) (L₁Of S iA u) (L₂Of S iA iB u sB) p).2 := by
    intro p hwp hpn
    rw [hL₂]
    apply shares_snd_eq S _ _ _ _ p hwp
    · intro q hwq hqb _
      have h' := hlow ⟨q, by have := hS.2.2; omega⟩ hqb
      rw [run_fromE₁, run_fromE₁, hL₂] at h'
      simp only [Local.sends, if_pos (And.intro hwq hqb)] at h'
      exact h'
    · intro q hbq hqp
      have h' := hO ⟨q, by omega⟩ hbq
      rw [Run.out, Run.out, run_fromE₁, run_fromE₂, run_fromE₁, run_fromE₂, hL₂] at h'
      simp only [Local.sends, if_neg (show ¬ (S.w ≤ q ∧ q < S.b) by omega), if_pos hbq] at h'
      exact h'
  refine (Prod.ext hd (funext fun p => ?_)).symm
  by_cases hp : p.val < S.b
  · exact hlow p hp
  · have hbp : S.b ≤ p.val := by omega
    show (run S iA' iB iC u' sB).fromE₁ p = (run S iA iB iC u sB).fromE₁ p
    rw [fromE₁_eq, fromE₁_eq (run S iA iB iC u sB), hO p hbp, run_fromE₂, run_fromE₂, hc₂ p (by have := hS.2.1; omega) p.2.le,
      hL₂]

/-- The first evaluator: two values of `I_B` with the same output, and a seed `B` moved by a bijection, give the same view. -/
theorem hides₁ (S : Shape) (iC : ℕ) (hS : S.Ok) (iA iB iB' : ℕ) (sA : Seed S.n)
    (hout : ∀ p, S.b ≤ p → p < S.n → bit (iA + iB + iC + 1) p = bit (iA + iB' + iC + 1) p) :
    (unif (Seed S.n)).map (fun sB => (run S iA iB iC sA sB).fromE₂) =
      (unif (Seed S.n)).map (fun sB => (run S iA iB' iC sA sB).fromE₂) := by
  let e := triEquiv timeB (padB S iA iB iC sA) (padB_local S iA iB iC hS sA)
  let e' := triEquiv timeB (padB S iA iB' iC sA) (padB_local S iA iB' iC hS sA)
  conv_rhs => rw [← unif_map_equiv (e.trans e'.symm), PMF.map_comp]
  congr 1
  funext u
  let u' := (e.trans e'.symm) u
  show (run S iA iB iC sA u).fromE₂ = (run S iA iB' iC sA u').fromE₂
  have hu : tri (padB S iA iB' iC sA) u' = tri (padB S iA iB iC sA) u := by
    show e' (e'.symm (e u)) = e u
    rw [Equiv.apply_symm_apply]
  have hm : (run S iA iB' iC sA u').masked₁ S = (run S iA iB iC sA u).masked₁ S := by
    rw [masked₁_eq, masked₁_eq, hu]
  have hlow : ∀ p : Fin S.n, p.val < S.b → (run S iA iB' iC sA u').fromE₂ p = (run S iA iB iC sA u).fromE₂ p := by
    intro p hp
    have := congrFun hm p
    simp only [Run.masked₁, if_pos hp] at this
    exact this
  have hO : ∀ q : Fin S.n, S.b ≤ q.val → (run S iA iB' iC sA u').out q = (run S iA iB iC sA u).out q := fun q hq => by
    rw [correct S iA iB' iC sA u' hS q hq, correct S iA iB iC sA u hS q hq, hout q hq q.2]
  have hc₁ : ∀ p, S.w ≤ p → p ≤ S.n → (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB' sA u') p).1 =
      (shares S (bit (iC + 1)) (L₁Of S iA sA) (L₂Of S iA iB sA u) p).1 := by
    intro p hwp hpn
    apply shares_fst_eq S _ _ _ _ p hwp
    · intro q hwq hqb _
      have h' := hlow ⟨q, by have := hS.2.2; omega⟩ hqb
      rw [run_fromE₂, run_fromE₂] at h'
      simp only [Local.sends, if_pos (And.intro hwq hqb)] at h'
      exact h'
    · intro q hbq hqp
      have h' := hO ⟨q, by omega⟩ hbq
      rw [Run.out, Run.out, run_fromE₁, run_fromE₂, run_fromE₁, run_fromE₂] at h'
      simp only [Local.sends, if_neg (show ¬ (S.w ≤ q ∧ q < S.b) by omega), if_pos hbq] at h'
      exact h'
  refine (funext fun p => ?_).symm
  by_cases hp : p.val < S.b
  · exact hlow p hp
  · have hbp : S.b ≤ p.val := by omega
    rw [fromE₂_eq, fromE₂_eq (run S iA iB iC sA u), hO p hbp, run_fromE₁, run_fromE₁, hc₁ p (by have := hS.2.1; omega) p.2.le]

theorem hides : Hides := fun S iC hS =>
  ⟨fun iA iA' iB sB hout => hides₂ S iC hS iA iA' iB sB hout, fun iA iB iB' sA hout => hides₁ S iC hS iA iB iB' sA hout⟩
end Nunatak.Adder
