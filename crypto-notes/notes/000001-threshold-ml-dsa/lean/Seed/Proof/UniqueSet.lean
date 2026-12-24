import Seed.Proof.UniqueState
import Seed.Proof.UniqueAlg
/-! # One mask or one part of the coin changed: what the answers and the values of a session keep -/
noncomputable section
namespace Seed.Uq
open Classical Finset Setup
variable {F S U V P K Y : Type} [Field F] {p : Setup F S U V P} {rule : Rule p K} {xs : List (p.Call K)}

/-- The pad and mask that the key k gives, less the pair that gives the true point at its address. -/
def gap (ω : p.Draws K Y) (s : S) (D : p.Deal) (X : p.Fix K) (v : V) (j h : F) (k : K) : p.Pair v :=
  ω.pad s v j h k - if h = 0 then (dealt ω s D j 0).1 v else column ω s D v j h - file ω s D X v j h

section Mask
variable (s : S) (v : V) (j h : F) (k : K)
/-- The draws with the mask of H(pad; (s, v, j, h), k) set to b. -/
def setMask (ω : p.Draws K Y) (b : p.Tag) : p.Draws K Y := { ω with
  pad := fun s' v' j' h' k' => if s' = s ∧ v' = v ∧ j' = j ∧ h' = h ∧ k' = k then ((ω.pad s' v' j' h' k').1, b)
    else ω.pad s' v' j' h' k' }
variable {s v j h k} {ω : p.Draws K Y} {b : p.Tag}

theorem setMask_get : ((setMask s v j h k ω b).pad s v j h k).2 = b := by simp [setMask]
theorem setMask_self : setMask s v j h k ω (ω.pad s v j h k).2 = ω := by
  cases ω
  simp only [setMask, Draws.mk.injEq, true_and, and_true]
  funext s' v' j' h' k'
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc; rfl
  · rfl
theorem setMask_setMask (b' : p.Tag) :
    setMask s v j h k (setMask s v j h k ω b) b' = setMask s v j h k ω b' := by
  simp only [setMask, Draws.mk.injEq, true_and, and_true]
  funext s' v' j' h' k'
  split_ifs <;> rfl

variable (hk : k ≠ trueKey ω s v j h)
include hk
theorem truePad_setMask : truePad (setMask s v j h k ω b) = truePad ω := by
  funext s' v' j' h'
  refine if_neg fun hc => hk ?_
  obtain ⟨rfl, rfl, rfl, rfl, e⟩ := hc
  exact e.symm
theorem honest_setMask : honest (setMask s v j h k ω b) = honest ω := by
  funext s' i x
  simp only [honest, truePad_setMask hk]
  rfl
theorem dealt_setMask : dealt (setMask s v j h k ω b) = dealt ω := by
  funext s' D i x
  simp only [dealt, honest_setMask hk]
theorem coin_setMask : coin (setMask s v j h k ω b) = coin ω := by
  funext s' D x
  simp only [coin, dealt_setMask hk]
theorem check_setMask : check (setMask s v j h k ω b) = check ω := by
  funext s' D v' y
  simp only [check, coin_setMask hk]
theorem column_setMask : column (setMask s v j h k ω b) = column ω := by
  funext s' D v' j' x
  simp only [column, dealt_setMask hk]
theorem point_setMask : point (setMask s v j h k ω b) = point ω := by
  funext s' D v' j'
  simp only [point, column_setMask hk]
theorem trueFile_setMask : trueFile (setMask s v j h k ω b) = trueFile ω := by
  funext s' D v' j' h'
  simp only [trueFile, column_setMask hk, truePad_setMask hk]
/-- A change of an unread mask moves the mask of the gap alone. -/
theorem gap_setMask (D : p.Deal) (X : p.Fix K) :
    gap (setMask s v j h k ω b) s D X v j h k = gap ω s D X v j h k + (0, b - (ω.pad s v j h k).2) := by
  have hp : (setMask s v j h k ω b).pad s v j h k = ω.pad s v j h k + (0, b - (ω.pad s v j h k).2) :=
    Prod.ext (by simp [setMask]) (by simp [setMask])
  simp only [gap, file, hp, dealt_setMask hk, column_setMask hk, trueFile_setMask hk]
  abel

/-- A mask that no honest value reads and no call has asked for changes no answer. -/
theorem rep_setMask (hx : (s, v, j, h, k) ∉ padCalls xs) (real : Bool) (x : p.Call K) (ys : List (p.Call K))
    (hs : x :: ys <:+ xs) : rep rule real (setMask s v j h k ω b) ys x = rep rule real ω ys x := by
  unfold rep
  cases x with
  | hashPad s' v' j' h' k' =>
    refine if_neg fun hc => hx ?_
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hc
    exact mem_padCalls (hs.subset List.mem_cons_self)
  | inspect => simp only [reply, honest_setMask hk]; rfl
  | deal => simp only [reply, trueFile_setMask hk]
  | fix => simp only [reply, coin_setMask hk, column_setMask hk, dealt_setMask hk, check_setMask hk]
  | tail => simp only [reply, point_setMask hk]
  | testSeed => simp only [reply, point_setMask hk]; rfl
  | testTail => simp only [reply, point_setMask hk]; rfl
  | _ => rfl
end Mask

section Coin
variable (s : S) (i₀ : F) (c : ℕ → F)
/-- One at party i₀ of session s, and zero elsewhere. -/
def spot (s' : S) (i : F) : F := if s' = s ∧ i = i₀ then 1 else 0
/-- The polynomial of degree at most n with the value 1 at 0 and the higher coefficients c. -/
def lam (n : ℕ) (x : F) : F := 1 + ∑ k : Fin n, x ^ (k.val + 1) * c k
/-- The draws in which party i₀'s sharing of its part of the coin gains δ times lam. -/
def shift (ω : p.Draws K Y) (δ : p.Coin) : p.Draws K Y := { ω with
  part := fun s' i => ω.part s' i + spot s i₀ s' i • δ
  coef := fun s' i k => ω.coef s' i k + (0, (spot s i₀ s' i * c k) • δ) }
variable {s i₀ c} {ω : p.Draws K Y} {δ : p.Coin}

theorem shift_zero : shift s i₀ c ω 0 = ω := by
  cases ω
  simp [shift, Prod.mk_zero_zero]
theorem shift_shift (δ' : p.Coin) : shift s i₀ c (shift s i₀ c ω δ) δ' = shift s i₀ c ω (δ + δ') := by
  simp [shift, add_assoc]
theorem honest_shift (s' : S) (i x : F) : honest (shift s i₀ c ω δ) s' i x =
    honest ω s' i x + (0, (spot s i₀ s' i * lam c (p.f s') x) • δ) := by
  refine Prod.ext ?_ ?_
  · simp [honest, shift, Prod.fst_sum, truePad, trueKey]
  · simp only [honest, shift, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_add, sum_add_distrib, lam, mul_add,
      mul_one, add_smul, mul_sum, sum_smul, smul_smul, mul_left_comm]
    abel
theorem dealt_shift_fst (s' : S) (D : p.Deal) (i x : F) : (dealt (shift s i₀ c ω δ) s' D i x).1 = (dealt ω s' D i x).1 := by
  unfold dealt
  split_ifs
  · rfl
  · simp [honest_shift]
theorem column_shift : column (shift s i₀ c ω δ) = column ω := by
  funext s' D v j x
  simp only [column, dealt_shift_fst]
theorem point_shift : point (shift s i₀ c ω δ) = point ω := by
  funext s' D v j
  simp only [point, column_shift]
theorem trueFile_shift : trueFile (shift s i₀ c ω δ) = trueFile ω := by
  funext s' D v j h
  simp only [trueFile, column_shift]
  rfl
theorem gap_shift (D : p.Deal) (X : p.Fix K) (v : V) (j h : F) (k : K) :
    gap (shift s i₀ c ω δ) s D X v j h k = gap ω s D X v j h k := by
  simp only [gap, file, dealt_shift_fst, column_shift, trueFile_shift]
  rfl
theorem dealt_shift_other {s' : S} (e : s' ≠ s) : dealt (shift s i₀ c ω δ) s' = dealt ω s' := by
  funext D i x
  simp [dealt, honest_shift, spot, e, Prod.mk_zero_zero]
theorem coin_shift {D : p.Deal} (h1 : i₀ ∈ D.dealers) (h2 : i₀ ∉ D.forged) :
    coin (shift s i₀ c ω δ) s D 0 = coin ω s D 0 + δ := by
  have : ∀ i, (dealt (shift s i₀ c ω δ) s D i 0).2 = (dealt ω s D i 0).2 + if i = i₀ then δ else 0 := fun i => by
    unfold dealt
    by_cases e : i = i₀
    · subst e; simp [h2, honest_shift, spot, lam]
    · split_ifs <;> simp [honest_shift, spot, e]
  simp [coin, this, sum_add_distrib, h1]

/-- Before the coin opens, a shift along a polynomial that vanishes on the corrupt points changes no answer. -/
theorem rep_shift (hX : (after rule xs).fix s = none) (hi : i₀ ∉ corruptIn (after rule xs) s)
    (hc : ∀ z ∈ corruptIn (after rule xs) s, lam c (p.f s) z = 0) (real : Bool) (x : p.Call K)
    (ys : List (p.Call K)) (hs : x :: ys <:+ xs) :
    rep rule real (shift s i₀ c ω δ) ys x = rep rule real ω ys x := by
  have hl := le_of_suffix (rule := rule) hs
  unfold rep
  cases x with
  | inspect s' h =>
    simp only [reply]
    split_ifs with h1 h2
    · have hz : s' = s → h ∈ corruptIn (after rule xs) s := fun e =>
        e ▸ hl.corruptIn s' ((inv_after _ s').1 h1)
      have e1 : spot s i₀ s' h = 0 := if_neg fun e : s' = s ∧ h = i₀ => hi (e.2 ▸ hz e.1)
      have e2 : ∀ i, spot s i₀ s' i * lam c (p.f s') h = 0 := fun i => by
        by_cases e : s' = s
        · rw [e, hc h (hz e), mul_zero]
        · simp [spot, e]
      simp only [honest_shift, e2]
      simp [shift, e1, Prod.mk_zero_zero]
    · simp only [honest_shift]
      simp [tailsOf, shift]
    · rfl
  | deal => simp only [reply, trueFile_shift]
  | fix s' X₀ =>
    by_cases e : s' = s
    · subst e
      have : (after rule (.fix s' X₀ :: ys)).fix s' = none := by
        by_contra hne
        obtain ⟨X, hX'⟩ := Option.ne_none_iff_exists'.1 hne
        simp [hl.2.2 _ _ hX'] at hX
      simp only [reply, this, Option.map_none]
    · have : coin (shift s i₀ c ω δ) s' = coin ω s' := by
        funext D x
        simp only [coin, dealt_shift_other e]
      simp only [reply, check, this, column_shift, dealt_shift_other e]
  | tail => simp only [reply, point_shift]
  | testSeed => simp only [reply, point_shift]; rfl
  | testTail => simp only [reply, point_shift]; rfl
  | _ => rfl

/-- For at most n nonzero points there is a polynomial of degree at most n that is 1 at 0 and 0 on them. -/
theorem exists_lam {n : ℕ} {Z : Finset F} (h0 : (0 : F) ∉ Z) (hn : #Z ≤ n) : ∃ c : ℕ → F, ∀ z ∈ Z, lam c n z = 0 := by
  obtain ⟨h1, h2, h3⟩ := through_spike (M := F) h0 1
  obtain ⟨c, hc⟩ := (h3.mono (Nat.succ_le_succ hn)).tail
  refine ⟨fun k => if h : k < n then c ⟨k, h⟩ else 0, fun z hz => ?_⟩
  have := hc z
  rw [h1, h2 z hz] at this
  simpa [lam] using this.symm
end Coin
end Seed.Uq
