import Pingo.Game.Inner.Ledger.Merge
import Pingo.Coin.Proof.Masks

/-! # Pingo: the kept bits of the masks of scores

A change of the kept bits of a pool moves the masks of its honest signers by any values, and it is one to one. -/
noncomputable section
namespace Pingo.Game.Scoring
open Classical Finset Function
open Common Coin
variable {Γ : Family} {C : Finset (Party Γ)} {L : Layout Γ} {T : Tapes Γ} {H H' : Hid Γ} {pid : Dig}

abbrev Spot (Γ : Family) := Sets Γ.row.T Γ.row.f ⊕ Place Γ × Place Γ

/-- The bits of a pool in the table of honest groups. -/
abbrev Bits (Γ : Family) := Serial → Serial → Place Γ → Fin 13 → Spot Γ → Bool
instance : Fintype (Bits Γ) :=
  haveI : Fintype (Fin 13 → Spot Γ → Bool) := inferInstance
  inferInstanceAs (Fintype (Serial → Serial → Place Γ → Fin 13 → Spot Γ → Bool))
def bitsOf (H : Hid Γ) (pid : Dig) : Bits Γ := fun b k i m => H (.bit pid b k i m)
def written (H : Hid Γ) (pid : Dig) (v : Bits Γ) : Hid Γ
  | .bit p b k i m => if p = pid then v b k i m else H (.bit p b k i m)
  | c => H c
theorem bitsOf_written (v : Bits Γ) : bitsOf (written H pid v) pid = v := by funext b k i m; simp [bitsOf, written]
theorem bitsOf_written_ne {p : Dig} (h : p ≠ pid) (v : Bits Γ) : bitsOf (written H pid v) p = bitsOf H p := by
  funext b k i m; simp [bitsOf, written, h]
theorem written_apply (v : Bits Γ) (c : Cell Γ) (u : Spot Γ) :
    written H pid v c u = H c u ∨ ∃ b k i m, c = .bit pid b k i m ∧ v b k i m u ≠ bitsOf H pid b k i m u := by
  cases c with
  | bit p b k i m =>
    by_cases e : p = pid
    · subst e
      exact (Classical.em _).imp (fun h : v b k i m u = bitsOf H p b k i m u => by simp only [written, if_true]; exact h) fun h => ⟨b, k, i, m, rfl, h⟩
    · simp [written, e]
  | _ => exact .inl rfl
theorem written_injective {τ : Bits Γ → Bits Γ} (i : Injective τ) : Injective fun H => written H pid (τ (bitsOf H pid)) := by
  intro H H' e
  have b : bitsOf H pid = bitsOf H' pid := i (by simpa only [bitsOf_written] using congrArg (bitsOf · pid) e)
  funext c
  have := congrFun e c
  cases c with
  | bit p b' k i m =>
    by_cases h : p = pid
    · subst h; exact congrFun (congrFun (congrFun (congrFun b b') k) i) m
    · simpa [written, h] using this
  | _ => exact this

variable (C L T) in
/-- The mask of the score of place `p`, from the tapes and its bits `w` in the table. -/
def maskOf (pid : Dig) (b k : Serial) (p : Place Γ) (w : Fin 13 → Spot Γ → Bool) : Score := (Coin.mask p fun m U =>
  if Hidden (Seeds.within L.S.toEmbedding C) U then w m (.inl U) else T (L.group U) (.bit pid b k p m) : ℕ)
theorem mask_merge (b k : Serial) (p : Place Γ) : (Coin.mask p (bitsAt (merge C L T H) L pid b k p) : Score) =
    maskOf C L T pid b k p (bitsOf H pid b k p) := by
  unfold maskOf bitsAt; congr 2; funext m U; exact cellsAt_merge ..
theorem maskOf_corrupt {b k : Serial} {p : Place Γ} (c : L.S p ∈ C) (w) :
    maskOf C L T pid b k p w = (Coin.mask p (bitsAt T L pid b k p) : ℕ) := by
  simp only [maskOf, mask, maskBit, bitSum]
  refine congrArg _ (sum_congr rfl fun m _ => ?_)
  refine congrArg (fun x => 2 ^ m.val * (value x % 2)) (funext fun U => ?_)
  by_cases h : p ∈ U.1
  · simp [without, h]
  · simp [without, h, not_hidden c h, bitsAt, cellsAt]

variable (C L) in
/-- The spot holds the kept bit of the honest place `p`. -/
def Kept (p : Place Γ) (u : Spot Γ) : Prop := L.S p ∉ C ∧ ∃ U, u = .inl U ∧ L.kept C p U
theorem exists_move (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (b k : Serial) (δ : Score) (p : Place Γ) :
    ∃ τ : (Fin 13 → Spot Γ → Bool) → Fin 13 → Spot Γ → Bool, Injective τ ∧ ∀ w, (∀ m u, τ w m u ≠ w m u → Kept C L p u) ∧
      maskOf C L T pid b k p (τ w) = maskOf C L T pid b k p w + if L.S p ∈ C then 0 else δ := by
  by_cases c : L.S p ∈ C
  · exact ⟨id, injective_id, fun w => ⟨fun _ _ e => (e rfl).elim, by simp [c]⟩⟩
  obtain ⟨U, kept, hid, out⟩ := exists_kept r few c
  let put (w : Fin 13 → Spot Γ → Bool) (x : Fin 13 → Bool) m := update (w m) (.inl U) (x m)
  have bij w : Bijective fun x => maskOf C L T pid b k p (put w x) := by
    convert Coin.Proof.kept_bijective (fun m V => if Hidden (Seeds.within L.S.toEmbedding C) V then w m (.inl V)
      else T (L.group V) (.bit pid b k p m)) (kept := fun _ => U) fun _ => out using 2 with x
    unfold maskOf; congr 2; funext m V
    by_cases e : V = U
    · simp [e, put, hid]
    · simp [e, put]
  choose z hz using fun w => (bij w).2 (maskOf C L T pid b k p w + δ)
  refine ⟨fun w => put w (z w), fun w w' e => ?_, fun w => ⟨fun m u e => ⟨c, U, by_contra fun n => e ?_, kept⟩, ?_⟩⟩
  · have same x : put w x = put w' x := by
      have := congrArg (put · x) e
      simpa only [put, update_idem] using this
    have self w : put w (fun m => w m (.inl U)) = w := by simp only [put, update_eq_self]
    have m : maskOf C L T pid b k p w = maskOf C L T pid b k p w' := add_right_cancel ((hz w).symm.trans ((congrArg _ e).trans (hz w')))
    rw [← self w, ← self w', same]
    congr 1
    exact (bij w').1 (by simp only [← same, self]; rwa [same, self])
  · exact update_of_ne n ..
  · rw [if_neg c]; exact hz w
/-- **A move of the kept bits of a pool.** -/
theorem exists_shift (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (L : Layout Γ) (T : Tapes Γ) (pid : Dig)
    (δ : Serial → Serial → Place Γ → Score) : ∃ τ : Bits Γ → Bits Γ, Injective τ ∧ ∀ v,
      (∀ b k p m u, τ v b k p m u ≠ v b k p m u → Kept C L p u) ∧ ∀ b k p, maskOf C L T pid b k p (τ v b k p) =
        maskOf C L T pid b k p (v b k p) + if L.S p ∈ C then 0 else δ b k p := by
  choose τ inj s using fun b k p => exists_move (L := L) (T := T) (pid := pid) r few b k (δ b k p) p
  exact ⟨fun v b k p => τ b k p (v b k p), fun v v' e => funext₃ fun b k p => inj b k p (congrFun (congrFun (congrFun e b) k) p),
    fun v => ⟨fun b k p => (s b k p _).1, fun b k p => (s b k p _).2⟩⟩
end Pingo.Game.Scoring
