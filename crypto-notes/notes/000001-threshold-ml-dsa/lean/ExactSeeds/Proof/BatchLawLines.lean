import ExactSeeds.Proof.BatchLawSwap
/-! # The distributions of digits in slots and of new parts of nonces, given what opens -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open ExactSeeds.Sorter (Row)
open scoped BigOperators ENNReal
variable {N : ℕ} (G : Program N) (r : BatchReq N)

theorem pos_inj {m i j i' j' : ℕ} (hj : j < m) (hj' : j' < m) (h : m * i + j = m * i' + j') : i = i' ∧ j = j' := by
  have e := congrArg (· % m) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at e
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h), rfl⟩

/-- A uniform sum for each slot and use. -/
abbrev Sums := (u : Use) → Fin (made r u.1) → Fin (G.lay u.1).slots → Fin (2 ^ u.bits)
/-- The sums that open, where the slot has a digit. -/
def thetaOf (sh : Use → ℕ → Option ℕ) (θ : Sums G r) (u : Use) (i j : ℕ) : Option ℕ :=
  (digitAt G r sh u i j).map fun _ => if h : i < made r u.1 ∧ j < (G.lay u.1).slots then θ u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem digit_law (B : Use → ℕ → ℕ → Row) (g : (Use → ℕ → Option ℕ) → (Use → ℕ → ℕ → Option ℕ) → ℝ≥0∞) :
    (mean (unif ((u : Use) → Fin (G.digits r u) → Fp)) fun d => g (shownOf G r fun u => spread 0 (d u)) fun u i j =>
      (digitAt G r (shownOf G r fun u => spread 0 (d u)) u i j).map fun l =>
        num u.bits fun e => B u i j e + bit (((spread 0 (d u) l).val + 3) % 2 ^ u.bits) e) =
    mean (unif ((u : Use) → Fin (G.digits r u) → Fp)) fun d => mean (unif (Sums G r)) fun θ =>
      g (shownOf G r fun u => spread 0 (d u)) (thetaOf G r (shownOf G r fun u => spread 0 (d u)) θ) := by
  have e := mean_uses (J := fun u : Use => Fin (made r u.1) × Fin (G.lay u.1).slots) (n := G.digits r) (0 : Fp) none
    (use := fun u t j => pick (G.digits r u) (t · ≠ none) ((G.lay u.1).slots * j.1 + j.2))
    (fun u => shown_whole u.bits (bits_le u))
    (fun u => ⟨fun _ _ _ h => pick_some h, fun _ j j' _ h h' =>
      have := pos_inj j.2.2 j'.2.2 (pick_inj h h'); Prod.ext (Fin.ext this.1) (Fin.ext this.2)⟩)
    fun t o => g t fun u i j => if h : i < made r u.1 ∧ j < (G.lay u.1).slots then
      (o u (⟨i, h.1⟩, ⟨j, h.2⟩)).map fun V => (plusBits u.bits (B u i j) V).val else none
  refine Eq.trans (congrArg _ (funext fun d => congrArg _ (funext fun u => funext fun i => funext fun j => ?_)))
    (e.trans (congrArg _ (funext fun d => ?_)))
  · unfold digitAt
    split_ifs with h
    · rw [Option.map_map]; rfl
    · rfl
  · rw [← mean_unif_congr (Equiv.piCongrRight fun u : Use => (Equiv.piCongrRight
      fun j : Fin (made r u.1) × Fin (G.lay u.1).slots => plusBits u.bits (B u j.1 j.2)).trans (Equiv.curry _ _ _))]
    refine congrArg _ (funext fun c => congrArg _ (funext fun u => funext fun i => funext fun j => ?_))
    unfold thetaOf digitAt
    split_ifs with h
    · rw [Option.map_map]; rfl
    · rfl

/-- New part `i` has a line at each place. -/
def Full (top : ℕ → ℕ) (P : Part) (i : ℕ) : Prop := i < made r P ∧ ∀ t < P.width * P.height, lineAt G r top P i t ≠ none
/-- The position of a place of a new part among the kept coefficients. -/
def position : (Fin r.kept × Fin (3 * 256)) ⊕ (Fin r.fresh × Fin (2 * 256)) → ℕ
  | .inl j => 768 * j.1 + j.2
  | .inr j => 768 * r.kept + 512 * j.1 + j.2
theorem position_inj : Function.Injective (position r) := by
  rintro (⟨i, t⟩ | ⟨i, t⟩) (⟨i', t'⟩ | ⟨i', t'⟩) h <;> simp only [position] at h <;>
    have := i.2 <;> have := i'.2 <;> have := t.2 <;> have := t'.2
  · rw [Fin.ext (show i.val = i' by omega), Fin.ext (show t.val = t' by omega)]
  · omega
  · omega
  · rw [Fin.ext (show i.val = i' by omega), Fin.ext (show t.val = t' by omega)]
theorem lineAt_kept (top : ℕ → ℕ) (i : Fin r.kept) (t : Fin (3 * 256)) :
    lineAt G r top .kept i t = pick (G.lines r) (top · ≠ 0) (position r (.inl (i, t))) := if_pos ⟨i.2, t.2⟩
theorem lineAt_fresh (top : ℕ → ℕ) (i : Fin r.fresh) (t : Fin (2 * 256)) :
    lineAt G r top .fresh i t = pick (G.lines r) (top · ≠ 0) (position r (.inr (i, t))) := if_pos ⟨i.2, t.2⟩

theorem nonce_law (hG : G.Sound) (g : (ℕ → ℕ) → (ℕ → Vec 3 ℤ) → (ℕ → Vec 2 ℤ) → ℝ≥0∞)
    (hg : ∀ top k k' f f', (∀ i, Full G r top .kept i → k i = k' i) → (∀ i, Full G r top .fresh i → f i = f' i) →
      g top k f = g top k' f') :
    (mean (many (G.lines r) (unif Fq) 0) fun y => g (topOf G r y) (keptBy G r y) (freshBy G r y)) =
    mean (many (G.lines r) (unif Fq) 0) fun y => mean (many r.kept (nonce 3) 0) fun k =>
      mean (many r.fresh (nonce 2) 0) fun f => g (topOf G r y) k f := by
  let val (o : Option (Fin (1048575 + 1))) : ℤ := o.elim 0 fun v => -524287 + v.val
  have e := mean_uses (U := Unit) (J := fun _ => (Fin r.kept × Fin (3 * 256)) ⊕ (Fin r.fresh × Fin (2 * 256)))
    (n := fun _ => G.lines r) (0 : Fq) 0 (use := fun _ t j => pick (G.lines r) (t · ≠ 0) (position r j))
    (fun _ => window_whole G.k hG.1.1 hG.1.2.1)
    (fun _ => ⟨fun _ _ _ h => pick_some h, fun _ _ _ _ h h' => position_inj r (pick_inj h h')⟩)
    fun t o => g (t ()) (spread 0 fun i t => val (o () (.inl (i, t)))) (spread 0 fun i t => val (o () (.inr (i, t))))
  simp only [mean_many_unif, nonce, boxInt, mean_many_map]
  rw [← mean_unif_congr (Equiv.funUnique Unit (Fin (G.lines r) → Fq)),
    ← mean_unif_congr (Equiv.funUnique Unit (Fin (G.lines r) → Fq))]
  refine Eq.trans (congrArg _ (funext fun y => hg _ _ _ _ _ (fun i h => funext fun t => ?_) fun i h => funext fun t => ?_))
    (e.trans (congrArg _ (funext fun y => ?_)))
  · rw [spread, dif_pos (show i < r.kept from h.1), keptBy, partOf, lineAt_kept G r _ ⟨i, h.1⟩]
    show _ = val (Option.map _ (pick _ (topOf G r (spread 0 (y ())) · ≠ 0) _))
    show (pick _ (topOf G r (spread 0 (y ())) · ≠ 0) _).elim _ _ = _
    cases pick (G.lines r) (topOf G r (spread 0 (y ())) · ≠ 0) (position r (.inl (⟨i, h.1⟩, t))) with
    | none => rfl
    | some l => exact (neg_add_eq_sub _ _).symm
  · rw [spread, dif_pos (show i < r.fresh from h.1), freshBy, partOf, lineAt_fresh G r _ ⟨i, h.1⟩]
    show _ = val (Option.map _ (pick _ (topOf G r (spread 0 (y ())) · ≠ 0) _))
    show (pick _ (topOf G r (spread 0 (y ())) · ≠ 0) _).elim _ _ = _
    cases pick (G.lines r) (topOf G r (spread 0 (y ())) · ≠ 0) (position r (.inr (⟨i, h.1⟩, t))) with
    | none => rfl
    | some l => exact (neg_add_eq_sub _ _).symm
  · rw [← mean_unif_prod (fun c : (Fin r.kept → Vec 3 (Fin (1048575 + 1))) × (Fin r.fresh → Vec 2 (Fin (1048575 + 1))) =>
      g _ (spread 0 fun i t => -524287 + ((c.1 i t).val : ℤ)) (spread 0 fun i t => -524287 + ((c.2 i t).val : ℤ))),
      ← mean_unif_congr ((Equiv.funUnique Unit _).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.curry _ _ _).prodCongr (Equiv.curry _ _ _))))]
    refine congrArg _ (funext fun c => hg _ _ _ _ _ (fun i h => funext fun t => ?_) fun i h => funext fun t => ?_)
    · have := h.2 t t.2
      rw [lineAt_kept G r _ ⟨i, h.1⟩] at this
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 this
      simp only [spread, dif_pos (show i < r.kept from h.1)]
      exact congrArg (fun o => val (Option.map _ o)) hl
    · have := h.2 t t.2
      rw [lineAt_fresh G r _ ⟨i, h.1⟩] at this
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 this
      simp only [spread, dif_pos (show i < r.fresh from h.1)]
      exact congrArg (fun o => val (Option.map _ o)) hl
end ExactSeeds.Proof.Batch
