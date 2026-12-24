import LowerBounds.Reject.Masked.Counts.Proof.Numbers
import LowerBounds.Reject.Masked.Counts.Proof.Dual
/-! # From the steps to the counts -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts
open Real Finset
open scoped ENNReal InnerProductSpace

section
variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ} {t : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem raise_pad (ht : 1 ≤ t) (hp : ∀ J, 0 < X.pad J) (J : ι) : X.pad J ≤ (raise X t).pad J := by
  simp only [raise]
  split_ifs
  · exact le_rfl
  · nlinarith [hp J]

omit [Fintype ι] [DecidableEq ι] in
theorem raise_ok (hX : X.Ok a) (ht : 1 ≤ t) (hp : ∀ J, 0 < X.pad J) : (raise X t).Ok a :=
  ⟨fun J => ⟨(hX.1 J).1, (hX.1 J).2.1, (hX.1 J).2.2.1, (hX.1 J).2.2.2.1, (hp J).le.trans (raise_pad ht hp J)⟩, hX.2⟩

omit [DecidableEq ι] in
theorem crowd_raise (ht : 1 ≤ t) (hp : ∀ J, 0 < X.pad J) : crowd (raise X t) ≤ crowd X :=
  sum_le_sum fun _ _ => sum_le_sum fun J _ =>
    add_le_add_right (one_div_le_one_div_of_le (hp J) (raise_pad ht hp J)) 1

end

theorem anySharing_of_steps (h0 : ShiftExists) (h1 : Placement) (h2 : Raise) (h3 : LateCount) (h4 : HeadCount) :
    AnySharing := by
  intro M D _ a ψ ρ₁ ρ₂ P hψ r1 r2 hh hS
  obtain ⟨S, ι, _, _, e, X, hX, hm, hl, hp, hf, hc, hv⟩ := h1 M a ψ hψ
  obtain ⟨hP, hk, hw, hs, hK⟩ := hS S
  have hW := wide_of_hard (P S) r1 r2 hh hw hs
  have hb : 0 < (P S).base 49 := lt_of_lt_of_le (by norm_num) hW.1
  have hKX : KeyFree (P S) X.miss X.lack (1 / 2 ^ 64) := fun J => by rw [hm, hl]; exact hK (e J)
  obtain ⟨Ξ, hΞ, -⟩ := h0 17 M 3 ι X a hX (Or.inl hp)
  refine ⟨S, ?_⟩
  set v := 1.84 * 0.020277 ^ 2 / (P S).base 49 with hvd
  have hv' : v * (P S).base 49 = 1.84 * 0.020277 ^ 2 := div_mul_cancel₀ _ hb.ne'
  rw [← hk] at hX
  rcases lt_or_ge (one X Ξ) v with hlt | hge
  · have : v ≤ value Ξ := le_trans (by rw [hvd, div_le_iff₀ hb]; nlinarith [hW.1]) (hv Ξ hΞ)
    obtain ⟨t, Ξ', ht, hΞ', hval⟩ := h2 17 M 3 ι X _ Ξ v hX hp hΞ hlt this
    refine h3 M 3 D ι (P S) (raise X t) Ξ' hP hW (raise_ok hX ht hp) (fun J => (hp J).trans_le (raise_pad ht hp J))
      (fun h => ?_) ((crowd_raise ht hp).trans hc) hΞ' (by rw [hval, hv']) hKX
    have : X.level (X.first h) = 0 := (hX.2.2.2.2 _).2 ⟨h, rfl⟩
    show (if X.level (X.first h) = 0 then X.pad (X.first h) else _) = _
    rw [if_pos this, hf]
  · have hH : (head X).Ok (P S).key :=
      ⟨fun h => ⟨(hX.1 _).1, fun i hi j hj => by
          have e1 : i = h := by simpa [head, hX.2.2.2.1] using hi
          have e2 : j = h := by simpa [head, hX.2.2.2.1] using hj
          rw [e1, e2], (hX.1 _).2.2⟩, Fin.val_injective, fun _ _ _ _ _ h => h, hX.2.2.2.1, fun J => ⟨fun _ => ⟨J, rfl⟩, fun _ => rfl⟩⟩
    obtain ⟨Ξ₀, hΞ₀, -⟩ := h0 17 M 0 (Fin 17) (head X) _ hH (Or.inl fun h => hp _)
    refine h4 M D (Fin 17) (P S) (head X) Ξ₀ hP hW hH hf hΞ₀ ?_ fun h => hKX _
    rw [(headValue_holds 17 M 3 ι X _ Ξ Ξ₀ hX hΞ hΞ₀).2, ← hv']
    exact mul_le_mul_of_nonneg_right hge hb.le

/-- The coalition that holds all signers of `S` but `h`. -/
def allBut (S : Sets 25 17) (h : Fin 17) : Sets 25 (17 - 1) :=
  ⟨S.1.erase (S.1.orderEmbOfFin S.2 h), by rw [card_erase_of_mem (orderEmbOfFin_mem _ _ _), S.2]⟩

theorem miss_allBut (S : Sets 25 17) (h : Fin 17) : miss S (allBut S h) = {h} := by
  ext i
  simp [miss, allBut, orderEmbOfFin_mem]

theorem card_allBut (S : Sets 25 17) {h h' : Fin 17} (hne : h ≠ h') : #((allBut S h).1 ∩ (allBut S h').1) = 15 := by
  have : (allBut S h).1 ∩ (allBut S h').1 = (S.1.erase (S.1.orderEmbOfFin S.2 h)).erase (S.1.orderEmbOfFin S.2 h') := by
    ext i; simp only [allBut, mem_inter, mem_erase]; tauto
  rw [this, card_erase_of_mem (mem_erase.2 ⟨fun e => hne ((S.1.orderEmbOfFin S.2).injective e).symm, orderEmbOfFin_mem _ _ _⟩),
    card_erase_of_mem (orderEmbOfFin_mem _ _ _), S.2]

theorem bestSharing_of_steps (h1 : BestGram) (h2 : EvenCount) : BestSharing := by
  intro M D _ a ψ ρ₁ ρ₂ S P hψ hB r1 r2 hh ⟨hP, hk, hw, hs, hK⟩
  obtain ⟨γ, g1, g2, hγ⟩ := h1 M ψ hB _ _ (card_allBut S (show (0 : Fin 17) ≠ 1 by decide))
  let X : Chain 17 M 0 (Fin 17) := ⟨fun h => miss S (allBut S h), fun h => ψ (allBut S h), fun _ h => h, fun _ => 0, id, fun _ => 0⟩
  have hX : X.Ok P.key :=
    ⟨fun h => ⟨by simp [X, miss_allBut], fun i hi j hj => by
        have e1 : i = h := by simpa [X, miss_allBut] using hi
        have e2 : j = h := by simpa [X, miss_allBut] using hj
        rw [e1, e2], hk ▸ (hψ _).1, (hψ _).2, le_rfl⟩, Fin.val_injective, fun _ _ _ _ _ h => h, miss_allBut S,
      fun J => ⟨fun _ => ⟨J, rfl⟩, fun _ => rfl⟩⟩
  refine h2 M D (Fin 17) P X γ hP (wide_of_hard P r1 r2 hh hw hs) hX (fun _ => rfl) g1 g2 (fun h h' => ?_) fun h => hK _
  split_ifs with e
  · subst e; exact hB.1 _
  · exact hγ _ _ (card_allBut S e)

end LowerBounds.Reject.Masked.Counts
