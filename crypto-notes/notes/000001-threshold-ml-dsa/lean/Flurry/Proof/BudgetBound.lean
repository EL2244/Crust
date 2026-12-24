import Flurry.Proof.BudgetStep
/-! # The budget machine: the claims Bounded and Whole -/
namespace Flurry.Budget
open Finset Function
variable {n : ℕ} {I V : Type} {B : Board n I} {X : Finset (Fin n)} {s : State n I V}

/-- One request: its load over `h_S` is within what its signers outside `X` paid, at the rate of their first budgets to
the key's budget. -/
theorem weight_le {t : ℕ} {D S : Finset (Fin n)} (hX : #X < t) (hS : t ≤ #S) (hD : S ⊆ D) (e : ℕ) :
    e * #(D \ X) ≤ (#S - t + 1) * (#(S \ X) * charge e (#S - t + 1) * (#D - t + 1)) := by
  have a1 := card_sdiff_add_card_inter D X
  have a2 := card_sdiff_add_card_inter S X
  have a3 : #(S ∩ X) ≤ #(D ∩ X) := card_le_card (inter_subset_inter_right hD)
  have a4 : #(D ∩ X) ≤ #X := card_le_card inter_subset_right
  have a5 := card_le_card hD
  have a6 := le_charge e (#S - t)
  obtain ⟨d, hd⟩ : ∃ d, #(D \ X) = (#D - t + 1) + d ∧ (#S - t + 1) + d ≤ #(S \ X) := ⟨t - 1 - #(D ∩ X), by omega⟩
  have a7 : #S - t + 1 ≤ #D - t + 1 := by omega
  generalize #S - t + 1 = h at *
  generalize #D - t + 1 = H at *
  generalize #(S \ X) = k at *
  rw [hd.1]
  have b1 : h * (H + d) ≤ k * H := by nlinarith [Nat.mul_le_mul_left d a7, Nat.mul_le_mul_right H hd.2]
  calc e * (H + d) ≤ charge e h * h ^ 2 * (H + d) := Nat.mul_le_mul_right _ a6
    _ = charge e h * h * (h * (H + d)) := by ring
    _ ≤ charge e h * h * (k * H) := Nat.mul_le_mul_left _ b1
    _ = _ := by ring
theorem Inv.bounded (hX : #X < B.T) (h : Inv B X s) (w : I → ℕ) (hw : s.Loads B w) (F : Finset I)
    (hF : ∀ ct ∈ F, s.Done B X ct) : weights B w F ≤ 2 ^ 32 * B.B := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | ⟨c0, h0⟩
  · simp [weights]
  have pos : ∀ ct ∈ F, 0 < #(B.S ct \ X) := fun ct m => by
    have := card_sdiff_add_card_inter (B.S ct) X
    have : #(B.S ct ∩ X) ≤ #X := card_le_card inter_subset_right
    have := (hF ct m).1; omega
  have sub : ∀ ct ∈ F, B.S ct ⊆ B.D := fun ct m => by
    obtain ⟨i, hi⟩ := card_pos.1 (pos ct m); exact (h.inside _ ((hF ct m).2 i hi)).1
  have mono (ct) {e e'} (l : e ≤ e') : cost B all ct e ≤ cost B all ct e' := charge_mono l _
  let r (b : Fin n × I) := out X b.1 (cost B all b.2 B.E)
  let c (b : Fin n × I) := out X b.1 (cost B all b.2 (w b.2))
  have q1 := refunds_le r c (fun x : Fin n × I × ℕ => (x.1, x.2.1))
    (fun x => out X x.1 (cost B all x.2.1 B.E - cost B all x.2.1 x.2.2))
    (fun b => by have := mono b.2 (hw.1 b.2); simp only [r, c, out]; split_ifs <;> omega) s.settled h.once.1
    (fun x hx => by
      have := mono x.2.1 (hw.1 x.2.1); have := mono x.2.1 (hw.2 x hx); simp only [r, c, out]; split_ifs <;> omega)
    s.bound.toFinset fun x hx => List.mem_toFinset.2 (h.once.2 x hx)
  have q2 := sum_le_list r s.bound s.bound.toFinset fun _ => List.mem_toFinset.1
  have q3 := sum_le_sum_of_subset (f := c) (s := (F.sigma fun ct => B.S ct \ X).image fun x => (x.2, x.1))
    (t := s.bound.toFinset) (image_subset_iff.2 fun x hx =>
      List.mem_toFinset.2 ((hF x.1 (mem_sigma.1 hx).1).2 _ (mem_sigma.1 hx).2))
  rw [sum_image (fun x _ y _ e => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    exact Sigma.ext e2 (heq_of_eq e1)), sum_sigma] at q3
  replace q3 : ∑ ct ∈ F, #(B.S ct \ X) * charge (w ct) (#(B.S ct) - B.T + 1) ≤ ∑ b ∈ s.bound.toFinset, c b := by
    refine le_trans (le_of_eq (sum_congr rfl fun ct _ => ?_)) q3
    rw [← smul_eq_mul, ← sum_const]; exact sum_congr rfl fun i hi => (out_eq (mem_sdiff.1 hi).2 _).symm
  have p2 : s.fund B X ≤ #(B.D \ X) * initial B.T B.B #B.D := by
    rw [State.fund, ← List.sum_toFinset _ h.opened.1, ← smul_eq_mul, ← sum_const, ← sum_filter_add_sum_filter_not _ (· ∈ X),
      sum_eq_zero (f := fun i => out X i (initial B.T B.B #B.D)) fun i hi => if_pos (mem_filter.1 hi).2, zero_add]
    refine (sum_le_sum fun i _ => out_le X i _).trans (sum_le_sum_of_subset fun i hi => ?_)
    exact mem_sdiff.2 ⟨(h.opened.2 i (List.mem_toFinset.1 (mem_filter.1 hi).1)).1, (mem_filter.1 hi).2⟩
  have p3 := h.budget ∅
  set H := #B.D - B.T + 1
  set K := #(B.D \ X)
  have p4 : initial B.T B.B #B.D * H ≤ 2 ^ 32 * B.B := Nat.div_mul_le_self _ _
  have p5 : (∑ ct ∈ F, #(B.S ct \ X) * charge (w ct) (#(B.S ct) - B.T + 1)) * H ≤ K * (2 ^ 32 * B.B) := by
    have : ∑ ct ∈ F, #(B.S ct \ X) * charge (w ct) (#(B.S ct) - B.T + 1) ≤ K * initial B.T B.B #B.D := by
      have e1 : s.paid B X = (s.bound.map r).sum := rfl
      simp only [sum_empty, State.back] at p3; omega
    calc _ ≤ K * initial B.T B.B #B.D * H := Nat.mul_le_mul_right _ this
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ p4
  have K0 : (0 : ℝ) < K := by
    have : 0 < K := (pos c0 h0).trans_le (card_le_card (sdiff_subset_sdiff (sub c0 h0) subset_rfl))
    positivity
  refine le_of_mul_le_mul_left ?_ K0
  have p6 : ((∑ ct ∈ F, #(B.S ct \ X) * charge (w ct) (#(B.S ct) - B.T + 1)) * H : ℝ) ≤ K * (2 ^ 32 * B.B) := by
    exact_mod_cast p5
  refine le_trans ?_ p6
  unfold weights
  rw [mul_sum, Nat.cast_sum, sum_mul]
  refine sum_le_sum fun ct m => ?_
  have k0 : (0 : ℝ) < (#(B.S ct) - B.T + 1 : ℕ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ k0]
  have : ((w ct * K : ℕ) : ℝ) ≤ ((#(B.S ct) - B.T + 1) * (#(B.S ct \ X) * charge (w ct) (#(B.S ct) - B.T + 1) * H) : ℕ) :=
    Nat.cast_le.2 (weight_le hX (hF ct m).1 (sub ct m) _)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at this; linarith
theorem Inv.revealed (hE : 0 < B.E) (h : Inv B X s) {p ct} (ok : Ok B all s (.reveal p ct)) : s.Whole B := by
  obtain ⟨a, hp, c, -, -, -, r⟩ := ok
  exact h.whole p a hp (c rfl) ((cost_pos hE ct).trans_le (r rfl))
/-- More invitations in the history keep the invariant, so a game may keep one list of invitations for all keys. -/
theorem Inv.invite (h : Inv B X s) (l : List V) (hl : s.invited ⊆ l) : Inv B X { s with invited := l } := by
  have ow : ({ s with invited := l } : State n I V).owed X ≤ s.owed X :=
    owed_le rfl fun nu x => x.imp (fun y z => y (hl z)) id
  exact ⟨h.party, h.opened, fun p a nu x y => hl (h.held p a nu x y), h.uniq,
    fun P => (Nat.add_le_add_left ow _).trans (h.budget P), h.inside, h.whole, h.gift, h.once⟩
theorem holds : Holds :=
  ⟨fun _ _ _ _ _ hC hX hE _ r w hw F hF => (r.inv hC hX hE).bounded hX w hw F hF,
    fun _ _ _ _ hC hE _ r _ _ ok => (r.inv subset_rfl hC hE).revealed hE ok⟩
end Flurry.Budget
