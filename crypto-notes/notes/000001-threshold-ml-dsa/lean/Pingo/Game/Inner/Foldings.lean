import Pingo.Game.Inner.Foldings.Step

/-! # Pingo: the values of an honest folding are uniform (stage 10 to 11) -/
noncomputable section
namespace Pingo.Game.FoldHop
open Classical Finset Function
open Common Coin Relation Ledger
open scoped ENNReal
variable {Γ : Family} {C : Finset (Party Γ)} {key : KeyOnly.Public} {part : Parts Γ} {l : Ledger Γ} {f : Prop} {s : St Γ} {t : Fips}
  {G : Moves Γ → Moves Γ} {V : Moves Γ → Vecs Γ} {ct : Dig} {k : Serial} {i : Party Γ} {j : Place Γ} {n : Fin 9} {g₀ : Col Γ}

/-- The move of the two masks of a level that adds `d` to the sent pair. -/
def pairMove (ct : Dig) (k : Serial) (i : Party Γ) (n : Fin 9) (g₀ : Col Γ) (d : F × F) : Moves Γ :=
  fun c => if c = (ct, k, i, some (n, false)) then -d.1 • g₀ else if c = (ct, k, i, some (n, true)) then -d.2 • g₀ else 0
theorem pairMove_none (φ : Moves Γ) (d c k' i') : (φ + pairMove ct k i n g₀ d) (c, k', i', none) = φ (c, k', i', none) := by
  simp [pairMove]
theorem pairMove_cases (φ : Moves Γ) (d c) {m : ℕ} (h : n.val ≤ m) : (φ + pairMove ct k i n g₀ d) c = φ c ∨
    (c.1, c.2.2.1) = (ct, i) ∧ ∀ n b, c.2.2.2 = some (n, b) → n.val ≤ m := by
  rw [Pi.add_apply, pairMove]
  split_ifs with e e
  · subst e; exact .inr ⟨rfl, fun _ _ e => by cases e; exact h⟩
  · subst e; exact .inr ⟨rfl, fun _ _ e => by cases e; exact h⟩
  · exact .inl (add_zero _)
theorem sent_move {μ : Option (Fin 9 × Bool) → Col Γ → F} (h : ∀ m g a, μ m (g + a • g₀) = μ m g + a) (N X Y) (φ : Moves Γ) (d) :
    Folding.sent N X Y (levels (fun m => μ m ((φ + pairMove ct k i n g₀ d) (ct, k, i, m))) n) =
      Folding.sent N X Y (levels (fun m => μ m (φ (ct, k, i, m))) n) + d := by
  have a : pairMove ct k i n g₀ d (ct, k, i, some (n, false)) = -d.1 • g₀ := if_pos rfl
  have b : pairMove ct k i n g₀ d (ct, k, i, some (n, true)) = -d.2 • g₀ := (if_neg (by simp)).trans (if_pos rfl)
  simp only [Folding.sent, levels, Pi.add_apply, a, b, h]
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

variable (r : Lasting.OnLine Γ.row) (few : #C ≤ Γ.row.f) (h : Good C l s G V)
include r few h
theorem alike_weights {w} (u : l.Allows C s.tapes s.pick (.weights ct j w)) :
    Alike C key part (.inr (.weights ct j w)) (fun φ => lift ((l, f, s), t) (G φ) (V φ)) ((l, f, s), t) := by
  obtain ⟨y, hy, hj⟩ := honest_of_proved h.legal u.1
  obtain ⟨⟨k, π⟩, hk⟩ := Option.ne_none_iff_exists'.1 u.1
  obtain ⟨⟨P, val⟩, hv⟩ := Option.ne_none_iff_exists'.1 (h.vals _ _ u.1)
  obtain ⟨g₀, hg⟩ := maskAt_add r few hj
  have un m φ : G φ (ct, k, y.2.2.S j, m) = φ (ct, k, y.2.2.S j, m) := h.fresh _ (fun y' hy' j' e w => by
    cases hy.symm.trans hy'; cases y.2.2.S.injective e; exact (w u.2).elim) φ
  let μ := maskAt C s y.2.2 ct k j
  let g (φ : Moves Γ) := claim (Γ := Γ) P (val.map Int.cast) (μ none (φ (ct, k, y.2.2.S j, none))) w
  refine alike_fold u id id (fun _ => rfl)
    (fun φ => Folding.sent (2 ^ 8) (g φ).X (g φ).Y (levels (fun m => μ m (φ (ct, k, y.2.2.S j, m))) 0))
    (pairMove ct k (y.2.2.S j) 0 g₀) (fun φ => (V φ).put ct j ((g φ).X, (g φ).Y)) (fun φ => ?_) rfl (fun φ d => ?_) fun v => ?_
  · rw [ten_weights hy hk hv]; simp only [un]; rfl
  · simp only [g, pairMove_none]; exact sent_move (hg s ct k) ..
  · refine h.fold (W := fun φ => (V φ).put ct j ((g φ).X, (g φ).Y)) u (.inl ⟨_, rfl⟩) hy (fun φ c => ?_) (fun φ c i e => if_neg e)
      fun m e => ?_
    · exact pairMove_cases φ _ c (Nat.zero_le _)
    rw [folded_skip _ _ (by simp), folded_nil_of h.legal u.2, List.length_nil, zero_add] at e
    refine ⟨k, μ none, g₀, (claim (Γ := Γ) P (val.map Int.cast) 0 w).X, Pi.single 436 1, (claim (Γ := Γ) P (val.map Int.cast) 0 w).Y,
      hg s ct k none, e ▸ alive_single, fun φ => (if_pos rfl).trans ?_⟩
    simp only [g, pairMove_none]
    exact Prod.ext (claim_X ..) rfl

theorem alike_coin {x} (u : l.Allows C s.tapes s.pick (.coin ct j x)) :
    Alike C key part (.inr (.coin ct j x)) (fun φ => lift ((l, f, s), t) (G φ) (V φ)) ((l, f, s), t) := by
  have p := proved_of_weighed h.legal u.1
  obtain ⟨y, hy, hj⟩ := honest_of_proved h.legal p
  obtain ⟨⟨k, π⟩, hk⟩ := Option.ne_none_iff_exists'.1 p
  obtain ⟨g₀, hg⟩ := maskAt_add r few hj
  have lt := u.2.1
  obtain ⟨k', z, g₁, X, D, Y, hz, hD, hv⟩ := h.affine ct j y hy u.1 (8 - (l.folded ct j).length) (by omega)
  replace hD := hD.halve u.2.2.1 u.2.2.2
  replace hv : ∀ φ, V φ ct j = _ := hv
  have len a : (folded (⟨.coin ct j x, a⟩ :: l) ct j).length = (l.folded ct j).length + 1 := by simp
  let N := 2 ^ (8 - (l.folded ct j).length)
  let W (φ : Moves Γ) := (V φ).put ct j (Folding.halve N x (V φ ct j).1, Folding.halve N x (V φ ct j).2)
  by_cases q : (l.folded ct j).length + 1 < 9
  · have un b φ : G φ (ct, k, y.2.2.S j, some (⟨_, q⟩, b)) = φ (ct, k, y.2.2.S j, some (⟨_, q⟩, b)) := h.fresh _ (fun y' hy' j' e w => by
      cases hy.symm.trans hy'; cases y.2.2.S.injective e; exact ⟨_, _, rfl, Nat.lt_succ_self _⟩) φ
    refine alike_fold u .inl (Sum.elim id 0) (fun _ => rfl)
      (fun φ => Folding.sent (2 ^ (7 - (l.folded ct j).length)) (Folding.halve N x (V φ ct j).1) (Folding.halve N x (V φ ct j).2)
        (levels (fun m => maskAt C s y.2.2 ct k j m (φ (ct, k, y.2.2.S j, m))) ⟨_, q⟩))
      (pairMove ct k (y.2.2.S j) ⟨_, q⟩ g₀) W (fun φ => ?_) ?_ (fun φ d => ?_) fun v => ?_
    · rw [ten_coin hy hk]; simp only [dif_pos q, levels, un]; rfl
    · simp only [stage, Nat.reduceLT, reduceIte, if_pos (show (l.folded ct j).length < 8 by omega)]; rfl
    · simp only [hv, pairMove_none]; exact sent_move (hg s ct k) ..
    · refine h.fold u (.inr ⟨_, rfl⟩) hy (fun φ c => pairMove_cases φ _ c (len _).ge) (fun φ c i e => if_neg e) fun m e => ?_
      rw [len] at e
      refine ⟨k', z, g₁, Folding.halve N x X, Folding.halve N x D, Folding.halve N x Y, hz,
        (show 8 - (l.folded ct j).length = m + 1 by omega) ▸ hD, fun φ => (if_pos rfl).trans ?_⟩
      simp only [hv, pairMove_none, halve_add]
  · have z0 : 8 - (l.folded ct j).length = 0 := by omega
    have ne : Folding.halve N x D 0 ≠ 0 := Alive.ne (z0 ▸ hD)
    refine alike_fold u .inr (Sum.elim 0 id) (fun _ => rfl) (fun φ => Folding.halve N x (V φ ct j).1 0)
      (fun d => Pi.single (ct, k', y.2.2.S j, none) ((d / Folding.halve N x D 0) • g₁)) W (fun φ => ?_) ?_ (fun φ d => ?_) fun v => ?_
    · rw [ten_coin hy hk]; simp only [dif_neg q]; rfl
    · simp only [stage, Nat.reduceLT, reduceIte, if_neg (show ¬ (l.folded ct j).length < 8 by omega)]; rfl
    · simp only [hv, halve_add, Pi.add_apply, Pi.single_eq_same, hz, Pi.smul_apply, smul_eq_mul]
      rw [add_mul, div_mul_cancel₀ _ ne, add_assoc]
    · refine h.fold u (.inr ⟨_, rfl⟩) hy (fun φ c => ?_) (fun φ c i e => if_neg e) fun m e => by rw [len] at e; omega
      by_cases e : c = (ct, k', y.2.2.S j, none)
      · subst e; exact .inr ⟨rfl, fun _ _ e => by cases e⟩
      · exact .inl (by rw [Pi.add_apply, Pi.single_eq_of_ne e, add_zero])
omit h in
theorem alike (z : Bytes ⊕ Inner Γ) (g : Moves Γ → Whole Γ) (w : Whole Γ) (h : Over C g w) : Alike C key part z g w := by
  obtain ⟨⟨l, f, s⟩, t⟩ := w
  obtain ⟨G, V, rfl, h⟩ := h
  rcases z with y | x
  · exact alike_hash h y
  by_cases u : l.Allows C s.tapes s.pick x
  swap; · exact alike_refused h u
  by_cases n : Folds x
  swap; · exact alike_other h u n
  cases x <;> try exact n.elim
  exacts [alike_weights r few h u, alike_coin r few h u]
end Pingo.Game.FoldHop

namespace Pingo.Game
open Common FoldHop
theorem FoldHop.mean_moved {Γ : Family} [Fintype (Hid Γ)] (g : Hid Γ → ENNReal) :
    mean (unif (Hid Γ)) g = mean (unif (Hid Γ)) fun H => mean (unif (Moves Γ)) fun φ => g (moved H φ) := by
  rw [mean_comm, ← mean_const (unif (Moves Γ)) (mean (unif (Hid Γ)) g)]
  exact congrArg _ (funext fun φ => (mean_unif_equiv (movedEquiv φ) g).symm)
theorem foldings : Foldings := Step.of_at (fun _ _ => le_rfl) fun Γ C key part D _ _ p _ => by
  rw [ENNReal.ofReal_zero, add_zero, runAt, runAt]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => ?_
  refine (@mean_moved Γ (_) _).trans_le ?_
  refine mean_mono _ fun H _ => le_of_eq (run_mix (Rel := Over C) (g := fun φ => first T E (moved H φ)) (unif (Moves Γ))
    (alike p.row p.few) ?_ D ⟨id, fun _ _ _ => 0, rfl, good_nil _ _⟩)
  rintro a _ w ⟨G, V, rfl, -⟩ φ
  simp only [verdict, lift, St.refold, Nat.reduceLeDiff]
end Pingo.Game
