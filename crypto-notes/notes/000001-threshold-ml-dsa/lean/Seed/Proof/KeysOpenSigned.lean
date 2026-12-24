import Seed.Proof.PhaseRealAll
/-! # The claims with a real KEM and real digests, with each advantage taken with its sign -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Hs] [Nonempty Hs]
  {kem : Kem Sd Cn EK DK Ct K} {N B q n l : ℕ} {η γ : ℝ}

theorem k_signed (hw : w.Ok N B η) (hγ : Spread kem γ) (𝒜 : KAdversary w.toCore Sd Cn α)
    (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls roundCall n) (hl : 𝒜.Calls (· matches .hashWeigh ..) l) :
    kPlay kem 𝒜 (fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ) ≤ Game.split N B η l n + signedSum kem N q n γ 𝒜 ∧
      ∀ D : α → Prop, |kPlay kem 𝒜 (fun a _ _ => D a) - ideal kem false 𝒜 D| ≤
        Game.split N B η l n + signedSum kem N q n γ 𝒜 := by
  have ok : ∀ x, (fixedGame kem x w).Ok N B η := fun x => ⟨hw.sizes, hw.check, hw.streamed, hw.layout, hw.slots,
    hw.sound, hw.finds, hw.solve, hw.cover, hw.tail⟩
  have c1 : ∀ x {o}, (∀ c, o c → ∃ r b i d, c = .hashWeigh r b i d) → (lower kem x 𝒜).Calls o l := fun x o h =>
    lower_calls hl (fun _ _ a => by obtain ⟨_, _, _, _, e⟩ := h _ a; cases e) (fun _ _ _ _ _ => rfl)
      fun c a => .inr (h c a)
  have c2 : ∀ x {o}, (∀ c, o c → ∃ j y, c = .round j y) → (lower kem x 𝒜).Calls o n := fun x o h =>
    lower_calls hn (fun _ _ _ => rfl) (fun _ _ _ _ a => by obtain ⟨_, _, e⟩ := h _ a; cases e) fun c a => .inl (h c a)
  have le := fun E E' hE => (kPlay_bad (kem := kem) 𝒜 E E' hE).trans (add_le_add le_rfl (bad_signed hw hγ 𝒜 q n hq hn))
  refine ⟨(le _ (fun x _ σ => Game.FalseSquares σ ∨ Game.FalseRoot σ) fun _ _ _ _ => id).trans ?_, fun D => ?_⟩
  · exact add_le_add ((Tree.mean_mono fun x => (play_map true _ (fun _ => ()) _).symm.trans_le
      ((Game.claim _ N B η (ok x)).2.1 _ l n
      (c1 x fun c a => by cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | cases a).map
      (c2 x fun c a => by cases c <;> first | exact ⟨_, _, rfl⟩ | cases a).map)).trans_eq (Tree.mean_const _)) le_rfl
  have a1 : kPlay kem 𝒜 (fun a _ _ => D a) ≤ ideal kem true 𝒜 D + _ := le _ (fun _ a _ => D a) fun _ _ _ _ => id
  have a2 := le (fun a _ _ => ¬ D a) (fun _ a _ => ¬ D a) fun _ _ _ _ => id
  rw [kPlay_eq, Tree.toReal_not, ← kPlay_eq kem 𝒜 fun a _ _ => D a, Tree.mean_congr fun x => play_not true _ _,
    Tree.mean_sub, Tree.mean_const] at a2
  have a3 : |ideal kem true 𝒜 D - ideal kem false 𝒜 D| ≤ Game.split N B η l n :=
    (Tree.mean_abs_le fun x => by
      have := (Game.claim _ N B η (ok x)).2.2 ((fun a => Decidable.decide (D a)) <$> lower kem x 𝒜) l n
        (c1 x fun c a => by cases c <;> first | exact ⟨_, _, _, _, rfl⟩ | cases a).map
        (c2 x fun c a => by cases c <;> first | exact ⟨_, _, rfl⟩ | cases a).map
      simpa only [play_map, decide_eq_true_eq] using this).trans_eq (Tree.mean_const _)
  have a4 : |kPlay kem 𝒜 (fun a _ _ => D a) - ideal kem true 𝒜 D| ≤ signedSum kem N q n γ 𝒜 :=
    abs_le.2 ⟨by change _ ≤ 1 - ideal kem true 𝒜 D + _ at a2; linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans (by linarith)

def isWeigh : DCall w.toCore Hs → Bool := (· matches .hashWeigh ..)
variable (c : Code w.toCore Hs) (𝒜 : DAdversary w.toCore Hs Sd Cn α) (hq : 𝒜.Calls (fun _ => true) q)
  (hn : 𝒜.Calls isRound n)
include hq hn
theorem d_signed (hw : w.Ok N B η) (hγ : Spread kem γ) (hl : 𝒜.Calls isWeigh l) :
    let t := Game.split N B η l n + collide Hs N q n + signedSum kem N q n γ (toObjects c 𝒜)
    dPlay kem 𝒜 (fun _ g σ => g.FalseRoot σ) ≤ t ∧
      ∀ D : α → Prop, |dPlay kem 𝒜 (fun a _ _ => D a) - ideal kem false (toObjects c 𝒜) D| ≤ t := by
  have h0 := hw.sizes.2.2.2.1
  have hN := hw.sizes.2.1
  have h1 : 1 ≤ N := by have := hw.sizes.1; omega
  have hr := hn
  obtain ⟨k2, k3⟩ := k_signed hw hγ (toObjects c 𝒜) (q := q) (n := n) (l := l) (by apply sim_calls hq <;> simp)
    (by apply sim_calls hn <;> simp [roundCall, isRound]) (by apply sim_calls hl <;> simp [isWeigh])
  refine ⟨?_, fun D => ?_⟩
  · linarith [play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun _ g σ => g.FalseRoot σ)
      (fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ) fun _ _ _ hf a => false_of h0 hf (.inr a)]
  · have a1 := play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun a _ _ => D a) (fun a _ _ => D a) fun _ _ _ _ => id
    have a2 := play_le h0 hN h1 𝒜 hq hr (c := c) (kem := kem) (fun a _ _ => ¬ D a) (fun a _ _ => ¬ D a)
      fun _ _ _ _ => id
    rw [play_eq', Tree.toReal_not, ← play_eq' 𝒜 fun a _ _ => D a, play_sim, Tree.toReal_not,
      ← play_sim 𝒜 fun a _ _ => D a] at a2
    have k4 := abs_le.1 (k3 D)
    exact abs_le.2 ⟨by linarith, by linarith⟩
/-- The term of a link is not negative, on any tails. -/
theorem link_nonneg (hN : #w.base.committee ≤ N) (j : Link F f) :
    kem.cca (toCca kem j (toObjects c 𝒜)) false ≤ kem.cca (toCca kem j (toObjects c 𝒜)) true + kem.fails +
      2 * (q + 2 * (N + 1) ^ 2 * n) / Fintype.card K := by
  linarith [link_le (kem := kem) (c := j) hN (toObjects c 𝒜) q n (by apply sim_calls hq <;> simp)
    (by apply sim_calls hn <;> simp [roundCall, isRound]), ENNReal.toReal_nonneg
      (a := Tree.prob (krep kem) (toObjects c 𝒜) fun _ => Hit kem j)]
end Seed.Phase.Real
