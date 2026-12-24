import LowerBounds.Aggregate.Proof.Frame
/-! # The rare events

A heavy value among the attempts, a call at the point of an attempt that the run did not see, a fresh digest that is
not fresh, two equal digests, and a low pass rate. -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset LowerBounds.Oracle

instance {Ω X C R Y F : Type} {N L : ℕ} [Nonempty Ω] [Nonempty C] [Nonempty R] [Nonempty Y] [Nonempty F] :
    Nonempty (Coins Ω X C R Y F N L) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩⟩

namespace Coins
variable {Ω X C R Y F : Type} {N L : ℕ}
/-- One nonce. -/
def nonce (j : Fin N) (i : Fin L) : Lens (Coins Ω X C R Y F N L) Y :=
  ⟨fun z => z.ys j i, fun z y => { z with ys := update z.ys j (update (z.ys j) i y) }, by simp, by simp, by simp⟩
/-- The world and one nonce. -/
def worldNonce (j : Fin N) (i : Fin L) : Lens (Coins Ω X C R Y F N L) (Ω × Y) :=
  ⟨fun z => (z.ω, z.ys j i), fun z p => { z with ω := p.1, ys := update z.ys j (update (z.ys j) i p.2) },
    by simp, by simp, by simp⟩
/-- The world and the framing party's choice. -/
def worldPick : Lens (Coins Ω X C R Y F N L) (Ω × F) :=
  ⟨fun z => (z.ω, z.f), fun z p => { z with ω := p.1, f := p.2 }, by simp, by simp, by simp⟩
/-- The world. -/
def world : Lens (Coins Ω X C R Y F N L) Ω := ⟨fun z => z.ω, fun z ω => { z with ω := ω }, by simp, by simp, by simp⟩
/-- All nonces. -/
def nonces : Lens (Coins Ω X C R Y F N L) (Fin N → Fin L → Y) :=
  ⟨fun z => z.ys, fun z ys => { z with ys := ys }, by simp, by simp, by simp⟩
/-- The world and the oracle's values under one fixed digest. -/
def worldRow {D W : Type} (d : D) : Lens (Coins Ω (D × W) C R Y F N L) (Ω × (W → C)) where
  get z := (z.ω, fun w => z.H (d, w))
  set z p := { z with ω := p.1, H := fun q => if q.1 = d then p.2 q.2 else z.H q }
  get_set := by simp
  set_get z := by
    have : (fun q : D × W => if q.1 = d then z.H (d, q.2) else z.H q) = z.H := by
      funext q; split_ifs with h
      · rw [← h]
      · rfl
    simp only [this]
  set_set z b b' := by
    have : (fun q : D × W => if q.1 = d then b'.2 q.2 else if q.1 = d then b.2 q.2 else z.H q) =
        fun q => if q.1 = d then b'.2 q.2 else z.H q := by
      funext q; split_ifs <;> rfl
    simp only [this]
end Coins

/-- The values `w` for which `(d, w)` stands in a list of points. -/
def under {D W : Type} (T : List (D × W)) (d : D) : Finset W := (T.toFinset.filter fun q => q.1 = d).image Prod.snd

theorem mem_under {D W : Type} {T : List (D × W)} {d : D} {w : W} : w ∈ under T d ↔ (d, w) ∈ T := by
  simp only [under, mem_image, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨⟨d', w'⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · exact fun h => ⟨(d, w), ⟨h, rfl⟩, rfl⟩

theorem card_under {D W : Type} (T : List (D × W)) (d : D) : (under T d).card ≤ T.length :=
  card_image_le.trans ((card_filter_le _ _).trans (List.toFinset_card_le _))

namespace Scheme
variable {K P Y W C S M D F : Type} {N L : ℕ} (G : Signer K P Y W C S) (A : Scheme K W C S M D N) (pick : F → M)

/-- The run that leaves an attempt out does not depend on the nonce of that attempt. -/
theorem skip_set (z : Coins A.Ω (D × W) C A.R Y F N L) (j : Fin N) (i : Fin L) (y : Y) :
    A.skip G ((Coins.nonce j i).set z y) j i = A.skip G z j i := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp only [skip, update_self]
    congr 1; funext i'
    by_cases hi : i' = i
    · subst hi; simp
    · simp [update_of_ne hi, att, Coins.nonce]
  · simp [skip, update_of_ne hl, sigs, sigOn, Coins.nonce]

variable [Fintype Y] [Fintype W] [Fintype C] [Fintype D] [Fintype F] [Nonempty Y] [Nonempty C] [Nonempty F]

theorem Pr_heavy {m β : ℝ} (h : A.Spread G m β) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ∃ i, m < G.mass (A.key z.ω j) (A.xs G z j i)) ≤ L * β :=
  calc _ ≤ _ := Pr_exists_fin _
    _ ≤ ∑ _i : Fin L, β := sum_le_sum fun i _ =>
      ((Coins.worldNonce j i).Pr_get fun p : A.Ω × Y => m < G.mass (A.key p.1 j) (G.commit (A.key p.1 j) p.2)).le.trans
        (h j)
    _ = L * β := by simp

theorem Pr_guessed (Q : ℕ) {m : ℝ} (hm : 0 ≤ m) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ∃ i, G.mass (A.key z.ω j) (A.xs G z j i) ≤ m ∧ A.Guessed G z Q j i) ≤
      L * (Q : ℝ) * m :=
  calc _ ≤ _ := Pr_exists_fin _
    _ ≤ ∑ _i : Fin L, (Q : ℝ) * m := sum_le_sum fun i _ => (Coins.nonce j i).Pr_le fun z => by
      have h1 := G.Pr_light (A.key z.ω j) (under ((A.trace z (A.skip G z j i)).take Q) (A.mu z.ω j)) hm
      have h2 : ((under ((A.trace z (A.skip G z j i)).take Q) (A.mu z.ω j)).card : ℝ) ≤ Q := by
        exact_mod_cast (card_under _ _).trans (List.length_take_le _ _)
      refine (Pr_mono fun y hy => ?_).trans (h1.trans (mul_le_mul_of_nonneg_right h2 hm))
      have hx : A.xs G ((Coins.nonce j i).set z y) j i = G.commit (A.key z.ω j) y := by simp [xs, Coins.nonce]
      obtain ⟨h3, h4⟩ := hy
      unfold Guessed at h4
      rw [A.skip_set, hx] at h4
      rw [hx] at h3
      exact ⟨mem_under.2 h4, h3⟩
    _ = _ := by simp [mul_assoc]

theorem Pr_stale (Q : ℕ) {κ ν : ℝ} (hD : A.Digests pick κ ν) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => A.Stale G pick z Q j) ≤ (Q + N : ℝ) * ν := by
  have one : ∀ g : Coins A.Ω (D × W) C A.R Y F N L → D, (∀ z f, g { z with f := f } = g z) →
      (Pr fun z => g z = A.star pick z j) ≤ ν := fun g hg =>
    Coins.worldPick.Pr_le fun z => (Pr_mono fun p hp => by
      have : g (Coins.worldPick.set z p) = g { z with ω := p.1 } := hg { z with ω := p.1 } p.2
      exact (this.symm.trans hp).symm).trans (hD.fresh j fun ω => g { z with ω := ω })
  let g : Fin Q → Coins A.Ω (D × W) C A.R Y F N L → D := fun t z =>
    (((A.trace z (A.sigs G z)).take Q)[t.val]?).elim (A.mu z.ω j) Prod.fst
  calc _ ≤ Pr fun z : Coins A.Ω (D × W) C A.R Y F N L =>
        (∃ t, g t z = A.star pick z j) ∨ ∃ l, A.mu z.ω l = A.star pick z j := by
        refine Pr_mono fun z hz => hz.imp_left fun ⟨q, hq, e⟩ => ?_
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hq
        exact ⟨⟨t, ht.trans_le (List.length_take_le _ _)⟩, by simp only [g, List.getElem?_eq_getElem ht]; exact e⟩
    _ ≤ _ := Pr_or _ _
    _ ≤ (∑ _t : Fin Q, ν) + ∑ _l : Fin N, ν :=
        add_le_add ((Pr_exists_fin _).trans (sum_le_sum fun t _ => one (g t) fun _ _ => rfl))
          ((Pr_exists_fin _).trans (sum_le_sum fun l _ => one (fun z => A.mu z.ω l) fun _ _ => rfl))
    _ = _ := by simp; ring

theorem Pr_clash {κ ν : ℝ} (hD : A.Digests pick κ ν) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => ¬ Injective (A.mu z.ω)) ≤ κ :=
  (Coins.world.Pr_get fun ω => ¬ Injective (A.mu ω)).le.trans hD.distinct

/-- An event of the key and of the oracle under the signer's digest has the probability that it has for a fresh oracle. -/
theorem Pr_row (E : K → (W → C) → Prop) (j : Fin N) :
    (Pr fun z : Coins A.Ω (D × W) C A.R Y F N L => E (A.key z.ω j) fun w => z.H (A.mu z.ω j, w)) =
      Pr fun p : A.Ω × (W → C) => E (A.key p.1 j) p.2 := by
  let d : D := A.mu (Classical.arbitrary _) j
  let Φ : Coins A.Ω (D × W) C A.R Y F N L → Coins A.Ω (D × W) C A.R Y F N L := fun z =>
    { z with H := fun q => z.H (Equiv.swap d (A.mu z.ω j) q.1, q.2) }
  have hΦ : Involutive Φ := fun z => by simp [Φ]
  rw [← (Coins.worldRow d : Lens (Coins A.Ω (D × W) C A.R Y F N L) _).Pr_get, ← Pr_bij hΦ.bijective]
  exact Pr_congr fun z => by simp [Φ, Coins.worldRow]
end Scheme
end LowerBounds.Aggregate
