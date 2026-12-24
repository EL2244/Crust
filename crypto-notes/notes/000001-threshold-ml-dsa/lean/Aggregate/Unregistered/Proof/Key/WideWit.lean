import Aggregate.Unregistered.Proof.Key.WideSound

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Wide

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

def KeyFits (pk : List Octet) : Prop :=
  ∀ k < 6, ∀ p < 5, ∃ a, ∃ n ≤ 24, RejNTTPoly (seedOf (pkDecode pk).1 k p) a n

theorem solve (hb : BlockComplete) (pk mu : List Octet) (hpk : pk.length = 1952) (hk : KeyFits pk) (f : ℕ → W)
    (hp : ∀ a ∈ pubAt, f (wordAt a) = pubWord (rowOf pk mu) a) :
    ∃ S : ℕ → ℕ → W, ∀ b < 30, (∀ j, ¬ Written j → S b j = f (blockWord b j)) ∧ blockCirc.check (S b) := by
  have h : ∀ b, ∃ s : ℕ → W, b < 30 → (∀ j, ¬ Written j → s j = f (blockWord b j)) ∧ blockCirc.check s := by
    intro b
    by_cases h30 : b < 30
    · obtain ⟨h1, h2⟩ := poly_lt b h30
      obtain ⟨a, n, hn, hr⟩ := hk _ h1 _ h2
      rw [← rho_block pk mu hpk f hp b h30] at hr
      obtain ⟨s, hs⟩ := hb _ _ _ a n (names _ f hp b h30) hr hn
      exact ⟨s, fun _ => hs⟩
    · exact ⟨f, fun h => absurd h h30⟩
  choose S hS using h
  exact ⟨S, hS⟩

def pubOnly (row : ℕ → W) (w : ℕ) : W := pubWord row (w - 30 * 4096)

def IsCopy (w : ℕ) : Prop := w / 4096 = 31 ∧ w % 4096 / 128 % 8 < 6 ∧ 96 ≤ w % 128 ∧ w % 128 < 119

instance : DecidablePred IsCopy := fun _ => by unfold IsCopy; infer_instance

def withCopies (row : ℕ → W) (S : ℕ → ℕ → W) (w : ℕ) : W :=
  if IsCopy w then
    S (6 + w % 4096 / 128 % 8 % 2 + 8 * (w % 4096 / 128 % 8 / 2)) (word 31 (w % 4096 / 128 / 8 + 4 * (w % 128 - 96)))
  else pubOnly row w

def joined (T : ℕ → ℕ → W) (zs : ℕ → W) (w : ℕ) : W :=
  if w % 4096 < 3840 then T (w % 4096 / 128) (w / 4096 * 128 + w % 128) else zs (w / 4096 * 256 + (w % 4096 - 3840))

theorem joined_block (T : ℕ → ℕ → W) (zs : ℕ → W) (b : ℕ) (hb : b < 30) : joined T zs ∘ blockWord b = T b := by
  funext j
  have h1 : blockWord b j % 4096 < 3840 := by unfold blockWord; omega
  have h2 : blockWord b j % 4096 / 128 = b := by unfold blockWord; omega
  have h3 : blockWord b j / 4096 * 128 + blockWord b j % 128 = j := by unfold blockWord; omega
  rw [Function.comp_apply, joined, if_pos h1, h2, h3]

theorem joined_sig (T : ℕ → ℕ → W) (zs : ℕ → W) : joined T zs ∘ sigWord = zs := by
  funext j
  have h1 : ¬ sigWord j % 4096 < 3840 := by unfold sigWord; omega
  have h3 : sigWord j / 4096 * 256 + (sigWord j % 4096 - 3840) = j := by unfold sigWord; omega
  rw [Function.comp_apply, joined, if_neg h1, h3]

theorem pubOnly_at (row : ℕ → W) (a : ℕ) : pubOnly row (wordAt a) = pubWord row a := by
  rw [pubOnly, wordAt, Nat.add_sub_cancel_left]

theorem pub_not_copy (a : ℕ) (ha : a ∈ pubAt) : ¬ IsCopy (wordAt a) := by
  unfold IsCopy wordAt
  rcases (mem_pubAt a).1 ha with ⟨b, hb, t, ht, rfl⟩ | ⟨k, hk, y, hy, t, ht, rfl⟩ | ⟨i, hi, rfl⟩
  · omega
  · unfold lane31; omega
  · unfold muAt lane31; omega

theorem withCopies_pub (row : ℕ → W) (S : ℕ → ℕ → W) (a : ℕ) (ha : a ∈ pubAt) :
    withCopies row S (wordAt a) = pubWord row a := by
  rw [withCopies, if_neg (pub_not_copy a ha), pubOnly_at]

theorem withCopies_copy (row : ℕ → W) (S : ℕ → ℕ → W) (k y e : ℕ) (hk : k < 6) (hy : y < 4) (he : e < 23) :
    withCopies row S (wordAt (lane31 k y (96 + e))) = S (6 + k % 2 + 8 * (k / 2)) (word 31 (y + 4 * e)) := by
  have h0 : IsCopy (wordAt (lane31 k y (96 + e))) := by unfold IsCopy wordAt lane31; omega
  have h1 : wordAt (lane31 k y (96 + e)) % 4096 / 128 % 8 = k := by unfold wordAt lane31; omega
  have h2 : wordAt (lane31 k y (96 + e)) % 4096 / 128 / 8 = y := by unfold wordAt lane31; omega
  have h3 : wordAt (lane31 k y (96 + e)) % 128 - 96 = e := by unfold wordAt lane31; omega
  rw [withCopies, if_pos h0, h1, h2, h3]

theorem withCopies_high (row : ℕ → W) (S : ℕ → ℕ → W) (b j : ℕ) (_hb : b < 30) (h6 : ¬ b % 8 < 6) :
    withCopies row S (blockWord b j) = pubOnly row (blockWord b j) := by
  rw [withCopies, if_neg (by unfold IsCopy blockWord; omega)]

theorem not_written_30 (t : ℕ) (h1 : 120 ≤ t) (h2 : t < 128) : ¬ Written (word 30 t) := by unfold Written word; omega
theorem not_written_31 (t : ℕ) (h1 : 92 ≤ t) : ¬ Written (word 31 t) := by unfold Written word; omega

theorem joined_facts (pk : List Octet) (zs : ℕ → W) (hzs : sigCirc.check zs) (f : ℕ → W)
    (hp : ∀ a ∈ pubAt, f (wordAt a) = pubWord (rowOf pk (muIn zs)) a) (T : ℕ → ℕ → W)
    (hT : ∀ b < 30, (∀ j, ¬ Written j → T b j = f (blockWord b j)) ∧ blockCirc.check (T b)) :
    fullCirc.check (joined T zs) ∧ (∀ a ∈ pubAt, joined T zs (wordAt a) = pubWord (rowOf pk (muIn zs)) a) ∧
      ∀ b < 30, ∀ j, ¬ Written j → joined T zs (blockWord b j) = f (blockWord b j) := by
  have hkeep : ∀ b < 30, ∀ j, ¬ Written j → joined T zs (blockWord b j) = f (blockWord b j) :=
    fun b h30 j hj => (congrFun (joined_block T zs b h30) j).trans ((hT b h30).1 j hj)
  refine ⟨(full_iff _).2 ⟨fun b h30 => ?_, ?_⟩, fun a ha => ?_, hkeep⟩
  · rw [joined_block T zs b h30]; exact (hT b h30).2
  · rw [joined_sig]; exact hzs
  · rcases (mem_pubAt a).1 ha with ⟨b, h30, t, ht, rfl⟩ | ⟨k, hk6, y, hy, t, ht, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [← hp _ ha, Nat.add_assoc, ← blockWord_30 b _ (by omega)]
      exact hkeep b h30 _ (not_written_30 _ (by omega) (by omega))
    · rw [← hp _ ha, ← blockWord_31 k y _ (by omega)]
      exact hkeep _ (by omega) _ (not_written_31 _ (by omega))
    · rw [pub_mu _ i hi, row_mu, ← sigWord_mu i hi, muIn, wbytes, Shake.laneOf_lanesBytes _ hi]
      exact congrFun (joined_sig T zs) _

end Aggregate.Circuit.Unregistered.Wide
