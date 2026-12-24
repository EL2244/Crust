import MoulinHelped.Witness.PackedCoordinator.ShowMoved
open Common
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} (t : Task G) (r : ℕ → Broadcast G) (T : Table G) (δ : Party G → ℕ → Pair) (i : Party G) (Δ : MoulinMajority.Vals)

theorem buildM_fst_succ (n m : ℕ) (h : m ≠ n + 1) : (buildM t r T δ i Δ (n + 1)).1 m = (buildM t r T δ i Δ n).1 m := by
  simp only [buildM, Function.update, dif_neg h]
theorem buildM_fst_new (n : ℕ) : (buildM t r T δ i Δ (n + 1)).1 (n + 1) =
    replyM t r i Δ (buildM t r T δ i Δ n).1 (buildM t r T δ i Δ n).2 (n + 1) := by
  simp only [buildM, Function.update_self]
theorem buildM_fst_le {m n n' : ℕ} (hm : m ≤ n) (hn : n ≤ n') : (buildM t r T δ i Δ n').1 m = (buildM t r T δ i Δ n).1 m := by
  induction n', hn using Nat.le_induction with
  | base => rfl
  | succ n' hn ih => rw [buildM_fst_succ t r T δ i Δ n' m (by omega), ih]

variable {t r T δ i Δ}
theorem saidM_off {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {e : ℕ} (he : e ≠ 11) : saidM t γ o i 11 Δ e = said t γ o e := by
  funext j; simp [saidM, he]
theorem pastM_eq (γ : ℕ → Broadcast G) (o : Party G → PartyState G) : pastM t γ o i 11 Δ = past t γ o := by
  simp only [pastM, past, List.map_cons, List.map_nil, saidM_off (show (1 : ℕ) ≠ 11 by decide),
    saidM_off (show (2 : ℕ) ≠ 11 by decide), saidM_off (show (3 : ℕ) ≠ 11 by decide)]
theorem replyM_off {γ : ℕ → Broadcast G} {o : Party G → PartyState G} {n : ℕ} (hn : n ≠ 11) :
    replyM t r i Δ γ o n = Wit.replyOf t r γ o n := by
  simp only [replyM, Wit.replyOf, saidM_off hn, if_neg hn]

theorem buildM_low : ∀ n ≤ 10, buildM t r T δ i Δ n = Wit.build t r T δ n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := buildM_low n (by omega)
    simp only [buildM, Wit.build, ih, replyM_off (show n + 1 ≠ 11 by omega)]

theorem fillOf_late (hk : t.slots ≠ 0) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) {n : ℕ} (hn : 10 ≤ n) :
    Wit.fillOf t γ o (n + 1) = o := by
  funext j
  simp only [Wit.fillOf, Nat.add_sub_cancel]
  congr 1
  funext b j' x
  exact hands_keep hk (by rw [place_high (show 11 ≤ n + 1 by omega)]; omega) _ _ j'
theorem build_snd_late (hk : t.slots ≠ 0) : ∀ n, 10 ≤ n → (Wit.build t r T δ n).2 = (Wit.build t r T δ 10).2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [← ih]; exact fillOf_late hk _ _ hn
theorem buildM_snd_late (hk : t.slots ≠ 0) : ∀ n, 10 ≤ n → (buildM t r T δ i Δ n).2 = (buildM t r T δ i Δ 10).2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [← ih]; exact fillOf_late hk _ _ hn
theorem oM_eq (hk : t.slots ≠ 0) : oM t r T δ i Δ = Wit.oOf t r T δ := by
  unfold oM Wit.oOf
  rw [buildM_snd_late hk 17 (by omega), build_snd_late hk 17 (by omega), buildM_low 10 le_rfl]
theorem buildM_snd (hk : t.slots ≠ 0) (n : ℕ) : (buildM t r T δ i Δ n).2 = (Wit.build t r T δ n).2 := by
  rcases le_total n 10 with h | h
  · rw [buildM_low n h]
  · rw [buildM_snd_late hk n h, build_snd_late hk n h, buildM_low 10 le_rfl]
theorem γM_low {e : ℕ} (he : e ≤ 10) : γM t r T δ i Δ e = Wit.γOf t r T δ e := by
  unfold γM Wit.γOf
  rw [buildM_fst_le t r T δ i Δ he (show 10 ≤ 17 by omega), Wit.build_fst_le t r T δ he (show 10 ≤ 17 by omega),
    buildM_low 10 le_rfl]

theorem sentAt_list {n : ℕ} (hn : n = 12 ∨ n = 14 ∨ n = 16) (γ γ' : ℕ → Broadcast G) (j : Party G) :
    sentAt t γ j n = sentAt t γ' j n := by
  rcases hn with rfl | rfl | rfl <;> simp only [sentAt] <;> norm_num
end MoulinHelped.Packed.CoordinatorWitness.Show
