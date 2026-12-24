import Rime.Estimates.Repair.Witness.Controls.MoveGive
import Rime.Estimates.Repair.Witness.Controls.MoveTake
import Rime.Estimates.Repair.Witness.Live.KeyWin
noncomputable section
namespace Rime.Estimates.Repair.Live.Mv
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Live (Toy)
theorem seats_exist {y : Toy} (hy : y.Fit) (h₁ : #y.C + 3 ≤ y.n) (h₂ : y.t + 2 ≤ y.n) :
    ∃ q a b j j' : Party y.G, ∃ J : List (Party y.G), Honest q ∧ Honest a ∧ Honest b ∧ a ≠ q ∧ b ≠ q ∧ a ≠ b ∧
      (j :: J).Nodup ∧ J.length + 1 = y.t ∧ q ∉ j :: J ∧ j' ≠ q ∧ j' ∉ j :: J := by
  obtain ⟨S, sub, e⟩ := exists_subset_card_eq (s := y.Cᶜ) (n := 3) (by rw [card_compl, Fintype.card_fin]; omega)
  obtain ⟨q, a, b, qa, qb, ab, rfl⟩ := card_eq_three.1 e
  obtain ⟨U, subU, eU⟩ := exists_subset_card_eq (s := univ.erase q) (n := y.t + 1)
    (by rw [card_erase_of_mem (mem_univ q), card_univ, Fintype.card_fin]; omega)
  have nd := U.nodup_toList
  have len := U.length_toList.trans eU
  have out : q ∉ U.toList := fun m => notMem_erase q univ (subU (mem_toList.1 m))
  have one := hy.one
  match hL : U.toList, nd, len, out with
  | j' :: j :: J, nd, len, out =>
    exact ⟨q, a, b, j, j', J, mem_compl.1 (sub (by simp)), mem_compl.1 (sub (by simp)), mem_compl.1 (sub (by simp)), qa.symm,
      qb.symm, ab, nd.of_cons, by simpa using len, fun m => out (List.mem_cons_of_mem _ m),
      fun e => out (e ▸ List.mem_cons_self), (List.nodup_cons.1 nd).1⟩
  | [_], _, len, _ => simp at len; omega
  | [], _, len, _ => simp at len
end Rime.Estimates.Repair.Live.Mv
namespace Rime.Estimates.Repair.Control
open Classical Finset
open Rime.Estimates.Repair.Live Rime.Estimates.Repair.Live.Mv
open Rime.Estimates.Live (rowW Good sess0 sess_support)
attribute [local irreducible] keyCheck gaussianSample
theorem moveControls {ρ : Row} (hρ : Good ρ) (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (coin : ℕ → B 8) (h₁ : #C + 3 ≤ ρ.n)
    (h₂ : ρ.t + 2 ≤ ρ.n) (M : Caps) :
    (Roomy M ρ.t → Unshown (M := M) (W := rowW ρ C h coin) ∧ Short (M := M) (W := rowW ρ C h coin) ∧
      Changed (M := M) (W := rowW ρ C h coin) ∧ Later (M := M) (W := rowW ρ C h coin) ∧
      Relabelled (M := M) (W := rowW ρ C h coin) ∧ Rebroken (M := M) (W := rowW ρ C h coin)) ∧
    (M.keys = 1 → 1 ≤ M.devices → NeEnds (M := M) (W := rowW ρ C h coin)) ∧
    (M.perKey = 1 → 2 ≤ M.messages → 1 ≤ M.devices → 1 ≤ M.keys → GiftEnds (M := M) (W := rowW ρ C h coin)) ∧
    (M.messages = 1 → 2 ≤ M.perKey → 1 ≤ M.devices → 1 ≤ M.keys → GiftEnds (M := M) (W := rowW ρ C h coin)) ∧
    (M.restores = 1 → 1 ≤ M.devices → 1 ≤ M.keys → ρ.t ≤ M.messages → ρ.t ≤ M.perKey → NtEnds (M := M) (W := rowW ρ C h coin)) := by
  have hy := hρ.fit C h coin
  have one : 1 ≤ ρ.t := hy.one
  have hr : ∀ i, Honest (G := (rowToy ρ C h (rowF ρ coin)).G) i →
      Ready (y := rowToy ρ C h (rowF ρ coin)) (Masked.signer ρ (rowW ρ C h coin)) sess0 i := fun i _ => passes hρ sess0 rfl i
  have sup := toyTable_support (Masked.signer ρ (rowW ρ C h coin)) sess0 (fun _ => 0) (sess_support _)
  have hn : ρ.t + 1 ≤ ρ.n := by omega
  have ex := seats_exist hy h₁ h₂
  obtain ⟨q, a, b, j, j', J, hq, ha, hb, aq, bq, ab, nd, hJ, hqJ, jq, jJ⟩ := ex
  refine ⟨fun ⟨n, e, g, k, t⟩ => ?_, fun e n => ⟨_, sup, ne_toy hy hr hq ha aq n e⟩,
    fun k g n e => ⟨_, sup, gift_toy hy hr hq ha aq n hn hb bq (by omega) (by omega) ab e (.inl k)⟩,
    fun g k n e => ⟨_, sup, gift_toy hy hr hq ha aq n hn hb bq (by omega) (by omega) ab e (.inr g)⟩,
    fun t n e g k => ⟨_, sup, nt_toy hy hn hr hq nd hJ hqJ n e g k (by omega) t⟩⟩
  have e' : 0 < M.keys := by omega
  have g' : ρ.t ≤ M.messages := by omega
  exact ⟨⟨_, sup, unshown_toy hy hr hq ha aq n hn hb bq (by omega) (by omega) e⟩,
    ⟨_, sup, short_toy hy hn hr hq nd hJ hqJ n e' g' k t⟩, ⟨_, sup, changed_toy hy hn hr hq nd hJ hqJ n e' g' k t⟩,
    ⟨_, sup, later_toy hy hn hr hq nd hJ hqJ n e' g' k t⟩, ⟨_, sup, relabelled_toy hy hn hr hq nd hJ hqJ n e' g' k t jq jJ⟩,
    ⟨_, sup, rebroken_toy hy hn hr hq nd hJ hqJ n e' g' k t⟩⟩
end Rime.Estimates.Repair.Control
