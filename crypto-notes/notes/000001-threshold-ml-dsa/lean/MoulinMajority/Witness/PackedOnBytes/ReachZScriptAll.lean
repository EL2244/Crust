import MoulinMajority.Witness.PackedOnBytes.ReachZScriptKey
import MoulinMajority.Witness.Runs.MoreKeyAll
import MoulinMajority.Witness.Runs.RestKey
open Moulin.Engine MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Shared.Games Moulin.Proof _root_.Common MoulinMajority.Linking MoulinMajority.Witness MoulinMajority.ByteMove.PkWit.R5.Script

def r5 : ℕ → Broadcast Tri := fun n => if n = 0 then { nonces := fun j => .inl j.val } else {}
theorem numbered5 (j : Sit) : numbered (Task.keygen 0 : Task Tri) 0 j = j.val := by
  rw [numbered, zero_add, show (Task.keygen 0 : Task Tri).parties = univ from tri_on_zero, Fin.sort_univ, List.idxOf_finRange]
theorem nonce5 : ∀ j ∈ Tri.members 0, (r5 0).nonces j = .inl (numbered (Task.keygen 0 : Task Tri) 0 j) ∧
    ∀ j' i, (r5 0).nonces j' = .inl i → i < #(Tri.members 0) := fun j _ => ⟨by rw [numbered5]; rfl, fun j' i h => by
  simp only [r5, if_true, Sum.inl.injEq] at h
  rw [← h, tri_on_zero, card_sit]; exact j'.2⟩

theorem key_five5 : ∃ (g : Oracles) (T : Table Tri) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast Tri) (N : ℕ) (κ : Sit → PrepResult Tri)
    (wd : Sit → Vals) (M : ℕ) (key : KeyInfo), KeyEarlyOn 0 T δ r N κ ∧ KeyLateOn g 0 T δ r N κ wd M key := by
  obtain ⟨t, htm⟩ : ∃ t : Task Tri, t = .keygen 0 := ⟨_, rfl⟩
  have ht : t.Ok := htm ▸ Kind.ok (.inl rfl)
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := More.key_table tri_ok t ht (by rw [htm]; rfl) δ (by rw [htm]; rfl)
  have hsig : t.plan.signs = 30984 := by rw [htm]; rfl
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by subst htm; show _ ≤ _ + _ + 32 + _ + _; omega
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) := not_bad_of t ht _ (fun n hn => by
      rw [hT.signs n (by omega), if_pos hn]; exact sg0_ne n) fun c hc => by rw [hT.signs _ (by omega), if_neg (by omega)]
  have hsg : ∀ n < 36616, seen (Find.totals t (own' t T δ)) n = sg0 n := fun n hn => by
    exact hT.seen hsig (by omega) n hn
  obtain ⟨N, κ, he⟩ := key_early_on planned tri_ok rfl t htm ht T δ r5 hδ nonce5 rfl hb
    (program_sure_make t 0 htm _ fun n h1 h2 => (hsg n h2).trans (sg0_gate n h1))
  have i : Sit := ⟨0, by decide⟩
  have hi : i ∈ t.parties := by rw [htm]; show i ∈ Tri.members 0; rw [tri_on_zero]; exact mem_univ _
  have nz : (nth (0 : Fin (2 ^ 21) → Twin) : ℕ → Twin) = 0 := by funext x; unfold nth; split <;> rfl
  have hpad : ∑ j ∈ t.dealers.toFinset, padOver j t.parties (own' t T δ j).streams .online = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [padOver, own', Witness.ownOf, hT.late, nz]
  have hnf := key_nofail_gen tri_ok t 0 htm ht T δ r5 rfl N κ hsg i (by subst htm; exact he.done i hi) hpad Chain.table
    (fun _ _ _ _ => rfl) t.parties ⟨i, hi⟩ (keepOn 0 T δ r5 N (fun _ => κ) fun _ => 0)
    (fun j _ => by subst htm; exact keepOn_eq rfl 0 T δ r5 he.long κ j) (D t T δ r5 N)
  obtain ⟨key, hst, hrep, hhome⟩ := stores_gen Chain.table t t.parties _ _ i hnf
  subst htm
  exact ⟨Chain.table, T, δ, r5, N, fun _ => κ, fun _ => 0, 5, key, he, KeyLateOn.of (fun _ => Witness.wide_zero _)
    (fun n hn j _ => hnf n hn j) (fun j _ => hst j) (fun j _ => hrep j) hhome⟩

theorem keyValues : KeyValues := keyValues_of key_five5
end MoulinMajority.ByteMove.PkWit.R5
