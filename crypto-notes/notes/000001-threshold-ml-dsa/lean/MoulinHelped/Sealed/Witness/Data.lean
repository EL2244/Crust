import MoulinHelped.Witness.Correct.Fast
/-! # The values of a plain batch in which the MAC keys and the first nonce are 0 -/
open Common Common.Hop Moulin MoulinMajority MoulinHelped.Correct MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC own' L D keepB entryAt lq batchQ)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

attribute [local irreducible] batchProgram in
theorem batch_data (g : Oracles) {key : KeyInfo} {sg : Finset ℕ} {s₀ : State G} {u : ℕ → Vals} (hG : G.Ok) (hC : G.corrupt = ∅) (j₀ : Party G)
    (ht : (Task.batch univ key ⟨4, 0, 0, sg⟩ : Task G).Ok) (hst : ∀ j, ∃ v, (j, key, v) ∈ s₀.stored)
    (hline : ∀ x ∈ s₀.stored, x.2.1 = key → x.2.2 = curve (G.f key.committee) u (G.point x.1)) : let t : Task G := .batch univ key ⟨4, 0, 0, sg⟩
    ∃ (T : Table G) (r : ℕ → Broadcast G) (N : ℕ) (κ : PrepResult G) (p : ReadyBatch), 1 < N ∧ Calm t T (fun _ => 0) r N ∧ (∀ n, (r n).request.1 = []) ∧
      (∀ j, Witness.after t j (L t T (fun _ => 0) r N) = .done κ) ∧
      let own (j : Party G) := update (κ.out j (own' t T (fun _ => 0) j)) .key (cut (2944, 1280) ((s₀.share t j).getD 0))
      let q₀ (j : Party G) := batchQ t key (D t T (fun _ => 0) r N) κ.revealed j
      LCalm g t univ own q₀ 2 ∧ (∀ j, lq g t univ own q₀ 2 j = .done (some p)) ∧ p.key = key ∧ p.A = g (Ora.a key.rho) ∧ p.image 0 ≠ none ∧
        ∀ j, own j .macKeys = 0 ∧ own j (.nonce 0) = 0 := by
  intro t
  have hn : t.receivers = ∅ := rfl
  have htk : t.slots = 0 := rfl
  have htr : t.attempts = 4 := rfl
  have nc (j : Party G) : j ∉ G.corrupt := by rw [hC]; exact notMem_empty j
  have hh (j : Party G) : j ∈ hon t := mem_sdiff.2 ⟨mem_univ j, nc j⟩
  set δ : Row → ℕ → Pair := fun _ => 0 with hδ_def
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hP, hT, hT0⟩ := exists_plainC shifts hG t ht hn (planned G hG _ ht htk) δ fun n => if n < t.plan.signs then zeroSign n else 0
  have htot : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = zeroSign n := fun n hn' => by rw [hT0 n (by omega), if_pos hn']
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) :=
    not_bad_of t ht _ (fun n hn' => by rw [htot n hn']; exact More.zeroSign_ne n) fun c hc => by rw [hT0 _ (by omega), if_neg (by omega)]
  set r := batchRepliesC t 0 with hr
  obtain ⟨N, κ, hN, -, hcalm, hd, -⟩ := batch_earlyC hG t ht (by omega) hn T δ r hT (batchRepliesC_audit _ _ htr) hb htk
  have hsh := share_curveC (t := t) rfl (fun j _ => hst j) hline
  obtain ⟨c, hc⟩ := keep_linedC hG t rfl ht rfl hT hN hd (P := []) nofun hsh
  have hA := ownC_key_m t hc
  have hkeep (j) : keepB T δ r univ key ⟨4, 0, 0, sg⟩ [] (N - 1) (fun _ => κ) s₀ j =
      update (κ.out j (own' t T δ j)) .key (cut (2944, 1280) ((s₀.share t j).getD 0)) := by
    have e := own_ge_twoC t T δ r hT (show 2 ≤ N - 1 + 1 by omega) j htk
    show update (entryAt t T δ r [] (N - 1) j κ).out _ _ = _
    have z : ∀ y ∈ ([] : List (SessionId G × (Party G → OutputShares))), y.2 = 0 := nofun
    simp only [entryAt, e, passed_zero z, Pi.zero_apply, add_zero, plain_late hP, Pi.single_zero]
    rfl
  have hown : ownC (keepB T δ r univ key ⟨4, 0, 0, sg⟩ [] (N - 1) (fun _ => κ) s₀) t.f c =
      fun j => update (κ.out j (own' t T δ j)) .key (cut (2944, 1280) ((s₀.share t j).getD 0)) := funext fun j => (if_neg (nc j)).trans (hkeep j)
  rw [hown] at hA
  have hcard : t.f + 1 ≤ #t.parties := by
    have h1 := ht.2.2.1.1
    have h2 : 2 * G.f key.committee + 1 ≤ G.minBatch key.committee := le_max_right _ _
    show G.f key.committee + 1 ≤ #(univ : Finset (Party G)); omega
  obtain ⟨hL, -⟩ := batch_lateC g t univ _ hG key ht subset_rfl subset_union_left ⟨j₀, mem_univ _, trivial⟩ hcard (D t T δ r N) κ.revealed hA
  obtain ⟨p, hall, hpk, hpA, hpim⟩ := load_doneA g t univ _ key (D t T δ r N) κ.revealed hG ht hcard ⟨j₀, mem_univ _, trivial⟩ hA
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf _ δ))
    (replies_true t _ r (N := N) fun _ => batchRepliesC_audit _ _ htr) (hd j₀ (mem_univ _))
  have hrun4 : ∀ e live, t.plan.program e live = batchProgram t.row (cell true) e 4 live := fun _ _ => rfl
  have hsig : t.plan.signs = 62716 * 4 := rfl
  rw [hrun4] at hsem
  obtain ⟨htold, hnx0, hg0, hpt0, hpd0⟩ := zero_outG (r := t.row) (fun i => htr ▸ live_lt t r₂ (by omega) i htk)
    (fun n hn' => ⟨(hsq n (by rw [hsig]; exact hn')).1, htot n (by rw [hsig]; exact hn')⟩) hsem
  have hout := fun j => ended_zero hP t δ r₂ hB (fun k => (hg0 k).trans (spare_plain hP _ _ _ _ _)) hnx0 hpt0 hpd0 j
  refine ⟨T, r, N, κ, p, hN, ⟨fun n h j _ => hcalm.fly n h j (hh j), fun n h i _ j _ => hcalm.echo n h i (hh i) j (hh j), fun n h i _ => hcalm.entry n h i (hh i)⟩,
    fun n => by simp only [r, batchRepliesC]; split_ifs <;> rfl, fun j => hd j (mem_univ j),
    ⟨fun n h j v => (hL.fly n h j v).imp fun _ => Exists.imp fun _ x => ⟨x.1, subset_univ _, x.2.2⟩, hL.echo, hL.entry, hL.noask⟩, hall, hpk, hpA, fun h => ?_, fun j => ?_⟩
  · have := hpim 0; rw [h, hκ] at this; simp [Plan.ended, htold] at this
  · obtain ⟨h1, h2, -⟩ := hout j
    dsimp only
    rw [update_of_ne (show Output.macKeys ≠ .key from nofun), update_of_ne (show Output.nonce 0 ≠ .key from nofun), hκ]
    exact ⟨h1, h2⟩
end MoulinHelped.Fast.Witness
