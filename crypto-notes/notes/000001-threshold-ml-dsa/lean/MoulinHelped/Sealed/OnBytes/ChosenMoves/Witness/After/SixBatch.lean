import MoulinHelped.Witness.Correct.Fast
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.SixWhole
/-! # The values of a plain batch among three of six machines, in the forms of its rounds, where the MAC keys and the first nonce are 0 -/
open Common Common.Hop Moulin MoulinMajority MoulinHelped.Correct MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness (hon CalmC own' L D keepB entryAt lq batchQ)
open MoulinHelped.Witness.More (Plain zeroSign)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

attribute [local irreducible] batchProgram in
theorem batch_among (g : Oracles) {S : Finset (Party G)} {key : KeyInfo} {sg : Finset ℕ} {s₀ : State G} {u : ℕ → Vals} (hG : G.Ok) (hC : G.corrupt = ∅) (j₀ : Party G) (h₀ : j₀ ∈ S)
    (ht : (Task.batch S key ⟨4, 0, 0, sg⟩ : Task G).Ok) (hst : ∀ j ∈ S, ∃ v, (j, key, v) ∈ s₀.stored)
    (hline : ∀ x ∈ s₀.stored, x.2.1 = key → x.2.2 = curve (G.f key.committee) u (G.point x.1)) : let t : Task G := .batch S key ⟨4, 0, 0, sg⟩
    let r := batchRepliesC t 0
    ∃ (T : Table G) (N : ℕ) (κ : PrepResult G) (p : ReadyBatch), 1 < N ∧ Calm t T (fun _ => 0) r N ∧
      (∀ j ∈ S, Witness.after t j (L t T (fun _ => 0) r N) = .done κ) ∧
      let own (j : Party G) := update (κ.out j (own' t T (fun _ => 0) j)) .key (cut (2944, 1280) ((s₀.share t j).getD 0))
      let q₀ (j : Party G) := batchQ t key (D t T (fun _ => 0) r N) κ.revealed j
      LCalm g t S own q₀ 2 ∧ (∀ j, lq g t S own q₀ 2 j = .done (some p)) ∧ p.key = key ∧ p.A = g (Ora.a key.rho) ∧ p.image 0 ≠ none ∧
        ∀ j, own j .macKeys = 0 ∧ own j (.nonce 0) = 0 := by
  intro t r₀
  have hn : t.receivers = ∅ := rfl
  have htk : t.slots = 0 := rfl
  have htr : t.attempts = 4 := rfl
  have nc (j : Party G) : j ∉ G.corrupt := by rw [hC]; exact notMem_empty j
  have hh (j : Party G) (m : j ∈ t.parties) : j ∈ hon t := mem_sdiff.2 ⟨m, nc j⟩
  set δ : Row → ℕ → Pair := fun _ => 0 with hδ_def
  have hlen : t.plan.signs + t.plan.masks + 24 ≤ (t.plan.count t false).1 := by
    show _ ≤ _ + _ + 32 + _ + _; omega
  obtain ⟨T, hP, hT, hT0⟩ := exists_plainC shifts hG t ht hn (planned G hG _ ht htk) δ fun n => if n < t.plan.signs then zeroSign n else 0
  have htot : ∀ n < t.plan.signs, Find.totals t (own' t T δ) false n = zeroSign n := fun n hn' => by rw [hT0 n (by omega), if_pos hn']
  have hb : ¬ Find.Bad t (Find.totals t (own' t T δ)) :=
    not_bad_of t ht _ (fun n hn' => by rw [htot n hn']; exact More.zeroSign_ne n) fun c hc => by rw [hT0 _ (by omega), if_neg (by omega)]
  set r := batchRepliesC t 0 with hr
  have hr₀ : r₀ = r := rfl
  rw [hr₀]
  obtain ⟨N, κ, hN, -, hcalm, hd, -⟩ := batch_earlyC hG t ht (by omega) hn T δ r hT (batchRepliesC_audit _ _ htr) hb htk
  have hsh := share_curveC (t := t) rfl (fun j m => hst j (mem_sdiff.1 m).1) hline
  obtain ⟨c, hc⟩ := keep_linedC hG t rfl ht rfl hT hN hd (P := []) nofun hsh
  have hA := ownC_key_m t hc
  have hkeep (j) : keepB T δ r S key ⟨4, 0, 0, sg⟩ [] (N - 1) (fun _ => κ) s₀ j =
      update (κ.out j (own' t T δ j)) .key (cut (2944, 1280) ((s₀.share t j).getD 0)) := by
    have e := own_ge_twoC t T δ r hT (show 2 ≤ N - 1 + 1 by omega) j htk
    show update (entryAt t T δ r [] (N - 1) j κ).out _ _ = _
    have z : ∀ y ∈ ([] : List (SessionId G × (Party G → OutputShares))), y.2 = 0 := nofun
    simp only [entryAt, e, passed_zero z, Pi.zero_apply, add_zero, plain_late hP, Pi.single_zero]
    rfl
  have hown : ownC (keepB T δ r S key ⟨4, 0, 0, sg⟩ [] (N - 1) (fun _ => κ) s₀) t.f c =
      fun j => update (κ.out j (own' t T δ j)) .key (cut (2944, 1280) ((s₀.share t j).getD 0)) := funext fun j => (if_neg (nc j)).trans (hkeep j)
  rw [hown] at hA
  have hcard : t.f + 1 ≤ #t.parties := by
    have h1 := ht.2.2.1.1
    have h2 : 2 * G.f key.committee + 1 ≤ G.minBatch key.committee := le_max_right _ _
    show G.f key.committee + 1 ≤ #S; omega
  obtain ⟨hL, -⟩ := batch_lateC g t S _ hG key ht subset_rfl subset_union_left ⟨j₀, h₀, trivial⟩ hcard (D t T δ r N) κ.revealed hA
  obtain ⟨p, hall, hpk, hpA, hpim⟩ := load_doneA g t S _ key (D t T δ r N) κ.revealed hG ht hcard ⟨j₀, h₀, trivial⟩ hA
  obtain ⟨r₂, out, h2, hκ, hsq, hB, hgives, hsem⟩ := pass_sem planned hG ht hn (agree_ownOf t T (dithOf _ δ))
    (replies_true t _ r (N := N) fun _ => batchRepliesC_audit _ _ htr) (hd j₀ h₀)
  have hrun4 : ∀ e live, t.plan.program e live = batchProgram t.row (cell true) e 4 live := fun _ _ => rfl
  have hsig : t.plan.signs = 62716 * 4 := rfl
  rw [hrun4] at hsem
  obtain ⟨htold, hnx0, hg0, hpt0, hpd0⟩ := zero_outG (r := t.row) (fun i => htr ▸ live_lt t r₂ (by omega) i htk)
    (fun n hn' => ⟨(hsq n (by rw [hsig]; exact hn')).1, htot n (by rw [hsig]; exact hn')⟩) hsem
  have hout := fun j => ended_zero hP t δ r₂ hB (fun k => (hg0 k).trans (spare_plain hP _ _ _ _ _)) hnx0 hpt0 hpd0 j
  refine ⟨T, N, κ, p, hN, ⟨fun n h j m => hcalm.fly n h j (hh j m), fun n h i m j m' => hcalm.echo n h i (hh i m) j (hh j m'), fun n h i m => hcalm.entry n h i (hh i m)⟩,
    fun j m => hd j m,
    ⟨fun n h j v => (hL.fly n h j v).imp fun _ => Exists.imp fun _ x => ⟨x.1, fun y u => (mem_union.1 (x.2.1 u)).elim id fun w => (nc y w).elim, x.2.2⟩, hL.echo, hL.entry, hL.noask⟩, hall, hpk, hpA, fun h => ?_, fun j => ?_⟩
  · have := hpim 0; rw [h, hκ] at this; simp [Plan.ended, htold] at this
  · obtain ⟨h1, h2, -⟩ := hout j
    dsimp only
    rw [update_of_ne (show Output.macKeys ≠ .key from nofun), update_of_ne (show Output.nonce 0 ≠ .key from nofun), hκ]
    exact ⟨h1, h2⟩
end MoulinHelped.Fast.Witness
namespace MoulinHelped.ByteMove.Six
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Witness MoulinHelped.ByteMove.Six.Script
open MoulinHelped.ByteBlame MoulinHelped.ByteBlame.Road.Sight
open MoulinHelped.ByteMove.Run.Script (reads_done)
theorem late_congr {t g B q₀ N A q} {own own' : Sit → OutputShares} (e : ∀ j ∈ S1, own j = own' j) (h : Late' t g B own q₀ N A q) : Late' t g B own' q₀ N A q :=
  let ⟨a, c, b⟩ := h
  ⟨a, c, fun n u j hj => let ⟨m, k, x, y, z⟩ := b n u j hj; ⟨m, k, x, by rw [← e j hj]; exact y, z⟩⟩
theorem batchValues : BatchValues := fun key home v c hc => by
  have k : Kind (tb key) := ⟨key, home, rfl⟩
  let s : State Tri := { GameState.init.2 with stored := (List.finRange Tri.n).map fun j : Sit => (j, key, curve 1 c (Tri.point j)) }
  have mem (j x) : (j, key, x) ∈ s.stored ↔ x = curve 1 c (Tri.point j) :=
    ⟨fun m => by obtain ⟨i, -, e⟩ := List.mem_map.1 m; cases e; rfl, fun e => e ▸ List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩
  have share (j) (hj : j ∈ S1) : (s.share (tb key) j).getD 0 = v j := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, (mem j _).2 rfl, by simp⟩ :
      (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).isSome)
    have := List.find?_some hy
    obtain ⟨a, b⟩ := of_decide_eq_true this
    simp only [State.share, Task.parties, hj, if_true, hy, Option.map_some, Option.getD_some]
    exact ((mem j _).1 (by rw [← a, ← b]; exact List.mem_of_find?_eq_some hy)).trans (hc j hj).symm
  obtain ⟨T, N, κ, p, long, calm, done, hL, ends, pk, pA, im, zero⟩ := Fast.Witness.batch_among (s₀ := s) (u := c) (sg := {1, 2, 3}) Chain.table six_ok rfl j₀ mem₀ k.ok
    (fun j _ => ⟨_, (mem j _).2 rfl⟩) fun x m _ => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; rfl
  let δ : Row → ℕ → Pair := fun _ => 0
  let r := Fast.Witness.batchRepliesC (tb key) 0
  let own (j : Sit) := update (κ.out j (own' (tb key) T δ j)) .key (cut (2944, 1280) ((s.share (tb key) j).getD 0))
  let q₀ (j : Sit) := batchQ (tb key) key (D (tb key) T δ r N) κ.revealed j
  let B := wholeB (tb key) (earlyB (tb key) T δ r) (lateB Chain.table (tb key) own q₀)
  have hδ (row : Row) : δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨0, Chain.mem_each fun _ => Chain.zero_dither row, Witness.nth_zero'⟩
  obtain ⟨hN, early⟩ := early_of k (B := B) (κ := fun _ => κ) hδ calm done ⟨rfl, .inr rfl⟩ whole_early
  have d0 : dithOf (tb key) δ = 0 := by funext j; simp [dithOf, δ]
  have eo (j) (hj : j ∈ S1) : own j = update (κ.out j (ownOf (tb key) (plainOf T) 0 B j)) .key (cut (2944, 1280) (v j)) := by
    rw [← d0, ← share j hj, reads_done (reads_member six_ok k.ok (tb key).plan) (done j hj) _ _
      (alike_own k (B := B) (whole_early 1 (by show 1 < 17; decide)) j hj)]
  have word : ((D (tb key) T δ r N).reply 4).word = 0 := by
    have e := replies_get (tb key) (own' (tb key) T δ) r (show 3 < N by rw [hN]; show 3 < 17; decide)
    simp only [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, show 4 - 1 = 3 from rfl, e]; rfl
  have eq : (fun j => some <$> openMaskedKey (tb key) j key 0 κ.revealed) = q₀ := by funext j; simp only [q₀, batchQ, word]
  have lt := late_of k (B := B) hL le_rfl (fun j hj => wk_loading home hj _ _) whole_late
  refine ⟨plainOf T, B, κ, p, fun n j => (lateAt Chain.table (tb key) S1 own q₀ n j).1, lq Chain.table (tb key) S1 own q₀, d0 ▸ early, ?_, fun j _ => ends j, pk, pA, im, fun j hj => ?_⟩
  · rw [eq]; exact late_congr eo lt
  · have z : own j .macKeys = 0 ∧ own j (.nonce 0) = 0 := zero j
    rwa [eo j hj] at z
end MoulinHelped.ByteMove.Six
