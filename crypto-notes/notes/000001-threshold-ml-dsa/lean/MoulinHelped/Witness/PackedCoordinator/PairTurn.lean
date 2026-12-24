import MoulinHelped.Witness.PackedCoordinator.PairBlame
import MoulinHelped.Witness.PackedCoordinator.PairRead
import MoulinHelped.Witness.PackedCoordinator.PairRuns
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Base.Four.Wit.Walk (Walk)
variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem holders_tn : (tn key).holders = W7.toFinset := by
  have e : (tn key).holders = (S9.toFinset.filter fun j => nine.point j ∈ sz9.signers) ∪ (((S9.toFinset \ S9.toFinset.filter
      fun j => nine.point j ∈ sz9.signers).sort (· ≤ ·)).take (7 - #(S9.toFinset.filter fun j => nine.point j ∈ sz9.signers))).toFinset := rfl
  rw [e]; decide

theorem hon_keep {j : Party nine} (hj : j ∉ nine.corrupt) : j ∈ (tn key).holders := by
  rw [holders_tn]
  revert j
  show ∀ j : Fin 9, j ∉ ({⟨7, by decide⟩, ⟨8, by decide⟩} : Finset (Fin 9)) → j ∈ ((List.finRange 9).take 7).toFinset
  decide

theorem sentAt_three_entry (γ : ℕ → Broadcast nine) (i : Party nine) (o : PartyState nine) (j : Party nine) :
    ((sentAt (tn key) γ i 3).body o).entry j = 0 := by simp [sentAt]

theorem gather_blameK (T : Table nine) (δ : Row → ℕ → Pair) (Vw : ℕ → View nine) (ht : Ok (tn key)) (c : Party nine → ℕ)
    (hci : Set.InjOn c (hon (tn key))) (w₀ : World nine) (s : State nine) (hw : HalfK (tn key) T δ Vw c 2 ∅ w₀)
    (v : View nine) (hbad : ∀ j ∈ hon (tn key), (v.priv j).spoiled = {seat8}) (hlist : ∀ i ∈ hon (tn key), v.broadcast.list i = 0)
    (n : ℕ) (prev : Party nine → Response nine) (opens : Bool) (m : CoordRuns nine) :
    ∃ (w : Party nine → Response nine) (at' : Party nine → ℕ × ℕ) (m' : CoordRuns nine) (w' : World nine) (said : Party nine → Response nine),
      said = (fun j => if j ∈ hon (tn key) then w j else .quiet) ∧
      More.Goes g (pairLiars xs key) (gather (tn key) v opens fun j => move (.reply (c j) v.broadcast (v.priv j))) m
        ((n + 1, prev), (w₀, s)) (actAt key (n + 1) prev said, w, at') m' ((n + 1 + 1, said), (w', s)) ∧
      (∀ j ∈ nine.corrupt, w j = (actAt key (n + 1) prev said).said j) ∧ (∀ j ∈ hon (tn key), w j = .complaint seat8) ∧
      w'.tags = w₀.tags := by
  have hold : (tn key).parties = univ := S9_all
  have h8o : seat8 ∈ (tn key).parties := by rw [hold]; exact mem_univ _
  obtain ⟨w, c', m', ⟨w', s'⟩, said, hsaid, hg, hC, hQ, rfl, htg, -, -⟩ :=
    Goes.gatherP (g := g) (xs := xs) (key := key) n prev (tn key) v opens (fun j => move (.reply (c j) v.broadcast (v.priv j)))
    (fun k z => z.2 = s ∧ z.1.tags = w₀.tags ∧ (∀ b ∈ z.1.runs, ∀ i ∉ nine.corrupt, b.own.1.named i = none) ∧
      ∀ j ∈ hon (tn key), k ≤ j → z.1.runs[c j]? = w₀.runs[c j]?)
    (fun _ y _ => y = .complaint seat8)
    (fun j hj ⟨w, s'⟩ ⟨h1, htg, hnm, hkeep⟩ => by
      dsimp only at h1 htg hnm hkeep
      have ha : w.runs[c j]? = some (runK (tn key) T δ Vw 2 j) := by
        rw [hkeep j hj le_rfl]; have := hw.runs j hj; simpa using this
      obtain ⟨k, hk⟩ := after_low (tn key) ht Vw (n := 2) le_rfl j
      obtain ⟨hwait, hlog⟩ := runK_wait (tn key) T δ Vw hk (fun h => absurd h (by omega))
      have hdg : (runK (tn key) T δ Vw 2 j).transcript = DK (tn key) Vw 2 := runK_dg _ _ _ _ _ _
      have hlen : (runK (tn key) T δ Vw 2 j).transcript.past.length = 2 := by rw [hdg]; simp [DK, LK_length]
      have hjC : j ∉ nine.corrupt := (mem_sdiff.1 hj).2
      have h8j : seat8 ≠ j := fun e => hjC (e ▸ seat8_C)
      have htake := take_blame (tn key) (a := runK (tn key) T δ Vw 2 j) (tags := w.tags)
        (apart := fun i => (runK (tn key) T δ Vw 2 j).transcript.past.length = 2 ∧ w.KeysDiffer (runK (tn key) T δ Vw 2 j) i)
        (r := v.broadcast) (p := v.priv j) (i8 := seat8) hwait (by rw [hlog, runK_seat]) (by rw [runK_seat]; exact hon_keep hjC)
        (hbad j hj) seat8_C h8o (by rw [runK_seat]; exact h8j) (fun i hi hij => ?_)
      · refine ⟨.complaint seat8, ({ w with runs := w.runs.set (c j) { runK (tn key) T δ Vw 2 j with wait := none } }, s'),
          fun m σ => More.Goes.move _ m σ (walk_reply_inl ha htake (by rw [hlen]; decide)), rfl, h1, htg,
          fun b hb i hi => ?_, fun j' hj' hk' => ?_⟩
        · rcases List.mem_or_eq_of_mem_set hb with hb | rfl
          · exact hnm b hb i hi
          · exact hnm _ (List.mem_of_getElem? ha) i hi
        · have hne : c j' ≠ c j := fun e => by
            have := hci hj' hj e; subst this; omega
          dsimp only
          rw [List.getElem?_set_ne (Ne.symm hne)]
          exact hkeep j' hj' (by omega)
      · rw [runK_seat] at hij
        have hiC : i ∉ nine.corrupt := (mem_sdiff.1 hi).2
        refine ⟨fun ⟨_, hA⟩ => ?_, ?_⟩
        · rcases hA with hA | ⟨b, hb, hbn⟩
          · exact hA (hnm _ (List.mem_of_getElem? ha) i hiC)
          · rw [runK_seat] at hbn
            exact hbn (hnm b (List.mem_of_find?_eq_some hb) j hjC)
        · obtain ⟨ki, hki⟩ := after_low (tn key) ht Vw (n := 2) le_rfl i
          have htag := hw.tags i hi 2 (by simp) _ ki hki (by rw [sentAt_echo, if_pos (by omega)]; exact mem_echo i (mem_sdiff.1 hi).1)
          refine ⟨_, htg ▸ htag, rfl, hdg.symm, ?_⟩
          dsimp only
          rw [sentAt_three_entry, hlist i hi])
    (fun j hj z ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun j' hj' hk' => h4 j' hj' (by
      rcases Nat.lt_or_ge j'.val j.val with h | h
      · exact absurd hk' (by omega)
      · rcases Nat.eq_or_lt_of_le h with h | h
        · exact absurd (Fin.ext h ▸ hj') hj
        · omega)⟩)
    m (w₀, s) ⟨rfl, rfl, hw.named, fun _ _ _ => rfl⟩
  exact ⟨w, c', m', w', said, hsaid, hg, hC, hQ, htg⟩
end MoulinHelped.Packed.CoordinatorWitness.Pair
