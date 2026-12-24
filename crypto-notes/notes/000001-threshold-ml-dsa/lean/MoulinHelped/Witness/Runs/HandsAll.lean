import MoulinHelped.Witness.Runs.HandsEarly2
import MoulinHelped.Witness.Runs.HandsTop
import MoulinHelped.Witness.Runs.ReadyInv
import MoulinHelped.Witness.Runs.ReadyTables
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

abbrev th (key : KeyInfo) : Task (trio 2) := .reshare ((trio 2).members 0) key 1

structure KeysAt2 (g : Oracles) (key : KeyInfo) (xs : List (Move (trio 2))) (w : World (trio 2)) (s : State (trio 2)) : Prop where
  path : Path Task.plan g Play.init xs (w, (s, false))
  len : w.runs.length = 3
  runs : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none
  tables : TablesOk w
  home : key.committee = 0
  stored : Stored (w, (s, false)) 0 key
  passed : ∀ y ∈ w.committed, y.2 = 0

structure HandEarly (key : KeyInfo) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)) (N : ℕ)
    (κ : Party (trio 2) → PrepResult (trio 2)) : Prop where
  dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support
  long : 1 < N
  calm : CalmS (th key) T δ r univ N
  done : ∀ j, after (th key) j (L (th key) T δ r N) = .done (κ j)
  nonce : ∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9

def HandStores (g : Oracles) (key : KeyInfo) (w : World (trio 2)) (s : State (trio 2)) : Prop :=
  ∃ (ys : List (Move (trio 2))) (z : Play (trio 2)), Path Task.plan g (w, (s, false)) ys z ∧
    ∀ j ∈ (trio 2).members 1, (∃ no v, (j, { key with runNo := no, committee := 1 }, v) ∈ z.2.1.stored) ∧
      ∃ a ∈ z.2.1.runs, ∃ S, a.party = j ∧ a.transcript.task = .reshare S key 1

theorem trio2_union : (trio 2).members 0 ∪ (trio 2).members 1 = univ := by decide

theorem trio2_card : #((trio 2).members 0) = 3 := by decide

theorem lookup_none_of {α β : Type} [BEq α] [LawfulBEq α] {a : α} : ∀ {l : List (α × β)}, (∀ p ∈ l, p.1 ≠ a) → l.lookup a = none
  | [], _ => rfl
  | (k, v) :: l, h => by
    have hk : (a == k) = false := by
      rw [beq_eq_false_iff_ne]; exact fun e => h (k, v) List.mem_cons_self e.symm
    simp only [List.lookup, hk]
    exact lookup_none_of fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem hands_of (hP : Pins) (h : ∃ g key xs w s T δ r N κ, KeysAt2 g key xs w s ∧ HandEarly key T δ r N κ ∧
    ∀ w', HandStores g key w' { s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map
      (handRun0 T δ r ((trio 2).members 0) key 1 w.committed (N - 1) κ s)) }) : Hands := by
  obtain ⟨g, key, xs, w, s, T, δ, r, N, κ, hk, he, hl⟩ := h
  have hold : (th key).parties = (trio 2).members 0 := rfl
  have hnew : (th key).receivers = (trio 2).members 1 := rfl
  have hon : (trio 2).members key.committee = (trio 2).members 0 := by rw [hk.home]
  have ht : (th key).Ok := by
    refine ⟨by show (trio 2).members 0 ⊆ (trio 2).members key.committee; rw [hon],
      ⟨⟨0, by decide⟩, (by decide : (⟨0, by decide⟩ : Party (trio 2)) ∈ (trio 2).members 0)⟩, ?_, ?_⟩
    · show (trio 2).threshold key.committee ≤ #((trio 2).members 0); rw [trio2_card]; rfl
    · refine ⟨by simp [hk.home], rfl, ⟨⟨3, by decide⟩, by decide⟩⟩
  have hSt : (univ : Finset (Party (trio 2))) ⊆ (th key).parties ∪ (th key).receivers := by rw [hold, hnew, trio2_union]
  have hs : ∀ j ∈ (th key).parties ∪ (th key).receivers, (later (trio 2) g).takes (th key) j (s, false) = true := by
    intro j _
    show (s.share (th key) j).isSome = true
    simp only [State.share]
    split_ifs with hj
    · obtain ⟨v, hv⟩ := hk.stored j (mem_sdiff.2 ⟨hj, notMem_empty _⟩)
      rw [Option.isSome_map]
      exact List.find?_isSome.2 ⟨_, hv, by simp⟩
    · rfl
  have hun : w.tables.lookup (rid₀ (th key) T δ r) = none := by
    refine lookup_none_of (α := SessionId (trio 2)) (β := Table (trio 2)) fun p hp hpe => ?_
    obtain ⟨a, ha, hrid⟩ := hk.tables p.1 (List.mem_map_of_mem hp)
    rw [hpe] at hrid
    have h1 := (hk.runs a ha).1
    unfold Transcript.sid at hrid
    cases hp : a.transcript.past.getLast? with
    | none => rw [hp] at hrid; cases hrid
    | some x =>
      rw [hp, Option.map_some] at hrid
      have := congrArg Prod.fst (Option.some.inj hrid)
      simp only [rid₀] at this
      rw [h1] at this; cases this
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_hand g T δ r ((trio 2).members 0) key 1 w.committed (N - 1) κ s (univ.sort (· ≤ ·)) s rfl
  have hlen : w.runs.length = 3 := hk.len
  obtain ⟨ys, w', hp, -, -, -⟩ := early_pathS g (th key) T δ r univ hP he.dith (fun j _ => notMem_empty j) ht hSt ⟨⟨0, by decide⟩, mem_univ _⟩
    he.long he.calm κ (fun j _ => he.done j) w s false _ (fun j hj => hs j (mem_sdiff.1 hj).1) (by rw [hlen]; decide)
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 (fun a ha => by simp [(hk.runs a ha).1, Task.cap])]
      simp [Task.cap, trio])
    (fun b hb i _ => by rw [(hk.runs b hb).2]) hun
    (fun j _ => by
      refine ⟨?_, fun j' i hi => ?_⟩
      · rw [(he.nonce j).1, hlen]; congr 1
        simp only [numberedS]
        rw [Fin.sort_univ]; exact congrArg (3 + ·) (List.idxOf_finRange j).symm
      · have := (he.nonce j).2 j' i hi
        rw [hlen, show #(univ : Finset (Party (trio 2))) = 6 from Finset.card_fin 6]; omega)
    hen
  obtain ⟨zs, z, hp', hz⟩ := hl w'
  refine ⟨trio 2, g, z, key, 1, trio_ok 2, ⟨xs ++ (ys ++ zs), Path.append g hk.path (Path.append g hp hp')⟩,
    by rw [hk.home]; exact ⟨⟨0, by decide⟩, by decide⟩, ?_,
    by rw [hk.home]; decide, ⟨⟨3, by decide⟩, by decide⟩, fun j hj => hz j (mem_sdiff.1 hj).1⟩
  rw [hk.home]
  intro j hj
  obtain ⟨v, hv⟩ := hk.stored j hj
  exact ⟨v, recs_path' (Path.append g hp hp') _ hv⟩
end MoulinHelped.Witness
