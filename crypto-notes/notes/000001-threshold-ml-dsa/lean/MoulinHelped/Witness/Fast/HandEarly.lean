import MoulinHelped.Witness.Fast.HandSetup
import MoulinHelped.Witness.Runs.MoreKey
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness MoulinHelped.Witness.More

theorem hand_after_gen {G : Setup} (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (hne : G.members ρ ≠ ∅) (T : Table G)
    (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (j : Party G) :
    (∃ m k, Witness.after (Task.reshare Sh key ρ : Task G) j (L (Task.reshare Sh key ρ : Task G) T δ r 2) = PartySteps.send m k) ∧
      ∃ κ, Witness.after (Task.reshare Sh key ρ : Task G) j (L (Task.reshare Sh key ρ : Task G) T δ r 3) = PartySteps.done κ := by
  have hne' : (Task.reshare Sh key ρ : Task G).receivers ≠ ∅ := hne
  constructor
  · simp only [Witness.after, L, replies, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Plan.party, exchange]
    simp only [bind, PartySteps.bind, if_neg hne']
    exact ⟨_, _, rfl⟩
  · simp only [Witness.after, L, replies, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      Plan.party, exchange]
    simp only [bind, PartySteps.bind, if_neg hne']
    exact ⟨_, rfl⟩

theorem calmS_sub {G : Setup} {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {S S' : Finset (Party G)}
    {N : ℕ} (h : CalmS t T δ r S N) (hS : S' ⊆ S) (hout : ∀ i ∈ S, i ∉ G.corrupt → i ∈ S') : CalmS t T δ r S' N :=
  ⟨fun n hn j hj => by
    obtain ⟨m, k, h1, h2, h3⟩ := h.fly n hn j (hS hj)
    exact ⟨m, k, h1, h2, fun i hi hiC => hout i (h3 i hi hiC) hiC⟩,
   fun n hn i hi j hj => h.echo n hn i (hS hi) j (hS hj),
   fun n hn i hi => h.entry n hn i (hS hi)⟩

def T₀C : Table duoH := fun _ _ => 0

def rC : ℕ → Broadcast duoH := fun n => if n = 0 then
  { nonces := fun j => if j ∈ honC then .inl (numberedS honC 2 j) else .inr 0 } else {}

theorem honC_make : hon (Task.keygen 0 : Task duoH) = {sC 1, sC 2} := by decide

theorem hand_enteredC {g : Oracles} {T : Table duoH} {δ : Row → ℕ → Pair} {n : ℕ} {key : KeyInfo} {w : World duoH}
    {s : State duoH} (hk : More.Keyed g (.keygen 0) T δ n key w s) (hz : Witness.Reached g (w, (s, false))) (δ₂ : Row → ℕ → Pair)
    (hδ₂ : ∀ row : Row, δ₂ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support) :
    ∃ (κ : Party duoH → PrepResult duoH) (ys : List (Move duoH)) (w' : World duoH), (∀ j, κ j = handKept (thC key)) ∧
      Witness.Path Task.plan g (w, (s, false)) ys (w', ({ s with runs := s.runs ++ ((honC.sort (· ≤ ·)).map
        (handRun0 T₀C δ₂ rC oldC key 1 w.committed 2 κ s)) }, false)) ∧
      w'.committed = passedAfter w.committed (rid₀ (thC key) T₀C δ₂ rC) := by
  have hne : duoH.members 1 ≠ ∅ := by decide
  have hne' : (thC key).receivers ≠ ∅ := hne
  have hlen : w.runs.length = 2 := by rw [hk.count, honC_make]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; rfl
  obtain ⟨xs, hxs⟩ := hz
  have htab : TablesOk w := tables_path hxs (by intro I hI; simp [Play.init, World.empty] at hI)
  have hun : w.tables.lookup (rid₀ (thC key) T₀C δ₂ rC) = none := by
    refine lookup_none_of (α := SessionId duoH) (β := Table duoH) fun p hp hpe => ?_
    obtain ⟨a, ha, hrid⟩ := htab p.1 (List.mem_map_of_mem hp)
    rw [hpe] at hrid
    obtain ⟨x, -, hx⟩ := Option.map_eq_some_iff.1 hrid
    have := congrArg Prod.fst hx
    simp only [rid₀, hruns a ha] at this
    cases this
  have hhome : key.committee = 0 := hk.home
  have ht : (thC key).Ok := by
    refine ⟨by show oldC ⊆ duoH.members key.committee; rw [hhome]; decide, ⟨sC 0, by show sC 0 ∈ oldC; decide⟩, ?_, ?_⟩
    · show duoH.threshold key.committee ≤ #oldC; rfl
    · exact ⟨by simp [hhome], rfl, ⟨sC 3, by decide⟩⟩
  obtain ⟨c, -, hcr, -⟩ := hk.line
  have hs : ∀ j ∈ ((thC key).parties ∪ (thC key).receivers) \ duoH.corrupt, (later duoH g).takes (thC key) j (s, false) = true := by
    intro j hj
    show (s.share (thC key) j).isSome = true
    simp only [State.share]
    split_ifs with hjo
    · have hj1 : j = sC 1 := by
        have hC : j ∉ duoH.corrupt := (mem_sdiff.1 hj).2
        have ho : j ∈ oldC := hjo
        simp only [oldC, mem_insert, mem_singleton] at ho
        rcases ho with rfl | rfl
        · exact absurd (by decide : sC 0 ∈ duoH.corrupt) hC
        · rfl
      have hv := hcr j (by rw [hj1, honC_make]; decide)
      rw [Option.isSome_map]
      exact List.find?_isSome.2 ⟨_, hv, by simp⟩
    · rfl
  choose hfly κ hκ using fun j => hand_after_gen oldC key 1 hne T₀C δ₂ rC j
  have hmin : ∀ m < 3, ∀ j ∈ (thC key).parties ∪ (thC key).receivers, ∀ κ', Witness.after (thC key) j (L (thC key) T₀C δ₂ rC m) ≠ .done κ' := by
    intro m hm j _ κ' h
    interval_cases m
    · obtain ⟨k, hk'⟩ := after_zero (thC key) T₀C δ₂ rC j; rw [hk'] at h; cases h
    · obtain ⟨k, hk'⟩ := after_one (thC key) T₀C δ₂ rC j; rw [hk'] at h; cases h
    · obtain ⟨m, k, hk'⟩ := hfly j; rw [hk'] at h; cases h
  have hcalm : CalmS (thC key) T₀C δ₂ rC honC 3 :=
    calmS_sub (calmS_of_first (thC key) T₀C δ₂ rC hne' κ (fun j _ => hκ j) hmin) (by show honC ⊆ oldC ∪ duoH.members 1; decide)
      (by show ∀ i ∈ oldC ∪ duoH.members 1, i ∉ duoH.corrupt → i ∈ honC; decide)
  have hκ' : ∀ j, κ j = handKept (thC key) := fun j => by
    have := hκ j; rw [after_three_hand (thC key) hne' T₀C δ₂ rC j] at this; exact (PartySteps.done.inj this).symm
  obtain ⟨ys, w', hp, -, -, hpass⟩ := early_pathS g (thC key) T₀C δ₂ rC honC pins hδ₂ (by decide) ht
    (by show honC ⊆ oldC ∪ duoH.members 1; decide)
    ⟨sC 1, by decide⟩ (by omega) hcalm κ (fun j _ => hκ j) w s false _ hs (by rw [hlen]; decide)
    (fun j _ _ => by
      rw [List.countP_eq_zero.2 (fun a ha => by simp [hruns a ha, Task.cap])]
      simp [Task.cap, duoH])
    (fun b hb i hi => hk.half.named b hb i hi) hun
    (fun j hj => ⟨by simp [rC, hj, hlen], fun j' i hi => by
      simp only [rC, if_true] at hi
      split_ifs at hi with hj'
      · simp only [Sum.inl.injEq] at hi; subst hi
        have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj')
        rw [length_sort] at this; simp only [numberedS, hlen]; omega⟩)
    (enters_hand g T₀C δ₂ rC oldC key 1 w.committed 2 κ s (honC.sort (· ≤ ·)) s rfl)
  exact ⟨κ, ys, w', hκ', hp, hpass⟩
end MoulinHelped.Fast.Witness
