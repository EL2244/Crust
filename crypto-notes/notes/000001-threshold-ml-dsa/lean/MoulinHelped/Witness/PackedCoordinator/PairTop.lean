import MoulinHelped.Witness.PackedCoordinator.NamedTop
import MoulinHelped.Witness.PackedCoordinator.PairEarly
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem life_pair (hkey : key.committee = 0) {y : Finding nine} (hy : y.misfit = none) {m' : CoordRuns nine} {z z' : GameState nine}
    {σ' : ℕ × (Party nine → Response nine)}
    (h : More.Goes g (pairLiars xs key) (batch S9 s0 key sz9 0) {} (((0 + 1 + 1 : ℕ), ({} : View nine).said), z)
      (some y, false) m' (σ', z')) :
    More.Goes g (pairLiars xs key) (lifetime key 4 1 {}) {} (((0 + 1 : ℕ), ({} : View nine).said), z)
      (Selector.note 0 { allowed := S9 } W7 y, [(S9, y)]) m' (σ', z') := by
  simp only [lifetime]
  refine (Goes.hearP (xs := xs) (key := key) _ _ 0 _ z).bind ?_
  rw [show (actAt key (0 + 1) ({} : View nine).said ({} : View nine).said).search = textSearch from rfl, hkey, pick_nine,
    W7_cons]
  dsimp only
  rw [← W7_cons, widen_nine]
  dsimp only
  refine More.Goes.bind h ?_
  simp only [hy, Option.isSome_none, Bool.false_eq_true, if_false, Option.elim, Option.map, Option.toList,
    List.singleton_append]
  exact (More.Goes.pure _ _ _).bind (More.Goes.pure _ _ _)

theorem s0_keeps : s0 ∉ nine.corrupt ∧ Keeps S9 s0 := ⟨by rw [nine_C]; decide, List.length_finRange,
  by show (⟨0, by decide⟩ : Fin 9) ∈ (List.finRange 9).take 7; decide⟩

theorem seat8_helps : seat8 ∈ nine.corrupt ∧ Helps S9 seat8 := ⟨seat8_C, List.length_finRange, List.mem_finRange _,
  by show (⟨8, by decide⟩ : Fin 9) ∉ (List.finRange 9).take 7; decide⟩

theorem paired_walk : PairedWalk := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task nine, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact nine_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨s0, show s0 ∈ nine.members 0 from nine_on0 ▸ mem_univ _⟩,
      by show nine.minBatch 0 ≤ #(nine.members 0); rw [nine_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := key_table nine_ok t₀ hok₀ (by rw [ht₀]; rfl) δ (by rw [ht₀]; rfl)
  have hhon₀ : #(Witness.hon t₀) = 7 := by rw [Witness.hon, hall₀]; exact nine_hon_card
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reached nine_ok t₀ ht₀ hok₀ (card_pos.1 (by rw [hhon₀]; norm_num))
    (by rw [hhon₀]; decide) (by decide) hδ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  have hall : (tn key).parties = univ := S9_all
  have hok : (tn key).Ok := by
    have hon : nine.members (tn key).committee = univ := by show nine.members key.committee = _; rw [hkey, nine_on0]
    refine ⟨by rw [hon]; exact subset_univ _, by rw [hall]; exact ⟨s0, mem_univ _⟩, ?_, ?_⟩
    · show nine.minBatch key.committee ≤ #S9.toFinset ∧ #sz9.signers = nine.threshold key.committee ∧ sz9.signers ⊆ S9.toFinset.image nine.point
      rw [S9_all, hkey]; decide
    · have hf : (tn key).f = 3 := nine_f _
      show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (2 = 0 ∧ 7 = 0 ∨ 2 ≤ 2 ∧ 2 * ((tn key).f + 2 - 1) + 1 ≤ #S9.toFinset ∧
        nine.minBatch (tn key).committee ≤ 7 ∧ 7 ≤ #S9.toFinset)
      rw [hf, S9_all]
      exact ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by decide, by show nine.minBatch key.committee ≤ 7; rw [hkey]; decide, by decide⟩⟩
  obtain ⟨u, -, hin, -⟩ := hk.line
  have hs : ∀ j ∈ Witness.hon (tn key), (later nine Chain.table).takes (tn key) j (s, false) = true := fun j hj => by
    have hj₀ : j ∈ Witness.hon t₀ := by rw [Witness.hon, hall₀]; exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩
    show (s.share (tn key) j).isSome = true
    simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hin j hj₀, by simp⟩
  have htab : ∀ p ∈ w.tables, p.1.1 ≠ tn key := fun p hp' he => by
    obtain ⟨a, ha, hrid⟩ := tables_runs hp p.1 (List.mem_map_of_mem hp')
    simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
    obtain ⟨_, _, hrid⟩ := hrid
    have := congrArg (·.1) hrid
    simp only [hruns a ha] at this
    rw [← this] at he
    cases he
  obtain ⟨y, m', z', hE, hpair, hmy, hz'⟩ := early_pair (g := Chain.table) (xs := xs) (key := key) T₀ δ hδ hok w s hs
    (by rw [hk.count, hhon₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, Task.cap]]; exact Nat.one_pos)
    hk.half.named htab {}
  have hB : More.Goes Chain.table (pairLiars xs key) (batch S9 s0 key sz9 0) {}
      (((0 + 1 + 1 : ℕ), ({} : View nine).said), (w, s)) (some y, false) m' z' := by
    unfold batch
    exact hE.bind (More.Goes.pure _ _ _)
  have hU : More.Goes Chain.table (pairLiars xs key) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {})) {}
      (((0 : ℕ), fun _ => .quiet), GameState.init) (key, Selector.note 0 { allowed := S9 } W7 y, [(S9, y)]) m' z' :=
    (Goes.hearP0 (xs := xs) (key := key) {} (path_walk _ hp rfl).2).bind ((life_pair hkey hmy hB).bind
      (More.Goes.pure _ _ _))
  have hW : Walk Chain.table (((pairLiars xs key).withCoordinator 1 ()).serve (host (μR (G := nine))) GameState.init)
      ((key, Selector.note 0 { allowed := S9 } W7 y, [(S9, y)], m'.missed), z'.2) := by
    have ha := walk_nest (pairLiars xs key) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Moulin.Base.Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  obtain ⟨j, hj⟩ := hk.holds.1
  exact ⟨pairLiars xs key, Chain.table, _, _, mild xs key,
    ⟨Chain.table_mem, hW, j, by rw [hz']; exact hk.holds.2.1 j hj⟩, (S9, y), rfl, s0, seat8,
    hpair, s0_keeps.1, s0_keeps.2, seat8_helps.1, seat8_helps.2⟩
end MoulinHelped.Packed.CoordinatorWitness.Pair
