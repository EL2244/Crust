import MoulinHelped.Witness.PackedCoordinator.Named
import MoulinHelped.Witness.PackedCoordinator.Plan
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem W7_cons : W7 = s0 :: W7.tail := rfl

theorem life_named (hkey : key.committee = 0) {y : Finding nine} (hy : y.misfit = none) {m' : CoordRuns nine} {z z' : GameState nine}
    (h : More.Goes g (More.listed xs fun _ => shownAct key) (batch S9 s0 key sz9 0) {} ((1 + 1 : ℕ), z)
      (some y, false) m' ((1 + 2 : ℕ), z')) :
    More.Goes g (More.listed xs fun _ => shownAct key) (lifetime key 4 1 {}) {} ((0 + 1 : ℕ), z)
      (Selector.note 0 { allowed := S9 } W7 y, [(S9, y)]) m' ((1 + 2 : ℕ), z') := by
  simp only [lifetime]
  refine (More.Goes.hear xs _ _ _ 0 z).bind ?_
  rw [show (shownAct key).search = textSearch from rfl, hkey, pick_nine, W7_cons]
  dsimp only
  rw [← W7_cons, widen_nine]
  dsimp only
  refine More.Goes.bind h ?_
  simp only [hy, Option.isSome_none, Bool.false_eq_true, if_false, Option.elim, Option.map, Option.toList,
    List.singleton_append]
  exact (More.Goes.pure _ _ _).bind (More.Goes.pure _ _ _)

theorem named_walk : NamedWalk := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task nine, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact nine_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨s0, show s0 ∈ nine.members 0 from nine_on0 ▸ mem_univ _⟩,
      by show nine.threshold 0 ≤ #(nine.members 0); rw [nine_on0, nine_t]; decide, trivial⟩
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
    refine ⟨by rw [hon]; exact subset_univ _, by rw [hall]; exact ⟨s0, mem_univ _⟩,
      ?_, ?_⟩
    · show nine.minBatch key.committee ≤ #S9.toFinset ∧ #(((univ : Finset (Party nine)).filter fun j => j.val < 7).image nine.point) =
          nine.threshold key.committee ∧ ((univ : Finset (Party nine)).filter fun j => j.val < 7).image nine.point ⊆ S9.toFinset.image nine.point
      rw [S9_all, nine_least, nine_t]; exact ⟨by simp only [card_univ, Fintype.card_fin]; decide, by decide, image_subset_image (filter_subset _ _)⟩
    have hf : (tn key).f = 3 := nine_f _
    show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (2 = 0 ∧ 7 = 0 ∨ 2 ≤ 2 ∧ 2 * ((tn key).f + 2 - 1) + 1 ≤ #S9.toFinset ∧
      nine.minBatch key.committee ≤ 7 ∧ 7 ≤ #S9.toFinset)
    rw [hf, S9_all, nine_least]
    exact ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by decide, le_rfl, by decide⟩⟩
  obtain ⟨u, -, hin, -⟩ := hk.line
  have hs : ∀ j ∈ Witness.hon (tn key), (later nine Chain.table).takes (tn key) j (s, false) = true := fun j hj => by
    have hj₀ : j ∈ Witness.hon t₀ := by rw [Witness.hon, hall₀]; exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩
    show (s.share (tn key) j).isSome = true
    simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hin j hj₀, by simp⟩
  obtain ⟨y, m', w', hE, h7, hy⟩ := early_named (g := Chain.table) (xs := xs) (key := key) T₀ δ hδ (fun _ => {}) w s hok hs
    (by rw [hk.count, hhon₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, Task.cap]]; exact Nat.one_pos)
    hk.half.named
    (lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [rid₀, hruns a ha] at this) {} s0
  have hB : More.Goes Chain.table (More.listed xs fun _ => shownAct key) (batch S9 s0 key sz9 0) {}
      ((1 + 1 : ℕ), (w, s)) (some y, false) m' ((1 + 2 : ℕ), (w', s)) := by
    unfold batch
    exact hE.bind (More.Goes.pure _ _ _)
  have hU : More.Goes Chain.table (More.listed xs fun _ => shownAct key) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {})) {}
      ((0 : ℕ), GameState.init) (key, Selector.note 0 { allowed := S9 } W7 y, [(S9, y)]) m' ((1 + 2 : ℕ), (w', s)) :=
    (More.Goes.hear0 xs _ {} (path_walk _ hp rfl).2).bind ((life_named hkey hy hB).bind (More.Goes.pure _ _ _))
  have hW : Walk Chain.table (((More.listed xs fun _ => shownAct key).withCoordinator 1 ()).serve (host (μR (G := nine)))
      GameState.init) ((key, Selector.note 0 { allowed := S9 } W7 y, [(S9, y)], m'.missed), (w', s)) := by
    have ha := walk_nest (More.listed xs fun _ => shownAct key) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Moulin.Base.Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  obtain ⟨j, hj⟩ := hk.holds.1
  exact ⟨_, Chain.table, _, _, ⟨Chain.table_mem, hW, j, hk.holds.2.1 j hj⟩, (S9, y), rfl,
    s7, h7, s7_helps⟩
end MoulinHelped.Packed.CoordinatorWitness
