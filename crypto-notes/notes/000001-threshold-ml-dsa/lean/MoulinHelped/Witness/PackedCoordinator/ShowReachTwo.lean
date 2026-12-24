import MoulinHelped.Witness.PackedCoordinator.CoinAll
import MoulinHelped.Witness.PackedCoordinator.ShowEnd2
import MoulinHelped.Witness.PackedCoordinator.ShowReach
import MoulinHelped.Witness.PackedCoordinator.ShowTiedTwo
import MoulinHelped.Witness.PackedCoordinator.ShowTop
import MoulinHelped.Witness.PackedCoordinator.ShowVerdict
import MoulinHelped.Witness.PackedCoordinator.ShowWeight
open Moulin.Engine
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof _root_.Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

theorem reachEnd (facts : Halt.StopFacts) (reads : Halt.BadReads) : ReachEnd := by
  have run := trueRun
  have causal := Packed.causal
  have sizes := Packed.sizes
  have shapes := Packed.shapes
  have splits := Prog.splits
  have pass := passesM run causal sizes shapes splits
  have coins := Coin.coinsM facts pass
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task nine8, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact nine8_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨s0, show s0 ∈ nine8.members 0 from nine8_on0 ▸ mem_univ _⟩,
      by show nine8.minBatch 0 ≤ #(nine8.members 0); rw [nine8_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := key_table nine8_ok t₀ hok₀ (by rw [ht₀]; rfl) δ (by rw [ht₀]; rfl)
  have hhon₀ : #(Witness.hon t₀) = 8 := by rw [Witness.hon, hall₀, nine8_C]; decide
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := key_reached nine8_ok t₀ ht₀ hok₀ (card_pos.1 (by rw [hhon₀]; norm_num))
    (by rw [hhon₀]; decide) (by decide) hδ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  obtain ⟨xs, hp, hxs⟩ : ∃ xs : List (Move nine8), Witness.Path Task.plan Chain.table Play.init xs
      (w, (s, false)) ∧ ∀ x ∈ xs, StartsBatch x = false :=
    ⟨_, path_filter hp (fun b hb _ _ _ e => by rw [hruns b hb] at e; cases e), filter_starts xs⟩
  have hall : (tn key).parties = univ := S9_all
  have hok : (tn key).Ok := by
    have hon : nine8.members (tn key).committee = univ := by show nine8.members key.committee = _; rw [hkey, nine8_on0]
    refine ⟨by rw [hon]; exact subset_univ _, by rw [hall]; exact ⟨s0, mem_univ _⟩, ?_, ?_⟩
    · show nine8.minBatch key.committee ≤ #S9.toFinset ∧ #sz8.signers = nine8.threshold key.committee ∧ sz8.signers ⊆ S9.toFinset.image nine8.point
      rw [S9_all, hkey]; decide
    · have hf : (tn key).f = 3 := nine8_f _
      show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (2 = 0 ∧ 7 = 0 ∨ 2 ≤ 2 ∧ 2 * ((tn key).f + 2 - 1) + 1 ≤ #S9.toFinset ∧
        nine8.minBatch (tn key).committee ≤ 7 ∧ 7 ≤ #S9.toFinset)
      rw [hf, S9_all]
      exact ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by decide, by show nine8.minBatch key.committee ≤ 7; rw [hkey]; decide, by decide⟩⟩
  have ht : Ok (tn key) := ⟨nine8_ok, hok, by show (2 : ℕ) ≠ 0; decide⟩
  have hb : (tn key).Batch := ⟨hok, S9.toFinset, key, sz8, rfl⟩
  have hsz := sizes nine8 (tn key) ht
  obtain ⟨u, -, hin, -⟩ := hk.line
  have hs : ∀ j ∈ Witness.hon (tn key), (later nine8 Chain.table).takes (tn key) j (s, false) = true := fun j hj => by
    have hj₀ : j ∈ Witness.hon t₀ := by rw [Witness.hon, hall₀]; exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩
    show (s.share (tn key) j).isSome = true
    simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hin j hj₀, by simp⟩
  have s8o : s8 ∈ (tn key).parties := by rw [hall]; exact mem_univ _
  have s8C : s8 ∈ nine8.corrupt := s8_helps.1
  have hR : ∀ j ∈ nine8.corrupt, j ∉ (tn key).rounders := fun j hj => by
    rw [nine8_C, mem_singleton] at hj; subst hj; exact s8_rounders key hsz
  have ha : (tn key).audits ≤ 64 := by
    have hk2 : (tn key).slots = 2 := rfl
    have h1 := hsz.units.2.2.2.2.1
    have h2 := hsz.units.2.2.2.1
    rw [hk2] at h1
    unfold Task.audits
    rw [if_neg ht.packed]
    exact Nat.max_le.2 ⟨by norm_num, by omega⟩
  set L := w.runs.length with hL
  set A := Chain.table (Ora.a key.rho)
  have hF₀ : FieldsOk (tn key) (Run.fields0 (tn key) L) := by
    have h3 := Run.fieldsH_three (tn key) L T₀ δ A
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, by simp [Run.fields0]⟩
    simpa [Run.fieldsH, Run.worded, Run.fields0, update_apply] using h3
  obtain ⟨T, hun₀, hcoin₀⟩ := coins nine8 (tn key) ht (Run.fields0 (tn key) L) (dithOf (tn key) δ) s8 1 hF₀ s8o
  set rF := Run.rF Chain.table (tn key) key L T δ with hrF
  set Δ : MoulinMajority.Vals := Pi.single (2 * attemptGroups (tn key)) ((1 : Moulin.Fp), (0 : Fq)) with hΔdef
  have hFF : FieldsOk (tn key) rF := ⟨Run.fieldsH_ok _ _ _ _ _, Run.fieldsH_three _ _ _ _ _, by simp [hrF, Run.rF, Run.fieldsH,
    Run.worded, Run.fields0]⟩
  have hwd := buildM_worded (t := tn key) (i := s8) (Δ := Δ) (Run.fields0 (tn key) L) T (dithOf (tn key) δ)
    (Run.word7 (tn key) L T δ A) 17
  have hoF : Wit.oOf (tn key) rF T (dithOf (tn key) δ) = Wit.oOf (tn key) (Run.fields0 (tn key) L) T (dithOf (tn key) δ) :=
    Run.oH_fieldsH (tn key) L T δ A
  have hγF : γM (tn key) rF T (dithOf (tn key) δ) s8 Δ =
      Run.worded (γM (tn key) (Run.fields0 (tn key) L) T (dithOf (tn key) δ) s8 Δ) (Run.word7 (tn key) L T δ A) := hwd.2
  have hun : ¬ Unlucky (tn key) (values (tn key) (pointsOf (tn key) (Wit.oOf (tn key) rF T (dithOf (tn key) δ)))) := by
    rw [hoF]; exact hun₀
  have hcoin : ∀ v < 4, ¬ Halt.Bad (tn key) (fun b j => points (tn key) j (Wit.oOf (tn key) rF T (dithOf (tn key) δ) j) b)
      (γM (tn key) rF T (dithOf (tn key) δ) s8 Δ) v := fun v hv => by
    rw [hoF, hγF, bad_worded]; exact hcoin₀ v hv
  obtain ⟨hg, hnot⟩ := refuses facts reads run causal sizes shapes splits ht hFF s8o hun hcoin
  have htie : TieMove (tn key) Δ := fun j hj => Pi.single_eq_of_ne (by omega) _
  have hsq := (pass nine8 (tn key) ht rF T (dithOf (tn key) δ) s8 Δ hFF htie s8o hun).1
  obtain ⟨d0, hd0, -⟩ := (PMF.mem_support_map_iff _ _ _).1 (hδ (tn key).roundingRow)
  set B : ℕ → Party nine8 → Message nine8 := fun n => sW (tn key) rF T δ s8 Δ n with hB
  set Aa := actsR key B (nth d0) with hAa
  have hA : ActsW (tn key) rF T δ s8 Δ Aa := fun e h2 h18 => ⟨rfl, rfl, fun _ => rfl, fun j hj => by
    simp only [hAa, actsR, More.saying, if_pos hj, if_neg (show e ≠ 19 by omega), if_pos (And.intro h2 h18), hB]⟩
  have hne : (Witness.hon (tn key)).Nonempty := ⟨s0, by simp only [Witness.hon, hall, nine8_C]; decide⟩
  have hnb : w.runs.length + nine8.n ≤ nine8.maxRuns := by rw [hk.count, hhon₀]; decide
  have hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tn key).cap.1) < (tn key).cap.2 := by
    rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, Task.cap]]; exact Nat.one_pos
  have hun0 : w.tables.lookup (ridK (tn key) (hvW (tn key) rF T δ s8 Δ)) = none :=
    lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [ridK, hruns a ha] at this
  have hsane : w.Sane Task.plan := More.sane_reached nine8_ok ⟨xs, hp⟩
  obtain ⟨c, h', v', m', w', hcW, hs', hk', hd', hw', -, hsn', hgo⟩ := earlyW (g := Chain.table) (key := key) (L := L) xs Aa
    hb ht hall s8C ha hδ hR hg hnot hsq hA hne s0 w rfl s hs hnb hcap hk.half.named hun0 hsane {} d0 hd0
  have hh := Run.fieldsH_ok (tn key) L T δ A
  have hΔ : Δ ≠ 0 := fun e => by
    have := congrFun e (2 * attemptGroups (tn key))
    simp [hΔdef] at this
  refine ⟨xs, Aa, Chain.table, key, 18, h', c, m', { prep := (tn key).sortedParties.map c }, w', s, Chain.table_mem,
    fun n i j => ?_, hxs, ?_, hok, hsn', tiedW hb ht hall s8C hg hs' hcW hw', hs'.len, rfl, ?_, fun j hj a ha => ?_, ?_,
    fun F m'' w'' hF hE => ?_⟩
  · simp only [hAa, actsR, More.saying]
    split_ifs <;> simp
  · obtain ⟨j, hj⟩ := hk.holds.1
    exact ⟨j, hk.holds.2.1 j hj⟩
  · simp only [hAa, actsR, More.saying, if_pos s8C, hk', hd']
    rfl
  · have hr := hw'.runs j hj
    rw [if_neg (notMem_empty j)] at hr
    rw [hr] at ha
    obtain rfl := Option.mem_some_iff.1 ha
    simp only [World.own, runM_named hb hvW_alike 16 j, if_neg (show (16 : ℕ) ≠ 0 by decide), namedC, if_pos s8C,
      Option.getD_some, hk']
    rfl
  · rw [hd']
    exact differs_leaver ht hh s8C (s8_rounders key hsz) hg hΔ hs' hk' (nth d0)
  · refine ⟨Selector.note 0 { allowed := S9 } W7 F, ?_⟩
    have hE' := hgo F m'' _ hE
    have hBt : More.Goes Chain.table (More.listed xs Aa) (batch S9 s0 key sz8 0) {} ((1 + 1 : ℕ), (w, s))
        (some F, false) m'' ((18 + 2 : ℕ), (w'', s)) := by
      unfold batch
      exact hE'.bind (More.Goes.pure _ _ _)
    exact (More.Goes.hear0 xs _ {} (path_walk _ hp rfl).2).bind ((life_moved hkey hF hBt).bind (More.Goes.pure _ _ _))

theorem replayed (facts : Halt.StopFacts) (reads : Halt.BadReads) : Replayed := replayed_of endNames (reachEnd facts reads)
end MoulinHelped.Packed.CoordinatorWitness.Show
