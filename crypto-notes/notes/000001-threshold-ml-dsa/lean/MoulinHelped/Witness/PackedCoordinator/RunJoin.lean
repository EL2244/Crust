import MoulinHelped.Witness.PackedCoordinator.LoadLate
import MoulinHelped.Witness.PackedCoordinator.RunNine
import MoulinHelped.Witness.PackedCoordinator.RunStart
import MoulinHelped.Witness.PackedCoordinator.Starts
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed MoulinHelped.Packed.Wit Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

variable {g : Oracles} {xs : List (Move nine0)} {key : KeyInfo}

theorem tn0_task (hkey : key.committee = 0) : (tn0 key).Ok := by
  have hon : nine0.members (tn0 key).committee = univ := by show nine0.members key.committee = _; rw [hkey, nine0_on0]
  have hall : (tn0 key).parties = univ := S9'_all
  refine ⟨by rw [hon]; exact subset_univ _, by rw [hall]; exact ⟨z0, mem_univ _⟩, ?_, ?_⟩
  · show nine0.minBatch key.committee ≤ #S9'.toFinset ∧ #sz0.signers = nine0.threshold key.committee ∧ sz0.signers ⊆ S9'.toFinset.image nine0.point
    rw [S9'_all, hkey]; decide
  · have hf : (tn0 key).f = 3 := nine0_f _
    show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (2 = 0 ∧ 7 = 0 ∨ 2 ≤ 2 ∧ 2 * ((tn0 key).f + 2 - 1) + 1 ≤ #S9'.toFinset ∧
      nine0.minBatch (tn0 key).committee ≤ 7 ∧ 7 ≤ #S9'.toFinset)
    rw [hf, S9'_all]
    exact ⟨le_rfl, by norm_num, dvd_rfl, .inr ⟨le_rfl, by decide, by show nine0.minBatch key.committee ≤ 7; rw [hkey]; decide, by decide⟩⟩

theorem tn0_ok (hkey : key.committee = 0) : Ok (tn0 key) := ⟨nine0_ok, tn0_task hkey, by show (2 : ℕ) ≠ 0; decide⟩

theorem life_loads (hkey : key.committee = 0) {m' : CoordRuns nine0} {z z' : GameState nine0} {e : ℕ}
    (h : More.Goes g (More.listed xs fun _ => quietAct key) (batch S9' z0 key sz0 0) {} ((1 + 1 : ℕ), z)
      (none, false) m' ((e : ℕ), z')) :
    More.Goes g (More.listed xs fun _ => quietAct key) (lifetime key 4 1 {}) {} ((0 + 1 : ℕ), z)
      ({ allowed := S9' }, []) m' ((e : ℕ), z') := by
  simp only [lifetime]
  refine (More.Goes.hear xs _ _ _ 0 z).bind ?_
  rw [show (quietAct key : CorruptReply nine0).search = textSearch from rfl, hkey, pick_nine0, W7'_cons]
  dsimp only
  rw [← W7'_cons, widen_nine0]
  dsimp only
  refine More.Goes.bind h ?_
  simp only [Option.elim, Option.map, Option.toList, List.nil_append, Bool.false_eq_true, if_false]
  exact (More.Goes.pure _ _ _).bind (More.Goes.pure _ _ _)

theorem dl_suffix {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) : ∀ n, D₀.past <:+ (Dl g t S own D₀ q₀ n).past
  | 0 => List.suffix_refl _
  | n + 1 => (dl_suffix g t S own D₀ q₀ n).trans (List.suffix_cons _ _)

theorem loads_walk : LoadsWalk := by
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨t₀, ht₀⟩ : ∃ t : Task nine0, t = .keygen 0 := ⟨_, rfl⟩
  have hall₀ : t₀.parties = univ := by rw [ht₀]; exact nine0_on0
  have hok₀ : t₀.Ok := by
    rw [ht₀]
    exact ⟨subset_rfl, ⟨z0, show z0 ∈ nine0.members 0 from nine0_on0 ▸ mem_univ _⟩,
      by show nine0.minBatch 0 ≤ #(nine0.members 0); rw [nine0_on0]; decide, trivial⟩
  obtain ⟨T₀, hT₀⟩ := More.key_table nine0_ok t₀ hok₀ (by rw [ht₀]; rfl) δ (by rw [ht₀]; rfl)
  have hhon₀ : Witness.hon t₀ = univ := by rw [Witness.hon, hall₀, nine0_C, sdiff_empty]
  obtain ⟨n, key, w, s, ⟨xs, hp⟩, hk⟩ := More.key_reached nine0_ok t₀ ht₀ hok₀ (by rw [hhon₀]; exact ⟨z0, mem_univ _⟩)
    (by rw [hhon₀]; decide) (by decide) hδ hT₀
  have hkey : key.committee = 0 := by rw [hk.home, ht₀]; rfl
  have hruns : ∀ a ∈ w.runs, a.transcript.task = .keygen 0 := fun a ha => by
    obtain ⟨j, -, rfl⟩ := More.run_of_mem hk.half hk.count ha
    rw [runAt_dg]; exact ht₀
  obtain ⟨xs, hp, hxs⟩ : ∃ xs : List (Move nine0), Witness.Path Task.plan Chain.table Play.init xs
      (w, (s, false)) ∧ ∀ x ∈ xs, StartsBatch x = false :=
    ⟨_, path_filter hp (fun b hb _ _ _ e => by rw [hruns b hb] at e; cases e), filter_starts xs⟩
  have ht : Ok (tn0 key) := tn0_ok hkey
  have hall : (tn0 key).parties = univ := S9'_all
  have hon : ∀ j, j ∈ Witness.hon (tn0 key) := fun j => by rw [Witness.hon, hall, nine0_C, sdiff_empty]; exact mem_univ _
  have hsz := sizes _ _ ht
  obtain ⟨T, hT, -⟩ := lucky_at ht hsz (shifts sizes) (fields0 (tn0 key) w.runs.length) (dithOf (tn0 key) δ)
    (ctgt (tn0 key)) (ctgt_ne (tn0 key))
  have hun : ¬ Unlucky (tn0 key) (values (tn0 key) (pointsOf (tn0 key)
      (oH (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ))) := by
    rw [oH_fieldsH]; exact hT
  have h3 := fieldsH_three (tn0 key) w.runs.length T δ (Chain.table (Ora.a key.rho))
  have hg : Goes (tn0 key) (γH (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ) 17 :=
    goes_all ht causal trueRun hsz h3 hun 17 le_rfl
  have htrue := true_all ht causal trueRun hsz h3 hun
  obtain ⟨u, -, hin, hall'⟩ := hk.line
  have hs : ∀ j ∈ Witness.hon (tn0 key), (later nine0 Chain.table).takes (tn0 key) j (s, false) = true := fun j hj => by
    have hj₀ : j ∈ Witness.hon t₀ := by rw [hhon₀]; exact mem_univ _
    show (s.share (tn0 key) j).isSome = true
    simp only [State.share, if_pos (mem_sdiff.1 hj).1, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hin j hj₀, by simp⟩
  have hz0 : z0 ∈ (tn0 key).holders := by rw [tn0_holders]; decide
  have hun0 : w.tables.lookup (ridK (tn0 key) (hv (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ)) = none :=
    lookup_none_of fun p hp' hpe => by
      obtain ⟨a, ha, hrid⟩ := tables_runs hp p.1 (List.mem_map_of_mem hp')
      rw [hpe] at hrid
      simp only [Transcript.sid, Option.map_eq_some_iff] at hrid
      obtain ⟨_, _, hrid⟩ := hrid
      have := congrArg (·.1) hrid
      simp [ridK, hruns a ha] at this
  obtain ⟨h', v', m', w', hE, hs', hw', hpa'⟩ := early_lock (g := Chain.table) (key := key) (L := w.runs.length) (T := T)
    (δ := δ) xs ht hall nine0_C (by show (if (2:ℕ) = 0 then (4:ℕ) else max 4 (4 / 4)) ≤ 64; decide) hδ hg hun ⟨z0, hon z0⟩ hz0 w rfl s hs
    (by rw [hk.count, hhon₀]; decide)
    (by rw [List.countP_eq_zero.2 fun a ha => by simp [hruns a ha, Task.cap]]; exact Nat.one_pos) hk.half.named hun0 {}
  have hci : Set.InjOn (More.slot (tn0 key) w.runs.length) (Witness.hon (tn0 key)) := fun a ha b hb e => by
    have h1 := hw'.runs a ha; have h2 := hw'.runs b hb
    rw [if_neg (notMem_empty a)] at h1; rw [if_neg (notMem_empty b), ← e, h1] at h2
    have := congrArg (Option.map Run.party) h2
    simpa [runK_seat] using this
  have hhon : Witness.hon (ta (tn0 key) key) = (tn0 key).holders := by rw [Witness.hon, nine0_C, sdiff_empty]; rfl
  have hef : (ta (tn0 key) key).f = t₀.f := by rw [show (ta (tn0 key) key).f = 3 from nine0_f _, show t₀.f = 3 from nine0_f _]
  have hPn : w.committed.lookup (ridK (tn0 key) (hv (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ)) = none := by
    rw [hk.passed]
    have hne : ridK (tn0 key) (hv (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ) ≠
        rid₀ t₀ T₀ δ (More.firstReplies t₀) := fun h => by
      have := congrArg Prod.fst h
      simp only [ridK, rid₀, ht₀] at this
      cases this
    simp [List.lookup, beq_eq_false_iff_ne.2 hne]
  obtain ⟨p, c', m'', w'', s'', hL, hw'', hh2, hpool, hrep⟩ := late_loads (g := Chain.table) (t := tn0 key) (key := key)
    (L := w.runs.length) (T := T) (δ := δ) (P := w.committed) (s₀ := s) rfl ht nine0_C rfl hg htrue hδ
    (More.slot (tn0 key) w.runs.length) hci (fun j _ => hon j) hhon
    (fun a _ b _ h => Fin.ext (by have : a.val + 1 = b.val + 1 := h; omega))
    (fun a _ => by show a.val + 1 ≤ 128; have := a.2; simp [nine0] at this; omega)
    (by rw [show (ta (tn0 key) key).f = 3 from nine0_f _, tn0_holders]; decide) (by show (tn0 key).holders ⊆ {j ∈ (tn0 key).holders | nine0.point j ∈ sz0.signers}; rw [tn0_holders]; decide) hz0 hPn u
    (fun j _ => by rw [hef]; exact hin j (by rw [hhon₀]; exact mem_univ _)) (fun x hx => by rw [hef]; exact (hall' x hx).2)
    hw' hpa' xs 19 (h'.rounds.getLast?.elim {} (·.2)) (by rw [hs'.last]; exact hs'.view)
    (h'.rounds[if (tn0 key).slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word))
    (ended (tn0 key) (DK (tn0 key) (hv (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ) 18).reply).revealed
    (tn0 key).parties m'
  have hB : More.Goes Chain.table (More.listed xs fun _ => quietAct key) (batch S9' z0 key sz0 0) {}
      ((1 + 1 : ℕ), (w, s)) (none, false) m'' ((19 + 1 + 1 + 2 : ℕ), (w'', s'')) := by
    unfold batch
    refine hE.bind ?_
    dsimp only
    refine hL.bind ?_
    dsimp only
    exact More.Goes.pure _ _ _
  have hU : More.Goes Chain.table (More.listed xs fun _ => quietAct key) (do
      let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) 1 {})) {}
      ((0 : ℕ), GameState.init) (key, ({ allowed := S9' } : Selector nine0), []) m'' ((19 + 1 + 1 + 2 : ℕ), (w'', s'')) :=
    (More.Goes.hear0 xs _ {} (path_walk _ hp rfl).2).bind ((life_loads hkey hB).bind (More.Goes.pure _ _ _))
  have hW : Walk Chain.table (((More.listed xs fun _ => quietAct key).withCoordinator 1 ()).serve
      (host (μR (G := nine0))) GameState.init) ((key, ({ allowed := S9' } : Selector nine0), [], m''.missed), (w'', s'')) := by
    have ha := walk_nest (More.listed xs fun _ => quietAct key) _ _ _ _ _ _ _ hU
    unfold Cheaters.withCoordinator
    exact Moulin.Base.Four.Wit.Walk.Under.map (fun y => (y.1.1.1, y.1.1.2.1, y.1.1.2.2, y.1.2.missed)) ha
  obtain ⟨j₀, hj₀⟩ := hk.holds.1
  have hpk : (pack key 4 : Task nine0) = tn0 key := by
    show Task.batch univ key sz0 = Task.batch S9'.toFinset key sz0; rw [S9'_all]
  refine ⟨More.listed xs fun _ => quietAct key, Chain.table, (key, { allowed := S9' }, [], m''.missed), (w'', s''), 4,
    noStarts_listed hxs, ⟨Chain.table_mem, hW, j₀, hrep _ (hk.holds.2.1 j₀ hj₀)⟩, rfl, fun j hj => ?_⟩
  simp only [hpk] at hj ⊢
  have hjk : j ∈ (tn0 key).holders := (mem_sdiff.1 hj).1
  have h1 := hw''.runs j (hon j); rw [if_pos hjk] at h1
  have hf : Witness.after (tn0 key) j (LK (hv (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ) 18) =
      .done (ended (tn0 key) (DK (tn0 key) (vw (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ) 18).reply) := by
    rw [afterA hv_alike, after_lock ht (fieldsH_ok _ _ _ _ _) hg j, if_pos hjk]
  obtain ⟨p', hp'⟩ := hpool j hjk
  have h2 := hh2.runs j hjk; rw [if_neg (notMem_empty j)] at h2
  refine ⟨_, List.mem_of_getElem? h2, (lrun_seat _ _ _ _ _ _ _ 2 j).1, ?_, ⟨p', ?_⟩,
    _, List.mem_of_getElem? h1, runK_seat _ _ _ _ _ _, by rw [runK_dg]; rfl, ?_, ?_⟩
  · rw [(lrun_seat _ _ _ _ _ _ _ 2 j).2.2, Dl_t]
    show ((DK (tn0 key) (hv (tn0 key) (rF Chain.table (tn0 key) key w.runs.length T δ) T δ) 18).afterCommit).task = _
    rw [Transcript.after_t]; rfl
  · have e : lq Chain.table (ta (tn0 key) key) (tn0 key).holders (ldOwn Chain.table (tn0 key) key w.runs.length T δ w.committed s)
        (ldQ' Chain.table (tn0 key) key w.runs.length T δ) 2 j = .done (some p') := hp'
    simp only [lrun, e, settleRun]
    rfl
  · simp only [runK, hf]; rfl
  · rw [runK_dg, (lrun_seat _ _ _ _ _ _ _ 2 j).2.2]
    exact dl_suffix _ _ _ _ _ _ 2

theorem loads : Loads := loads_of loads_walk
end MoulinHelped.Packed.CoordinatorWitness.Run
