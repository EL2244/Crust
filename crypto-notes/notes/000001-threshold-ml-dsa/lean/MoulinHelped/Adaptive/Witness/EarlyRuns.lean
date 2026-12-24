import MoulinHelped.Adaptive.Witness.RunsBase
import MoulinHelped.Proof.KeyConsistency.StepWorldStay
import MoulinHelped.Witness.Correct.FullReady
import MoulinHelped.Witness.Runs.MoreSigEarly
/-! # Runs of the static game, cut after the second reply -/
open Moulin.Engine
noncomputable section
open MoulinMajority
namespace MoulinHelped.Witness.Across
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
variable {G : Setup}

/-- From K, where no run waits, the parties of t begin a session I, and at M each has got two replies. No run begins between M and z. -/
structure Cut (g : Oracles) (t : Task G) (K M z : Play G) (I : SessionId G) (T : Table G) : Prop where
  first : ∃ xs, PathN g Play.init xs K
  idle : ∀ a ∈ K.1.runs, a.wait = none ∧ a.transcript.sid ≠ some I
  second : ∃ xs, PathN g K xs M
  third : ∃ xs, PathN g M xs z
  len : z.1.runs.length = M.1.runs.length
  table : M.1.tables.lookup I = some T
  named : ∀ a ∈ M.1.runs, a.own.1.named = fun _ => none
  fresh : ∀ c a, K.1.runs.length ≤ c → M.1.runs[c]? = some a → a.transcript.sid = some I ∧ 3 ≤ a.log.length ∧ a.result = none
  each : ∀ j ∈ t.parties, ∃ a ∈ M.1.runs, a.party = j ∧ a.transcript.task = t ∧ a.transcript.past.length = 2 ∧ a.wait.isSome ∧ a.transcript.sid = some I
  committed : M.1.committed = K.1.committed
  same : M.2 = K.2
  passed : z.1.committed = passedAfter K.1.committed I
  ended : ∀ j ∈ t.parties, ∃ a ∈ z.1.runs, a.party = j ∧ a.transcript.sid = some I ∧ a.result.isSome
theorem Cut.more {g : Oracles} {t : Task G} {K M z z' I T xs} (h : Cut g t K M z I T) (p : PathN g z xs z') (l : z'.1 = z.1) : Cut g t K M z' I T :=
  { h with third := h.third.elim fun _ q => ⟨_, PathN.append g q p⟩, len := l ▸ h.len, passed := l ▸ h.passed, ended := l ▸ h.ended }
theorem Cut.reached {g : Oracles} {t : Task G} {K M z I T} (h : Cut g t K M z I T) : ∃ xs, PathN g Play.init xs z :=
  let ⟨_, a⟩ := h.first; let ⟨_, b⟩ := h.second; let ⟨_, c⟩ := h.third; ⟨_, PathN.append g a (PathN.append g b c)⟩

variable (g : Oracles) (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)
theorem early_cut (hG : G.Ok) (hδ : ∀ r : Row, δ r ∈ (nth <$> each 64 fun _ => dither r).support)
    (hC : G.corrupt = ∅) (ht : t.Ok) {N : ℕ} (hcalm : Calm t T δ r N) (κ : Party G → PrepResult G)
    (hdone : ∀ j ∈ t.parties, after t j (L t T δ r N) = .done (κ j)) (w₀ : World G) (s₀ : State G) (b : Bool) (s' : State G)
    (hs : ∀ j ∈ t.parties, (later G g).takes t j (s₀, b) = true) (hnb : w₀.runs.length + #t.parties ≤ G.maxRuns)
    (hcap : ∀ j ∈ t.parties, t.IsLeader j → w₀.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    (hnamed : ∀ b ∈ w₀.runs, b.own.1.named = fun _ => none) (hun : w₀.tables.lookup (rid₀ t T δ r) = none)
    (h0 : ∀ j ∈ t.parties, (r 0).nonces j = .inl (numbered t w₀.runs.length j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < w₀.runs.length + #t.parties)
    (he : Enters g t T δ r w₀.committed (N - 1) κ (t.parties.sort (· ≤ ·)) s₀ s')
    (first : ∃ xs, PathN g Play.init xs (w₀, (s₀, b))) (idle : ∀ a ∈ w₀.runs, a.wait = none) :
    ∃ xs w' M, PathN g (w₀, (s₀, b)) xs (w', (s', b)) ∧
      Half t T δ r (numbered t w₀.runs.length) (N - 1) t.parties w' ∧ w'.runs.length = w₀.runs.length + #t.parties ∧
      w'.committed = passedAfter w₀.committed (rid₀ t T δ r) ∧ Cut g t (w₀, (s₀, b)) M (w', (s', b)) (rid₀ t T δ r) T := by
  have hN : 3 ≤ N := by simpa [L_length] using Key.SW.kept_long (hdone _ ht.2.1.choose_spec)
  have hsort : ∀ j ∈ t.parties.sort (· ≤ ·), j ∈ t.parties := fun j hj => (mem_sort _).1 hj
  obtain ⟨w₁, hp₁, hr₁, htg₁, htb₁, hpa₁⟩ := startsN g t T δ r pins hδ hC ht (s₀, b) hs (t.parties.sort (· ≤ ·)) w₀ (sort_nodup _ _)
    hsort (by rw [length_sort]; exact hnb) (fun j hj => hcap j (hsort j hj))
  have hlen₁ : w₁.runs.length = w₀.runs.length + #t.parties := by rw [hr₁]; simp
  have hw₁ : Half t T δ r (numbered t w₀.runs.length) 0 ∅ w₁ := first_half t T δ r w₀ w₁ hr₁ hnamed (by rw [htb₁]; exact hun)
  have fly (m) (hm : m < N) (j) (hj : j ∈ t.parties) : ∃ m' k', after t j (L t T δ r m) = .send m' k' :=
    let ⟨m', k', h, _⟩ := hcalm.fly m hm j hj; ⟨m', k', h⟩
  obtain ⟨xsa, wa, hpa, hwa, hla, hqa⟩ := roundsN g t T δ r pins hδ hC (numbered t w₀.runs.length) (numbered_inj t _) ht.2.1
    hcalm (s₀, b) 2 0 w₁ (by omega) hw₁ (fun m _ hm => fly _ (by omega)) (fun _ _ j hj => by rw [hlen₁]; exact h0 j hj)
  obtain ⟨xs₂, w₂, hp₂, hw₂, hl₂, hq₂⟩ := roundsN g t T δ r pins hδ hC (numbered t w₀.runs.length) (numbered_inj t _) ht.2.1
    hcalm (s₀, b) (N - 3) 2 wa (by omega) hwa (fun m _ hm => fly _ (by omega)) nofun
  rw [show 2 + (N - 3) = N - 1 by omega] at hw₂
  obtain ⟨xs₃, w₃, hp₃, hw₃, hl₃, hq₃, -, ht₃⟩ := round_passN g t T δ r pins hδ hC (numbered t w₀.runs.length) (numbered_inj t _)
    (N := N) (n := N - 1) (by omega) hcalm κ b (t.parties.sort (· ≤ ·)) ∅ w₂ s₀ s' (sort_nodup _ _)
    (fun j hj => ⟨hsort j hj, notMem_empty _⟩) hw₂
    (fun h => absurd h (by omega)) (fun j hj => by rw [show N - 1 + 1 = N by omega]; exact hdone j (hsort j hj))
    (by rw [hq₂, hqa, hpa₁]; exact he)
  have hne : (t.parties.sort (· ≤ ·)) ≠ [] := fun h => by
    have := congrArg List.length h; rw [length_sort] at this; exact ht.2.1.card_pos.ne' this
  have at2 (j) (hj : j ∈ t.parties) : wa.runs[numbered t w₀.runs.length j]? = some (runAt t T δ r 2 j) := by simpa using hwa.runs j hj
  have sid (j) : (runAt t T δ r 2 j).transcript.sid = some (rid₀ t T δ r) := by rw [runAt_dg]; exact D_rid ..
  have pass : w₃.committed = passedAfter w₀.committed (rid₀ t T δ r) := by rw [hq₃ hne, hq₂, hqa, hpa₁]
  refine ⟨_, w₃, (wa, (s₀, b)), PathN.append g hp₁ (PathN.append g hpa (PathN.append g hp₂ hp₃)), by simpa using hw₃, by rw [hl₃, hl₂, hla, hlen₁],
    pass, first, fun a m => ⟨idle a m, fun e => ?_⟩, ⟨_, PathN.append g hp₁ hpa⟩, ⟨_, PathN.append g hp₂ hp₃⟩, hl₃.trans hl₂, hwa.table (.inl (by omega)),
    hwa.named, fun c a l e => ?_, fun j hj => ?_, hqa.trans hpa₁, rfl, pass, fun j hj => ?_⟩
  · obtain ⟨c, hc⟩ := List.getElem?_of_mem m
    have := (((sane_reached hG (first.imp fun _ h => h.1)).runs c a hc).mate (by rintro q; simp [Transcript.sid, q] at e)).2
    simp only [World.index, e, Option.bind_some, List.isSome_idxOf?, List.map_reverse, List.mem_reverse] at this
    have := lookup_isSome_iff.2 this
    rw [hun] at this; cases this
  · have lt : c - w₀.runs.length < (t.parties.sort (· ≤ ·)).length := by
      have := (List.getElem?_eq_some_iff.1 e).1
      rw [length_sort]; simp only [hla, hlen₁] at this l; omega
    have hj := hsort _ (List.getElem_mem lt)
    have := at2 _ hj
    rw [numbered, List.Nodup.idxOf_getElem (sort_nodup _ _), Nat.add_sub_cancel' l] at this
    obtain rfl := Option.some.inj (e.symm.trans this)
    refine ⟨sid _, ?_⟩
    obtain ⟨_, _, e₁⟩ := fly 1 (by omega) _ hj
    obtain ⟨_, _, e₂⟩ := fly 2 (by omega) _ hj
    obtain ⟨k, e₀⟩ := member_first t (t.parties.sort (· ≤ ·))[c - w₀.runs.length]
    simp [runAt, e₀, e₁, e₂, heard, fresh]
  · obtain ⟨_, _, e₂⟩ := fly 2 (by omega) _ hj
    exact ⟨_, List.mem_of_getElem? (at2 j hj), runAt_seat .., by rw [runAt_dg]; rfl, by simp [runAt_dg, D, L_length],
      by rw [(runAt_wait t T δ r e₂ nofun).1]; rfl, sid j⟩
  · have e := hw₃.runs j hj
    rw [if_pos (by simpa using hj)] at e
    refine ⟨_, List.mem_of_getElem? e, runAt_seat .., by rw [runAt_dg]; exact D_rid .., ?_⟩
    have d := hdone j hj
    rw [show N = N - 1 + 1 by omega] at d
    simp only [runAt, d]; rfl

theorem key_cut {g : Oracles} {T : Table (trio 1)} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast (trio 1)} {N : ℕ}
    {κ : Party (trio 1) → PrepResult (trio 1)} {wd : Party (trio 1) → Vals} {M : ℕ} {key : KeyInfo} (he : KeyEarly T δ r N κ)
    (hl : KeyLate g T δ r N κ wd M key) :
    ∃ (xs : List (Move (trio 1))) (w' : World (trio 1)) (sM : State (trio 1)), PathN g Play.init xs (w', (sM, false)) ∧ w'.runs.length = 3 ∧
      (∀ a ∈ w'.runs, a.transcript.task = .keygen 0 ∧ a.own.1.named = fun _ => none) ∧ Stored (w', (sM, false)) 0 key ∧
      (∀ j, (j, key) ∈ sM.reports) ∧ BatchBase (w', (sM, false)) key ∧ (∀ x ∈ sM.stored, x.2.2 =
        shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) (keepK T δ r N κ wd x.1)) ∧
      (∀ a ∈ w'.runs, a.wait = none) ∧ ∃ y I, Cut g (.keygen 0) Play.init y (w', (sM, false)) I T := by
  have hold : (Task.keygen 0 : Task (trio 1)).parties = univ := trio_on_zero
  have hcard : #(Task.keygen 0 : Task (trio 1)).parties = 3 := by rw [hold]; exact Finset.card_fin 3
  have hN : N - 1 + 1 = N := by have := he.long; omega
  have hen := enters_list g T δ r (N - 1) κ wd hl.wide (univ.sort (· ≤ ·)) GameState.init.2
  rw [hN] at hen
  obtain ⟨xs, w', y, hp, hw', hlen, hpass, cut⟩ := early_cut g (.keygen 0) T δ r (trio_ok 1) he.dith (by rfl) mk0_ok he.calm κ
    (fun j _ => he.done j) World.empty GameState.init.2 false _ (fun j _ => rfl) (by rw [hcard]; simp [trio, World.empty])
    (fun j _ _ => by simp [World.empty, Task.cap, trio]) (by simp [World.empty]) (by simp [World.empty])
    (fun j _ => by
      refine ⟨?_, fun j' i h => ?_⟩
      · rw [(he.nonce j).1]; congr 1
        simp only [numbered, World.empty, List.length_nil, zero_add, hold]
        rw [Fin.sort_univ]; exact (List.idxOf_finRange j).symm
      · have := (he.nonce j).2 j' i h; rw [hcard]; simp [World.empty]; omega)
    (by rw [hold]; exact hen) ⟨_, PathN.nil g _⟩ nofun
  have hs0 := lhalf_zero g T δ r N κ wd { GameState.init.2 with runs := GameState.init.2.runs ++ ((univ.sort (· ≤ ·)).map fun j =>
    keyRun0 (.keygen 0) (D (.keygen 0) T δ r N) ((entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)) j) }
    (by simp [GameState.init, keepK])
  obtain ⟨ys, sM, hp', hsM, hfrom⟩ := late_roundsF g (.keygen 0) univ (keepK T δ r N κ wd) (fun _ => 0) (D (.keygen 0) T δ r N)
    (keyQ (.keygen 0) (D (.keygen 0) T δ r N)) (by rfl) (fun j => j.val) Fin.val_injective.injOn hl.calm w' false
    M 0 _ (by omega) hs0 (fun x hx => absurd hx List.not_mem_nil)
  have hst : Stored (w', (sM, false)) 0 key := fun j _ => by
    obtain ⟨m, hm, sh, hst⟩ := hl.store j
    exact ⟨_, hsM.recs j (mem_univ _) m (by simpa using hm) key sh hst⟩
  have all (a) (ha : a ∈ w'.runs) : ∃ j, a = runAt (.keygen 0) T δ r (N - 1 + 1) j := by
    obtain ⟨i, hi, hai⟩ := List.getElem_of_mem ha
    have hi3 : i < 3 := by rw [hlen, hcard] at hi; simpa [World.empty] using hi
    have hr := hw'.runs ⟨i, by simp [trio]; omega⟩ (by rw [hold]; exact mem_univ _)
    have hc : numbered (Task.keygen 0 : Task (trio 1)) (World.empty : World (trio 1)).runs.length ⟨i, by simp [trio]; omega⟩ = i := by
      simp only [numbered, World.empty, List.length_nil, zero_add, hold]
      rw [Fin.sort_univ, List.idxOf_finRange]
    rw [hc, List.getElem?_eq_getElem hi, hai, if_pos (by rw [hold]; exact mem_univ _)] at hr
    exact ⟨_, Option.some.inj hr⟩
  refine ⟨xs ++ ys, w', sM, PathN.append g hp hp', by rw [hlen, hcard]; rfl, fun a ha => ?_, hst, fun j => ?_,
    ⟨hl.home, ?_, hst, fun y hy => ?_⟩, fun x hx => ?_, fun a ha => ?_, y, _, cut.more hp' rfl⟩
  · obtain ⟨j, rfl⟩ := all a ha
    exact ⟨by rw [runAt_dg]; rfl, hw'.named _ ha⟩
  · obtain ⟨m, hm, hre⟩ := hl.report j
    exact hsM.reports j (mem_univ _) m (by simpa using hm) key hre
  · obtain ⟨K, Mb, Gd, hK, hM, hG⟩ := keepK_lines he wd
    obtain ⟨c, hc⟩ := share_line (keepK T δ r N κ wd)
      (firstLate g (.keygen 0) univ (keepK T δ r N κ wd) (D (.keygen 0) T δ r N)) hK hM hG
    refine ⟨c, fun j _ v hv => ?_⟩
    obtain ⟨m, sh, hm, hv'⟩ := hfrom _ hv
    rw [← hc j, ← store_share g _ _ _ _ hm]
    exact hv'
  · change y ∈ w'.committed at hy
    rw [hpass] at hy
    simp [passedAfter, World.empty] at hy
    rw [hy]
  · obtain ⟨m, sh, hm, e⟩ := hfrom x hx
    rw [e, store_share g _ _ _ _ hm]
  · obtain ⟨j, rfl⟩ := all a ha
    simp only [runAt, hN.symm ▸ he.done j, heard]
end MoulinHelped.Witness.Across
