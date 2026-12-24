import MoulinMajority.Strong.Witness.Statement
import MoulinMajority.Witness.Correct.Top
import MoulinMajority.Proof.Simulation.HandRoots
/-! # A run that reaches a release -/
open Common Moulin Moulin.Proof MoulinMajority.Correct MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

section
variable {g : Oracles} (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (p : Party G → ReadyBatch)
  (mu : Party G → Bytes) (m : Bytes)
theorem wave_value (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (hS : t.parties ⊆ S) (hinj : Set.InjOn G.point t.parties)
    (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hf : t.f + 1 ≤ #t.parties) {A : Mat} (hA : ∀ j, (p j).A = A) {X C : ℕ → Vals}
    (hX : ∀ j ∈ t.parties, own j (.nonce 0) = curve t.f X (G.point j)) (hC : ∀ j ∈ t.parties, own j (.noise 0) = curve t.f C (G.point j))
    (h0 : (C 0 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp))
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) (hq : ∀ j, q₀ j = waveQ t j (p j) [0] m (mu j)) (j : Party G) :
    ∀ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c → (c 0 0).1 = ((2 ^ 41 : ℕ) : Moulin.Fp) := by
  have hw : ∀ n i, lqW g t S own q₀ n i =
      (walkLogW g (waveQ t i (p i) [0] m (mu i)) ((List.range n).map fun k => heardAtW g t S own q₀ k i)).2 :=
    fun n i => by rw [lqW_walk, hq]
  have hlive : ∀ i c, liveW g t (p i) [0] (mu i) c ≠ [] := fun i c => by rw [liveW_zero t hH]; simp
  have hW : ∀ i ∈ t.parties, signW A [0] (own i) = curve t.f (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) (G.point i) :=
    fun i hi => lin_on_curve (lin_signW A [0]) (.nonce 0) (signW_reads A) (hX i hi)
  generalize (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) = W at hW
  have e1 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 1 j).2 i =
      codeword t.f (cut (0, 1536 * 1) (curve t.f W (G.point i))) (G.point j) := fun j i hi => by
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_two g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i)
    rw [heardW_spread g t S own q₀ (hS hi) ((hw 1 i).trans hfk) hs j, hb, hA, hW i hi]; rfl
  have f1 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c := fun j =>
    fit_of_curve fun i hi => by rw [e1 j i hi, symbols_curve]
  choose c1 h1 using f1
  have v1 : ∀ j, c1 j 0 = codeword t.f (cut (0, 1536 * 1) (W 0)) (G.point j) := fun j =>
    spread_own hinj h128 (h1 j) subset_rfl hf _ W _ (e1 j)
  have e2 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 2 j).2 i =
      cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (c1 i 0) 0 := fun j i hi =>
    heardW_list g t S own q₀ (E := fun i => cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (c1 i 0) 0) (fun i => by
      obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_three g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ (h1 i)
      exact ⟨f, k, (hw 2 i).trans hfk, hs, hb _⟩) j hi
  have f2 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c := fun j =>
    fit_of_curve (c := fun k => cat (ceilDiv 0 (t.f + 1), ceilDiv (1536 * 1) (t.f + 1)) (groups t.f (cut (0, 1536 * 1) (W 0)) k)
      ((fun _ => (0 : Vals)) k)) fun i hi => by rw [e2 j i hi, v1, ← cat_curve, ← symbols_eq, curve_zero_vals]
  choose c2 h2 using f2
  have e3 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 3 j).2 i =
      curve t.f (fun k => gvOne (Pi.single (.noise 0) (C k))) (G.point i) := fun j i hi => by
    rw [← lin_on_curve lin_gvOne (.noise 0) gvOne_reads (hC i hi)]
    refine heardW_list g t S own q₀ (E := fun i => gvOne (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_four g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ (h1 i) (h2 i)
      (hlive i _)
    refine ⟨f, k, (hw 3 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_zero t hH, gvPoints_one t _ (chalW_zero t hH _ _ _)]
  intro c hc
  rw [fit_unique hinj h128 hf hc (e3 j) 0 (Nat.zero_le _), ← h0]
  simp only [gvOne, ofP, if_true, Pi.single_eq_same]
end
variable (g : Oracles) (t : Task G) in
theorem wave_accept_step (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 γ3 : Broadcast G × (Party G → Vals)) {c1 c2 c3 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2)
    (hlive : liveW g t p ts mu c2 ≠ []) (h3 : fit G.point t.parties t.f γ3.2 = some c3) :
    ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0, γ1, γ2, γ3]).2 = .send f k ∧ f.step = .accept (gvOf (liveW g t p ts mu c2) (c3 0)) := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [walkLogW, servedW, waveQ, signing, openBatched, listing, openChecked, exchange, fitted, ask,
    PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, h3, Option.elim, waveLate_pure, require, if_pos hc]
  exact ⟨_, _, rfl, rfl⟩
variable (g : Oracles) in
theorem wave_shown (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) (hgo : ∀ j, WaveGo g own p D₀ [0] m j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧
      ∀ j, ∃ a ∈ s'.runs, a.party = j ∧ a.own = own j ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] m).past ∧
        ∃ e ∈ a.log, ∃ c, fit (trio 1).point D₀.task.parties D₀.task.f
          (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 3 j).2 = some c ∧ e.1.step = .accept (gvOf [0] (c 0)) := by
  have hnf := wave_nofail_of g own p D₀ [0] m hgo
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk univ (by rw [hlen]; omega) j (hnf n hn j)
  have hcalm := lcalm_ofW D₀.task g (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 hq
    (fun n hn j _ => by rw [hold]; exact hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  rw [hold] at hcalm
  have hlq0 : ∀ j, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j = waveQ₀ g p D₀ [0] m j ∧
      (lateAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQ₀_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : LHalfW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m)
      (fun j => base + j.val) 0 ∅ s := by
    refine ⟨fun j _ => ?_, fun i _ m' hm f k hf hie => ?_, fun i _ m' hm key sh h => ?_, fun i _ m' hm key h => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQ₀, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQ₀_fly g p D₀ [0] m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i).2).entry = 0 := hen _
      rw [this]; exact htags i
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      rw [(hlq0 i).2] at h; simp at h
  obtain ⟨xs, s', hp, hs', hkeep⟩ := late_roundsN' g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 5 0 s le_rfl h0
  refine ⟨xs, s', hp, hkeep, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, h4, ht⟩ := hgo j
  obtain ⟨f₄, k₄, e₄, st⟩ := wave_accept_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ h1 h2 hl h3
  have q₄ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 j).trans e₄
  choose f k hf using fun n (hn : n ≤ 5) => hfly n hn j
  rw [liveW_zero D₀.task hH] at st
  refine ⟨_, List.mem_of_getElem? hr, hseat,
    by simp only [lrunW, hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), q₄, hf 5 (by omega), settleRun],
    by rw [hdg, DlW_t]; rfl, by rw [hdg]; rfl, (f₄, f₄.body (own j).2), ?_, c3, h3, st⟩
  simp only [lrunW, hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), q₄, hf 5 (by omega), settleRun]
  simp
theorem reaches : Strong.Reaches := by
  obtain ⟨T, δ, r, N, κ, wd, M, key, he, hl⟩ := key_at_table
  obtain ⟨T', N', κ', x, hplain, hbe, hN', hx, hx0, ⟨X, C, hX, hC, h0, hj⟩, hq0⟩ := batch_zero key hl.home
  obtain ⟨⟨w, s, b⟩, d, own, p, D₀, hat, hwv, hsuf, hruns₀, htab, ⟨no, hno, hpass⟩, himg, hown⟩ := ready_tied he hl hbe
  have hA : ∀ j, (p j).A = 0 := fun j => (hown j).1
  have hgo := wave_goes Chain.table key own p D₀ 0 [] (fun _ => rfl) hat.task hA
    ⟨X, C, fun j => ((hown j).2 0).1.trans (hX j), fun j => ((hown j).2 0).2.1.trans (hC j), h0, hj⟩
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  have hsort : (univ : Finset (Party (trio 1))).sort (· ≤ ·) = List.finRange (trio 1).n := Fin.sort_univ _
  have hL : ((univ : Finset (Party (trio 1))).sort (· ≤ ·)).length = 3 := by rw [hsort, List.length_finRange]; rfl
  have hmem : ∀ j : Party (trio 1), j ∈ (univ : Finset (Party (trio 1))).sort (· ≤ ·) := fun j => (mem_sort _).2 (mem_univ _)
  have hold : D₀.task.parties = univ := by rw [hat.task]; rfl
  obtain ⟨xs, s₁, hp₁, -, -, hrec, htag, hses, -, hruns⟩ := waves_only Chain.table D₀ d hat.inj own p [0] [] (by simp)
    (fun j τ hτ => by obtain rfl := List.mem_singleton.1 hτ; exact ((hown j).2 0).2.2 (by rw [hx]; rfl)) w b
    (univ.sort (· ≤ ·)) s (sort_nodup _ _) (fun j _ => hat.loads j)
    (by rw [hL, show s.attemptsSpent = 0 from hat.met]; decide)
  obtain ⟨xs₀, hp₀⟩ := hat.reached
  have hreach : Reached Chain.table (w, (s₁, b)) := ⟨_, Path.append _ hp₀ hp₁⟩
  obtain ⟨ys, s₂, hp₂, hkeep, hsent⟩ := wave_shown Chain.table (fun _ => rfl) own p D₀ [] hold hgo w s₁ b
    s.runs.length (fun j => by
      obtain ⟨a, h1, h2, h3, h4⟩ := hruns j.val (by rw [hL]; exact j.2)
      have hj : ((univ : Finset (Party (trio 1))).sort (· ≤ ·))[j.val]'(by rw [hL]; exact j.2) = j := by
        simp only [hsort, List.getElem_finRange]; rfl
      rw [hj] at h1 h3 h4
      exact ⟨a, h1, h2, h3, h4⟩) fun j => htag j (hmem j) (by rw [hold]; exact mem_univ _)
  have hend : Reached Chain.table (w, (s₂, b)) := hreach.elim fun _ h => ⟨_, Path.append _ h hp₂.1⟩
  have hf : D₀.task.f = 1 := by rw [hat.task]; exact tb_f key
  have hCo (j) : (own j).2 (.noise 0) = curve D₀.task.f C ((trio 1).point j) := by rw [hf]; exact ((hown j).2 0).2.1.trans (hC j)
  obtain ⟨a, ha, -, ho, ta, pa, e, he', c, hc, st⟩ := hsent j₀
  have val := wave_value (g := Chain.table) D₀.task univ (fun j => (own j).2) p (fun j => muAt Chain.table (p j) []) [] (fun _ => rfl) (subset_univ _)
    (by rw [hold]; exact trio_point_inj) (fun a _ => trio_point_le a) (by rw [hold, hf, Finset.card_fin]; simp [trio]) hA
    (fun j _ => by rw [hf]; exact ((hown j).2 0).1.trans (hX j)) (fun j _ => hCo j) h0 (waveQ₀ Chain.table p D₀ [0] []) (fun _ => rfl) j₀ c hc
  refine ⟨trio 1, Chain.table, (w, (s₂, b)), key, [], trio_ok 1, rfl, rfl, fun _ => rfl, fun _ => Chain.ball_full, hend, hat.report.imp fun j h => hkeep.2.2.2 _ (reports_path hp₁ _ h),
    Set.encard_ne_zero.2 ⟨(no, 0), (key.keyNo, waveDg D₀ [0] [], [], muAt Chain.table (p j₀) []), hkeep.2.1 _ ?_, rfl, rfl, fun j hj => ?_,
      a, ha, by rw [ho]; exact hno j₀, ta, pa ▸ List.drop_suffix .., e, he', _, _, st, rfl, fun j => (own j).2, fun j _ => ?_, ?_⟩⟩
  · rw [hses, ← hat.pool j₀]
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun j => ((p j).key.keyNo, waveDg D₀ [0] [], [], muAt Chain.table (p j) []))
      (List.mem_reverse.2 (hmem j₀)))
  · exact ⟨_, hkeep.1 _ (htag j (hmem j) (by rw [hold]; exact mem_univ _)), rfl, rfl⟩
  · obtain ⟨b, h1, h2, h3, -⟩ := hsent j
    exact ⟨b, h1, h2, h3.trans (Prod.ext (hno j) rfl)⟩
  · show ∑ j ∈ range 120 with Admitted D₀.task.row (c 0 0).1 j, (secretOf D₀.task.parties D₀.task.f (fun j => (own j).2) (.noise 0) (1 + j)).1 = 1
    rw [Hand.total_curve (trio_ok 1) (hat.task ▸ tb_ok key hl.home) fun j _ => hCo j, sum_congr rfl fun j _ => hj j, sum_hot, val]
    exact if_pos (Chain.accepts0 _)
end MoulinMajority.Witness.More
