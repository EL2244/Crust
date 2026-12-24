import MoulinHelped.Witness.Correct.Full
open MoulinMajority MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common MoulinHelped.Witness.More
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {g : Oracles} (t : Task G)

section
variable {p : ReadyBatch} {mu : Bytes} {c : ℕ → Vals} {P : Pick} (h : pickW g t p [0] mu c 0 = some P)
include h
theorem chalW_of : chalW g t p [0] mu c 0 = some P.c := by rw [chalW, h]; rfl
theorem liveW_of : liveW g t p [0] mu c = [0] := by
  unfold liveW
  rw [List.filter_cons_of_pos (by rw [h]; simp), List.filter_nil]
theorem takenW_of {c4 : ℕ → Vals} (a : (c4 0 0).1 = 1) : takenW g t p [0] mu c c4 = [0] := by
  unfold takenW
  rw [liveW_of t h]; exact List.filter_cons_of_pos (by simpa using a)
end
theorem acc_at (v c : Vals) (hv : Admitted t.row (v 0).1 0) (hc : ∀ j, (c (1 + j)).1 = hotOf 0 j) :
    (accPoints t [0] (gvOf [0] v) (Pi.single (.noise 0) c) 0).1 = 1 := by
  have hg : (gvOf [0] v 0).getD 0 = (v 0).1 := by simp [gvOf]
  unfold accPoints ofP
  simp only [byTry_one, Nat.zero_div, if_true, hg, Pi.single_eq_same, hc]
  rw [sum_eq_single 0]
  · simp [hotOf]
  · intro j _ hj
    simp [hotOf, hj.symm]
  · intro h
    exact absurd (mem_filter.2 ⟨mem_range.2 (by norm_num), hv⟩) h
def zAt (c : Shared.Gauss.Chal) (o : OutputShares) : Vals := ofQ (byAttempt [0] 1280 fun τ => Moulin.Engine.nth (signZ (fun _ => some c) o τ))

section
variable (S : Finset (Party G)) (own : Party G → OutputShares) (p : Party G → ReadyBatch) (mu : Party G → Bytes) (m : Bytes)
theorem wave_fits_at (hS : t.parties ⊆ S) (hinj : Set.InjOn G.point t.parties)
    (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hf : t.f + 1 ≤ #t.parties) {A : Mat} (hA : ∀ j, (p j).A = A) {X C : ℕ → Vals}
    (hX : ∀ j ∈ t.parties, own j (.nonce 0) = curve t.f X (G.point j)) (hC : ∀ j ∈ t.parties, own j (.noise 0) = curve t.f C (G.point j))
    {d : ℕ → Moulin.Fp} (hd : ∀ j, (p j).maskedKey = d) {P : Pick} (hP : ∀ j c, wOf t [0] c = cut (0, 1536 * 1) (signW A [0] (Pi.single (.nonce 0) (X 0))) →
      pickW g t (p j) [0] (mu j) c 0 = some P) {V : ℕ → Vals}
    (hV : ∀ j ∈ t.parties, gvPoints t d (fun _ => some P.c) [0] (own j) = curve t.f V (G.point j))
    (hV0 : Admitted t.row (V 0 0).1 0) (hhot : ∀ j, (C 0 (1 + j)).1 = hotOf 0 j)
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) (hq : ∀ j, q₀ j = waveQ t j (p j) [0] m (mu j)) (j : Party G) :
    ∃ c1 c2 c3 c4 : ℕ → Vals, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c1 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c2 ∧ pickW g t (p j) [0] (mu j) c2 0 = some P ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c3 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 4 j).2 = some c4 ∧ (c4 0 0).1 = 1 := by
  have hw : ∀ n i, lqW g t S own q₀ n i =
      (walkLogW g (waveQ t i (p i) [0] m (mu i)) ((List.range n).map fun k => heardAtW g t S own q₀ k i)).2 :=
    fun n i => by rw [lqW_walk, hq]
  have hW : ∀ i ∈ t.parties, signW A [0] (own i) = curve t.f (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) (G.point i) :=
    fun i hi => lin_on_curve (lin_signW A [0]) (.nonce 0) (signW_reads A) (hX i hi)
  generalize hW' : (fun k => signW A [0] (Pi.single (.nonce 0) (X k))) = W at hW
  rw [congrFun hW' 0] at hP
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
  have pk : ∀ j, pickW g t (p j) [0] (mu j) (c2 j) 0 = some P := fun j => hP j _ <|
    (spread_list hinj h128 (h2 j) subset_rfl hf (0, 1536 * 1) (cut (0, 1536 * 1) (W 0)) (fun _ => 0)
      fun i hi => by rw [e2 j i hi, v1, curve_zero_vals]).1.trans (funext fun k => by simp only [cut]; split_ifs <;> rfl)
  have hlive : ∀ i, liveW g t (p i) [0] (mu i) (c2 i) ≠ [] := fun i => by rw [liveW_of t (pk i)]; simp
  have e3 : ∀ j, ∀ i ∈ t.parties, (heardAtW g t S own q₀ 3 j).2 i =
      curve t.f V (G.point i) := fun j i hi => by
    rw [← hV i hi]
    refine heardW_list g t S own q₀ (E := fun i => gvPoints t d (fun _ => some P.c) [0] (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_four g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ (h1 i) (h2 i)
      (hlive i)
    refine ⟨f, k, (hw 3 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_of t (pk i), hd, gvPoints_at t (chalW_of t (pk i))]
  have f3 : ∀ j, ∃ c, fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c := fun j => fit_of_curve (e3 j)
  choose c3 h3 using f3
  have v3 : ∀ j, c3 j 0 = V 0 := fun j =>
    fit_unique hinj h128 hf (h3 j) (e3 j) 0 (Nat.zero_le _)
  generalize V 0 = V at v3 hV0
  have e4 : ∀ i ∈ t.parties, (heardAtW g t S own q₀ 4 j).2 i =
      curve t.f (fun k => accPoints t [0] (gvOf [0] V) (Pi.single (.noise 0) (C k))) (G.point i) := fun i hi => by
    rw [← lin_on_curve (lin_accPoints t [0] (gvOf [0] V)) (.noise 0) (accPoints_reads t _) (hC i hi)]
    refine heardW_list g t S own q₀ (E := fun i => accPoints t [0] (gvOf [0] V) (own i)) (fun i => ?_) j hi
    obtain ⟨f, k, hfk, hs, hb⟩ := wave_sends_five g t i (p i) [0] m (mu i) (heardAtW g t S own q₀ 0 i) _ _ _ (h1 i) (h2 i)
      (hlive i) (h3 i)
    refine ⟨f, k, (hw 4 i).trans hfk, hs, fun j => ?_⟩
    rw [hb, liveW_of t (pk i), v3]
  obtain ⟨c4, h4⟩ := fit_of_curve e4
  have v4 : (c4 0 0).1 = 1 := by
    rw [fit_unique hinj h128 hf h4 e4 0 (Nat.zero_le _)]; exact acc_at t V (C 0) hV0 hhot
  exact ⟨c1 j, c2 j, c3 j, c4, h1 j, h2 j, pk j, h3 j, h4, v4⟩
end
def GoesAt (g : Oracles) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch) (D₀ : Transcript (trio 1)) (m : Bytes) (P : Pick)
    (j : Party (trio 1)) : Prop := ∃ c1 c2 c3 c4 : ℕ → Vals,
  fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).2 = some c1 ∧
  fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 2 j).2 = some c2 ∧
  pickW g D₀.task (p j) [0] (muAt g (p j) m) c2 0 = some P ∧
  fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 3 j).2 = some c3 ∧
  fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 j).2 = some c4 ∧ (c4 0 0).1 = 1
theorem GoesAt.go {own p D₀ m P j} (h : GoesAt g own p D₀ m P j) : WaveGo g own p D₀ [0] m j := by
  obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a⟩ := h
  exact ⟨c1, c2, c3, c4, h1, h2, by rw [liveW_of _ pk]; simp, h3, h4, by rw [takenW_of _ pk a]; simp⟩
variable (g) in
theorem wave_sent_at (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) {P : Pick} (hgo : ∀ j, GoesAt g own p D₀ m P j)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧
      ∃ lb cb, fit (trio 1).point D₀.task.parties D₀.task.f lb = some cb ∧ (cb 0 0).1 = 1 ∧ ∀ j, ∃ a ∈ s'.runs, a.party = j ∧ a.own = own j ∧
        a.wait.isSome ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] m).past ∧ ∃ b₁ b₂ b₃ b₄ b₅ b₆,
          a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = cut (0, 1536 * 1) (signW (p j).A [0] (own j).2) ∧
          b₅.entry j = lb j ∧ b₆.toCoordinator = zAt P.c (own j).2 := by
  have hnf := wave_nofail_of g own p D₀ [0] m fun j => (hgo j).go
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
  let j₀ : Party (trio 1) := ⟨0, by decide⟩
  obtain ⟨-, -, -, d4, -, -, -, -, e4, acc⟩ := hgo j₀
  refine ⟨xs, s', hp, hkeep, _, d4, e4, acc, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m)
    (waveQ₀ g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a4⟩ := hgo j
  have hl : liveW g D₀.task (p j) [0] (muAt g (p j) m) c2 ≠ [] := by rw [liveW_of _ pk]; simp
  have tk := takenW_of _ pk a4
  have ht : takenW g D₀.task (p j) [0] (muAt g (p j) m) c2 c4 ≠ [] := by rw [tk]; simp
  obtain ⟨f₁, k₁, e₁, hstep, hb₁⟩ := wave_two_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j)
  obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
  have q₁ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).trans e₁
  have q₅ := (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 5 j).trans e₅
  choose f k hf using fun n (hn : n ≤ 5) => hfly n hn j
  have five (i) : ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i = .send f k ∧ f.spread = false := by
    obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, -⟩ := (hgo i).go
    obtain ⟨f, k, e, s⟩ := wave_five_step g D₀.task i (p i) [0] m (muAt g (p i) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 i) _ _ _ h1 h2 hl h3
    exact ⟨f, k, (lqW_walk g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 i).trans e, s⟩
  refine ⟨_, List.mem_of_getElem? hr, hseat, by simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun],
    by rw [(lrunW_fly g D₀.task univ _ _ _ _ q₅).1]; rfl, by rw [hdg, DlW_t]; rfl,
    by rw [hdg]; rfl, (f 0 (by omega)).body (own j).2, f₁.body (own j).2, (f 2 (by omega)).body (own j).2, (f 3 (by omega)).body (own j).2,
    (f 4 (by omega)).body (own j).2, f₅.body (own j).2, ?_, ?_, ?_, ?_⟩
  · simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun, List.map_cons, List.map_nil]
  · exact hb₁ _
  · have ns : ¬ lateSpread univ (lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4) := by
      rintro ⟨i, -, f, k, e, s⟩
      obtain ⟨f', k', e', s'⟩ := five i
      cases e.symm.trans e'; rw [s'] at s; cases s
    simp only [heardAtW, lateGot, if_neg ns, lateView, decide_eq_false ns, honest, formReply, hf 4 (by omega), hold]
    simp
  · rw [hb₅, tk, zAt]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_of _ pk]
end MoulinHelped.Witness.Keyed
