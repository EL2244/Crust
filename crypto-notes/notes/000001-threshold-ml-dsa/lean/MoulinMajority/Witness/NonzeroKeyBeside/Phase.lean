import MoulinMajority.Witness.NonzeroKey.Phase
import MoulinMajority.Witness.Packed.WaveGoEnds
import MoulinMajority.Witness.Runs.CorruptLock
/-! # The six rounds beside corrupt parties

The values of all parties are those of the program, and only the honest parties have runs. -/
noncomputable section
namespace MoulinMajority.Witness.Keyed.Beside
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common MoulinMajority.Witness.More
open MoulinMajority.Packed.Wit (waveQG waveQG_fly WaveGoG wave_nofailG)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

section
variable (g : Oracles) (t : Task G) (own : Party G → OutputShares) (no : Party G → ℕ) (D₀ : Transcript G)
  (q₀ : Party G → PostCommit G (Option ReadyBatch)) (d : Party G → ℕ)
/-- The honest parties of D' have taken reply n, and the others wait for it. -/
structure Half (n : ℕ) (D' : Finset (Party G)) (s : State G) : Prop where
  runs : ∀ j ∈ hon t, s.runs[d j]? = some (lrunW g t t.parties own no D₀ q₀ (if j ∈ D' then n + 1 else n) j)
  tags : ∀ i ∈ hon t, ∀ m ≤ (if i ∈ D' then n + 1 else n), ∀ f k, lqW g t t.parties own q₀ m i = .send f k → i ∈ f.echo →
    (i, DlW g t t.parties own D₀ q₀ m, (f.body (own i)).entry) ∈ s.tags
variable (hdi : Set.InjOn d (hon t)) {N : ℕ} (hcalm : LCalmW g t t.parties own q₀ N)
  (hfly : ∀ n ≤ N, ∀ j, ∃ f k, lqW g t t.parties own q₀ n j = .send f k)
include hdi hcalm hfly
theorem half_step {n : ℕ} (hn : n < N) {D' : Finset (Party G)} {s : State G} (hs : Half g t own no D₀ q₀ d n D' s) {j : Party G}
    (hj : j ∈ hon t) (hjD : j ∉ D') : ∃ said s', fixed g (State.answer realHooks (.next (d j)
      (lateView t t.parties own (lqW g t t.parties own q₀ n)).broadcast ((lateView t t.parties own (lqW g t t.parties own q₀ n)).priv j)) s) =
        PMF.pure (said, s') ∧ Half g t own no D₀ q₀ d n (insert j D') s' := by
  have hjo := (mem_sdiff.1 hj).1
  have hc := hs.runs j hj; rw [if_neg hjD] at hc
  obtain ⟨f, k, hf, hsub, hspr⟩ := hcalm.fly n hn j hjo
  obtain ⟨hwait, hhead⟩ := lrunW_fly g t t.parties own no D₀ q₀ hf
  obtain ⟨hseat, hown, hdg⟩ := lrunW_seat g t t.parties own no D₀ q₀ n j
  generalize hv : lateView t t.parties own (lqW g t t.parties own q₀ n) = v
  have htake : (lrunW g t t.parties own no D₀ q₀ n j).take s.tags (fun _ => False) v.broadcast (v.priv j) =
      some (.inr (k v.broadcast (lateGot t t.parties own (lqW g t t.parties own q₀ n) j))) := by
    subst hv
    rw [← got_eq t t.parties own hspr j]
    refine take_ok' _ _ _ _ _ hwait hhead (fun _ => ?_) (by simp [lateView, honest, formReply]) fun i hi hiC => ⟨id, ?_⟩
    · rw [hseat, got_eq t t.parties own hspr j, hcalm.entry n hn j hjo f k hf j hjo]
    · have hiS := hsub (mem_of_mem_erase hi)
      obtain ⟨fi, ki, hfi, -, -⟩ := hcalm.fly n hn i hiS
      have hie : i ∈ fi.echo := by rw [hcalm.echo n hn i hiS j hjo fi ki f k hfi hf]; exact mem_of_mem_erase hi
      refine ⟨_, hs.tags i (mem_sdiff.2 ⟨hiS, hiC⟩) n (by split_ifs <;> omega) fi ki hfi hie, rfl, hdg.symm, ?_⟩
      dsimp only
      rw [hseat, hcalm.entry n hn i hiS fi ki hfi j hjo, got_eq t t.parties own hspr j]
  rw [late_oneW g s (d j) _ hc _ _ htake]
  have hla : lateAtW g t t.parties own q₀ (n + 1) j = servedW g (k v.broadcast (lateGot t t.parties own (lqW g t t.parties own q₀ n) j)) := by
    subst hv
    show (match (lateAtW g t t.parties own q₀ n j).2 with
      | .send _ k => servedW g (k (lateView t t.parties own fun i => (lateAtW g t t.parties own q₀ n i).2).broadcast
          (lateGot t t.parties own (fun i => (lateAtW g t t.parties own q₀ n i).2) j))
      | p => ([], p)) = _
    rw [show (lateAtW g t t.parties own q₀ n j).2 = .send f k from hf]; rfl
  rw [← hla]
  have hlt : d j < s.runs.length := (List.getElem?_eq_some_iff.1 hc).1
  have hrec : lateHeard (lrunW g t t.parties own no D₀ q₀ n j) v.broadcast =
      { lrunW g t t.parties own no D₀ q₀ n j with wait := none, transcript := DlW g t t.parties own D₀ q₀ (n + 1) } := by
    subst hv; simp only [lateHeard, hdg, DlW_t]; rfl
  have hl1 : lrunW g t t.parties own no D₀ q₀ (n + 1) j = settleRun (lateHeard (lrunW g t t.parties own no D₀ q₀ n j) v.broadcast)
      (lateAtW g t t.parties own q₀ (n + 1) j).2 := by rw [hrec]; rfl
  generalize ha : lateHeard (lrunW g t t.parties own no D₀ q₀ n j) v.broadcast = a at hrec hl1
  have hsa : a.party = j ∧ a.own = (no j, own j) := by subst ha; exact ⟨hseat, hown⟩
  obtain ⟨hr₂, ht₂⟩ := loggedW_runs g { s with runs := s.runs.set (d j) a } a (lateAtW g t t.parties own q₀ (n + 1) j).1
  obtain ⟨f', k', hq⟩ := hfly (n + 1) hn j
  have hq' : (lateAtW g t t.parties own q₀ (n + 1) j).2 = .send f' k' := hq
  rw [hq', late_fly g _ (d j) a (by rw [hr₂]; simp [List.getElem?_set_self hlt]) f' k']
  refine ⟨_, _, rfl, fun i hi => ?_, fun i hi m hm x y hx hie => ?_⟩
  · by_cases e : i = j
    · subst e
      rw [if_pos (mem_insert_self _ _), hl1, hq']
      simp only [hr₂, List.set_set, List.getElem?_set_self (by simpa using hlt)]; rfl
    · have ne : d j ≠ d i := fun h => e (hdi hi hj h.symm)
      simp only [hr₂, List.set_set, List.getElem?_set_ne ne, hs.runs i hi, mem_insert, e, false_or]
  · by_cases e : i = j ∧ m = n + 1
    · obtain ⟨rfl, rfl⟩ := e
      cases hq.symm.trans hx
      simp only [Run.send, hsa.1, hsa.2, if_pos hie, ht₂]
      rw [hrec]; exact List.mem_cons_self
    · have old := hs.tags i hi m (by
        by_cases c : i = j
        · subst c; rw [if_neg hjD]; rw [if_pos (mem_insert_self _ _)] at hm; have : m ≠ n + 1 := fun u => e ⟨rfl, u⟩; omega
        · simpa [mem_insert, c] using hm) x y hx hie
      simp only [Run.send, ht₂]; split_ifs <;> simp [old]
theorem half_list {n : ℕ} (hn : n < N) (w : World G) (b : Bool) : ∀ (l : List (Party G)) (D' : Finset (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, j ∈ hon t ∧ j ∉ D') → Half g t own no D₀ q₀ d n D' s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ Half g t own no D₀ q₀ d n (D' ∪ l.toFinset) s'
  | [], D', s, _, _, hs => ⟨[], s, .nil _, by simpa using hs⟩
  | j :: l, D', s, hnd, hl, hs => by
    obtain ⟨hj, hjD⟩ := hl j List.mem_cons_self
    obtain ⟨said, s₁, hfix, hs₁⟩ := half_step g t own no D₀ q₀ d hdi hcalm hfly hn hs hj hjD
    obtain ⟨xs, s', hp, hs'⟩ := half_list hn w b l (insert j D') s₁ (List.nodup_cons.1 hnd).2
      (fun i hi => ⟨(hl i (List.mem_cons_of_mem _ hi)).1, by
        rw [mem_insert]; rintro (rfl | h)
        · exact (List.nodup_cons.1 hnd).1 hi
        · exact (hl i (List.mem_cons_of_mem _ hi)).2 h⟩) hs₁
    refine ⟨_ ++ xs, s', Path.append g (Path.single g (after_mem g w s b _ _ s₁ hfix)) hp, ?_⟩
    rwa [show D' ∪ (j :: l).toFinset = insert j D' ∪ l.toFinset by ext i; simp]
theorem half_rounds (w : World G) (b : Bool) : ∀ (k n : ℕ) (s : State G), n + k ≤ N → Half g t own no D₀ q₀ d n ∅ s →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ Half g t own no D₀ q₀ d (n + k) ∅ s'
  | 0, n, s, _, hs => ⟨[], s, .nil _, hs⟩
  | k + 1, n, s, hk, hs => by
    obtain ⟨xs₁, s₁, hp₁, h⟩ := half_list g t own no D₀ q₀ d hdi hcalm hfly (n := n) (by omega) w b
      ((hon t).sort (· ≤ ·)) ∅ s (sort_nodup _ _) (fun j hj => ⟨(mem_sort _).1 hj, notMem_empty _⟩) hs
    obtain ⟨xs, s', hp, hs'⟩ := half_rounds w b k (n + 1) s₁ (by omega)
      ⟨fun j hj => by simpa [hj] using h.runs j hj, fun i hi m hm => h.tags i hi m (by simpa [hi] using hm)⟩
    exact ⟨_ ++ xs, s', Path.append g hp₁ hp, by rwa [show n + (k + 1) = n + 1 + k by omega]⟩
end

def GoesAt (g : Oracles) (own : Party G → OutputShares) (p : Party G → ReadyBatch) (D₀ : Transcript G) (m : Bytes) (P : Pick)
    (j : Party G) : Prop := ∃ c1 c2 c3 c4 : ℕ → Vals,
  fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 1 j).2 = some c1 ∧
  fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 2 j).2 = some c2 ∧
  pickW g D₀.task (p j) [0] (muAt g (p j) m) c2 0 = some P ∧
  fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 3 j).2 = some c3 ∧
  fit G.point D₀.task.parties D₀.task.f (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 4 j).2 = some c4 ∧ (c4 0 0).1 = 1
theorem GoesAt.go {g own p} {D₀ : Transcript G} {m P j} (h : GoesAt g own p D₀ m P j) : WaveGoG g own p D₀ [0] m j := by
  obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a⟩ := h
  exact ⟨c1, c2, c3, c4, h1, h2, by rw [liveW_of _ pk]; simp, h3, h4, by rw [takenW_of _ pk a]; simp⟩
theorem sent_beside (g : Oracles) (no : ℕ) (own : Party G → OutputShares) (p : Party G → ReadyBatch) (D₀ : Transcript G) (m : Bytes) {P : Pick}
    (hgo : ∀ j, GoesAt g own p D₀ m P j) (j₀ : Party G) (w : World G) (s : State G) (b : Bool) (d : Party G → ℕ) (hd : Set.InjOn d (hon D₀.task))
    (hruns : ∀ j ∈ hon D₀.task, ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧
      s.runs[d j]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j ∈ hon D₀.task, (j, waveDg D₀ [0] m, (0 : Party G → Vals)) ∈ s.tags) :
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧
      ∃ lb cb, fit G.point D₀.task.parties D₀.task.f lb = some cb ∧ (cb 0 0).1 = 1 ∧ ∀ j ∈ hon D₀.task, ∃ a ∈ s'.runs, a.party = j ∧
        a.own = (no, own j) ∧ a.wait.isSome ∧ a.transcript.task = D₀.task ∧ a.transcript.past.drop 5 = (waveDg D₀ [0] m).past ∧
        ∃ b₁ b₂ b₃ b₄ b₅ b₆, a.log.map (·.2) = [b₆, b₅, b₄, b₃, b₂, b₁] ∧ b₂.toCoordinator = cut (0, 1536 * 1) (signW (p j).A [0] (own j)) ∧
          b₅.entry j = lb j ∧ b₆.toCoordinator = zAt P.c (own j) := by
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQG g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQG g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hlen : (waveKinds D₀.task).length = 6 := rfl
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) n j = .send f k :=
    fun n hn j => fly_of_nofailW D₀.task g _ _ _ hq hk _ (by rw [hlen]; omega) j (wave_nofailG g own p D₀ [0] m j (hgo j).go n hn)
  have hcalm := lcalm_ofW D₀.task g own (waveQG g p D₀ [0] m) 5 hq
    (fun n hn j _ => hfly n hn.le j)
    (fun n _ i _ j _ _ _ _ _ hi hj => align_ofW D₀.task g _ _ _ hq hk _ n i j hi hj)
  have hlq0 : ∀ j, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 0 j = waveQG g p D₀ [0] m j ∧
      (lateAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 0 j).1 = [] := by
    intro j
    obtain ⟨f, k, hf, -, -⟩ := waveQG_fly g p D₀ [0] m j
    simp only [lqW, lateAtW, hf]; exact ⟨rfl, rfl⟩
  have h0 : Half g D₀.task own (fun _ => no) (waveDg D₀ [0] m) (waveQG g p D₀ [0] m) d 0 ∅ s := by
    refine ⟨fun j hj => ?_, fun i hi m' hm f k hf hie => ?_⟩
    · obtain ⟨a, h1, h2, h3, h4⟩ := hruns j hj
      simp only [notMem_empty, if_false]
      rw [h4]
      congr 1
      simp only [waveRun, lrunW, (hlq0 j).1, waveQG, h1, h2, h3, waveDg]
    · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
      obtain ⟨f', k', hf', -, hen⟩ := waveQG_fly g p D₀ [0] m i
      rw [(hlq0 i).1, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
      have : (f'.body (own i)).entry = 0 := hen _
      rw [this]; exact htags i hi
  obtain ⟨xs, s', hp, hs'⟩ := half_rounds g D₀.task own (fun _ => no) (waveDg D₀ [0] m) (waveQG g p D₀ [0] m) d hd hcalm hfly w b 5 0 s le_rfl h0
  obtain ⟨-, -, -, d4, -, -, -, -, e4, acc⟩ := hgo j₀
  refine ⟨xs, s', hp, _, d4, e4, acc, fun j hj => ?_⟩
  have hr := hs'.runs j hj
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨hseat, -, hdg⟩ := lrunW_seat g D₀.task D₀.task.parties own (fun _ => no) (waveDg D₀ [0] m)
    (waveQG g p D₀ [0] m) 5 j
  obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a4⟩ := hgo j
  have hl : liveW g D₀.task (p j) [0] (muAt g (p j) m) c2 ≠ [] := by rw [liveW_of _ pk]; simp
  have tk := takenW_of _ pk a4
  have ht : takenW g D₀.task (p j) [0] (muAt g (p j) m) c2 c4 ≠ [] := by rw [tk]; simp
  obtain ⟨f₁, k₁, e₁, hstep, hb₁⟩ := wave_two_step g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 0 j)
  obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g D₀.task j (p j) [0] m (muAt g (p j) m)
    (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 0 j) _ _ _ _ h1 h2 hl h3 h4 ht
  have q₁ := (lqW_walk g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 1 j).trans e₁
  have q₅ := (lqW_walk g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 5 j).trans e₅
  choose f k hf using fun n (hn : n ≤ 5) => hfly n hn j
  have five (i) : ∃ f k, lqW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 4 i = .send f k ∧ f.spread = false := by
    obtain ⟨c1, c2, c3, c4, h1, h2, hl, h3, -⟩ := (hgo i).go
    obtain ⟨f, k, e, s⟩ := wave_five_step g D₀.task i (p i) [0] m (muAt g (p i) m)
      (heardAtW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 0 i) _ _ _ h1 h2 hl h3
    exact ⟨f, k, (lqW_walk g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 4 i).trans e, s⟩
  refine ⟨_, List.mem_of_getElem? hr, hseat, by simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun],
    by rw [(lrunW_fly g D₀.task _ _ _ _ _ q₅).1]; rfl, by rw [hdg, DlW_t]; rfl,
    by rw [hdg]; rfl, (f 0 (by omega)).body (own j), f₁.body (own j), (f 2 (by omega)).body (own j), (f 3 (by omega)).body (own j),
    (f 4 (by omega)).body (own j), f₅.body (own j), ?_, ?_, ?_, ?_⟩
  · simp only [lrunW, hf 0 (by omega), q₁, hf 2 (by omega), hf 3 (by omega), hf 4 (by omega), q₅, settleRun, List.map_cons, List.map_nil]
  · exact hb₁ _
  · have ns : ¬ lateSpread D₀.task.parties (lqW g D₀.task D₀.task.parties own (waveQG g p D₀ [0] m) 4) := by
      rintro ⟨i, -, f, k, e, s⟩
      obtain ⟨f', k', e', s'⟩ := five i
      cases e.symm.trans e'; rw [s'] at s; cases s
    simp only [heardAtW, lateGot, if_neg ns, lateView, decide_eq_false ns, honest, formReply, hf 4 (by omega)]
    simp [(mem_sdiff.1 hj).1]
  · rw [hb₅, tk, zAt]
    refine congrArg ofQ (funext fun k => ?_)
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_of _ pk]
end MoulinMajority.Witness.Keyed.Beside
