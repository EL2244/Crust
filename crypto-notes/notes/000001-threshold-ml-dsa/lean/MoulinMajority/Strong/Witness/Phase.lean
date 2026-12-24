import MoulinMajority.Strong.Witness.Proof
import MoulinMajority.Strong.Witness.Frame
/-! # An online phase up to the shares of b -/
open Common Moulin Moulin.Proof MoulinMajority.Correct MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

section
variable {g : Oracles} (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (p : Party G → ReadyBatch)
  (mu : Party G → Bytes) (m : Bytes)
theorem wave_three (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (hS : t.parties ⊆ S) (hinj : Set.InjOn G.point t.parties)
    (h128 : ∀ a ∈ t.parties, G.point a ≤ 128) (hf : t.f + 1 ≤ #t.parties) {A : Mat} (hA : ∀ j, (p j).A = A) {X C : ℕ → Vals}
    (hX : ∀ j ∈ t.parties, own j (.nonce 0) = curve t.f X (G.point j)) (hC : ∀ j ∈ t.parties, own j (.noise 0) = curve t.f C (G.point j))
    (q₀ : Party G → PostCommit G (Option ReadyBatch)) (hq : ∀ j, q₀ j = waveQ t j (p j) [0] m (mu j)) (j : Party G) :
    ∃ c1 c2 c3 : ℕ → Vals, fit G.point t.parties t.f (heardAtW g t S own q₀ 1 j).2 = some c1 ∧
      fit G.point t.parties t.f (heardAtW g t S own q₀ 2 j).2 = some c2 ∧ fit G.point t.parties t.f (heardAtW g t S own q₀ 3 j).2 = some c3 ∧
      (c3 0 0).1 = (C 0 0).1 := by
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
  obtain ⟨c, hc⟩ := fit_of_curve (e3 j)
  refine ⟨_, _, c, h1 j, h2 j, hc, ?_⟩
  rw [fit_unique hinj h128 hf hc (e3 j) 0 (Nat.zero_le _)]
  simp only [gvOne, ofP, if_true, Pi.single_eq_same]
end
theorem wave_left {g : Oracles} {s s' : State G} {c : ℕ} {a : OnlineRun G} (hc : s.runs[c]? = some a) {pool : ReadyBatch}
    (hk : a.result = some (some pool)) {ts : List ℕ} {msg : Bytes} (hts : s.Opens a pool ts) {y : Response G}
    (h : fixed g (State.answer realHooks (.sign c ts msg) s) = PMF.pure (y, s')) : s'.runs[c]? = some (a.left pool ts) := by
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  rw [answer_wave, hc] at h
  simp only [hk, if_pos hts] at h
  rw [show (realHooks : Hooks G _) = plainHooks fun _ => drawWideMask from rfl, fixed_settle g _ _ _ (waved_get ..)] at h
  have e := (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  rw [show s' = (_ : Response G × State G).2 from (congrArg Prod.snd e).symm, ends_ne lt.ne, State.waved]; dsimp only
  rw [List.getElem?_append_left (by simpa using lt), List.getElem?_set_self lt]
theorem waves_left (g : Oracles) (D₀ : Transcript G) (d : Party G → ℕ) (hd : Function.Injective d) (own : Party G → ℕ × OutputShares) (p : Party G → ReadyBatch)
    (ts : List ℕ) (m : Bytes) (hts : ts ≠ [] ∧ ts.Pairwise (· < ·)) (hp : ∀ j, ∀ τ ∈ ts, (p j).image τ ≠ none)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (s : State G), l.Nodup → (∀ j ∈ l, LoadsAt s d own p D₀ j) →
    s.attemptsSpent + l.length * ts.length ≤ G.maxAttempts →
    ∃ xs s', Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.runs.length = s.runs.length + l.length ∧
      (∀ x ∈ s.tags, x ∈ s'.tags) ∧ s'.stored = s.stored ∧
      (∀ j ∈ l, j ∈ D₀.task.parties → (j, waveDg D₀ ts m, (0 : Party G → Vals)) ∈ s'.tags) ∧
      s'.sessions = (l.reverse.map fun j => ((p j).key.keyNo, waveDg D₀ ts m, m, muAt g (p j) m)) ++ s.sessions ∧
      (∀ i, i < s.runs.length → (∀ j ∈ l, i ≠ d j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ k (hk : k < l.length), ∃ a, a.party = l[k] ∧ a.transcript = D₀ ∧ a.own = own l[k] ∧
        s'.runs[s.runs.length + k]? = some (waveRun a (p l[k]) ts m (muAt g (p l[k]) m))) ∧
      s'.attemptsSpent ≤ s.attemptsSpent + l.length * ts.length ∧
      ∀ j ∈ l, LoadsAt s' d own (fun j => { p j with image := fun τ => if τ ∈ ts then none else (p j).image τ }) D₀ j
  | [], s, _, _, _ => ⟨[], s, .nil _, by simp, fun _ h => h, rfl, by simp, by simp, fun _ _ _ => rfl,
      fun k hk => absurd hk (by simp), by simp, nofun⟩
  | j :: l, s, hnd, hl, hmet => by
    obtain ⟨a, ha, hseat, hdg, hown, hkept⟩ := hl j List.mem_cons_self
    have hts' : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, (p j).image τ ≠ none) ∧
        s.attemptsSpent + (if a.transcript.task.IsLeader a.party then ts.length else 0) ≤ G.maxAttempts := by
      refine ⟨hts.1, hts.2, hp j, ?_⟩
      simp only [List.length_cons] at hmet
      split_ifs <;> nlinarith
    obtain ⟨y, s₁, hfix, hlen, htg, -, hrec, -, -, htag, hmet1, hother, hnew⟩ := wave_step g s (d j) a ha (p j) hkept ts m hts'
    have hadd := wave_adds ha hkept hts' hfix
    have hp₁ := Path.single g (after_mem g w s b _ y s₁ hfix)
    have hl₁ : ∀ i ∈ l, LoadsAt s₁ d own p D₀ i := by
      intro i hi
      obtain ⟨a', ha', h1, h2, h3, h4⟩ := hl i (List.mem_cons_of_mem _ hi)
      have hij : d i ≠ d j := fun h => (List.nodup_cons.1 hnd).1 (hd h ▸ hi)
      have hlt : d i < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
      exact ⟨a', by rw [hother _ hij hlt, ha'], h1, h2, h3, h4⟩
    obtain ⟨xs, s', hp, hlen', htg', hrec', htag', hwv', hother', hruns', hsp, hleft⟩ :=
      waves_left g D₀ d hd own p ts m hts hp w b l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by rw [hmet1]; simp only [List.length_cons] at hmet; split_ifs <;> nlinarith)
    refine ⟨_ ++ xs, s', Path.append g hp₁ hp, by rw [hlen', hlen]; simp; omega, fun x hx => htg' x (htg x hx),
      hrec'.trans hrec, fun i hi ho => ?_, by rw [hwv', hadd, hdg]; simp, fun i hi hne => ?_, fun k hk => ?_, ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · have := htg' _ (htag (by rw [hseat, hdg]; exact ho))
        rw [hseat, hdg] at this; exact this
      · exact htag' i hi ho
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · cases k with
      | zero =>
        refine ⟨a, hseat, hdg, hown, ?_⟩
        have hne : ∀ j' ∈ l, s.runs.length ≠ d j' := by
          intro j' hj' h
          obtain ⟨a', ha', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
          have : d j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 ha' with ⟨h, -⟩; exact h
          omega
        rw [Nat.add_zero, hother' s.runs.length (by omega) hne, hnew]
        rfl
      | succ k =>
        obtain ⟨a', h1, h2, h3, h4⟩ := hruns' k (by simpa using hk)
        refine ⟨a', h1, h2, h3, ?_⟩
        rw [show s.runs.length + (k + 1) = s₁.runs.length + k by rw [hlen]; omega]
        exact h4
    · refine hsp.trans ?_
      rw [hmet1, List.length_cons]; split_ifs <;> nlinarith
    · rcases List.mem_cons.1 hi with rfl | hi
      · have lt := (List.getElem?_eq_some_iff.1 ha).1
        refine ⟨a.left (p i) ts, ?_, hseat, hdg, hown, rfl⟩
        rw [hother' (d i) (by omega) fun j' hj' e => (List.nodup_cons.1 hnd).1 (by rw [hd e]; exact hj')]
        exact wave_left ha hkept hts' hfix
      · exact hleft i hi

variable (g : Oracles) (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m mu : Bytes) (γ0 γ1 γ2 : Broadcast G × (Party G → Vals)) {c1 c2 : ℕ → Vals}
theorem early_steps (h1 : fit G.point t.parties t.f γ1.2 = some c1) (h2 : fit G.point t.parties t.f γ2.2 = some c2) (hlive : liveW g t p ts mu c2 ≠ []) :
    ∀ l ∈ [[], [γ0], [γ0, γ1], [γ0, γ1, γ2]], ∃ f k, (walkLogW g (waveQ t i p ts m mu) l).2 = .send f k ∧ ∀ tv, f.step ≠ .accept tv := by
  have hc := hlive
  unfold liveW pickW wOf at hc
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, walkLogW, servedW, waveQ, signing, openBatched, listing,
    openChecked, exchange, fitted, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map, Function.comp_apply, h1, h2, Option.elim, waveLate_pure,
    require, if_pos hc]
  exact ⟨⟨_, _, rfl, nofun⟩, ⟨_, _, rfl, nofun⟩, ⟨_, _, rfl, nofun⟩, _, _, rfl, nofun⟩
theorem wave_w_step : ∃ f k, (walkLogW g (waveQ t i p ts m mu) [γ0]).2 = .send f k ∧ ∃ part, f.step = .w p.A part := by
  simp only [walkLogW, servedW, waveQ, signing, openBatched, exchange, ask, PartySteps.bind_eq, PartySteps.bind, Functor.map, waveLate_pure]
  exact ⟨_, _, rfl, _, rfl⟩
/-- The run has sent its share of b for attempt 0 alone, on the value V, in the phase that began with d. -/
def Top (no : ℕ) (V : Moulin.Fp) (d : Transcript G) (a : OnlineRun G) : Prop := a.own.1 = no ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past ∧
  (∃ e ∈ a.log, ∃ tv, e.1.step = .accept tv) ∧ (∀ e ∈ a.log, ∀ tv, e.1.step = .accept tv → tv 0 = some V ∧ ∀ τ ≠ 0, tv τ = none) ∧
  ∃ e ∈ a.log, ∃ A part, e.1.step = .w A part
theorem wave_five (hH : ∀ y, g (Box.Ora.h y) = Chain.full) (own : Party (trio 1) → ℕ × OutputShares) (p : Party (trio 1) → ReadyBatch)
    (D₀ : Transcript (trio 1)) (m : Bytes) (hold : D₀.task.parties = univ) {no V} (hno : ∀ j, (own j).1 = no)
    (hgo : ∀ j, ∃ c1 c2 c3 : ℕ → Vals,
      fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 1 j).2 = some c1 ∧
      fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 2 j).2 = some c2 ∧
      fit (trio 1).point D₀.task.parties D₀.task.f (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 3 j).2 = some c3 ∧ (c3 0 0).1 = V)
    (w : World (trio 1)) (s : State (trio 1)) (b : Bool) (base : ℕ)
    (hruns : ∀ j : Party (trio 1), ∃ a, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧
      s.runs[base + j.val]? = some (waveRun a (p j) [0] m (muAt g (p j) m)))
    (htags : ∀ j : Party (trio 1), (j, waveDg D₀ [0] m, (0 : Party (trio 1) → Vals)) ∈ s.tags) :
    ∃ xs s', PathN g (w, (s, b)) xs (w, (s', b)) ∧ KeepsW s s' ∧ ∀ j : Party (trio 1), ∃ a, s'.runs[base + j.val]? = some a ∧ Top no V (waveDg D₀ [0] m) a := by
  have hq : ∀ j, EveryL (Calm1L D₀.task) AnyAsk (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).1
  have hk : ∀ j, Kinds (waveKinds D₀.task) (waveQ₀ g p D₀ [0] m j) := fun j => (waveQ_facts D₀.task j (p j) [0] m _).2
  have hst : ∀ j, (∀ n < 4, ∃ f k, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) n j = .send f k ∧ ∀ tv, f.step ≠ .accept tv) ∧
      ∃ f k v, lqW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 j = .send f k ∧ f.step = .accept (gvOf [0] v) ∧ (v 0).1 = V := fun j => by
    obtain ⟨c1, c2, c3, h1, h2, h3, hv⟩ := hgo j
    have hl : liveW g D₀.task (p j) [0] (muAt g (p j) m) c2 ≠ [] := by rw [liveW_zero D₀.task hH]; simp
    have e := early_steps g D₀.task j (p j) [0] m (muAt g (p j) m) (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ h1 h2 hl
    obtain ⟨f₄, k₄, e₄, st⟩ := wave_accept_step g D₀.task j (p j) [0] m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j) _ _ _ h1 h2 hl h3
    rw [liveW_zero D₀.task hH] at st
    refine ⟨fun n hn => ?_, f₄, k₄, _, (lqW_walk ..).trans e₄, st, hv⟩
    rw [lqW_walk]
    interval_cases n <;> exact e _ (by simp [List.range_succ])
  have hcalm := lcalm_ofW D₀.task g (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 4 hq
    (fun n hn j _ => by rw [hold]; exact let ⟨f, k, e, _⟩ := (hst j).1 n hn; ⟨f, k, e⟩)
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
    (waveQ₀ g p D₀ [0] m) rfl (fun j => base + j.val) (fun i _ j _ h => Fin.ext (by simpa using h)) hcalm w b 4 0 s le_rfl h0
  refine ⟨xs, s', hp, hkeep, fun j => ?_⟩
  have hr := hs'.runs j (mem_univ _)
  simp only [notMem_empty, if_false, zero_add] at hr
  obtain ⟨-, ho, hdg⟩ := lrunW_seat g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m) 4 j
  obtain ⟨early, f₄, k₄, v, q₄, st, hv⟩ := hst j
  choose f k hf hn using early
  have lg : (lrunW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m) 4 j).log.map Prod.fst =
      [f₄, f 3 (by omega), f 2 (by omega), f 1 (by omega), f 0 (by omega)] := by
    simp only [lrunW, hf 0 (by omega), hf 1 (by omega), hf 2 (by omega), hf 3 (by omega), q₄, settleRun, List.map_cons, List.map_nil]
  refine ⟨_, hr, by rw [ho]; exact hno j, by rw [hdg, DlW_t], by rw [hdg]; exact ⟨[_, _, _, _], rfl⟩, ?_, fun e he tv h => ?_, ?_⟩
  · obtain ⟨e, he, q⟩ := List.mem_map.1 (lg ▸ List.mem_cons_self)
    exact ⟨e, he, _, by rw [q]; exact st⟩
  · have := lg ▸ List.mem_map_of_mem (f := Prod.fst) he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with q | q | q | q | q <;> rw [q] at h <;> first | exact (hn _ _ _ h).elim | skip
    cases st.symm.trans h
    exact ⟨congrArg some hv, fun τ n => by rw [gvOf, List.idxOf?_eq_none_iff.2 (by simpa using n)]; rfl⟩
  · obtain ⟨f₁, k₁, e₁, part, st₁⟩ := wave_w_step g D₀.task j (p j) [0] m (muAt g (p j) m)
      (heardAtW g D₀.task univ (fun j => (own j).2) (waveQ₀ g p D₀ [0] m) 0 j)
    obtain ⟨q, -⟩ := PartySteps.send.inj ((hf 1 (by omega)).symm.trans ((lqW_walk ..).trans e₁))
    obtain ⟨e, he, q'⟩ := List.mem_map.1 (lg.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) :
      f 1 (by omega) ∈ (lrunW g D₀.task univ (fun j => (own j).2) (fun j => (own j).1) (waveDg D₀ [0] m) (waveQ₀ g p D₀ [0] m) 4 j).log.map Prod.fst)
    exact ⟨e, he, _, _, by rw [q', q]; exact st₁⟩
end MoulinMajority.Witness.More
