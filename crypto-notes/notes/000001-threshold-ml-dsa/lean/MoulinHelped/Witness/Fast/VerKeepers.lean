import MoulinHelped.Witness.Fast.ShortSigns
import MoulinHelped.Witness.Fast.VerKeeper
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem keepers_waveV (hH : ∀ y, g (Ora.h y) = Chain.full) (key : KeyInfo) (A₀ : Mat) (D : Transcript G) (msg : Bytes)
    (c : Party G → ℕ) (a : Party G → OnlineRun G) (pool : Party G → ReadyBatch) (w : World G) (b : Bool) (rx : MoulinMajority.Vals) :
    ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, s.runs[c j]? = some (a j) ∧ (a j).party = j ∧ (a j).transcript = D ∧ (a j).result = some (some (pool j)) ∧
      (pool j).key = key ∧ (pool j).A = A₀ ∧ (pool j).image 0 ≠ none ∧ j ∈ D.task.signers ∧ (a j).own.2 .macKeys = 0 ∧
      (a j).own.2 .part = 0 ∧ (a j).own.2 (.nonce 0) = 0) →
    s.attemptsSpent + l.length ≤ G.maxAttempts → (∀ v ∈ s.fast.pads, v.2 = 0) →
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧
      s'.sessions = l.reverse.map (fun _ => (key.keyNo, firstDg D msg, msg, Hop.eval g (digest hash (key.pk A₀) msg))) ++
        s.sessions ∧
      s.runs.length ≤ s'.runs.length ∧ (∀ i < s.runs.length, (∀ j ∈ l, i ≠ c j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (∀ j ∈ l, (j, firstDg D msg) ∈ s'.fast.marks.map (·.1)) ∧
      (∀ v ∈ s'.fast.pads, v.2 = 0) ∧
      ∀ j ∈ l, ∃ e ∈ s'.runs, e.party = j ∧
        e.transcript = ⟨D.task, ({} : Broadcast G) :: { sum := rx } :: ({} : Broadcast G) :: (firstDg D msg).past⟩ ∧
        e.log.length = 4 ∧ (j, e.transcript) ∈ s'.fast.marks.map (·.1) ∧ e.log.map (·.2.sum) = [0, 0, v3Of g (a j) (pool j) msg, 0] ∧
        e.log.map (·.1) = flightsOf D.task j (pool j) rx ∧ e.own = (a j).own
  | [], s, _, _, _, hpad => ⟨[], s, .nil _, rfl, rfl, rfl, by simp, le_rfl, fun _ _ _ => rfl, fun _ h => h,
      fun _ h => absurd h List.not_mem_nil, hpad, fun _ h => absurd h List.not_mem_nil⟩
  | j :: l, s, hnd, hl, hmet, hpad => by
    obtain ⟨hc, hseat, hdg, hk, hkey, hA, h0, hkeep, hg, hp, hnx⟩ := hl j List.mem_cons_self
    obtain ⟨xs, s₁, hp1, htag, hrec, hrep, hwv, hmet1, hlen, hother, hmk, hmine, hpad1, e, he, hes, hed, hel, hem, hlog, hfl, hown⟩ :=
      keeper_waveV g hH w b s (c j) (a j) hc (pool j) hk msg h0 (by simp only [List.length_cons] at hmet; omega)
        (by rw [hdg]; rw [← hseat] at hkeep; exact hkeep) hg hp hnx rx hpad
    have hfirst : dOf (a j) msg = firstDg D msg := by simp [dOf, shortRun, firstDg, hdg]
    have hl₁ : ∀ j' ∈ l, s₁.runs[c j']? = some (a j') ∧ (a j').party = j' ∧ (a j').transcript = D ∧
        (a j').result = some (some (pool j')) ∧ (pool j').key = key ∧ (pool j').A = A₀ ∧ (pool j').image 0 ≠ none ∧
        j' ∈ D.task.signers ∧ (a j').own.2 .macKeys = 0 ∧ (a j').own.2 .part = 0 ∧ (a j').own.2 (.nonce 0) = 0 := by
      intro j' hj'
      obtain ⟨hc', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have hne : c j' ≠ c j := by
        intro h
        rw [h, hc] at hc'
        have ha : a j = a j' := Option.some.inj hc'
        have hjj : j' = j := by rw [← h1, ← ha, hseat]
        exact (List.nodup_cons.1 hnd).1 (hjj ▸ hj')
      have hlt : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      exact ⟨by rw [hother _ hne hlt, hc'], h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    obtain ⟨ys, s', hp', htag', hrec', hrep', hwv', hlen', hother', hmk', hmine', hpad', hruns'⟩ :=
      keepers_waveV hH key A₀ D msg c a pool w b rx l s₁ (List.nodup_cons.1 hnd).2 hl₁
        (by simp only [List.length_cons] at hmet; omega) hpad1
    have hkeepn : ∀ j' ∈ l, s.runs.length ≠ c j' := by
      intro j' hj' h
      obtain ⟨hc', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      omega
    refine ⟨xs ++ ys, s', path_append g hp1 hp', htag'.trans htag, hrec'.trans hrec, hrep'.trans hrep, ?_,
      by omega, fun i hi hne => ?_, fun m hm => hmk' m (hmk m hm), fun j' hj' => ?_, hpad', fun j' hj' => ?_⟩
    · rw [hwv', hwv, hfirst]
      simp [muOf, hkey, hA]
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 hmine
        exact List.mem_map.2 ⟨m, hmk' m hm, by rw [he, hseat, hfirst]⟩
      · exact hmine' j' hj'
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · refine ⟨e, ?_, by rw [hes, hseat], by rw [hed, hfirst, hdg], hel, ?_, hlog, by rw [hfl, hdg, hseat], hown⟩
        · have := hother' s.runs.length (by omega) hkeepn
          rw [he] at this
          exact List.mem_of_getElem? this
        · obtain ⟨m, hm, hme⟩ := List.mem_map.1 hem
          exact List.mem_map.2 ⟨m, hmk' m hm, by rw [hme, hseat]⟩
      · exact hruns' j' hj'
end MoulinHelped.Fast.Witness
