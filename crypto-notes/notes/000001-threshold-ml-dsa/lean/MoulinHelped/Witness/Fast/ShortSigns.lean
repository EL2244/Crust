import MoulinHelped.Witness.Fast.ShortKeeper
import MoulinHelped.Witness.Specs.WitSpec
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

structure ReadyAt (bad : Bool) (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (K : ℕ) (D : Transcript G) : Prop where
  duo : Duo G
  home : key.committee = 0
  corrupt : if bad then #G.corrupt = 1 ∧ G.corrupt ⊆ (tb key K : Task G).signers else G.corrupt = ∅
  reached : Reached g z
  stored : Stored z 0 key
  ok : (tb key K : Task G).Ok
  hash : ∀ y, g (Ora.h y) = Chain.full
  met : z.2.1.attemptsSpent + 2 ≤ G.maxAttempts
  dg : D.task = tb key K
  runs : ∀ j ∈ (tb key K : Task G).signers \ G.corrupt, ∃ (i : ℕ) (a : OnlineRun G) (pool : ReadyBatch), z.2.1.runs[i]? = some a ∧ a.party = j ∧ a.transcript = D ∧
    a.result = some (some pool) ∧ pool.key = key ∧ pool.image 0 ≠ none
def DuoReady (bad : Bool) : Prop := ∃ G g z key K D, ReadyAt bad G g z key K D

def firstDg (D : Transcript G) (msg : Bytes) : Transcript G := ⟨D.task, { request := ([0], msg), fast := true } :: D.past⟩

theorem keepers_wave (hH : ∀ y, g (Ora.h y) = Chain.full) (key : KeyInfo) (D : Transcript G) (msg : Bytes) (c : Party G → ℕ)
    (w : World G) (b : Bool) : ∀ (l : List (Party G)) (s : State G), l.Nodup →
    (∀ j ∈ l, ∃ (a : OnlineRun G) (pool : ReadyBatch), s.runs[c j]? = some a ∧ a.party = j ∧ a.transcript = D ∧ a.result = some (some pool) ∧ pool.key = key ∧
      pool.image 0 ≠ none ∧ j ∈ D.task.signers) →
    s.attemptsSpent + l.length ≤ G.maxAttempts →
    ∃ xs s', Witness.Path Task.plan g (w, (s, b)) xs (w, (s', b)) ∧ s'.tags = s.tags ∧ s'.stored = s.stored ∧
      s'.reports = s.reports ∧ (∀ y ∈ s.sessions, y ∈ s'.sessions) ∧ (l ≠ [] → ∃ mu, (key.keyNo, firstDg D msg, msg, mu) ∈ s'.sessions) ∧
      s.runs.length ≤ s'.runs.length ∧ (∀ i < s.runs.length, (∀ j ∈ l, i ≠ c j) → s'.runs[i]? = s.runs[i]?) ∧
      (∀ m ∈ s.fast.marks, m ∈ s'.fast.marks) ∧ (∀ j ∈ l, (j, firstDg D msg) ∈ s'.fast.marks.map (·.1)) ∧
      ∀ j ∈ l, ∃ e ∈ s'.runs, e.party = j ∧ e.transcript.task = D.task ∧ (firstDg D msg).past <:+ e.transcript.past ∧ e.log.length = 4 ∧
        (j, e.transcript) ∈ s'.fast.marks.map (·.1)
  | [], s, _, _, _ => ⟨[], s, .nil _, rfl, rfl, rfl, fun _ h => h, fun h => absurd rfl h, le_rfl, fun _ _ _ => rfl,
      fun _ h => h, fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩
  | j :: l, s, hnd, hl, hmet => by
    obtain ⟨a, pool, hc, hseat, hdg, hk, hkey, h0, hkeep⟩ := hl j List.mem_cons_self
    have hcl : c j < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc with ⟨h, -⟩; exact h
    obtain ⟨xs, s₁, hp, htag, hrec, hrep, hwv, hmet1, hlen, hother, hmk, hmine, e, he, hes, het, hep, hel, hem⟩ :=
      keeper_wave g hH w b s (c j) a hc pool hk msg h0 (by simp only [List.length_cons] at hmet; omega)
        (by rw [hdg]; rw [← hseat] at hkeep; exact hkeep)
    have hfirst : dOf a msg = firstDg D msg := by simp [dOf, shortRun, firstDg, hdg]
    have hl₁ : ∀ j' ∈ l, ∃ (a : OnlineRun G) (pool : ReadyBatch), s₁.runs[c j']? = some a ∧ a.party = j' ∧ a.transcript = D ∧ a.result = some (some pool) ∧
        pool.key = key ∧ pool.image 0 ≠ none ∧ j' ∈ D.task.signers := by
      intro j' hj'
      obtain ⟨a', pool', hc', h1, h2, h3, h4, h5, h6⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have hne : c j' ≠ c j := by
        intro h
        rw [h, hc] at hc'
        have ha : a = a' := Option.some.inj hc'
        have hjj : j' = j := by rw [← h1, ← ha, hseat]
        exact (List.nodup_cons.1 hnd).1 (hjj ▸ hj')
      have hlt : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      exact ⟨a', pool', by rw [hother _ hne hlt, hc'], h1, h2, h3, h4, h5, h6⟩
    obtain ⟨ys, s', hp', htag', hrec', hrep', hwv', -, hlen', hother', hmk', hmine', hruns'⟩ :=
      keepers_wave hH key D msg c w b l s₁ (List.nodup_cons.1 hnd).2 hl₁ (by simp only [List.length_cons] at hmet; omega)
    have hkeepn : ∀ j' ∈ l, s.runs.length ≠ c j' := by
      intro j' hj' h
      obtain ⟨a', -, hc', -⟩ := hl j' (List.mem_cons_of_mem _ hj')
      have : c j' < s.runs.length := by rcases List.getElem?_eq_some_iff.1 hc' with ⟨h, -⟩; exact h
      omega
    refine ⟨xs ++ ys, s', path_append g hp hp', htag'.trans htag, hrec'.trans hrec, hrep'.trans hrep,
      fun y hy => hwv' y (by rw [hwv]; exact List.mem_cons_of_mem _ hy), fun _ => ⟨muOf g pool msg, hwv' _ ?_⟩,
      by omega, fun i hi hne => ?_, fun m hm => hmk' m (hmk m hm), fun j' hj' => ?_, fun j' hj' => ?_⟩
    · rw [hwv, ← hkey, ← hfirst]; exact List.mem_cons_self
    · rw [hother' i (by omega) fun j' hj' => hne j' (List.mem_cons_of_mem _ hj'), hother i (hne j List.mem_cons_self) hi]
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 hmine
        exact List.mem_map.2 ⟨m, hmk' m hm, by rw [he, hseat, hfirst]⟩
      · exact hmine' j' hj'
    · rcases List.mem_cons.1 hj' with rfl | hj'
      · refine ⟨e, ?_, by rw [hes, hseat], by rw [het, hdg], by rw [← hfirst]; exact hep, hel, ?_⟩
        · have := hother' s.runs.length (by omega) hkeepn
          rw [he] at this
          exact List.mem_of_getElem? this
        · obtain ⟨m, hm, hme⟩ := List.mem_map.1 hem
          exact List.mem_map.2 ⟨m, hmk' m hm, by rw [hme, hseat]⟩
      · exact hruns' j' hj'

theorem short_signs_of {bad : Bool} (h : DuoReady bad) : ShortSigns bad := by
  obtain ⟨G, g, ⟨w, s, b⟩, key, K, D, hr⟩ := h
  choose! c a pool hc hseat hdg hk hkey h0 using hr.runs
  obtain ⟨msg, hmsg⟩ := Infinite.exists_notMem_finset ((s.tags.map fun τ => (τ.2.1.past.headD {}).request.2).toFinset)
  have hkc := Task.Ok.keepers_card (S := G.members key.committee) (key := key) (K := ⟨K, 0, 0, {1, 2}⟩) hr.duo.1 hr.ok
  have hH : ((tb key K : Task G).signers \ G.corrupt).card ≤ 2 := (card_le_card sdiff_subset).trans (by
    show #(Task.batch (G.members key.committee) key ⟨K, 0, 0, {1, 2}⟩ : Task G).signers ≤ 2
    rw [hkc, hr.home, hr.duo.2.2.2.1])
  have hne : ((tb key K : Task G).signers \ G.corrupt).sort (· ≤ ·) ≠ [] := by
    obtain ⟨j, hj⟩ := Task.Ok.honest_keeper hr.duo.1 hr.ok
    exact List.ne_nil_of_mem ((mem_sort _).2 hj)
  obtain ⟨xs, s', hp, htag, hrec, -, -, hwv, -, -, -, hmarks, hruns⟩ := keepers_wave g hr.hash key D msg c w b
    (((tb key K : Task G).signers \ G.corrupt).sort (· ≤ ·)) s (sort_nodup _ _) (fun j hj => by
      have hj' := (mem_sort _).1 hj
      exact ⟨a j hj', pool j hj', hc j hj', hseat j hj', hdg j hj', hk j hj', hkey j hj', h0 j hj', by
        rw [hr.dg]; exact (mem_sdiff.1 hj').1⟩)
    (by rw [length_sort]; have := hr.met; simp only at this; omega)
  obtain ⟨mu, hmu⟩ := hwv hne
  obtain ⟨ys, hys⟩ := hr.reached
  refine ⟨G, g, (w, (s', b)), key, K, hr.duo, hr.home, hr.corrupt, ⟨ys ++ xs, path_append g hys hp⟩,
    fun j hj => ?_, hr.ok, (key.keyNo, firstDg D msg, msg, mu), hmu, rfl, hr.dg, ⟨_, rfl, rfl⟩, fun j hj => ?_,
    fun τ hτ he => ?_, fun j hj => ?_⟩
  · obtain ⟨v, hv⟩ := hr.stored j hj
    exact ⟨v, by rw [show (w, (s', b)).2.1.stored = s.stored from hrec]; exact hv⟩
  · exact .inr (hmarks j ((mem_sort _).2 (by rw [← hr.dg]; exact hj)))
  · rw [show (w, (s', b)).2.1.tags = s.tags from htag] at hτ
    exact hmsg (List.mem_toFinset.2 (List.mem_map.2 ⟨τ, hτ, by rw [he]; rfl⟩))
  · obtain ⟨e, he, h1, h2, h3, h4, h5⟩ := hruns j ((mem_sort _).2 hj)
    exact ⟨e, he, h1, h2, h3, h4, h5⟩
end MoulinHelped.Fast.Witness
