import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartStep
import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1Opens
import Refine.MoulinMajorityFull.Proof.ClaimKeepsWordTie
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem runNamed_grows {os os' : OnState G} {d d' : Hosts G} (hg : Grows os os') (hdd : d'.disk = d.disk)
    {r : RunOf G} (hc : r.c < os.1.1.links.length) (h : RunNamed os d r) : RunNamed os' d' r := by
  have hl : os'.1.1.links[r.c]? = os.1.1.links[r.c]? := by
    rw [List.getElem?_eq_getElem hc]; exact hg.linksAt _ _ (List.getElem?_eq_getElem hc)
  obtain ⟨h1, h4, hrep⟩ := h
  refine ⟨h1, fun hk l hl' => ?_, fun hR => ?_⟩
  · rw [hl] at hl'
    obtain ⟨S, key, ρ, e1, y, hy, e2, e3⟩ := h4 hk l hl'
    exact ⟨S, key, ρ, e1, y, by rw [hg.recs]; exact hy, e2, e3⟩
  · obtain ⟨key, keys, ⟨l, e, a, k', h1', h2', h3', h4', h5'⟩, hr, hd, ho⟩ := hrep hR
    refine ⟨key, keys, ⟨l, e, a, k', by rw [hl]; exact h1', h2', by rw [hg.late]; exact h3', h4', h5'⟩,
      by rw [hg.recs]; exact hr, by rw [hdd]; exact hd, fun u => ?_⟩
    obtain ⟨y, hy, e1, e2⟩ := ho u
    exact ⟨y, by rw [hg.recs]; exact hy, e1, e2⟩

theorem runNamed_new {os : OnState G} {d : Hosts G} {r : RunOf G} (hf : r.round = 1)
    (h1 : r.kind = 1 → r.origin = [])
    (h4 : r.kind = 4 → ∀ l, os.1.1.links[r.c]? = some l →
      ∃ S key ρ, l.task = .reshare S key ρ ∧ ∃ y ∈ os.1.1.stored, y.2.1 = r.origin ∧ y.2.2.1 = key) :
    RunNamed os d r := by
  refine ⟨h1, h4, fun hR => ?_⟩
  exfalso
  obtain ⟨-, e⟩ := hR
  rw [hf] at e; unfold storesAt at e; split_ifs at e <;> omega

theorem belowTied_start {k : Kit G} {s s' : St G} {os os' : OnState G} {st : State G} {wpk : Party G → Bytes}
    (hB : BelowTied k s os st wpk) (hg : Grows os os') (a : PrepRun G)
    (hruns : os'.1.2.2.1.runs = os.1.2.2.1.runs ++ [a])
    (hlead : a.transcript.task.IsLeader a.party → (a.transcript.task.cap.1 = 0 → s.keysLed + 1 ≤ s'.keysLed) ∧ (a.transcript.task.cap.1 = 2 → s.resharingsLed + 1 ≤ s'.resharingsLed))
    (hlinks : s'.links = s.links + 1) (hkl : s.keysLed ≤ s'.keysLed) (hhl : s.resharingsLed ≤ s'.resharingsLed)
    (hring : os'.2.2.2.length ≤ os.2.2.2.length + 256 * (s'.keygen - s.keygen)) (hkey : s.keygen ≤ s'.keygen)
    (hm : 256 * s'.keygen ≤ k.m) (hpk : os'.2.1.pk = os.2.1.pk) : BelowTied k s' os' st wpk := by
  refine ⟨?_, fun c => ?_, fun y hy => ?_, ⟨?_, hm⟩, by rw [hpk]; exact hB.pk⟩
  · rw [hruns, List.length_append, hlinks]; have := hB.runs; simp; omega
  · rw [hruns, List.countP_append]
    have hb := hB.leads c
    by_cases hc : a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c
    · have e1 : ([a].countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) = 1 := by simp [hc]
      rw [e1]
      obtain ⟨l1, l2⟩ := hlead hc.1
      split_ifs at hb ⊢ with h0 h2
      · have := l1 (hc.2.trans h0); omega
      · have := l2 (hc.2.trans h2); omega
      · rw [hlinks]; omega
    · have e1 : ([a].countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) = 0 := by simp [hc]
      rw [e1, Nat.add_zero]
      split_ifs at hb ⊢ <;> omega
  · have hy' : y ∈ os.1.1.stored := by rw [← hg.recs]; exact hy
    exact hB.recs y hy'
  · have := hB.ring.1
    have h2 : 256 * s.keygen + 256 * (s'.keygen - s.keygen) = 256 * s'.keygen := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hkey]
    omega

theorem links_back {os os' : OnState G} (hg : Grows os os') {c : ℕ} (hc : c < os.1.1.links.length) {l : Link G}
    (hl : os'.1.1.links[c]? = some l) : os.1.1.links[c]? = some l := by
  rw [hg.linksAt _ _ (List.getElem?_eq_getElem hc)] at hl
  rw [List.getElem?_eq_getElem hc]; exact hl

theorem task_reshare_rec {X : Tables} {ws : Wires G} {j : Party G} {dd : Bytes} {parts : List Bytes} {task : MoulinMajority.Task G}
    {keys : Party G → ℕ} (hT : testsOf X ws j dd = some (parts, task, keys)) {x : TaskOf} (hx : readTask dd = some x)
    (hk : x.kind = 3) : ∃ S key ρ, task = .reshare S key ρ ∧ ∃ y ∈ ws.stored, y.2.1 = x.keyShare ∧ y.2.2.1 = key := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, -, hcase⟩ := testsOf_some hT
  rw [readTask, hdec] at hx
  simp only [Option.bind_some, List.getD_cons_succ, List.getD_cons_zero] at hx
  have hxk : x.kind = kd.val ∧ x.keyShare = nm := by
    split_ifs at hx <;> (obtain rfl := Option.some_inj.mp hx; exact ⟨rfl, rfl⟩)
  obtain ⟨hk', hr'⟩ := hxk
  rw [hk'] at hk; rw [hr']
  rcases hcase with ⟨h1, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h1, -⟩ | ⟨new', y', x', ρ', -, -, hheld, -, -, -, -, ht', -⟩
  · omega
  · omega
  · omega
  · refine ⟨_, x'.2.2.1, ρ', ht', x', List.mem_of_find?_eq_some hheld, ?_, rfl⟩
    have := List.find?_some hheld
    simp only [decide_eq_true_eq] at this
    exact this.1

section
variable {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem start_leads (d : Drawn) (n : ℕ) (hist : List Point) (w : World (partyQ (G := G) pq) (Tables.of k r d))
    (t : Beside k N fin out last) (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (new : Bool)
    (dd : Bytes) {j : Party G} {parts : List Bytes} {task : MoulinMajority.Task G} {keys : Party G → ℕ}
    (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok) (hhost : k.host j = h)
    (hnew : new = true → j ∈ task.receivers) (hL : task.IsLeader j) :
    (task.cap.1 = 0 → new = false ∧ taskKind dd = [1] ∧ t.st.Leads k dd h) ∧
      (task.cap.1 = 2 → new = false ∧ taskKind dd = [3] ∧ t.st.Leads k dd h) := by
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
  obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
  have hem : e ∈ t.st.committees := by rw [← ht.wire.committees]; exact List.mem_of_find?_eq_some hfe
  have he2 : e.2.2 = ros := by simpa using List.find?_some hfe
  have hjoC : j ∈ task.parties \ G.corrupt := Finset.mem_of_min hL
  have hjo : j ∈ task.parties := (Finset.mem_sdiff.1 hjoC).1
  have hnf : new = false := by
    cases new
    · rfl
    · exact absurd ((Finset.mem_sort _).2 (hnew rfl)) (t1o_olds_news hok j ((Finset.mem_sort _).2 hjo))
  have hmemOn : ∀ {i' : Party G} {ρ₀ : ℕ}, i' ∈ G.members ρ₀ → G.committee i' = ρ₀ := fun {i' ρ₀} h0 => by
    exact (Finset.mem_filter.1 h0).2
  have honOf : ∀ {i' : Party G}, G.committee i' = ρ → i' ∈ G.members ρ := fun {i'} h0 => by
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
  have hlistsOf : ∀ j', w.Lists dd j' → j' ∈ (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i)) := by
    rintro j' ⟨p, hp, x, hx, hx1, hx2, hx3⟩
    rw [hdec] at hp
    obtain rfl := Option.some_inj.1 hp
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hx1 hx3
    rw [← ht.committees.world] at hx
    obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
    have hxe : x' = e := ht.committees.inj x' hx' e hem (by rw [ht.committees.hashes x' hx', he2]; exact hx1)
    subst hxe
    refine Finset.mem_filter.2 ⟨honOf (by rw [hx2, he1]), ?_⟩
    simpa using hx3
  have hlists : ∀ j', j' ∈ (G.members ρ).filter (fun i => sts.tail.contains (.ofNat 256 (G.point i))) → w.Lists dd j' := by
    intro j' hj'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj'
    refine ⟨_, hdec, (e.1, e.2.1), ?_, ?_, ?_, ?_⟩
    · rw [← ht.committees.world]; exact List.mem_map.2 ⟨e, hem, rfl⟩
    · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [← he2, ht.committees.hashes e hem]
    · rw [hmemOn h1, he1]
    · simpa using h2
  have hleadsS : ∀ (hS : task.parties = (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i))), t.st.Leads k dd h := by
    intro hS
    refine ⟨j, hhost, (Finset.mem_sdiff.1 hjoC).2, (lists_iff ht.committees dd j).1 (hlists j (hS ▸ hjo)), fun j' hl hc => ?_⟩
    have hm : j' ∈ task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨hS ▸ hlistsOf j' ((lists_iff ht.committees dd j').2 hl), hc⟩
    have := Finset.min_le hm
    rw [hL] at this
    exact WithTop.coe_le_coe.1 this
  subst hnf
  rcases hcase with ⟨hk1, -, -, -, hS, -, htask, -⟩ | ⟨y, x, hk2, -, -, -, -, htask, -⟩ |
    ⟨slots, w', y, x, -, -, -, -, -, -, htask, -⟩ |
    ⟨nw, y, x, ρ', hk3, -, -, -, -, -, -, htask, -⟩
  · subst htask
    have hkind : taskKind dd = [1] := by
      simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
      congr 1; exact Fin.ext hk1
    exact ⟨fun _ => ⟨rfl, hkind, hleadsS hS.symm⟩, fun h2 => by simp [Task.cap] at h2⟩
  · subst htask
    exact ⟨fun h0 => by simp [Task.cap] at h0, fun h2 => by simp [Task.cap] at h2⟩
  · subst htask
    exact ⟨fun h0 => by simp [Task.cap] at h0, fun h2 => by simp [Task.cap] at h2⟩
  · subst htask
    have hkind : taskKind dd = [3] := by
      simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
      congr 1; exact Fin.ext hk3
    exact ⟨fun h0 => by simp [Task.cap] at h0, fun _ => ⟨rfl, hkind, hleadsS rfl⟩⟩
end

theorem openTargets_batch (S : Finset (Party G)) (key : KeyInfo) (K : Size) (j : Party G) : openTargets (.batch S key K) j = [] := by
  rcases K with ⟨K, _ | k, w⟩ <;> simp [openTargets, Link.fields, Task.rounds, Field.targets]

theorem below_started {k : Kit G} {s s1 : St G} {os os' : OnState G} {st : State G} {wpk : Party G → Bytes}
    (hB : BelowTied k s os st wpk) (hg : Grows os os') (hG : G.Ok) {task : MoulinMajority.Task G} {j : Party G} (hok : task.Ok)
    (hruns : os'.1.2.2.1.runs = os.1.2.2.1.runs ++ [firstRun task j])
    (hringL : ∃ L, os'.2.2.2 = os.2.2.2 ++ L ∧ L.length = ((openTargets task j).filter (· ∉ G.corrupt)).length)
    (hpk : os'.2.1.pk = os.2.1.pk) (hlinks : s1.links = s.links + 1)
    (hlead : task.IsLeader j → (task.cap.1 = 0 → s.keysLed + 1 ≤ s1.keysLed) ∧ (task.cap.1 = 2 → s.resharingsLed + 1 ≤ s1.resharingsLed))
    (hkl : s.keysLed ≤ s1.keysLed) (hhl : s.resharingsLed ≤ s1.resharingsLed)
    (hkey : s1.keygen = s.keygen + 1 ∨ s1.keygen = s.keygen ∧ ∃ S key K, task = .batch S key K)
    (hm : 256 * s1.keygen ≤ k.m) : BelowTied k s1 os' st wpk := by
  obtain ⟨L, hL1, hL2⟩ := hringL
  have hLlen : L.length ≤ 256 := by
    rw [hL2]
    have h1 := List.length_filter_le (· ∉ G.corrupt) (openTargets task j)
    have h2 := openTargets_length task j (t1o_olds_news hok)
    have h3 := t1o_olds_le hG hok
    have h4 := t1o_news_le hG task
    simp only [decide_not] at h1 ⊢
    omega
  refine belowTied_start hB hg (firstRun task j) hruns (fun hl => hlead hl) hlinks hkl hhl ?_ ?_ hm hpk
  · rw [hL1, List.length_append]
    rcases hkey with e | ⟨e, S, key, K, rfl⟩
    · rw [e]; simp; omega
    · rw [hL2, openTargets_batch]; simp [e]
  · rcases hkey with e | ⟨e, -⟩ <;> omega

theorem newLink_reshare {os os' : OnState G} (hg : Grows os os') {X : Tables} {j : Party G} {dd : Bytes} {parts : List Bytes}
    {task : MoulinMajority.Task G} {keys : Party G → ℕ} (hT : testsOf X os.1.1 j dd = some (parts, task, keys))
    (hlink : ∃ l, os'.1.1.links[os.1.1.links.length]? = some l ∧ l.task = task) {x : TaskOf} (hx : readTask dd = some x)
    (hk : x.kind = 3) :
    ∀ l, os'.1.1.links[os.1.1.links.length]? = some l →
      ∃ S key ρ, l.task = .reshare S key ρ ∧ ∃ y ∈ os'.1.1.stored, y.2.1 = x.keyShare ∧ y.2.2.1 = key := by
  intro l hl
  obtain ⟨l0, hl0, ht0⟩ := hlink
  rw [hl0] at hl; obtain rfl := Option.some_inj.mp hl
  obtain ⟨S, key, ρ, htask, y, hy, e1, e2⟩ := task_reshare_rec hT hx hk
  exact ⟨S, key, ρ, ht0.trans htask, y, by rw [hg.recs]; exact hy, e1, e2⟩
end Refine.MoulinMajorityFull
