import Refine.MoulinMajorityFull.Proof.ClaimKeepsStartT1
import Refine.MoulinMajorityFull.Proof.StartOpenRest
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Finset
variable {G : Setup} {α β B W : Type}
variable (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
  (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (pq : QParts B W) (r : Rest)

theorem t1o_targets_batch (S : Finset (Party G)) (key : KeyInfo) (K : Size) (j : Party G) : openTargets (.batch S key K) j = [] := by
  rcases K with ⟨K, _ | c, w⟩ <;> simp [openTargets, Link.fields, Task.rounds, Field.senders, Field.targets]
theorem openTargets_length (t : MoulinMajority.Task G) (j : Party G) (hdisj : ∀ i ∈ t.partyList, i ∉ t.receiverList) :
    (openTargets t j).length ≤ t.partyList.length + t.receiverList.length := by
  cases t with
  | keygen ρ =>
    simp only [openTargets, Link.fields, Task.rounds, List.getD, List.cons_append, List.getElem?_cons_zero, Option.getD_some,
      if_true]
    simp only [List.filter_cons, List.filter_nil, Field.senders]
    split_ifs <;> simp only [Field.targets, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.length_append, List.length_nil, List.length_erase] <;> (try split_ifs) <;> omega
  | batch S key K => simp [t1o_targets_batch]
  | reshare S key ρ =>
    by_cases hS : j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).partyList
    · have hN : j ∉ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList := hdisj j hS
      simp [openTargets, Link.fields, Task.rounds, Field.senders, Field.targets, hS, hN, List.length_erase]
    · by_cases hN : j ∈ (Task.reshare S key ρ : MoulinMajority.Task G).receiverList
      · simp [openTargets, Link.fields, Task.rounds, Field.senders, Field.targets, hS, hN, List.length_erase]
      · simp [openTargets, Link.fields, Task.rounds, Field.senders, Field.targets, hS, hN]

theorem openTargets_sub (t : MoulinMajority.Task G) (j : Party G) : ∀ i ∈ openTargets t j, i ∈ t.partyList ++ t.receiverList := by
  intro i hi
  cases t with
  | keygen ρ =>
    simp only [openTargets, Link.fields, Task.rounds, List.getD, List.cons_append, List.getElem?_cons_zero, Option.getD_some,
      if_true, List.filter_cons, List.filter_nil, Field.senders] at hi
    split_ifs at hi <;> simp only [Field.targets, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] at hi <;>
      first | exact List.mem_append.2 (Or.inl (List.mem_of_mem_erase hi)) | simp at hi
  | batch S key K => simp [t1o_targets_batch] at hi
  | reshare S key ρ =>
    simp only [openTargets, Link.fields, Task.rounds, List.getD, List.cons_append, List.getElem?_cons_zero, Option.getD_some,
      if_true, List.filter_cons, List.filter_nil, Field.senders] at hi
    split_ifs at hi <;> simp only [Field.targets, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.mem_append] at hi <;>
      first
      | exact List.mem_append.2 (Or.inr (List.mem_of_mem_erase hi))
      | exact List.mem_of_mem_erase hi
      | (rcases hi with hi | hi <;> first | exact List.mem_append.2 (Or.inr (List.mem_of_mem_erase hi)) | exact List.mem_of_mem_erase hi)
      | simp at hi

theorem lookup_of_mem' {β' : Type} {l : List (ℕ × β')} {a : ℕ} {b : β'} (h : (a, b) ∈ l) :
    ∃ b', l.lookup a = some b' ∧ (a, b') ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨x1, x2⟩ := x
    by_cases e : a = x1
    · subst e; exact ⟨x2, by simp [List.lookup], List.mem_cons_self⟩
    · have h' : (a, b) ∈ l := by
        rcases List.mem_cons.1 h with h0 | h0
        · exact absurd (congrArg Prod.fst h0) e
        · exact h0
      obtain ⟨b', hb, hm⟩ := ih h'
      refine ⟨b', ?_, List.mem_cons_of_mem _ hm⟩
      simp only [List.lookup]
      have : (a == x1) = false := by simp [e]
      rw [this]; exact hb

theorem share_batch (s : State G) (S : Finset (Party G)) (key : KeyInfo) (K : Size) (j : Party G)
    (h : j ∈ S → ∃ z ∈ s.stored, z.1 = j ∧ z.2.1 = key) : (s.share (.batch S key K) j).isSome := by
  show (if j ∈ S then ((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)) else some 0).isSome
  by_cases hj : j ∈ S
  · rw [if_pos hj, Option.isSome_map]
    obtain ⟨z, hz, h1, h2⟩ := h hj
    exact List.find?_isSome.2 ⟨z, hz, by simp [h1, h2]⟩
  · rw [if_neg hj]; rfl
theorem share_reshare (s : State G) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (j : Party G)
    (h : j ∈ S → ∃ z ∈ s.stored, z.1 = j ∧ z.2.1 = key) : (s.share (.reshare S key ρ) j).isSome := by
  show (if j ∈ S then ((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)) else some 0).isSome
  by_cases hj : j ∈ S
  · rw [if_pos hj, Option.isSome_map]
    obtain ⟨z, hz, h1, h2⟩ := h hj
    exact List.find?_isSome.2 ⟨z, hz, by simp [h1, h2]⟩
  · rw [if_neg hj]; rfl

theorem t1o_olds_le (hG : G.Ok) {t : MoulinMajority.Task G} (hok : t.Ok) : t.partyList.length ≤ 128 := by
  simp only [Task.partyList, Finset.length_sort]
  exact (Finset.card_le_card hok.1).trans (card_on_le hG _)
theorem t1o_news_le (hG : G.Ok) (t : MoulinMajority.Task G) : t.receiverList.length ≤ 128 := by
  cases t <;> simp [Task.receiverList, Task.receivers, card_on_le hG]
theorem t1o_olds_news {t : MoulinMajority.Task G} (hok : t.Ok) : ∀ i ∈ t.partyList, i ∉ t.receiverList := by
  cases t with
  | keygen ρ => intro i _ hn; simp [Task.receiverList, Task.receivers] at hn
  | batch S key K => intro i _ hn; simp [Task.receiverList, Task.receivers] at hn
  | reshare S key ρ =>
    intro i hi hn
    simp only [Task.partyList, Task.receiverList, Task.receivers, Task.parties, Finset.mem_sort] at hi hn
    have h1 := hok.1 hi
    have e1 : G.committee i = key.committee := by
      first
      | exact (Finset.mem_filter.1 h1).2
      | simpa [Task.committee, Setup.members, Finset.mem_filter_univ] using h1
      | (simp only [Task.committee, Setup.members] at h1; exact Finset.mem_setOf.1 h1)
    have e2 : G.committee i = ρ := by
      first
      | exact (Finset.mem_filter.1 hn).2
      | simpa [Setup.members, Finset.mem_filter_univ] using hn
      | (simp only [Setup.members] at hn; exact Finset.mem_setOf.1 hn)
    exact hok.2.2.2.1 (e2.symm.trans e1)
theorem t1o_attempts_le {t : MoulinMajority.Task G} (hok : t.Ok) : t.attempts ≤ 32 := by
  cases t with
  | keygen ρ => simp [Task.attempts]
  | batch S key K => exact hok.2.2.2.2.1
  | reshare S key ρ => simp [Task.attempts]

theorem t1o_cands_le {t : MoulinMajority.Task G} (hok : t.Ok) : t.candidates ≤ 64 := by
  have := t1o_attempts_le hok
  unfold Task.candidates Task.audits; split_ifs <;> omega

theorem admit_opens' {M} (hG : G.Ok) (hR : Reach k M) (d : Drawn) (n : ℕ) (hn : n < M) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (new : Bool) (dd : Bytes)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) {j : Party G} {parts : List Bytes} {task : MoulinMajority.Task G}
    {keys : Party G → ℕ} (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hjin : j ∈ (task.parties ∪ task.receivers) \ G.corrupt) (hhost : k.host j = h) (hnew : new = true → j ∈ task.receivers)
    (hk : ∀ i, k.host (k.host i) = k.host i)
    (hruns : t.below.1.2.2.1.runs.length ≤ t.st.links)
    (hleads : ∀ c, (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = c) ≤
      if c = 0 then t.st.keysLed else if c = 2 then t.st.resharingsLed else t.st.links)
    (hrecs : ∀ y ∈ t.wires.stored, ∃ z ∈ t.state.stored, z.1 = y.1 ∧ z.2.1 = y.2.2.1)
    (hring : t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m)
    (hpk : t.below.2.1.pk = w.pk) :
    ∀ dty : Duty G, (∀ i ∈ openTargets task j, dty.hostKey i = committeeKey t.wires i) →
      (∀ i ∈ task.partyList ++ task.receiverList, i ≠ j → j ∈ task.parties → i ∈ task.parties → (∀ ρ, task ≠ .keygen ρ) →
        t.below.2.1.pairs.getD (keys i) [] = dty.keys i ∧ keys i < t.below.2.1.pairs.length) →
      OpensAt k t.below j task keys dty := by
  intro dty hkey hkeys
  have hnb : t.below.1.2.2.1.runs.length < G.maxRuns := by
    have h1 := ht.count.2.1
    have h2 := hR.1
    unfold sent at h2
    omega
  have hlen := openTargets_length task j (t1o_olds_news hok)
  have hol := t1o_olds_le hG hok
  have hnl := t1o_news_le hG task
  refine ⟨⟨hok, hjin, hnb, ?_, ?_⟩, hkey, ?_, ?_, ?_, hkeys⟩
  ·
    obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
    rcases hcase with ⟨-, -, -, -, -, -, htask, -⟩ | ⟨y, x, -, -, hheld, -, -, htask, -⟩ |
      ⟨sl, wk, y, x, -, -, -, hheld, -, -, htask, -⟩ |
      ⟨nw, y, x, ρ', -, -, hheld, -, -, -, -, htask, -⟩
    · subst htask; simp [State.share]
    · subst htask
      have hx := List.find?_some hheld
      simp only [decide_eq_true_eq] at hx
      obtain ⟨z, hz, hz1, hz2⟩ := hrecs x (List.mem_of_find?_eq_some hheld)
      exact share_batch _ _ _ _ j (fun hjS => ⟨z, hz, hz1.trans (hx.2.2 hjS), hz2⟩)
    · subst htask
      have hx := List.find?_some hheld
      simp only [decide_eq_true_eq] at hx
      obtain ⟨z, hz, hz1, hz2⟩ := hrecs x (List.mem_of_find?_eq_some hheld)
      exact share_batch _ _ _ _ j (fun hjS => ⟨z, hz, hz1.trans (hx.2.2 hjS), hz2⟩)
    · subst htask
      have hx := List.find?_some hheld
      simp only [decide_eq_true_eq] at hx
      obtain ⟨z, hz, hz1, hz2⟩ := hrecs x (List.mem_of_find?_eq_some hheld)
      exact share_reshare _ _ _ _ j (fun hjS => ⟨z, hz, hz1.trans (hx.2.2 hjS), hz2⟩)
  ·
    intro hL
    obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
    obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
    have hem : e ∈ t.st.committees := by rw [← ht.wire.committees]; exact List.mem_of_find?_eq_some hfe
    have he2 : e.2.2 = ros := by simpa using List.find?_some hfe
    have hjoC : j ∈ task.parties \ G.corrupt := Finset.mem_of_min hL
    have hjo : j ∈ task.parties := (Finset.mem_sdiff.1 hjoC).1
    have hnf : new = false := by
      cases new
      · rfl
      · exact absurd ((Finset.mem_sort _).2 (hnew rfl))
          (t1o_olds_news hok j ((Finset.mem_sort _).2 hjo))
    subst hnf
    have hcaps := hpass.2.2.2.2.2.2.2 dd (Or.inl rfl)
    have hmemOn : ∀ {i' : Party G} {ρ₀ : ℕ}, i' ∈ G.members ρ₀ → G.committee i' = ρ₀ := fun {i' ρ₀} h0 => by
      first
      | exact (Finset.mem_filter.1 h0).2
      | simpa [Setup.members, Finset.mem_filter_univ] using h0
    have honOf : ∀ {i' : Party G}, G.committee i' = ρ → i' ∈ G.members ρ := fun {i'} h0 => by
      first
      | exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
      | simp [Setup.members, h0]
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
    have hleadsW : ∀ (hS : task.parties = (G.members ρ).filter fun i => sts.tail.contains (.ofNat 256 (G.point i))), w.Leads k dd h := by
      intro hS
      refine ⟨j, hhost, (Finset.mem_sdiff.1 hjoC).2, hlists j (hS ▸ hjo), fun j' hl hc => ?_⟩
      have hm : j' ∈ task.parties \ G.corrupt := Finset.mem_sdiff.2 ⟨hS ▸ hlistsOf j' hl, hc⟩
      have := Finset.min_le hm
      rw [hL] at this
      exact WithTop.coe_le_coe.1 this
    have hkc := ht.caps
    rcases hcase with ⟨hk1, -, -, -, hS, -, htask, -⟩ | ⟨y, x, hk2, -, -, -, -, htask, -⟩ |
      ⟨sl, wk, y, x, hk2, -, -, -, -, -, htask, -⟩ |
      ⟨nw, y, x, ρ', hk3, -, -, -, -, -, -, htask, -⟩
    · subst htask
      have hkind : taskKind dd = [1] := by
        simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
        congr 1; exact Fin.ext hk1
      have hlt := hcaps.2.1 rfl hkind (hleadsW hS.symm)
      have hle := hleads 0
      simp only [if_true] at hle
      show _ < G.maxKeys
      rw [← hkc.2.1] at hlt
      exact lt_of_le_of_lt hle hlt
    · subst htask
      have hle := hleads 1
      simp only [show (1 : ℕ) ≠ 0 from by decide, show (1 : ℕ) ≠ 2 from by decide, if_false] at hle
      show (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 1) < G.maxBatches
      have h1 := ht.count.2.1
      have h2 := hR.2.1
      unfold sent at h2
      omega
    · subst htask
      have hle := hleads 1
      simp only [show (1 : ℕ) ≠ 0 from by decide, show (1 : ℕ) ≠ 2 from by decide, if_false] at hle
      show (t.below.1.2.2.1.runs.countP fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = 1) < G.maxBatches
      have h1 := ht.count.2.1
      have h2 := hR.2.1
      unfold sent at h2
      omega
    · subst htask
      have hkind : taskKind dd = [3] := by
        simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
        congr 1; exact Fin.ext hk3
      have hlt := hcaps.2.2 rfl hkind (hleadsW rfl)
      have hle := hleads 2
      simp only [show (2 : ℕ) ≠ 0 from by decide, if_false, if_true] at hle
      show _ < G.maxReshares
      rw [← hkc.2.2] at hlt
      exact lt_of_le_of_lt hle hlt
  ·
    intro i hi hiC
    refine ⟨?_, hk i⟩
    obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, hρ, hcase⟩ := testsOf_some hT
    obtain ⟨e, hfe, he1⟩ := Option.map_eq_some_iff.1 hρ
    have hem : e ∈ t.wires.committees := List.mem_of_find?_eq_some hfe
    have hmemOn : ∀ {i' : Party G} {ρ₀ : ℕ}, i' ∈ G.members ρ₀ → G.committee i' = ρ₀ := fun {i' ρ₀} h0 => by
      first
      | exact (Finset.mem_filter.1 h0).2
      | simpa [Setup.members, Finset.mem_filter_univ] using h0
    have hhome : ∃ e' ∈ t.wires.committees, e'.1 = G.committee i := by
      have hin := openTargets_sub task j i hi
      have hold : i ∈ task.partyList → G.committee i = task.committee := fun ho => hmemOn (hok.1 ((Finset.mem_sort _).1 ho))
      rcases hcase with ⟨-, -, -, -, -, -, htask, -⟩ | ⟨y, x, -, -, hheld, -, -, htask, -⟩ |
        ⟨sl, wk, y, x, -, -, -, hheld, -, -, htask, -⟩ |
        ⟨nw, y, x, ρ', -, -, hheld, hρ', -, -, -, htask, -⟩
      · subst htask
        rcases List.mem_append.1 hin with ho | hn
        · exact ⟨e, hem, by rw [he1, hold ho]; rfl⟩
        · simp [Task.receiverList, Task.receivers] at hn
      · subst htask
        have hx := List.find?_some hheld
        simp only [decide_eq_true_eq] at hx
        rcases List.mem_append.1 hin with ho | hn
        · exact ⟨e, hem, by rw [he1, hold ho]; exact hx.2.1.symm⟩
        · simp [Task.receiverList, Task.receivers] at hn
      · subst htask
        have hx := List.find?_some hheld
        simp only [decide_eq_true_eq] at hx
        rcases List.mem_append.1 hin with ho | hn
        · exact ⟨e, hem, by rw [he1, hold ho]; exact hx.2.1.symm⟩
        · simp [Task.receiverList, Task.receivers] at hn
      · subst htask
        have hx := List.find?_some hheld
        simp only [decide_eq_true_eq] at hx
        rcases List.mem_append.1 hin with ho | hn
        · exact ⟨e, hem, by rw [he1, hold ho]; exact hx.2.1.symm⟩
        · obtain ⟨e2, hfe2, he21⟩ := Option.map_eq_some_iff.1 hρ'
          refine ⟨e2, List.mem_of_find?_eq_some hfe2, ?_⟩
          have : i ∈ G.members ρ' := by simpa [Task.receiverList, Task.receivers] using hn
          rw [he21, hmemOn this]
    obtain ⟨e', he', he'1⟩ := hhome
    obtain ⟨v, hv, hvm⟩ := lookup_of_mem' (a := G.committee i) (b := e'.2) (by rw [← he'1]; exact he')
    have hx : ((G.committee i, v) : ℕ × Bytes × Bytes) ∈ t.st.committees := by rw [← ht.wire.committees]; exact hvm
    have hiR : i ∈ G.members (G.committee i) := by
      first
      | exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      | simp [Setup.members]
    have hkey' := (ht.committeeKeys _ hx i hiR).2 hiC
    show committeeKey t.wires i = t.below.2.1.pk (k.host i)
    unfold committeeKey
    rw [hv, hpk, ← ht.pk.1]
    exact hkey'
  ·
    have hcaps := hpass.2.2.2.2.2.2.2 dd (by cases new <;> simp)
    obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, -, hcase⟩ := testsOf_some hT
    have hf : ((openTargets task j).filter (· ∉ G.corrupt)).length ≤ (openTargets task j).length := List.length_filter_le _ _
    have hkc := ht.caps.1
    rcases hcase with ⟨hk1, -, -, -, -, -, htask, -⟩ | ⟨y, x, hk2, -, -, -, -, htask, -⟩ |
      ⟨sl, wk, y, x, hk2, -, -, -, -, -, htask, -⟩ |
      ⟨nw, y, x, ρ', hk3, -, -, -, -, -, -, htask, -⟩
    · have hkind : taskKind dd = [1] := by
        simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
        congr 1; exact Fin.ext hk1
      have hc := hcaps.1 (Or.inl hkind)
      have := hring.1
      omega
    · subst htask
      rw [t1o_targets_batch]
      simp only [List.filter_nil, List.length_nil, add_zero]
      exact hring.1.trans hring.2
    · subst htask
      rw [t1o_targets_batch]
      simp only [List.filter_nil, List.length_nil, add_zero]
      exact hring.1.trans hring.2
    · have hkind : taskKind dd = [3] := by
        simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
        congr 1; exact Fin.ext hk3
      have hc := hcaps.1 (Or.inr hkind)
      have := hring.1
      omega
  ·
    have := t1o_cands_le hok
    omega

section
open Refine.MoulinMajorityFull.Msg (runW runW_bind)
variable (ch : Pick) (X : Tables)
def NoFail {γ : Type} (p : MoulinMajority.W G γ) : Prop := ∀ w b f, ∃ a, (runW k X ch p w b f).1.1 = some a

theorem noFail_pure {γ : Type} (a : γ) : NoFail k ch X (pure a : MoulinMajority.W G γ) := fun w b f => ⟨a, rfl⟩
theorem noFail_down (x : Vault G) : NoFail k ch X (MoulinMajority.down x) := fun w b f => ⟨_, rfl⟩
theorem noFail_bind {γ δ : Type} {p : MoulinMajority.W G γ} {g : γ → MoulinMajority.W G δ} (hp : NoFail k ch X p) (hg : ∀ a, NoFail k ch X (g a)) :
    NoFail k ch X (p >>= g) := by
  intro w b f
  rw [runW_bind]
  obtain ⟨a, ha⟩ := hp w b f
  rcases e : runW k X ch p w b f with ⟨⟨_ | a', w'⟩, b', f'⟩
  · rw [e] at ha; cases ha
  · exact hg a' w' b' f'
theorem noFail_map {γ δ : Type} {p : MoulinMajority.W G γ} (g : γ → δ) (hp : NoFail k ch X p) : NoFail k ch X (g <$> p) := by
  rw [map_eq_pure_bind]; exact noFail_bind k ch X hp fun a => noFail_pure k ch X _
theorem noFail_mapM {γ δ : Type} (g : γ → MoulinMajority.W G δ) (l : List γ) (hg : ∀ a ∈ l, NoFail k ch X (g a)) :
    NoFail k ch X (l.mapM g) := by
  induction l with
  | nil => exact noFail_pure k ch X _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact noFail_bind k ch X (hg a List.mem_cons_self) fun b =>
      noFail_bind k ch X (ih fun a' ha' => hg a' (List.mem_cons_of_mem _ ha')) fun bs => noFail_pure k ch X _
theorem noFail_entry (l : Link G) (b : Message G) (fd : MoulinMajority.Field G) : NoFail k ch X (l.entry b fd) := by
  cases fd with
  | octets by' =>
    rcases hn : l.n with _ | _ | m
    · simp only [Link.entry, hn]
      exact noFail_map k ch X _ (noFail_mapM k ch X _ _ fun a _ => by obtain ⟨x, c⟩ := a; exact noFail_down k ch X _)
    · simp only [Link.entry, hn]
      exact noFail_map k ch X _ (noFail_mapM k ch X _ _ fun _ _ => noFail_down k ch X _)
    · simp only [Link.entry, hn]
      exact noFail_down k ch X _
  | _ => exact noFail_pure k ch X _
theorem noFail_message (l : Link G) (b : Message G) : NoFail k ch X (l.message b) := by
  unfold Link.message
  refine noFail_map k ch X _ (noFail_mapM k ch X _ _ fun fd _ => noFail_bind k ch X (noFail_entry k ch X l b fd) fun x => ?_)
  split
  · exact noFail_map k ch X _ (noFail_mapM k ch X _ _ fun _ _ => noFail_down k ch X _)
  · exact noFail_map k ch X _ (noFail_mapM k ch X _ _ fun _ _ => noFail_down k ch X _)
  · exact noFail_pure k ch X _
end

theorem opens_room (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (new : Bool) (dd : Bytes)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) {j : Party G} {parts : List Bytes} {task : MoulinMajority.Task G}
    {keys : Party G → ℕ} (hT : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys)) (hok : task.Ok)
    (hring : t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m) :
    t.below.2.2.2.length + ((openTargets task j).filter (· ∉ G.corrupt)).length ≤ k.m := by
  have hlen := openTargets_length task j (t1o_olds_news hok)
  have hol := t1o_olds_le hG hok
  have hnl := t1o_news_le hG task
  have hcaps := hpass.2.2.2.2.2.2.2 dd (by cases new <;> simp)
  obtain ⟨kd, kb, ros, sts, nm, more, ρ, hdec, -, -, hcase⟩ := testsOf_some hT
  have hf : ((openTargets task j).filter (· ∉ G.corrupt)).length ≤ (openTargets task j).length := List.length_filter_le _ _
  have hkc := ht.caps.1
  rcases hcase with ⟨hk1, -, -, -, -, -, htask, -⟩ | ⟨y, x, hk2, -, -, -, -, htask, -⟩ |
    ⟨sl, wk, y, x, hk2, -, -, -, -, -, htask, -⟩ |
    ⟨nw, y, x, ρ', hk3, -, -, -, -, -, -, htask, -⟩
  · have hkind : taskKind dd = [1] := by
      simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
      congr 1; exact Fin.ext hk1
    have hc := hcaps.1 (Or.inl hkind)
    have := hring.1
    omega
  · subst htask
    rw [t1o_targets_batch]
    simp only [List.filter_nil, List.length_nil, add_zero]
    exact hring.1.trans hring.2
  · subst htask
    rw [t1o_targets_batch]
    simp only [List.filter_nil, List.length_nil, add_zero]
    exact hring.1.trans hring.2
  · have hkind : taskKind dd = [3] := by
      simp only [taskKind, hdec, Option.getD_some, List.getD_cons_succ, List.getD_cons_zero]
      congr 1; exact Fin.ext hk3
    have hc := hcaps.1 (Or.inr hkind)
    have := hring.1
    omega

open Refine.MoulinMajorityFull.Msg (runW runW_bind) in
theorem wireAt_start_eq (X : Tables) (ch : Pick) (ws : Wires G) (bb : GameState G × Safe G × KemState G) (f : Feed) (j : Party G)
    (dd : Bytes) : wireAt k X ch (.start j dd) ws bb f =
      (let y := runW k X ch (openWith ws j dd (openRest k ws j)) ws bb f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := by
  have e0 : wireAt k X ch (.start j dd) ws bb f =
      (let y := runW k X ch (MoulinMajority.act k (.start j dd)) ws bb f; (y.1.1, (y.1.2, y.2.1), y.2.2)) := rfl
  have e1 : MoulinMajority.act k (.start j dd) = MoulinMajority.startRun k j dd := rfl
  have e2 : runW k X ch (MoulinMajority.startRun k j dd) ws bb f = runW k X ch (openWith ws j dd (openRest k ws j)) ws bb f := by
    rw [opening_eq, runW_bind]; rfl
  rw [e0, e1, e2]

open Refine.MoulinMajorityFull.Msg (runW runW_bind) in
theorem start_none_below' (hG : G.Ok) (d : Drawn) (n : ℕ) (hist : List Point)
    (w : World (partyQ (G := G) pq) (Tables.of k r d)) (t : Beside k N fin out last)
    (ht : Tied k N fin out last (Tables.of k r d) pq n hist w t) (h : Party G) (p : Proc G)
    (new : Bool) (dd : Bytes) (c : ℕ) (u : Fin 3 → Sixty) {j : Party G}
    (hkeys : ∀ g rr parts task keys, StartNeeds k (Tables.of k r d) t.held j dd g rr →
      testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) → task.Ok → j ∈ (task.parties ∪ task.receivers) \ G.corrupt →
      KeysReached k t.wires task j)
    (hpass : w.Passes k N h (if new then .join dd else .start dd)) (hk : ∀ i, k.host (k.host i) = k.host i)
    (hring : t.below.2.2.2.length ≤ 256 * t.st.keygen ∧ 256 * t.st.keygen ≤ k.m)
    {l1 : List Point} {d2 : Hosts G} {b2 : Lower k last} {l2 : List Point}
    (hs : GateRun k last (Tables.of k r d) (.inl (.inr (.start j dd)))
      (t.held, (feedBelow t u).hedged p.hedge c, l1) none (d2, b2, l2)) :
    b2 = (feedBelow t u).hedged p.hedge c ∧ d2 = { t.held with seen := d2.seen } ∧ ∃ pts, l2 = l1 ++ pts := by
  have hpost := starting_post k last (Tables.of k r d) j dd t.held _ _ none d2 b2 l2 hs
  rcases hpost with ⟨-, -, hd, hb, q, hl⟩ | ⟨g, rr, hN, q, hact, -, hd⟩ | ⟨g, rr, -, q, m, -, hy, -⟩
  · exact ⟨hb, hd, q, hl⟩
  · generalize hbdef : (feedBelow t u).hedged p.hedge c = b at hact ⊢
    have hb1 : b.1.1 = t.wires := by rw [← hbdef]; rfl
    have hb2 : b.2.2.2 = t.below.2.2.2 := by rw [← hbdef]; rfl
    have hu : b.2.1.2 = u 0 :: u 1 :: [u 2] := by
      rw [← hbdef]
      show List.ofFn u = _
      simp [List.ofFn_succ]
    obtain ⟨ch, -, pts, hby, hl2⟩ := lowerAct_by k last (Tables.of k r d) _ _ _ _ _ _ hact
    have hw := lowerBy_wireAt' k last (Tables.of k r d) ch (.start j dd) b 0
    rw [hby] at hw
    obtain ⟨hr, hst⟩ := hw
    refine ⟨?_, hd, q ++ pts, by rw [hl2, List.append_assoc]⟩
    let ch' : Pick := fun n _ p => ch n p
    rw [wireAt_start_eq k (Tables.of k r d) ch' b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, 0⟩ j dd] at hr hst
    dsimp only at hr hst
    rw [open_tests k (Tables.of k r d) ch' b.1.1 j dd (openRest k b.1.1 j) (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, 0⟩] at hr hst
    cases hT : testsOf (Tables.of k r d) b.1.1 j dd with
    | none =>
      simp only [hT] at hst
      rw [hst]
      rfl
    | some v =>
      obtain ⟨parts, task, keys⟩ := v
      simp only [hT] at hr hst
      by_cases hc : task.Ok ∧ j ∈ (task.parties ∪ task.receivers) \ G.corrupt ∧ b.1.2.2.1.runs.length < G.maxRuns ∧
          (b.1.2.2.2.share task j).isSome ∧
          (task.IsLeader j → b.1.2.2.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = task.cap.1) < task.cap.2)
      · exfalso
        have hT' : testsOf (Tables.of k r d) t.wires j dd = some (parts, task, keys) := by rw [← hb1]; exact hT
        have hlen := openTargets_length task j (t1o_olds_news hc.1)
        have hol := t1o_olds_le hG hc.1
        have hnl := t1o_news_le hG task
        have htr := t1o_cands_le hc.1
        have hroom := opens_room k N fin out last pq r hG d n hist w t ht h new dd hpass hT' hc.1 hring
        rw [← hb2] at hroom
        have hkey : ∀ i ∈ openTargets task j, k.K.key (committeeKey b.1.1 i) := fun i hi => by
          have := hkeys g rr parts task keys hN hT' hc.1 hc.2.1 i hi
          rw [hb1]; simpa using this
        rw [hu, openRest_run k (Tables.of k r d) ch' b.1.1 b.1.2.2 b.2.1.1 b.2.2 (u 0) (u 1) [u 2] 0 j task
          parts keys hc hkey (by omega) hroom (fun i _ _ => hk i)] at hr
        obtain ⟨a, ha⟩ := noFail_message k ch' (Tables.of k r d) _ {} _ _ _
        rw [ha] at hr
        cases hr
      · rw [openRest_no k (Tables.of k r d) ch' b.1.1 (b.1.2.2, b.2.1.1, b.2.2) ⟨b.2.1.2, 0⟩ j parts task keys hc] at hst
        rw [hst]
        rfl
  · cases hy
end Refine.MoulinMajorityFull
