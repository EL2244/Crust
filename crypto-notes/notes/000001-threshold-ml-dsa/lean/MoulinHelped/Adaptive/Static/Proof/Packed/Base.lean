-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.Base`.
import MoulinHelped.Adaptive.Static.Model.Game
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {t : Task G}

instance : Coe ℕ Size := ⟨fun K => { attempts := K, signers := {1, 2, 3} }⟩
instance {K : ℕ} : OfNat Size K := ⟨{ attempts := K, signers := {1, 2, 3} }⟩
theorem Task.packed (h : t.slots ≠ 0) : ∃ S key K k w T, t = .batch S key ⟨K, k + 1, w, T⟩ := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  all_goals first | exact ⟨_, _, _, _, _, _, rfl⟩ | exact absurd rfl h
theorem Task.holders_plain (h : t.slots = 0) : t.holders = t.parties := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  all_goals first | rfl | exact absurd h (Nat.succ_ne_zero _)
theorem Task.after_plain (h : t.slots = 0) : t.afterCommit = t := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  all_goals first | rfl | exact absurd h (Nat.succ_ne_zero _)
theorem Task.audits_plain (h : t.slots = 0) : t.audits = t.attempts := if_pos h
theorem Task.cands_plain (h : t.slots = 0) : t.candidates = 2 * t.attempts := by rw [Task.candidates, Task.audits_plain h, two_mul]
theorem Task.hands_plain (h : t.slots = 0) (n : ℕ) (old new : Bool → Party G → MoulinMajority.Vals) :
    t.receives n old new = if n = 1 then new else old := if_pos h
theorem Plan.cx_plain (h : t.slots = 0) (P : Plan) (i : Party G) (o : PartyState G) : P.nonceMask t i o = P.points t i o true := if_pos h
theorem Plan.cx_packed (h : t.slots ≠ 0) (P : Plan) (i : Party G) (o : PartyState G) : P.nonceMask t i o = Packed.nonceMask t i o := if_neg h
theorem Transcript.after_plain {d : Transcript G} (h : d.task.slots = 0) : d.afterCommit = d := if_pos h
theorem Task.new_packed (h : t.slots ≠ 0) : t.receivers = ∅ := by obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed h; rfl
theorem Task.plain_of_new (h : t.receivers ≠ ∅) : t.slots = 0 := not_not.1 fun e => h (Task.new_packed e)
theorem Task.plain_of_tries (ht : t.Ok) (h : t.attempts = 0) : t.slots = 0 := not_not.1 fun e => by
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed e
  have := ht.2.2.2.1
  change K = 0 at h; omega
@[simp] theorem Task.k_make (ρ : ℕ) : (Task.keygen ρ : Task G).slots = 0 := rfl
@[simp] theorem Task.k_hand (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : (Task.reshare S key ρ : Task G).slots = 0 := rfl
@[simp] theorem Task.k_batch (S : Finset (Party G)) (key : KeyInfo) (K : Size) : (Task.batch S key K : Task G).slots = K.slots := rfl
@[simp] theorem Task.holders_make (ρ : ℕ) : (Task.keygen ρ : Task G).holders = G.members ρ := rfl
@[simp] theorem Task.holders_hand (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) : (Task.reshare S key ρ : Task G).holders = S := rfl
theorem Task.keepers_old (t : Task G) : t.signers ⊆ t.parties := by
  rcases t with _ | _ | _
  exacts [empty_subset _, filter_subset _ _, empty_subset _]
theorem Task.holders_subset (t : Task G) : t.holders ⊆ t.parties := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  any_goals exact subset_rfl
  refine union_subset (Task.keepers_old _) fun j hj => ?_
  exact (mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj)))).1
theorem Task.keepers_holders (t : Task G) : t.signers ⊆ t.holders := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  any_goals exact Task.keepers_old _
  exact subset_union_left
theorem Task.side_new {j : Party G} (h : j ∈ t.receivers) : t.padSet j = t.receivers := if_pos h
theorem Task.side_old {j : Party G} (h : j ∉ t.receivers) : t.padSet j = t.holders := if_neg h
theorem Task.side_of_new (h : t.receivers = ∅) (j : Party G) : t.padSet j = t.holders := if_neg (by rw [h]; exact notMem_empty j)
theorem Task.side_plain (hk : t.slots = 0) (h : t.receivers = ∅) (j : Party G) : t.padSet j = t.parties := (Task.side_of_new h j).trans (Task.holders_plain hk)
theorem Task.testers_old (h : t.receivers = ∅) : t.testers = t.parties := if_pos h
theorem Task.testers_new (h : t.receivers ≠ ∅) : t.testers = t.receivers := if_neg h
theorem Setup.le_least (G : Setup) (ρ : ℕ) : G.threshold ρ ≤ G.minBatch ρ ∧ 2 * G.f ρ + 1 ≤ G.minBatch ρ := ⟨le_max_left _ _, le_max_right _ _⟩
theorem Task.Ok.counts (hG : G.Ok) (ht : t.Ok) : 1 ≤ t.f ∧ t.f < G.threshold t.committee ∧ G.threshold t.committee ≤ #t.parties ∧ (t.receivers = ∅ → G.minBatch t.committee ≤ #t.parties) := by
  obtain ⟨j, hj⟩ := ht.2.1
  have h := ((hG.2 t.committee).2.2.resolve_left (Finset.ne_empty_of_mem (ht.1 hj))).1
  have e := ht.2.2.1
  refine ⟨h.1, h.2, ?_, fun hn => ?_⟩
  · cases t
    exacts [(G.le_least _).1.trans e, (G.le_least _).1.trans e.1, e]
  · cases t
    exacts [e, e.1, absurd hn ht.2.2.2.2.2.ne_empty]
theorem Task.Ok.keepers_card (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (ht : (Task.batch S key K : Task G).Ok) :
    #(Task.batch S key K : Task G).signers = G.threshold key.committee := by
  obtain ⟨-, h1, h2⟩ := ht.2.2.1
  rw [← h1]
  refine card_bij (fun j _ => G.point j) (fun j hj => (mem_filter.1 hj).2) (fun a ha b hb e => ?_) fun x hx => ?_
  · exact (hG.2 key.committee).1.injOn (ht.1 (mem_filter.1 ha).1) (ht.1 (mem_filter.1 hb).1) e
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 (h2 hx)
    exact ⟨j, mem_filter.2 ⟨hj, hx⟩, rfl⟩
theorem Task.Ok.holders_card (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K k w T}
    (ht : (Task.batch S key ⟨K, k + 1, w, T⟩ : Task G).Ok) : #(Task.batch S key ⟨K, k + 1, w, T⟩ : Task G).holders = w := by
  have hk := ht.keepers_card hG
  have hs : (Task.batch S key ⟨K, k + 1, w, T⟩ : Task G).signers ⊆ S := Task.keepers_old _
  obtain ⟨-, -, hw, hS⟩ := ht.2.2.2.2.2.2.resolve_left fun e => Nat.succ_ne_zero _ e.1
  have h1 : G.threshold key.committee ≤ w := (G.le_least _).1.trans hw
  show #(_ ∪ (((S \ _).sort (· ≤ ·)).take (w - _)).toFinset) = w
  rw [card_union_of_disjoint (disjoint_left.2 fun j hj hj' =>
    (mem_sdiff.1 ((Finset.mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 hj')))).2 hj),
    List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, Finset.length_sort,
    card_sdiff_of_subset hs, hk]
  change G.threshold key.committee + min (w - G.threshold key.committee) (#S - G.threshold key.committee) = w
  omega
theorem Task.Ok.least_holders (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : G.minBatch t.committee ≤ #t.holders := by
  by_cases h : t.slots = 0
  · rw [Task.holders_plain h]; exact (ht.counts hG).2.2.2 hn
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed h
  rw [ht.holders_card hG]
  exact (ht.2.2.2.2.2.2.resolve_left fun e => Nat.succ_ne_zero _ e.1).2.2.1
theorem Task.keepers_le (hG : G.Ok) (ht : t.Ok) : #t.signers ≤ 128 := by
  have := card_le_card_of_injOn G.point (s := t.signers) (t := Icc 1 128) (fun a _ => mem_Icc.2 (hG.1 a))
    ((hG.2 t.committee).1.injOn.mono (coe_subset.2 (t.keepers_old.trans ht.1)))
  simpa using this
theorem Task.Ok.honest_keeper (hG : G.Ok) {S : Finset (Party G)} {key : KeyInfo} {K : Size} (ht : (Task.batch S key K : Task G).Ok) :
    ((Task.batch S key K : Task G).signers \ G.corrupt).Nonempty := by
  have h1 := card_sdiff_add_card_inter (Task.batch S key K : Task G).signers G.corrupt
  have h2 : #((Task.batch S key K : Task G).signers ∩ G.corrupt) ≤ G.f key.committee :=
    (card_le_card (inter_subset_inter_right ((Task.keepers_old _).trans ht.1))).trans (hG.2 _).2.1
  have h3 : G.f key.committee < G.threshold key.committee := (ht.counts hG).2.1
  rw [ht.keepers_card hG] at h1
  exact card_pos.1 (by omega)

variable (t)
theorem Task.after_facts : t.afterCommit.slots = 0 ∧ t.afterCommit.parties = t.holders ∧ t.afterCommit.receivers = t.receivers ∧ t.afterCommit.committee = t.committee ∧
    t.afterCommit.attempts = t.attempts ∧ t.afterCommit.cap = t.cap := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem Task.after_k : t.afterCommit.slots = 0 := t.after_facts.1
@[simp] theorem Task.after_old : t.afterCommit.parties = t.holders := t.after_facts.2.1
@[simp] theorem Task.after_new : t.afterCommit.receivers = t.receivers := t.after_facts.2.2.1
@[simp] theorem Task.after_home : t.afterCommit.committee = t.committee := t.after_facts.2.2.2.1
@[simp] theorem Task.after_tries : t.afterCommit.attempts = t.attempts := t.after_facts.2.2.2.2.1
@[simp] theorem Task.after_f : t.afterCommit.f = t.f := by rw [Task.f, Task.after_home]; rfl
@[simp] theorem Task.after_row : t.afterCommit.row = t.row := by rw [Task.row, Task.after_home]; rfl
@[simp] theorem Task.after_holders : t.afterCommit.holders = t.holders := (Task.holders_plain t.after_k).trans t.after_old
@[simp] theorem Task.after_keepers : t.afterCommit.signers = t.signers := by
  rcases t with _ | ⟨S, key, K, _ | k, w, T⟩ | _
  any_goals rfl
  ext j
  exact ⟨fun h => mem_filter.2 ⟨Task.holders_subset _ (mem_filter.1 h).1, (mem_filter.1 h).2⟩,
    fun h => mem_filter.2 ⟨Task.keepers_holders _ h, (mem_filter.1 h).2⟩⟩
@[simp] theorem Task.after_guards : t.afterCommit.macCount = t.macCount := by rw [Task.macCount, Task.after_tries, Task.after_keepers]; rfl
@[simp] theorem Task.after_leads (j : Party G) : t.afterCommit.IsLeader j ↔ t.IsLeader j := by rw [Task.IsLeader, Task.after_holders]; rfl
@[simp] theorem Transcript.after_t (d : Transcript G) : d.afterCommit.task = d.task.afterCommit := by
  unfold Transcript.afterCommit; split
  · rw [Task.after_plain ‹_›]
  · rfl
variable {t}
theorem Task.Ok.after (hG : G.Ok) (ht : t.Ok) : t.afterCommit.Ok := by
  by_cases h : t.slots = 0
  · rwa [Task.after_plain h]
  have hl := ht.least_holders hG (Task.new_packed h)
  obtain ⟨S, key, K, k, w, T, rfl⟩ := Task.packed h
  have h0 := (G.le_least key.committee).2
  refine ⟨(Task.holders_subset _).trans ht.1, Finset.card_pos.1 (lt_of_lt_of_le (by omega) (h0.trans hl)), ⟨hl, ht.2.2.1.2.1, fun x hx => ?_⟩,
    ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨j, hj, rfl⟩ := mem_image.1 (ht.2.2.1.2.2 hx)
  exact mem_image.2 ⟨j, Task.keepers_holders _ (mem_filter.2 ⟨hj, hx⟩), rfl⟩
end MoulinHelped.Adaptive
