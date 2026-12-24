import MoulinMajority.Witness.Controls.Spec
open Common
noncomputable section
namespace MoulinMajority.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem signingF_true {G : Setup} (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) :
    signingF true t i p ts m = signing t i p ts m := rfl

theorem take_bare {G : Setup} (a : OnlineRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G)
    (p : Private G) (hk : a.wait = some k) (hb : ∃ b, a.log.head? = some ({ echo := ∅ }, b)) :
    a.take tags apart r p = some (.inr (k r r.list)) := by
  obtain ⟨b, hb⟩ := hb
  simp [Run.take, hk, hb]
  rfl

theorem elim_min {α β : Type} [LinearOrder α] {S : Finset α} {j : α} (h : j ∈ S) (x : β) (f : α → β) :
    ∃ m, Option.elim S.min x f = f m := by
  obtain ⟨m, hm⟩ := Finset.min_of_mem h
  exact ⟨m, by rw [hm]; rfl⟩

theorem take_echo {G : Setup} (a : OnlineRun G) k (tags : List (Tag G)) (apart : Party G → Prop) (r : Broadcast G)
    (p : Private G) (j : Party G) (hk : a.wait = some k) (hb : ∃ b, a.log.head? = some ({ echo := a.transcript.task.parties }, b))
    (hj : j ∈ a.transcript.task.parties \ G.corrupt) (hja : j ≠ a.party) (ht : ∀ τ ∈ tags, τ.1 = j → τ.2.1 ≠ a.transcript) :
    ∃ j', a.take tags apart r p = some (.inl (.complaint j')) := by
  obtain ⟨b, hb⟩ := hb
  rw [mem_sdiff] at hj
  simp [Run.take, hk, hb]
  refine elim_min (j := j) ?_ _ _
  simp only [mem_filter, mem_erase]
  exact ⟨⟨hja, hj.1⟩, .inr ⟨hj.2, .inr fun a1 a2 b h1 h2 h3 _ => ht (a1, a2, b) h1 h2 h3⟩⟩

theorem wave_ne {G : Setup} (t : Task G) (past : List (Broadcast G)) (ts : List ℕ) (m m' : Bytes) (h : m ≠ m') :
    (⟨t, { request := (ts, m) } :: past⟩ : Transcript G) ≠ ⟨t, { request := (ts, m') } :: past⟩ := by
  intro e
  apply h
  have := congrArg (fun d : Transcript G => ((d.past.headD {}).request).2) e
  simpa using this

theorem oneTry : OneTry := ⟨fun _ => signingF_true, fun _ => take_bare, fun _ => take_echo, fun _ => wave_ne⟩
end MoulinMajority.Ablation
