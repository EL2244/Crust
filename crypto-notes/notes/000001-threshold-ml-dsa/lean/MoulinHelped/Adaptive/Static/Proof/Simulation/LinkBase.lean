-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.LinkBase`.
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Adaptive.Static.Proof.Simulation.LinkPlan
import MoulinHelped.Adaptive.Static.Proof.Simulation.ShapeTidy
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List Box.KeyState}
  {C : Crowd G} {i j : Party G} {d d' : Transcript G} {n : ℕ}

theorem set_self (n : ℕ) (f : Party G → OutputShares) : (γ.set n f) n = f := update_self ..
theorem set_ne {m : ℕ} (h : m ≠ n) (f : Party G → OutputShares) : (γ.set n f) m = γ m := update_of_ne h ..
theorem set_set (n : ℕ) (f f' : Party G → OutputShares) : (γ.set n f).set n f' = γ.set n f' := by simp only [Gap.set, update_idem]
theorem set_same (n : ℕ) : γ.set n (γ n) = γ := by simp only [Gap.set, update_eq_self]

theorem pair_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {x : List (α × β)} {a : α} {b : β} (h : x.lookup a = some b) : (a, b) ∈ x := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 h; simp

theorem crowds_get : (w.crowds ds)[n]? = ds[n]?.map fun D => D.crowd n (w.of n) fun j => w.committed[n]?.elim 0 (·.2 j) :=
  List.getElem?_mapIdx ..
theorem due_of_crowd (h : (w.crowds ds)[n]? = some C) : ∃ D, ds[n]? = some D ∧ C.base = D.base.afterCommit ∧ C.no = n ∧ C.of = w.of n := by
  rw [crowds_get, Option.map_eq_some_iff] at h
  obtain ⟨D, hD, rfl⟩ := h
  exact ⟨D, hD, rfl, rfl, rfl⟩
theorem base_of_new {D : Due G} (e : C.base = D.base.afterCommit) (new : C.t.receivers ≠ ∅) : C.base = D.base := by
  rw [Crowd.t, e, Transcript.after_t, Task.after_new] at new
  rw [e, Transcript.after_plain (Task.plain_of_new new)]
theorem new_of_hand {t : Task G} (ok : t.Ok) {S key ρ} (ht : t = .reshare S key ρ) : t.receivers ≠ ∅ := fun e =>
  (new_eq_empty ok).1 e S key ρ ht
theorem crowds_length : (w.crowds ds).length = ds.length := List.length_mapIdx ..
theorem crowd_at (h : C ∈ w.crowds ds) : (w.crowds ds)[C.no]? = some C := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
  obtain ⟨_, -, -, e, -⟩ := due_of_crowd hn
  exact e ▸ hn
theorem World.Owes.length (h : w.Owes ds) : ds.length = w.committed.length := List.Forall₂.length_eq h
theorem World.Owes.get (h : w.Owes ds) {D : Due G} (hD : ds[n]? = some D) :
    ∃ y, w.committed[n]? = some y ∧ D.base.sid = some y.1 ∧ w.Pays D := by
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 hD
  have hn' : n < w.committed.length := h.length ▸ hn
  exact ⟨w.committed[n], List.getElem?_eq_getElem hn', List.Forall₂.get h hn hn'⟩

theorem rid_task {I : SessionId G} (h : d.sid = some I) : I.1 = d.task := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
theorem mate_congr (h : d.sid = d'.sid) : w.peerRun d j = w.peerRun d' j := by unfold World.peerRun; rw [h]
theorem unparted (enters : Enters) (hG : G.Ok) (W : Well w g s ds) (new : d.task.receivers ≠ ∅) (h : w.Entered d j)
    (hi : i ∈ (d.task.parties ∪ d.task.receivers) \ G.corrupt) (ne : i ≠ j) : ¬ w.Parted d j i ∧ ¬ w.Parted d i j := by
  obtain ⟨b, hb, hk⟩ := h
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 hk
  have hp := List.find?_some hb
  simp only [decide_eq_true_eq] at hp
  obtain ⟨I, hI⟩ := Option.isSome_iff_exists.1 hp.2.1
  obtain ⟨no, D, v, hD, hv, -, -, -, -, hB⟩ := enters G w ds b κ I hG W.sane W.owes (List.mem_of_find?_eq_some hb) hκ hI
  obtain ⟨y, hy, hr, -⟩ := W.owes.get hD
  obtain rfl : y = (I, v) := Option.some.inj (hy.symm.trans hv)
  have hd : d.sid = some I := hp.2.2.symm.trans hI
  have e : b.transcript.task = d.task := by rw [← rid_task hI, rid_task hd]
  have := hB (e ▸ new) i (e ▸ hi) (hp.1 ▸ ne)
  simp only [World.Parted, mate_congr (hr.trans hd.symm), hp.1] at this
  exact this
theorem Well.entered_of_tag (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C) (h : s.Tagged j d) (u : C.Under d)
    (new : C.t.receivers ≠ ∅) : w.Entered C.base j := by
  obtain ⟨b, hb, rfl, hn, -⟩ := W.tidy.has_run hC h u
  obtain ⟨D, hD, e, -⟩ := due_of_crowd hC
  exact base_of_new e new ▸ W.entered b hb D (hn ▸ hD)

theorem Joined.make (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[n]? = some C) {ρ} (ht : C.t = .keygen ρ) :
    HidesMake g s C (γ C.no) l := by
  have h := J.hides C (List.mem_of_getElem? hC); unfold Hides at h; rwa [ht] at h
theorem Joined.batch (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[n]? = some C) {S key K} (ht : C.t = .batch S key K) :
    ∃ σ π, (γ C.no = fun j => vanishing key.committee j • σ + Pi.single .pad (π j)) ∧ HidesBatch g s C key σ π (γ.extra C.no) l := by
  have h := J.hides C (List.mem_of_getElem? hC); unfold Hides at h; rwa [ht] at h
theorem Joined.hand (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[n]? = some C) {S key ρ} (ht : C.t = .reshare S key ρ) :
    HidesHand w s C (γ C.no) key ρ l := by
  have h := J.hides C (List.mem_of_getElem? hC); unfold Hides at h; rwa [ht] at h
theorem Joined.has (J : Joined g w s ds p γ l) (hG : G.Ok) (W : Well w g s ds) {x} (hx : x ∈ s.stored) : Has (G := G) g l x.2.1 := by
  obtain ⟨-, C₀, h₀, m⟩ := pin_rec hG W hx
  obtain ⟨ρ, ht⟩ := m.make
  exact (J.make (crowd_at h₀) ht).has _ m
theorem mem_recs_of_share {t : Task G} {key : KeyInfo} {S} (ht : (∃ K, t = .batch S key K) ∨ ∃ ρ, t = .reshare S key ρ)
    (hj : j ∈ t.parties) {y} (h : s.share t j = some y) : (j, key, y) ∈ s.stored := by
  have : (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) = some y := by
    rcases ht with ⟨K, rfl⟩ | ⟨ρ, rfl⟩ <;> exact (if_pos hj).symm.trans h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 this
  have hp := List.find?_some hx
  simp only [decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact List.mem_of_find?_eq_some hx
theorem Joined.has_key (J : Joined g w s ds p γ l) (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[n]? = some C) {S key}
    (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) : Has (G := G) g l key := by
  obtain ⟨D, hD, e, -⟩ := due_of_crowd hC
  obtain ⟨h, hh⟩ := honest_nonempty hG (W.tidy.ok hC)
  have e' : C.t = D.base.afterCommit.task := congrArg _ e
  exact J.has hG W (mem_recs_of_share ht (mem_sdiff.1 hh).1 (e' ▸ (W.keys n D hD).1 h (e' ▸ hh)))
theorem old_of_reached (h : s.Reached C i d) (hn : C.t.receivers = ∅) : i ∈ C.t.parties \ G.corrupt := by
  have := h.seat; rwa [hn, union_empty] at this
end MoulinHelped.Adaptive
