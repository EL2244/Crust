import MoulinHelped.Adaptive.Proof.LinkTagAlg
/-! # Lemmas of the static proof, for the relation with real tags -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List Box.KeyState}
  {C : Crowd G} {i j : Party G} {d d' : Transcript G} {n : ℕ}
theorem Joined.make (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[n]? = some C) {ρ} (ht : C.t = .keygen ρ) :
    HidesMake g C (γ C.no) l := by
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
theorem Joined.has_key (J : Joined g w s ds p γ l) (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[n]? = some C) {S key}
    (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) : Has (G := G) g l key := by
  obtain ⟨D, hD, e, -⟩ := due_of_crowd hC
  obtain ⟨h, hh⟩ := honest_nonempty hG (W.tidy.ok hC)
  have e' : C.t = D.base.afterCommit.task := congrArg _ e
  exact J.has hG W (mem_recs_of_share ht (mem_sdiff.1 hh).1 (e' ▸ (W.keys n D hD).1 h (e' ▸ hh)))
end MoulinHelped.Adaptive.Link
