import Refine.NunatakCores.Statement.Party
import Refine.NunatakCores.Proof.Rules
import Refine.NunatakCores.Proof.Pool
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem Memory.Serve.shrinks {φ : Type} {m m' : Memory φ} {S : ℕ} {x : Ident × ℕ} (h : m.Serve S x) (s : m.Shrinks m') : m'.Serve S x := by
  intro k hk e
  obtain ⟨k', hk', e1, e2⟩ := s.2.1 k hk
  rw [e2]; exact h k' hk' (e1 ▸ e)

theorem FitMemory.shrinks {p j m m'} (h : FitMemory p j m) (s : m.Shrinks m') : FitMemory p j m' := by
  refine ⟨s.1, fun k hk => ?_, fun a ha => ?_⟩
  · obtain ⟨k', hk', -, e2⟩ := s.2.1 k hk
    rw [e2]; exact h.items k' hk'
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.attempts a (s.2.2 ha)
    exact ⟨h1, h2, h3, h4, fun x hx => (h5 x hx).shrinks s, h6⟩

theorem FitParty.shrinks {P : Party} (h : FitParty P) {pl : pool.Pool} (s : (memory id P.pool).Shrinks (memory id pl)) :
    FitParty { P with pool := pl } :=
  ⟨h.share, h.keys, h.layer, h.limits, h.pool.shrinks s, fun w hw => ⟨(h.work w hw).1, (h.work w hw).2.1, fun x hx => ((h.work w hw).2.2 x hx).shrinks s⟩⟩

theorem FitParty.below {P : Party} (h : FitParty P) {pl : pool.Pool} (s : Memory.Below (· = .free) (memory id P.pool) (memory id pl)) :
    FitParty { P with pool := pl } := h.shrinks (s.shrinks (fun _ e => by cases e) h.pool.apart)

/-- Flights and kept digests change, and nothing else. -/
theorem FitParty.touch {P : Party} (h : FitParty P) {pl : pool.Pool} (g : ℕ → Opened pool.Flight → Opened pool.Flight)
    (e : memory id pl = ⟨(memory id P.pool).items, (memory id P.pool).attempts.mapIdx g⟩)
    (hg : ∀ i, ∀ a ∈ (memory id P.pool).attempts[i]?, (g i a).key = a.key ∧ (g i a).signers = a.signers ∧ (g i a).approvers = a.approvers ∧
      (g i a).names = a.names ∧ (g i a).data = a.data ∧ ∀ f ∈ (g i a).flight, FitFlight P.share.group.profile f) :
    FitParty { P with pool := pl } := by
  have hk : (memory id pl).keys = (memory id P.pool).keys := by
    rw [e]; refine List.ext_getElem? fun i => ?_
    simp only [Memory.keys, List.getElem?_map, List.getElem?_mapIdx]
    cases c : (memory id P.pool).attempts[i]? with
    | none => rfl
    | some a => simp [(hg i a c).1]
  have hi : (memory id pl).items = (memory id P.pool).items := by rw [e]
  have hs : ∀ S x, (memory id P.pool).Serve S x → (memory id pl).Serve S x := fun S x h k hk => h k (hi ▸ hk)
  refine ⟨h.share, h.keys, h.layer, h.limits, ⟨?_, fun k hk => h.pool.items k (hi ▸ hk), fun a ha => ?_⟩,
    fun w hw => ⟨(h.work w hw).1, (h.work w hw).2.1, fun x hx => hs _ _ ((h.work w hw).2.2 x hx)⟩⟩
  · have := h.pool.apart
    unfold Memory.Apart Memory.names at *
    rwa [hk, hi]
  · rw [e] at ha
    obtain ⟨i, hi', rfl⟩ := List.mem_mapIdx.1 ha
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hg i _ (List.getElem?_eq_getElem hi')
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.pool.attempts _ (List.getElem_mem hi')
    rw [e2, e3, e4, e5]
    exact ⟨h1, h2, h3, h4, fun x hx => hs _ _ (h5 x hx), e6⟩

theorem FitParty.row {P : Party} (h : FitParty P) : Row P.share.group.profile := h.share.group.row
theorem FitParty.layer_length {P : Party} (h : FitParty P) : P.layer.val.val.length = P.share.group.profile.n.val := by
  have := congrArg List.length h.layer
  simp only [keyBytes, layerKeys, List.length_map, List.length_range] at this
  rw [this, h.keys.2.1.1.1]

end Refine.NunatakCores
