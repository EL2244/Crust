import Refine.Nunatak.Proof.Whole.StartZ
/-! # The adversary's calls of the oracles -/
noncomputable section
namespace Refine.Nunatak.Whole
open Common _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim)

variable {Y : Scene} {n : ℕ} {s : Code.State} {B : Books} {u u' : U}
theorem inv_reground {O c K G G' N st} (h : Code.Inv O c K G s N st) (g : G st → G' st) : Code.Inv O c K G' s N st :=
  { h with holds := fun p hp => { h.holds p hp with ground := g (h.holds p hp).ground } }
/-- Joint passes to an engine state that has the same runs and may have more names. -/
theorem Joint.passes {z : Z} (J : Joint Y n s B u) (S : Sees u' z u.1.2.proto) (runs : z.runs = u.1.1.runs)
    (g : Ground Y u.1.1 s.names s.link u.1.2.proto → Ground Y z s.names s.link u.1.2.proto) (r : Runs Y z)
    (p : ∀ q x, Placed Y q x B u.1.1 → Placed Y q x B z) : Joint Y n s B u' := by
  have e := S.1.runs.trans runs
  refine { J with
    signing := S.2 ▸ inv_reground J.signing fun x => S.1.ground (g x)
    runs := ⟨S.1.ran r, e ▸ J.runs.2⟩, placed := fun q hq => ?_, full := e ▸ J.full }
  have := J.placed q hq
  split at this
  exacts [S.1.placed (p _ _ this), this]
theorem Joint.alike (J : Joint Y n s B u) (S : Sees u' u.1.1 u.1.2.proto) : Joint Y n s B u' :=
  J.passes S rfl id J.runs.1 fun _ _ => id
theorem Joint.named (J : Joint Y n s B u) {rq} (S : Sees u' (withName u.1.1 rq (Y.name' rq)) u.1.2.proto)
    (c : Unclashed u.1.1 rq (Y.name' rq)) : Joint Y n s B u' := by
  obtain ⟨q, hq⟩ : ∃ q, Honest Y.c q :=
    ⟨Y.c.party + 1, fun h => (by decide : ∀ a : Fin 3, a ≠ a + 1) _ h.2⟩
  have := name_runs (J.signing.holds q hq).ground J.runs.1 c
  exact J.passes S rfl (fun _ => this.1) this.2 fun q x h =>
    (opens_name q _ rq _).placed h Y.h.1 h.stage ⟨rfl, rfl⟩ rfl fun _ m _ => m
theorem matched_oracle (z) : Matched Y (.oracle z) := by
  intro n s B u _ J
  have e : Y.above (.oracle z) B u = Y.host (.inl (.inr z)) u >>= fun r => pure ((r.1, B), r.2) := rfl
  rw [e]
  by_cases h : ∃ rq, z = .sid rq
  · obtain ⟨rq, rfl⟩ := h
    obtain ⟨u', a, -, S, c⟩ := host_sid Y u rq
    rw [a]
    by_cases o : Off u'
    exacts [.bad (Or.inr o), .ret ⟨rfl, J.named S (c o)⟩]
  · obtain ⟨u', a, -, S⟩ := host_oracle Y u z fun rq e => h ⟨rq, e⟩
    rw [a]; exact .ret ⟨rfl, J.alike S⟩
theorem matched_hash (y) : Matched Y (.hash y) := by
  intro n s B u _ J
  have e : Y.above (.hash y) B u = Y.host (.inr (.hash y)) u >>= fun r => pure ((r.1, B), r.2) := rfl
  obtain ⟨u', a, -, S⟩ := host_hash Y u y
  rw [e, a]; exact .ret ⟨rfl, J.alike S⟩

end Refine.Nunatak.Whole
