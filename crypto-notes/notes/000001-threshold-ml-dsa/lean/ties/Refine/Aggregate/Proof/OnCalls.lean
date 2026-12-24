import Aggregate.Built.Proof.OnCalls
import Refine.Aggregate.Main
import Refine.Aggregate.Statement.OnCalls

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Reader.Mod aggregate_verify
open _root_.Aggregate

theorem onCalls : OnCalls := by
  intro files F₀ file P sol hs passed expands ha hf b U n i j A hA B aim
  have hp : Built.Premises F₀ file P := ⟨passed, keys_differ F₀ fun p m => (hf (fun _ => default) p m).1, expands⟩
  have key (h : Sha) := @fixed_meets ⟨h, files⟩ F₀ file P sol hp.2.2 ha (fun p m => (hf h p m).1) fun p m => (hf h p m).2
  exact (carriedWhole files _ ⟨file, fun h => (key h).2⟩ (key fun _ => default).1 b U A).1.trans
    ((Built.onCalls F₀ file P sol b Built.onRequest hp).2 U n B hs (reader_hashes A hA))

theorem unhashed : Unhashed := by
  intro h h' files
  have d : @systems.decoded ⟨h, files⟩ = @systems.decoded ⟨h', files⟩ := by
    delta systems.decoded systems.pinned.listed systems.pinned.key_holds systems.pinned.list_or_decoded
      pins.fields.Pin.prefix pins.fields.Pin.terms pins.fields.Pin.pieces
    rfl
  have l : @systems.load ⟨h, files⟩ = @systems.load ⟨h', files⟩ := by
    delta systems.load systems.load_loop systems.load_loop.body systems.decode_wanted systems.decode_beside systems.decode
      systems.decode_sharing systems.sibling systems.sibling_loop systems.sibling_loop.body pins.fields.Pin.terms
    rw [d]
    rfl
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · delta api.two_layer.load; rw [l]
  · delta api.two_layer.load_for systems.load_for; rw [l]

end Refine.Aggregate
