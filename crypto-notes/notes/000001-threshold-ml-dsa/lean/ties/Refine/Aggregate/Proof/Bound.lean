import Aggregate.Built.Main
import Aggregate.Main
import Aggregate.Outer.Main
import Refine.Aggregate.Proof.Counts
import Refine.Aggregate.Proof.KeysDiffer
import Refine.Aggregate.Proof.Whole
import Refine.Aggregate.Proof.WitnessParts

noncomputable section
namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Mod.Scheme Aggregate.Reader Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Fidelity.End (fixed)
open _root_.Aggregate

theorem carriedWhole_of (loads : Loads) (refined : Refined) (registered : Registered) : CarriedWhole :=
  fun _ _ ht hc _ _ _ _ A => ⟨forged_le loads refined registered ht hc A, misweighed_le loads refined registered ht hc A,
    fun _ _ hn hr => ⟨reader_hashes A hn, reader_reads A hn, reader_registers A hn hr⟩, fun _ => reader_signs A⟩

theorem fixed_meets [aggregate_verify.Ext] (F₀ : Fixed Nw) (file P sol) (h1 : F₀.eA = Built.expand)
    (h2 : F₀.absent = Registry.absent)
    (h3 : ∀ p ∈ aggregate_verify.pins.two_layer.TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F₀.key (byte p.class)))
    (h4 : ∀ p ∈ aggregate_verify.pins.two_layer.TWO_LAYER.val, Unpacks file p) :
    Commits (fixed F₀ file P sol) ∧ Stored (fixed F₀ file P sol) file := by
  refine ⟨⟨(parts_eA F₀ file P sol).trans h1, (parts_absent F₀ file P sol).trans h2, parts_root F₀ file P sol⟩, ?_, h4,
    parts_Ms F₀ file P sol, parts_dig F₀ file P sol⟩
  rw [parts_key]
  exact h3

theorem bound_of (whole : CarriedWhole) : Bound := by
  intro files F₀ file P sol hs passed expands ha hf b U n i j A hA B aim
  have hp : Built.Premises F₀ file P := ⟨passed, keys_differ F₀ fun p m => (hf (fun _ => default) p m).1, expands⟩
  have key (h : Sha) := @fixed_meets ⟨h, files⟩ F₀ file P sol hp.2.2 ha (fun p m => (hf h p m).1) fun p m => (hf h p m).2
  obtain ⟨h1, h2, -, -⟩ := whole files _ ⟨file, fun h => (key h).2⟩ (key fun _ => default).1 b U A
  have hh := reader_hashes A hA
  exact ⟨h2.trans (_root_.Aggregate.extraction _ _ _ _ U _ n _ (Outer.extractsClosed.2 _ sol hs) hh),
    h1.trans (Built.joinedOnDemand F₀ file P sol b Built.onRequest U n B hs hp hh)⟩

theorem counts_of (whole : CarriedWhole) : Counts := by
  intro files F₀ file P sol hs he ha hf b U n c m i j A hn hc hm B aim u
  have key (h : Sha) := @fixed_meets ⟨h, files⟩ F₀ file P sol he ha (fun p m => (hf h p m).1) fun p m => (hf h p m).2
  obtain ⟨-, -, h3, h4⟩ := whole files _ ⟨file, fun h => (key h).2⟩ (key fun _ => default).1 b U A
  obtain ⟨-, r, g⟩ := h3 n c hn fun pk => by
    refine (congrArg (Common.Prog.Calls · (A pk) c) ?_).mp (hc pk)
    funext x; rcases x with (x | x)
    · cases x <;> rfl
    · rfl
  obtain ⟨-, a, a', a'', -⟩ := Built.saltsOnRequest _ sol b U n n (c + n + 1) B hs
  have s := h4 m fun pk => by
    refine (congrArg (Common.Prog.Calls · (A pk) m) ?_).mp (hm pk)
    funext x; rcases x with (x | x)
    · cases x <;> rfl
    · rfl
  exact ⟨(a r u).1, (a r u).2.1, a'' m s u, (a' g).2 u⟩

end Refine.Aggregate
