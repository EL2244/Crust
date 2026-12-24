import Aggregate.Outer.Proof.Built
import Refine.Aggregate.Proof.Bound
import Refine.Aggregate.Proof.Frames
import Refine.Aggregate.Proof.Keys
import Refine.Aggregate.Proof.Lists
import Refine.Aggregate.Proof.Refusal
import Refine.Aggregate.Proof.WitnessFile
import Refine.Aggregate.Statement
open aggregate_verify.pins.two_layer

/-! # The premises of the claims can be met -/

noncomputable section
namespace Refine.Aggregate.Witness
open Aeneas Aeneas.Std Classical Aggregate.Iop Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Fidelity.End (fixed regCall)
open _root_.Aggregate

/-- The inputs and outputs of both hashes are finite types. -/
theorem finite : Nonempty (Fintype In) ∧ Nonempty (Fintype (Slice U8)) ∧ Nonempty (Fintype Block) := by
  have : Finite U8 := .of_injective (·.bv.toFin) fun _ _ h => UScalar.eq_of_val_eq (congrArg Fin.val h)
  have short (n : ℕ) : Finite {l : List U8 // l.length ≤ n} := (List.finite_length_le U8 n).to_subtype
  have : Finite (Slice U8) := have := short Usize.max
    .of_injective (fun s => (⟨s.val, s.property⟩ : {l : List U8 // l.length ≤ Usize.max})) fun _ _ h =>
      (Slice.eq_iff _ _).2 (congrArg Subtype.val h)
  have : Finite Block := have := short 64
    .of_injective (fun s => (⟨s.val, by simp⟩ : {l : List U8 // l.length ≤ 64})) fun _ _ h =>
      Aeneas.Std.Array.ext _ _ (congrArg Subtype.val h)
  exact ⟨⟨inferInstance⟩, ⟨.ofFinite _⟩, ⟨.ofFinite _⟩⟩

/-- Each function in the place of SHA-512 frames some G. -/
theorem frames (h : Sha) : ∃ G, Frames h G := ⟨_, apart.2.1 h⟩

/-- The instance of the model's lower layer meets the premises on F, if it starts from FIPS 204's ExpandA, the absent
key and the crate's keys, and if the files pass the test Unpacks. -/
theorem model [aggregate_verify.Ext] (F₀ : Fixed Nw) (file P sol) (h1 : F₀.eA = Built.expand) (h2 : F₀.absent = Registry.absent)
    (h3 : ∀ p ∈ TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F₀.key (byte p.class)))
    (h4 : ∀ p ∈ TWO_LAYER.val, Unpacks file p) :
    Commits (fixed F₀ file P sol) ∧ Stored (fixed F₀ file P sol) file := fixed_meets F₀ file P sol h1 h2 h3 h4

/-- For each solver, some files and some closed form meet Tables and Commits together. -/
theorem tables (P : ℕ → Fidelity.Tie.Cert) (sol) : ∃ files F₀, Tables files (closedForm F₀ sol) ∧ Commits (closedForm F₀ sol) := by
  obtain ⟨F₀, h1, h2, h3⟩ : ∃ F₀ : Fixed Nw, F₀.eA = Built.expand ∧ F₀.absent = Registry.absent ∧ F₀.key = crateKey :=
    ⟨{ keyed with eA := Built.expand, absent := Registry.absent }, by dsimp only, by dsimp only, by dsimp only [keyed]⟩
  have key (h : Sha) := @model ⟨h, Small.files⟩ F₀ (fun _ => Small.plain) P sol h1 h2 (h3 ▸ crateKey_ok) (Small.packed_ok h)
  unfold fixed at key
  exact ⟨Small.files, _, ⟨_, fun h => (key h).2⟩, (key fun _ => default).1⟩

/-- A list that register takes is one that the model's registration takes. -/
theorem taken {h l} (t : Takes h l) : Built.Taken (Registry.table (onBytes h)) l :=
  ⟨t.1, fun pk hp => ⟨(t.2 pk hp).1, _, (t.2 pk hp).2⟩⟩

/-- A list meets at most one refusal, so the claim on register fixes the kind and the indices. -/
theorem oneRefusal {h l e e'} (a : Refusal h l e) (b : Refusal h l e') : e = e' := refusal_unique a b

/-- Three equal keys with the weights 2^63, 2^63 and 1, whose total passes 2^64, meet Duplicate 0 1, and so no other refusal. -/
theorem firstDuplicate (h pk) : Refusal h [(pk, 2 ^ 63), (pk, 2 ^ 63), (pk, 1)] (.Duplicate 0#usize 1#usize) :=
  ⟨by simp, by simp, by simp, rfl, fun _ _ _ _ => by scalar_tac⟩

/-- On three equal keys with these weights the code returns just that refusal. -/
theorem codeRefuses [X : aggregate_verify.Ext] (P : ℕ → Fidelity.Tie.Cert) (sol : KeyLists.Solver) (R : Type) (inst : register.fast.Runner R) (runner : R)
    (l salt pk) (e : keysOf l = [(pk, 2 ^ 63), (pk, 2 ^ 63), (pk, 1)]) :
    api.two_layer.register inst l salt runner ⦃ r => r = .Err (.Duplicate 0#usize 1#usize) ⦄ := by
  obtain ⟨-, F₀, -, hc⟩ := tables P sol
  obtain ⟨G, hG⟩ := frames X.sha512
  have hr := e ▸ firstDuplicate X.sha512 pk
  refine WP.spec_mono (registered _ G hc hG R inst l salt runner) fun r h => ?_
  cases r with
  | Ok x => exact absurd (refuses_of_address hr.2.1 hr.2.2.1 (by unfold KeyLists.addr; rw [show KeyLists.tr _ = KeyLists.tr _ from hr.2.2.2.1])) h.1.1.1
  | Err e' => rw [oneRefusal (h.2 e' rfl) hr]

end Refine.Aggregate.Witness
