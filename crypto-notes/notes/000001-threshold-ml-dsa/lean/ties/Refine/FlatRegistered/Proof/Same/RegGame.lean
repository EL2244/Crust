-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat.Proof.Game.Relay
import Refine.Flat.Proof.Game.Count
import Refine.Flat203.Proof.Game.RegWhole
import Refine.Flat203.Proof.Game.RegPrefix
import Refine.FlatRegistered.Statement.Registered
import Aggregate.Registered.Main
/-! # The games of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Listed
open Aeneas Aeneas.Std Classical Common Finset _root_.Aggregate _root_.Aggregate.Form Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.Aggregate (Sha Block bytes slice)
open Aggregate.Registered (In Pairs Bounds OnDemand)
open Aggregate.Flat3 (Val)
open Aggregate.Flat (Addr addr)
open Aggregate.Flat.Ring (Stream)

theorem tagged : Tagged tag := by first | exact .inl rfl | exact .inr rfl
theorem bounds : Bounds suite := by first | exact Aggregate.Registered.classical.1 | exact Aggregate.Registered.classical.2
theorem demand : OnDemand suite := by first | exact Aggregate.Registered.onDemand.1 | exact Aggregate.Registered.onDemand.2
theorem frames_inj : frames.Inj := cells_inj tagged
theorem apart : frames.Apart := frames_inj.apart

theorem keys_le (y : Play) : y.keys.length ≤ 2 ^ 14 := by
  unfold Play.keys
  split
  · simpa using ‹_›
  · simp

section
variable (derives : Derives) (verifies : Verifies) {h : Sha} {G : In suite → Val} {T : Addr → Stream}
  (hf : frames.Frames h (both G T))
include derives verifies hf

theorem code_spec (y : Play) : ∃ r, code h y = .ok r ∧ ∀ pairs ∈ r, pairs = y.read.1.pairs ∧ ∀ P : Pairs,
    (∀ pk ∈ y.keys, P (addr pk) = pairsOf T (addr pk)) → Accepts G (Aggregate.Registered.verify suite (P, y.read.1) y.read.2) := by
  let X : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  have hu : Under X G T := ⟨terms_slice, constants_slice, hf⟩
  obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (derives G T hu Unit ⟨⟩ () y.list)
  unfold code
  dsimp only
  rw [e]
  cases o with
  | Err _ => exact ⟨none, by simp only [bind_ok], nofun⟩
  | Ok t =>
    have hk : y.keys = y.list.val.map fun k => bytes k.val := if_pos (by simpa using ho.1.2.1)
    rw [← hk] at ho
    obtain ⟨hl, ⟨cb, hr, -, -, hid, -⟩, -⟩ := ho
    obtain ⟨v, e', hv⟩ := WP.spec_imp_exists (verifies G T hu Unit ⟨⟩ () t.id.to_slice y.header y.message y.object)
    simp only [bind_ok]
    rw [e']
    cases v with
    | Err _ => exact ⟨none, by simp only [bind_ok], nofun⟩
    | Ok indices =>
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      rintro _ ⟨rfl⟩
      have a := outcome_accepted hv.1
      rw [show t.id.to_slice.val = t.id.val by simp, hid] at a
      exact ⟨pairs_of hv.2 fun i => (y.keys.getD i [], bytes y.message.val), fun P hP => accepts_verify hl hr hP a⟩

variable {b : Fips204.Bound}
theorem sound_digest : Sound (F := digested b) code Play.read h G T := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec derives verifies hf y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, a⟩ := hr pairs hp
  exact ⟨fun _ => trivial, fun _ => a _ fun pk hk => (only_keys y.read.1 _ pk hk).trans (congrFun source_read _), fun _ => id⟩
theorem sound_fixed (t) : Sound (F := extracted b T) code Play.read h G t := fun y => by
  obtain ⟨r, e, hr⟩ := code_spec derives verifies hf y
  refine ⟨r, e, fun pairs hp => ?_⟩
  obtain ⟨rfl, a⟩ := hr pairs hp
  exact ⟨fun _ => trivial, fun _ => a _ fun _ _ => rfl, fun _ => id⟩
end

theorem carried_of (derives : Derives) (verifies : Verifies) : Carried := fun _ _ r =>
  ⟨fun A => cells_le (fun G T => sound_digest derives verifies (apart.2 (both G T) r)) A,
    fun T _ A => cells_le (fun G t => sound_fixed derives verifies (apart.2 (both G T) r) t) A⟩

theorem bound_of (derives : Derives) (verifies : Verifies) : Bound := by
  intro b U n _ _
  let i : Fintype (In suite) := inferInstance
  refine ⟨fun A hA => ?_, fun T A hA => ?_⟩
  · let _ : Fintype (digested b).proof.In := i
    have e : reading A = readerOf (F := digested b) Play.read padded A frames padded := rfl
    have le := bytes_le (F := digested b) frames (fun T => askOf (F := digested b) padded fun α => padded (T α))
      (fun G T => both G T) (fun G T z => askOf_via (F := digested b) padded G _ z) (sha := id)
      (unif_read frames_inj cells_width _ _ _ _) (fun G T r => sound_digest derives verifies (apart.2 (both G T) r)) A _
      (readerOf_whole (F := digested b) Play.read padded A frames padded)
    obtain ⟨h1, h2, h3⟩ := demand b U n n _ (readerOf_hashes (F := digested b) Play.read padded A frames padded hA)
    rw [e]
    exact ⟨le.trans h1, le.trans h2, h3 (readerOf_reads (F := digested b) Play.read padded A frames padded hA
      fun y => places_le (keys_le y))⟩
  · let _ : Fintype (extracted b T).proof.In := i
    refine le_trans (bytes_le (F := extracted b T) frames (fun _ => askOf (F := extracted b T) padded fun α => padded (T α))
      (fun G _ => both G T) (fun G _ z => askOf_via (F := extracted b T) padded G _ z) (unif_fixed frames_inj cells_width _ _ _ T)
      (fun G t r => sound_fixed derives verifies (apart.2 (both G T) r) t) A (fixed T A) fun _ _ _ => rfl) ?_
    exact (bounds b U n).2 _ _ fun pk _ _ => askOf_calls (F := extracted b T) Play.read padded A frames _ (hA pk)
theorem refined_of (derives : Derives) (verifies : Verifies) : Refined := by
  intro h G T hf y
  let X : Ext := ⟨h, slice Tables.terms, slice Tables.constants⟩
  have hu : Under X G T := ⟨terms_slice, constants_slice, hf⟩
  obtain ⟨o, e, ho⟩ := WP.spec_imp_exists (derives G T hu Unit ⟨⟩ () y.list)
  unfold code
  dsimp only
  rw [e]
  cases o with
  | Err _ =>
    simp only [bind_ok]
    refine congrArg _ (if_neg fun a => ?_).symm
    have hl := a.1
    unfold Play.keys at hl
    split at hl
    · exact ho.2 hl
    · exact absurd hl.1 (by simp)
  | Ok t =>
    have hk : y.keys = y.list.val.map fun k => bytes k.val := if_pos (by simpa using ho.1.2.1)
    rw [← hk] at ho
    obtain ⟨hl, ⟨cb, hr, -, -, hid, -⟩, -⟩ := ho
    obtain ⟨v, e', hv⟩ := WP.spec_imp_exists (verifies G T hu Unit ⟨⟩ () t.id.to_slice y.header y.message y.object)
    rw [show t.id.to_slice.val = t.id.val by simp, hid] at hv
    have h8 : (bytes y.header.val).length = y.header.length := Refine.Aggregate.bytes_length _
    simp only [bind_ok]
    rw [e']
    cases v with
    | Err r =>
      simp only [bind_ok]
      refine congrArg _ (if_neg fun a => ?_).symm
      have a := accepted_of hl hr (h8 ▸ a.2.1) a.2.2.1 a.2.2.2
      rw [a] at hv
      cases r <;> cases hv
    | Ok indices =>
      simp only [bind_ok]
      have l := outcome_laid hv.1
      rw [if_pos ⟨hl, h8 ▸ l.1, l.2, accepts_verify hl hr (fun _ _ => rfl) (outcome_accepted hv.1)⟩]
      exact congrArg (fun x => Result.ok (some x)) (pairs_of hv.2 fun i => (y.keys.getD i [], bytes y.message.val))

theorem extraction : (Aggregate.Registered.system suite).Extracts (Aggregate.Registered.error suite) := by
  first | exact Aggregate.Registered.extracts.1.1 | exact Aggregate.Registered.extracts.2.1
theorem counted_of (derives : Derives) (verifies : Verifies) : Counted := by
  intro n T _ _ _ A hA
  have ex := extraction
  refine missed_le (w := 216) (Φ := cells suite tag) frames_inj cells_width (Aggregate.Registered.system suite).finite
    (Aggregate.Registered.system suite).inhabited (Aggregate.Registered.system suite).rel (Aggregate.Registered.system suite).verify
    (Aggregate.Registered.system suite).extract ex T code (fun y : Play => ((pairsOf T, y.read.1), y.read.2)) _
    (fun G r y => ?_) (fun y log hw => ?_) A hA
  swap
  · dsimp only at hw ⊢
    generalize y.read = z at hw ⊢
    exact rel_holds (c := suite) hw
  obtain ⟨o, e, ho⟩ := code_spec derives verifies (apart.2 (both G T) r) y
  refine ⟨o, e, fun h1 => ?_⟩
  obtain ⟨pairs, rfl⟩ := Option.isSome_iff_exists.1 h1
  have a := (ho pairs rfl).2 (pairsOf T) fun _ _ => rfl
  dsimp only
  generalize y.read = z at a ⊢
  exact a

/-! ## For the witness -/

theorem framed (h : Sha) : ∃ G T, frames.Frames h (both (w := 216) (w' := 5474) G T) :=
  ⟨fun c i => (cells suite tag).read h c i, _, Framing.frames_both fun c i hi => dif_pos (hi.trans_le (cells_width c))⟩
theorem under_met (h : Sha) : ∃ G T, Under ⟨h, slice Tables.terms, slice Tables.constants⟩ G T :=
  let ⟨G, T, hf⟩ := framed h; ⟨G, T, terms_slice, constants_slice, hf⟩
theorem prefix_free {z z' j j'} (h : 0 < frames.width z) (h' : 0 < frames.width z') (e : frames.frame z j <+: frames.frame z' j') :
    frames.frame z j = frames.frame z' j' := cells_prefix tagged h h' e

end Refine.FlatRegistered.Listed
