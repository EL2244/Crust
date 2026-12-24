import Refine.MoulinSealed.Proof.Chain
import Refine.MoulinSealed.Witness.Run
/-! # An opening that succeeds -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le span_loop slice_eq array_eq
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority

/-- For all tables and shared pair keys, three parties seal one byte each, one of them as its last message, and the coordinator opens them. -/
def Unseals : Prop := System.Platform.numBits = 64 → ∀ (X : Tables) (K : Party three → Party three → Dig) (hedge : Party three → Dig) (m : Party three → Fin
    256),
  (∀ a b, K a b = K b a) → ∃ (R : Reading three) (c : sealed.chain.Chain) (g : group.Group) (set last : Slice _) (ms : Heard) (w : Party three → Option
      Bytes) (o : sealed.chain.Opened),
  R.X = X ∧ R.listed.length = 3 ∧ Lists R g R.listed [] ∧ Hears R.listed ms w ∧ Marks R.listed last {2} ∧
  (∀ j, w j = some (closedBytes (R.asks j (K j) (hedge j) (.close .view (digest c.view) Finset.univ (decide (j = 2)) [m j])))) ∧
  c.open (X := X.ext) g set last ms = ok (.Ok o) ∧ Shows R.listed o.messages fun j => some [m j]
theorem unseals : Unseals := by
  intro bits X K hedge m sym
  let R := coded X
  let c : sealed.chain.Chain := ⟨true, arr _ 0, 3#usize⟩
  let y (j) := closedBytes (R.asks j (K j) (hedge j) (.close .view (digest c.view) Finset.univ (decide (j = 2)) [m j]))
  have ly (j) : (y j).length ≤ 2 ^ 10 := by
    have : (others (Finset.univ : Finset (Party three)) j).length ≤ 3 := by rw [others, Finset.length_sort]; exact Finset.card_le_univ _
    simp only [y, asks_close, closedBytes, List.length_append, List.flatMap_map, Sealed.under, List.length_mapIdx, List.length_replicate, List.length_singleton]
    rw [flat_length]; split <;> [rw [List.flatMap_map, flat_length]; rw [List.flatMap_nil, List.length_nil]] <;> omega
  have C := chain_claim R bits
  have L : Lists R seat.group (R.listed) [] := ⟨seated.rising, seated.few, seated.old, ⟨rfl, rfl⟩, seated.number⟩
  let ms : Heard := (vecOf [some (octets (y 0) (ly 0)), some (octets (y 1) (ly 1)), some (octets (y 2) (ly 2))]).deref
  have em : ms.val = _ := (Slice.from_val ..).trans (vecOf_val ..)
  have H : Hears R.listed ms fun j => some (y j) := fun p j e => by
    refine ⟨?_, fun _ u => by cases u; exact (ly j).trans_lt (by decide)⟩
    rw [em]
    match p, e with
    | 0, e | 1, e | 2, e => cases e; simp [octets_bytes]
    | p + 3, e => cases e
  have M : Marks R.listed (vecOf [2#usize]).deref {2} := fun p j e => by
    rw [show (vecOf [2#usize]).deref.val = _ from (Slice.from_val ..).trans (vecOf_val ..)]
    match p, e with
    | 0, e | 1, e | 2, e => cases e; decide
    | p + 3, e => cases e
  have u := C.honest .view (digest c.view) (nats seat.group.old.deref.val) Finset.univ {2} K hedge (fun j => [m j]) (fun j => some (y j)) sym (fun _ _ =>
      by simp)
    fun j _ => by rw [show decide (j ∈ ({2} : Finset (Party three))) = decide (j = 2) from decide_eq_decide.2 Finset.mem_singleton]
  rw [show (Finset.univ : Finset (Party three)).sort (· ≤ ·) = R.listed by
    rw [show Finset.univ = reading.listed.toFinset by decide]; exact sort_rising seated.rising] at u
  have se : senders seat.group c.round.val R.listed [] = R.listed := if_neg fun v => by cases v.1
  obtain ⟨r, e, h⟩ := spec_imp_exists (C.opens c seat.group R.listed [] seat.group.old.deref _ {2} ms _ L H M (by rw [se]; nofun))
  rw [se, u] at h
  obtain ⟨o, rfl, h, -⟩ := h
  exact ⟨R, c, _, _, _, ms, _, o, rfl, rfl, L, H, M, fun _ => rfl, e, by simpa using h⟩
end Refine.MoulinSealed
