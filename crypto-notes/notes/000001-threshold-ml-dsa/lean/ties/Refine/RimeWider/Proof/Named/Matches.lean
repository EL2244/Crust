import Refine.RimeWider.Statement
import Refine.RimeWider.Proof.Named.Tools
import Refine.RimeWider.Proof.Ends.Sources
/-! # Honest heads fit -/
noncomputable section
namespace Refine.RimeWider.Heads
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)

theorem fit : Matches := by
  intro φ a n n' c ctx msg q ln sub ld e
  obtain ⟨z, ez, e⟩ := Ends.bind_ok e
  obtain ⟨_, rd, ez⟩ := Ends.bind_ok ez
  obtain ⟨mu, em, ez⟩ := Ends.bind_ok ez
  cases ez
  cases e
  refine ⟨List.prefix_append .., fun r m h => ?_⟩
  rw [Signer.onReveal, taken] at h
  split at h
  swap; · cases h
  rw [List.drop_left] at h
  dsimp only at h
  cases ew : a.reveal φ c (le 8 (bitset n.d.S) ++ n.d.digests ++ n.d.sum) ctx msg <;> rw [ew] at h <;> cases h
  iterate 5 obtain ⟨_, -, ew⟩ := Ends.bind_ok ew
  obtain ⟨mu', em', ew⟩ := Ends.bind_ok ew
  cases em.symm.trans em'
  cases ew
  have s : setOf (num (le 8 (bitset n.d.S) ++ n.d.digests ++ n.d.sum) 0 8) = n.d.S := by
    rw [num, part, List.drop_zero, List.append_assoc, List.take_left' (le_length ..), number_le,
      Nat.mod_eq_of_lt (show _ < 256 ^ 8 from bitset_lt sub), setOf_bitset sub]
  have d1 : part (le 8 (bitset n.d.S) ++ n.d.digests ++ n.d.sum) 8 (64 * a.g.ρ.T) = n.d.digests := by
    rw [part, List.append_assoc, List.drop_left' (le_length ..), List.take_left' ld]
  have d2 : (le 8 (bitset n.d.S) ++ n.d.digests ++ n.d.sum).drop (8 + 64 * a.g.ρ.T) = n.d.sum := List.drop_left' (by simp [ld])
  have gid : a.g.gid φ = n.d.gid := (Ends.need_ok rd).1
  refine ⟨?_, ?_, s, d1⟩ <;> simp only [s, d1, d2, gid]
  exact List.prefix_append ..

theorem bind_err {α β : Type} {x : Except Why α} {f : α → Except Why β} {w} (h : x >>= f = .error w) :
    x = .error w ∨ ∃ a, x = .ok a ∧ f a = .error w := by
  cases x with
  | error e => cases h; exact .inl rfl
  | ok a => exact .inr ⟨a, rfl, h⟩
theorem need_err {p : Prop} {w w'} (h : need p w = .error w') : w' = w := by unfold need at h; split at h <;> cases h; rfl
theorem heads {st S x v β} {f : List Bytes → Except Why β} {j} (h : bodiesOf st S x v >>= f = .error (.party j)) :
    ∀ i ∈ members S, head st i x <+: valueOf S v i := by
  obtain h | ⟨_, h, -⟩ := bind_err h
  · obtain h | ⟨_, h, -⟩ := bind_err h
    · cases need_err h
    · exact Ends.need_ok h
  · obtain ⟨_, h, -⟩ := Ends.bind_ok h; exact Ends.need_ok h
/-- The coordinator names a signer only if all values have the heads of this step and session. -/
theorem names (φ) (n : Front) (g v j) :
    (n.revealed φ g v = .error (.party j) → ∀ i ∈ members n.d.S, head 2 i n.ssid <+: valueOf n.d.S v i) ∧
    (n.flagged φ g v = .error (.party j) → ∀ i ∈ members n.d.S, head 3 i n.ssid <+: valueOf n.d.S v i) ∧
    (n.responded φ g v = .error (.party j) → ∀ i ∈ members n.d.S, head 4 i n.ssid <+: valueOf n.d.S v i) ∧
    ∀ S nm, Front.committed φ g S nm v = .error (.party j) → ∀ i ∈ members S, head 1 i nm <+: valueOf S v i := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun S nm h => ?_⟩ <;> obtain h | ⟨_, -, h⟩ := bind_err h
  all_goals first | cases need_err h | exact heads h
theorem back_names_nobody (φ) (u : Run) (b w) (h : u.onReply φ b = .ok (.back w)) : w = .malformed ∨ w = .nobody := by
  unfold Run.onReply at h
  split at h
  · cases h; split <;> simp [*]
  · cases e : u.reply φ b <;> rw [e] at h <;> cases h
theorem flag_names_none (φ) (a : Signer) (r seeds j) : a.flag φ r seeds ≠ .error (.party j) := fun h => by
  iterate 3 (obtain h | ⟨_, -, h⟩ := bind_err h; · cases need_err h)
  obtain h | ⟨_, -, h⟩ := bind_err h
  · generalize every _ _ = o at h
    cases o <;> cases h
  · cases h
theorem flagIn_names_none (φ) (a : Signer) (r seeds j Λ) : a.flagIn φ Λ r seeds ≠ .error (.party j) := fun h => by
  obtain h | ⟨_, -, h⟩ := bind_err h
  · cases need_err h
  · exact flag_names_none φ a r seeds j h
theorem flag_spares (φ) (a : Signer) (r : Revealed) (d d' : Desk) (v seeds) (e : d.revealed φ a.g v = .ok (seeds, d')) (eS : r.S = d.S)
    (ed : r.digests = d.digests) : a.flag φ r seeds ≠ .error .coordinator := fun h => by
  iterate 2 obtain ⟨_, -, e⟩ := Ends.bind_ok e
  obtain ⟨_, k, e⟩ := Ends.bind_ok e
  cases e
  iterate 2 (obtain h | ⟨_, -, h⟩ := bind_err h; · cases need_err h)
  obtain h | ⟨_, -, h⟩ := bind_err h
  · rw [need, if_pos (eS ▸ ed ▸ blame_ok k)] at h; cases h
  obtain h | ⟨_, -, h⟩ := bind_err h
  · generalize every _ _ = o at h
    cases o <;> cases h
  · cases h
theorem relay_names (φ) (t : Relay) (v j) (h : t.step φ v = .error (.party j)) :
    t.seen.round = 7 ∧ ∀ i ∈ t.d.ρ.parties, t.Takes φ i v[i - 1]! := by
  obtain h | ⟨_, -, h⟩ := bind_err h; · cases need_err h
  obtain h | ⟨_, k, h⟩ := bind_err h; · cases need_err h
  obtain h | ⟨_, -, h⟩ := bind_err h
  swap; · cases h
  refine ⟨by_contra fun c => ?_, Ends.need_ok k⟩
  rw [blame, List.find?_eq_none.2 fun _ _ => by simp [c]] at h
  cases h
theorem naming : Naming := ⟨names, back_names_nobody,
  fun φ a r seeds j => ⟨flag_names_none φ a r seeds j, flagIn_names_none φ a r seeds j⟩,
  fun φ a r d d' v seeds e eS ed => ⟨flag_spares φ a r d d' v seeds e eS ed, fun _ h => by
    obtain h | ⟨_, -, h⟩ := bind_err h
    · cases need_err h
    · exact flag_spares φ a r d d' v seeds e eS ed h⟩, relay_names⟩
end Refine.RimeWider.Heads
