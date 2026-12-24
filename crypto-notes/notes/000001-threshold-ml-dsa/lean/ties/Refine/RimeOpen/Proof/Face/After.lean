import Refine.RimeOpen.Proof.Face.Base
import Refine.RimeOpen.Proof.Host
/-! # What the inner calls leave -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
open rime.judge (OpenSession)
open rime.open_link (OpenSigner OpenCoordinator)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)} [X : rime.Ext] {J : OpenSession → Record φ κ → Prop}
  {y : group.Group} (hJ : Judges O g J y) {x : OpenSession} {t : Record φ κ} (hx : J x t)
omit X in
theorem of_bind {α β : Type} {x : Result α} {f : α → Result β} {b : β} (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp_all [bind_tc_ok]
/-- A refusal of reveal leaves the session as it is. -/
theorem reveal_still {x x' : OpenSession} {y' ctx msg aud a} (e : OpenSession.reveal x y' ctx msg aud = ok (.Err a, x')) : x' = x := by
  unfold OpenSession.reveal at e
  dsimp only at e
  split at e
  · cases Result.ok_injective e; rfl
  obtain ⟨⟨r, z⟩, t, e⟩ := of_bind e
  rcases r with v | b
  · obtain ⟨_, c, e⟩ := of_bind e
    cases Result.ok_injective c
    dsimp only at e
    iterate 15 obtain ⟨_, -, e⟩ := of_bind e
    cases Result.ok_injective e
  have : z = x := by
    unfold OpenSession.turn at t
    rw [array_ne, bind_tc_ok] at t
    dsimp only at t
    split_ifs at t <;> try (cases Result.ok_injective t; rfl)
    obtain ⟨_, -, t⟩ := of_bind t
    cases Result.ok_injective t
  obtain ⟨_, c, e⟩ := of_bind e
  cases Result.ok_injective c
  dsimp only at e
  obtain ⟨_, -, e⟩ := of_bind e
  cases Result.ok_injective e
  exact this
include hJ hx
theorem signed_after (w) : ∃ r x', OpenSession.signed x y w = ok (r, x') ∧ ∃ t', J x' t' ∧ t'.S = t.S := by
  obtain ⟨⟨r, x'⟩, e, h⟩ := spec_imp_exists (hJ.signed x t w hx)
  refine ⟨r, x', e, still (P := fun t' => t'.S = t.S) h rfl rfl fun all nx => ?_⟩
  obtain ⟨c, hc⟩ := any_values (fun c => .sign c) is_sign all fun _ => .idle
  exact ⟨_, (nx c hc).2, rfl⟩
theorem revealed_after (hℓ : ℓ ∈ lines) (w) : ∃ r x', OpenSession.revealed x y w = ok (r, x') ∧ (∃ t', J x' t' ∧ t'.S = t.S) ∧
    ∀ out, r = .Ok out → w.length = ℓ.t ∧ out.val.length = ℓ.t ∧ ∀ b ∈ out.val, b.val ≠ [] ∧ Room (b.val.length + 8192) := by
  obtain ⟨⟨r, x'⟩, e, h⟩ := spec_imp_exists (hJ.revealed x t w hx)
  refine ⟨r, x', e, still (P := fun t' => t'.S = t.S) h rfl rfl fun all nx => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := any_values (fun c => .reveal c) is_reveal all (0, [], 0)
    have := nx c hc
    dsimp only at this
    split_ifs at this <;> exact ⟨_, this.2, rfl⟩
  rintro out rfl
  have hw : w.length = ℓ.t := by
    by_contra n
    change AtStep _ _ _ _ _ _ _ _ _ _ at h
    unfold AtStep at h
    rw [if_pos (.inr n)] at h
    exact not_refuses h.1
  obtain ⟨nx, all⟩ := took h
  obtain ⟨c, hc⟩ := any_values (fun c => .reveal c) is_reveal all (0, [], 0)
  have := nx c hc
  dsimp only at this
  split_ifs at this
  · exact (not_refuses this.1).elim
  have q := gives_ok this.1
  unfold Each at q
  have hS : t.S.1.card = ℓ.t := t.S.2
  refine ⟨hw, by simpa [owned, hS] using congrArg List.length q, fun b hb => ?_⟩
  have m : bytes b.val ∈ owned out.val := List.mem_map_of_mem hb
  rw [q] at m
  obtain ⟨j, -, ej⟩ := List.mem_map.1 m
  have len := congrArg List.length ej
  simp only [signRequestBytes, List.length_append, row_length, listOf_length, length_B, Rust.bytes_length] at len
  have := Finset.card_erase_le (s := t.S.1) (a := j)
  have := line_sizes hℓ
  have := Sess.big
  exact ⟨fun e => by rw [e, List.length_nil] at len; omega, by unfold Room; omega⟩
theorem pair_after (own : U16) (q c : Slice U8) (hq : Room q.length) : ∃ r x', host.OpenSession.request_pair x y own q c = ok (r, x') ∧
    (∃ t', J x' t' ∧ t'.S = t.S) ∧ ∀ out, r = .Ok out → out.val.length = q.val.length + 4675 := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (hJ.pair x t own q c hx hq)
  obtain ⟨⟨r', x'⟩, e', rfl, h'⟩ := spec_imp_exists (Host.notes x y own q c r e)
  refine ⟨_, x', e', ?_, ?_⟩
  · split at h'
    · obtain ⟨w, -, s⟩ := h'
      exact ⟨_, at_ok (hJ.silent x t w hx) s, rfl⟩
    · subst h'; exact ⟨t, hx, rfl⟩
  rintro out rfl
  split_ifs at h with c1 c2
  · exact (not_refuses h).elim
  · exact (not_refuses h).elim
  simp only [not_or, not_forall, not_not] at c1
  obtain ⟨-, -, j, hj, ho⟩ := c1
  replace h := h j hj ho
  split_ifs at h with c3
  · exact (not_refuses h).elim
  obtain ⟨w, hw, ew, jw⟩ := decodes O g c3
  obtain ⟨⟨sd, ns, sig⟩, rfl⟩ := is_reveal w hw
  have l := four_seeds jw
  rw [show revealBytes (sd, ns, sig) = bytes c.val from ew, Rust.bytes_length] at l
  rw [gives_ok h, List.length_append, List.length_append, List.length_take, List.length_drop]
  omega
end Rime.Tie.OpenTie.Face
