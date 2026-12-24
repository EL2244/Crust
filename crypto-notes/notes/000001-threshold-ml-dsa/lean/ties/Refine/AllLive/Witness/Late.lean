import Refine.AllLive.Witness.Sealed
import Refine.AllLive.Witness.Through
/-! # A reply under the head of another step is set aside -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row seedOf cell_zero shift_zero)
attribute [local irreducible] Row.choose w1Encode Common.sampleInBall Rime.Live.fine replyHead
theorem lateMet : LateMet := by
  let _ := calls φ₀ O₀
  obtain ⟨empty, he⟩ := holds_slice [] (by decide)
  have h := (correct.1 φ₀ O₀ computes₀ row row_mem seedOf 0 0 empty empty fun _ => rfl).1
  have p (k) : drawn₀.pick O₀ k = some (picked₀ drawn₀.mu) := by
    rw [← pick_zero ⟨0, 0, 0, 0, drawn₀.mu, 0, [], 0⟩ rfl k]
    simp only [Drawn.pick, Drawn.opened, drawn₀, Pi.zero_apply, Common.image_zero, cell_zero, sum_const_zero, pickOf, openedAt, run,
      at_commitPad, sub_zero]
  have s : (drawn₀.signature O₀).isSome := by
    rw [Drawn.signature, List.findSome?_isSome_iff]
    refine ⟨_, first_asked (fun _ => rfl) (by rw [p]; rfl), ?_⟩
    rw [p, Option.bind_some, show modq (drawn₀.sum _ (picked₀ drawn₀.mu)).1 = 0 by
      simp only [Drawn.sum, drawn₀, Pi.zero_apply, sum_const_zero, shift_zero, add_zero, Prod.fst_zero, modq_zero]]
    exact combined _
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 s
  rw [he, drawn_zero, Option.map_some, hσ] at h
  have run (ask) := (same φ₀ O₀ computes₀ row row_mem seedOf 0 0 ask empty empty fun _ => rfl).trans h
  have big := usize_big
  have h := run (.repeat _ 0#u8)
  unfold linked at h
  obtain ⟨x₀, e₀, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨⟨record, parcels⟩, ed, h⟩ := of_bind h
  obtain ⟨x, e1, h⟩ := of_bind h
  obtain ⟨g, e2, h⟩ := of_bind h
  obtain ⟨c, e3, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨s₀, e4, h⟩ := of_bind h
  obtain ⟨⟨q, s₁⟩, e5, h⟩ := of_bind h
  obtain ⟨v, e6, h⟩ := of_bind h
  obtain ⟨vs, -, h⟩ := of_bind h
  obtain ⟨⟨_, s₂⟩, e7, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨⟨_ | _, s₃⟩, e8, h⟩ := of_bind h
  · cases (Prod.mk.inj (Option.some.inj (Result.ok_injective h))).2
  obtain ⟨_, -, h⟩ := of_bind h
  obtain ⟨⟨_ | out, s₄⟩, e9, h⟩ := of_bind h
  · cases (Prod.mk.inj (Option.some.inj (Result.ok_injective h))).2
  replace e1 := of_passes (of_parties (n := 4) e1)
  replace e3 := of_passes (of_parties (n := 4) e3)
  replace e6 := of_passes (of_parties (n := 4) e6)
  have l₁ : Led g s₁ _ := .reveal (.committed (of_passes e4)) (of_steps e5)
  obtain ⟨R, desk, ⟨M, D, -⟩, L, K⟩ := wraps φ₀ O₀ computes₀
  obtain ⟨r, hr, rec, -, hg⟩ := Linked.read_ok M (of_passes e2)
  have l₀ : Led g s₀ _ := .committed (of_passes e4)
  have z₀ : s₀.list.val = [] := by
    have k := at_ok (K.committed r hr g rec hg _ _) (of_passes e4)
    split at k; · cases k
    split at k; · cases k
    obtain ⟨ws, -, k⟩ := k
    obtain ⟨s, e, _, ⟨⟩, -, -, -, z⟩ := k.ok
    exact z
  obtain ⟨d₀, c₀⟩ := Linked.called D K hr hg (Linked.led D K hr hg l₀)
  have z₁ : dig s₁.session = 0 ∧ s₁.list.val = [] := by
    obtain ⟨res, s', -, k⟩ := at_ok (K.reveal r hr _ rec d₀ g c₀ _ _) (of_steps e5)
    cases res with
    | Err e => cases k
    | Ok v =>
      obtain ⟨z, a, e, -, k⟩ := k
      cases e
      exact ⟨k.trans (quiet_cut "session" (by decide) (by decide) ..), z₀⟩
  obtain ⟨d, c⟩ := Linked.called D K hr hg (Linked.led D K hr hg l₁)
  have t := at_ok (K.revealed r hr _ rec d g c vs) (of_steps e7)
  unfold Turn at t
  split at t; · cases t
  rename_i go
  have n : 0 < vs.val.length := by have := (tame hr).sizes; have := (not_not.1 go).2.2; simp only [Slice.length] at this; omega
  obtain ⟨w, ws, ev⟩ := List.exists_cons_of_length_pos n
  have hl (k) : (replyHead 0 1 k []).length = 64 := by unfold replyHead; exact first_len ..
  obtain ⟨w', hw⟩ := holds (replyHead 0 1 2 []) (by rw [hl]; decide)
  let vs' : Slice (alloc.vec.Vec U8) := .from (w' :: ws) (by simpa [ev] using vs.property)
  have e' : vs'.val = w' :: ws := Slice.from_val _ _
  have o : (owned vs'.val).getD 0 [] = replyHead 0 1 2 [] := by simp [e', owned, hw]
  have len : vs'.length = vs.length := by simp [Slice.length, e', ev]
  refine ⟨φ₀, O₀, _, computes₀, _, g, s₁, _, vs, vs', of_passes e2, l₁, ⟨_, _, of_steps e7⟩, by rw [len]; exact n,
    by rw [o, z₁.1], by rw [z₁.1, z₁.2]; exact Sealed.heads, ?_⟩
  obtain ⟨y, e, t'⟩ := spec_imp_exists (K.revealed r hr _ rec d g c vs')
  unfold Turn at t'
  rw [if_neg (by rw [len]; exact go), if_pos (fun u => by
    have := u 0 (by rw [len]; exact n)
    rw [o, z₁.1, z₁.2] at this
    exact Sealed.heads (this.eq_of_length ((hl 1).trans (hl 2).symm)))] at t'
  exact e.trans (congrArg ok t')
end AllLive.Tie.Witness
