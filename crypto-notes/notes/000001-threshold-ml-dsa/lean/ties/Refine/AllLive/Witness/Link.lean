import Refine.AllLive.Witness.Run
import Refine.AllLive.Witness.Limits
import Refine.AllLive.Public
/-! # A run on the public calls that signs, and the values that it passes through -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Finset Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row seedOf cell_zero shift_zero)
attribute [local irreducible] Row.choose w1Encode Common.sampleInBall Rime.Live.fine

section
variable {α β σ : Type}
theorem of_bind {x : OptionT Result α} {f : α → OptionT Result β} {b} (h : (x >>= f).run = ok (some b)) :
    ∃ a, x.run = ok (some a) ∧ (f a).run = ok (some b) := by
  obtain ⟨_ | a, e, h⟩ := bind_ok (show x.run >>= _ = _ from h)
  · cases Result.ok_injective h
  · exact ⟨a, e, h⟩
theorem of_passes {x : Result (Res α)} {a} (h : (passes x).run = ok (some a)) : x = ok (.Ok a) := by
  obtain ⟨_ | _, e, h⟩ := bind_ok (show x >>= _ = _ from h) <;> cases Result.ok_injective h
  exact e
theorem of_steps {x : Result (Res α × σ)} {a s} (h : (steps x).run = ok (some (a, s))) : x = ok (.Ok a, s) := by
  obtain ⟨⟨_ | _, _⟩, e, h⟩ := bind_ok (show x >>= _ = _ from h) <;> cases Result.ok_injective h
  exact e
theorem of_parties {n : ℕ} {f : Fin (n + 1) → OptionT Result α} {v} (h : (parties f).run = ok (some v)) : (f 0).run = ok (some (v 0)) := by
  unfold parties Common.each at h
  obtain ⟨a, e, h⟩ := of_bind h
  obtain ⟨w, -, h⟩ := of_bind h
  cases Result.ok_injective h
  exact e
end
/-- n + 1 bytes other than these. -/
theorem other (n : ℕ) (l : List U8) : ∃ t : List U8, t.length = n + 1 ∧ t ≠ l :=
  (Classical.em (l = .replicate (n + 1) 0#u8)).elim (fun h => ⟨.replicate (n + 1) 1#u8, by simp, by
    rw [h, List.replicate_succ, List.replicate_succ]; exact fun c => absurd (List.cons.inj c).1 (by decide)⟩) fun h => ⟨_, by simp, Ne.symm h⟩

theorem linkedRun : LinkedRun := by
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
  obtain ⟨x₁, e₁, hx⟩ := find_ok (Y := ⟨φ₀, row, ∅, 0, 0⟩) M row_mem
  obtain rfl : x₀ = x₁ := Option.some.inj (Result.ok_injective (e₀.symm.trans e₁))
  refine ⟨φ₀, O₀, _, computes₀, ⟨row, row_mem, _, _, _, _, _, _, σ, run⟩,
    ⟨row, row_mem, _, _, _, _, _, hx, of_passes ed, (0 : Fin 5), _, _, _, _, e1⟩,
    ⟨_, _, _, g, _, _, out, _, of_passes e2, .flagged (.revealed l₁ (of_steps e7)) (of_steps e8), of_steps e9, rfl⟩, ?_, ?_, ?_⟩
  · obtain ⟨_, _, _, P, _, e1⟩ : ∃ s i b P x, link.Signer.load s i b P = ok (.Ok x) := ⟨_, _, _, _, _, e1⟩
    obtain ⟨-, _, -, _, _, -, -, _, -, -, t⟩ := Linked.load_ok M L e1
    have l : P.val.length = (untagged P).val.length + 32 := by simpa [recordTag, first_len] using congrArg List.length t
    obtain ⟨t, lt : t.length = 32, ne⟩ := other 31 (P.val.drop (untagged P).val.length)
    let P' : Slice U8 := .from ((untagged P).val ++ t) (by rw [List.length_append, lt, ← l]; exact P.property)
    have e : P'.val = (untagged P).val ++ t := Slice.from_val _ _
    refine ⟨_, _, _, P, P', ⟨_, e1⟩, Linked.slice_of (untagged_of (t := bytes t) (by rw [e, bytes_append]) (by simpa)), fun c => ne ?_⟩
    rw [← c, e, c, List.drop_left]
  · have l : 32 ≤ q.deref.val.length := by
      obtain ⟨-, r, hr, _, _, -, -, a, -, sx, -⟩ := Linked.load_ok M L e1
      by_contra c
      unfold link.Signer.reveal at e6
      rw [if_pos (by unfold link.HEAD; scalar_tac)] at e6
      cases Result.ok_injective e6
    obtain ⟨t, lt : t.length = 32, ne⟩ := other 31 (q.deref.val.take 32)
    let q' : Slice U8 := .from (t ++ q.deref.val.drop 32) (by rw [List.length_append, lt, List.length_drop]; exact le_trans (by omega) q.deref.property)
    have e : q'.val = t ++ q.deref.val.drop 32 := Slice.from_val _ _
    refine ⟨_, _, q.deref, q', _, _, ⟨_, _, _, _, e1⟩, ⟨_, _, _, e3⟩, ⟨_, e6⟩, Linked.slice_of ?_, by simp [Slice.length, e, lt], fun c => ne ?_⟩
    · rw [body_bytes, body_bytes, e, bytes_append, List.drop_left' (by simpa), bytes_drop]
    · rw [← c, e, List.take_left' lt]
  · obtain ⟨r, hr, rec, -, hg⟩ := Linked.read_ok M (of_passes e2)
    obtain ⟨d, c⟩ := Linked.called D K hr hg (Linked.led D K hr hg l₁)
    have t := at_ok (K.revealed r hr _ rec d g c vs) (of_steps e7)
    unfold Turn at t
    split at t; · cases t
    split at t; · cases t
    rename_i go un
    have n : 0 < vs.val.length := by have := (tame hr).sizes; have := (not_not.1 go).2.2; simp only [Slice.length] at this; omega
    obtain ⟨w, ws, ev⟩ := List.exists_cons_of_length_pos n
    have l : 64 ≤ w.val.length := by simpa [ev, owned, replyHead, first_len] using (not_not.1 un 0 n).length_le
    obtain ⟨t, lt : t.length = 64, ne⟩ := other 63 (w.val.take 64)
    let w' : alloc.vec.Vec U8 := .from (t ++ w.val.drop 64) (by rw [List.length_append, lt, List.length_drop]; exact le_trans (by omega) w.property)
    have e : w'.val = t ++ w.val.drop 64 := alloc.vec.Vec.from_val _ _
    let vs' : Slice (alloc.vec.Vec U8) := .from (w' :: ws) (by simpa [ev] using vs.property)
    have e' : vs'.val = w' :: ws := Slice.from_val _ _
    refine ⟨g, s₁, vs, vs', ⟨_, _, of_passes e2, l₁⟩, ⟨_, _, of_steps e7⟩, ?_, fun c => ne ?_⟩
    · simp only [e', ev, owned, List.map_cons, e, bytes_append, bytes_drop, List.drop_left' (show (bytes t).length = 64 by simpa)]
    · rw [c, ev] at e'
      rw [(List.cons.inj e').1, e, List.take_left' lt]
end AllLive.Tie.Witness
