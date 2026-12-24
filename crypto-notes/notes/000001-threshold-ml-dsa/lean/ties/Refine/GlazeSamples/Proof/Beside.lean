import Refine.GlazeSamples.Statement.Beside
import Refine.GlazeJoined.Proof.Sign.Answer
import Refine.GlazeLasting.Proof.Session.Base
/-! # Messages beside the channel, and the bits of a product -/
noncomputable section
namespace Refine.GlazeSamples.Beside.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples
open Common (Bytes)
open GlazeJoined.Sign (frames frames_succ frames_none le_two two_at)

theorem put_spec (m : Slice U8) (out : alloc.vec.Vec U8) (h : out.length + m.length + 2 ≤ Usize.max) :
    beside.put m out ⦃ r => bytes r.val = bytes out.val ++ Glaze.two m.length ++ bytes m.val ⦄ := by
  unfold beside.put
  simp only [lift, bind_tc_ok]
  step as ⟨a, ea⟩
  have la : a.val.length = out.val.length + 2 := by simp [ea]
  step as ⟨b, eb⟩
  rw [eb, ea, bytes_append, bytes_append]
  exact congrArg (fun x => bytes out.val ++ x ++ bytes m.val) (by simpa using Glaze.Rd.two_cast m.len)
theorem end_spec (w : Usize.max = 2 ^ 64 - 1) (b : Slice U8) (hb : b.length < 2 ^ 40) (p : Usize) (hp : p.val ≤ b.val.length) : beside.end b p ⦃ o =>
    let y := (bytes b.val).drop p.val; if 2 ≤ y.length ∧ number (y.take 2) ≤ y.length - 2 then ∃ e ∈ o, e.val = p.val + 2 + number (y.take 2) else o = none ⦄ := by
  unfold beside.end
  simp only [lift, bind_tc_ok, List.length_drop, bytes_length]
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun q eq => ?_
  have eq : q.val = p.val + 2 := eq
  split
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
  have le : p.val + 2 ≤ b.val.length := by scalar_tac
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun q1 e1 => spec_bind (Slice.index_usize_spec b p (by scalar_tac)) fun x ex =>
    spec_bind (Usize.add_spec (by scalar_tac)) fun q2 e2 => spec_bind (Slice.index_usize_spec b q2 (by scalar_tac)) fun y ey => ?_
  have e1 : q1.val = p.val + 2 := e1
  have e2 : q2.val = p.val + 1 := e2
  have ln := le_two x y
  have lt : (UScalar.cast .Usize (core.num.U16.from_le_bytes (Array.make 2#usize [x, y]))).val < 2 ^ 16 := by scalar_tac
  generalize UScalar.cast .Usize _ = len at ln lt ⊢
  rw [show [x, y] = (b.val.drop p.val).take 2 by simp only [ex, ey, e2]; exact two_at _ _ (by omega), bytes_take, bytes_drop] at ln
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun e ee => ?_
  rw [← ln]
  split
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)]; exact ⟨e, rfl, by omega⟩)
theorem spans_spec (w : Usize.max = 2 ^ 64 - 1) (b : Slice U8) (n : Usize) (hb : b.length < 2 ^ 40) : beside.spans b n ⦃ o =>
    o.map (·.val.map (spanned (bytes b.val))) = GlazeJoined.Pool.framed n.val (bytes b.val) ∧
      ∀ v ∈ o, v.val.length = n.val ∧ ∀ s ∈ v.val, s.1.val ≤ s.2.val ∧ s.2.val ≤ b.val.length ⦄ := by
  let I (v : alloc.vec.Vec (Usize × Usize)) (p : Usize) (f : Bool) : Prop := v.val.length ≤ n.val ∧ p.val ≤ b.val.length ∧
    (∀ x ∈ v.val, x.1.val ≤ x.2.val ∧ x.2.val ≤ p.val) ∧ if f then (frames v.val.length).run (bytes b.val) =
      some (v.val.map (spanned (bytes b.val)), (bytes b.val).drop p.val) else (frames n.val).run (bytes b.val) = none
  unfold beside.spans beside.spans_loop
  refine spec_bind (loop.spec_decr_nat (fun s => n.val - s.1.val.length + if s.2.2 then 1 else 0) (fun s => I s.1 s.2.1 s.2.2)
    (fun s => I s.1 s.2.1 s.2.2 ∧ (s.2.2 → s.1.val.length = n.val)) _ _ ?_ ?_) ?_
  rotate_left
  · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [alloc.vec.Vec.with_capacity], rfl⟩
  rotate_right
  · rintro ⟨v, p, f⟩ inv
    obtain ⟨h1, h2, h3, h4⟩ := id inv
    dsimp only at h1 h2 h3 h4
    simp only [beside.spans_loop.body]
    cases f
    · exact (spec_ok _).2 ⟨inv, nofun⟩
    simp only [if_true] at h4 ⊢
    split
    · rename_i c
      have c : v.val.length < n.val := by scalar_tac
      refine spec_bind (end_spec w b hb p h2) fun o ho => ?_
      dsimp only at ho
      split at ho
      · rename_i t
        obtain ⟨e, rfl, ee⟩ := ho
        have t' := t
        simp only [List.length_drop, bytes_length] at t'
        refine spec_bind (Usize.add_spec (by scalar_tac)) fun q eq => spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)) fun v' ev => (spec_ok _).2 ?_
        have eq : q.val = p.val + 2 := eq
        have l : v'.val.length = v.val.length + 1 := by simp [ev]
        refine ⟨⟨by show v'.val.length ≤ _; omega, by show e.val ≤ _; omega, fun z hz => ?_, ?_⟩, by show n.val - v'.val.length + 1 < n.val - v.val.length + 1; omega⟩
        · rw [show (v', e, true).1 = v' from rfl, ev] at hz
          rcases List.mem_append.1 hz with c | c
          · have := h3 z c; show _ ∧ _ ≤ e.val; omega
          · rw [List.mem_singleton.1 c]; show q.val ≤ e.val ∧ e.val ≤ e.val; omega
        · show (frames v'.val.length).run _ = some (v'.val.map _, List.drop e.val _)
          rw [l, frames_succ, h4, Option.bind_some, if_pos t]
          simp only [List.drop_drop, ev, List.map_append, List.map_singleton, spanned, eq, ee, Nat.add_sub_cancel_left]
      · rename_i t
        subst ho
        refine (spec_ok _).2 ⟨⟨h1, h2, h3, frames_none c ?_⟩, by show n.val - v.val.length + 0 < n.val - v.val.length + 1; omega⟩
        rw [frames_succ, h4, Option.bind_some, if_neg t]
    · exact (spec_ok _).2 ⟨inv, fun _ => by show v.val.length = _; scalar_tac⟩
  · rintro ⟨v, p, f⟩ ⟨⟨h1, h2, h3, h4⟩, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    cases f
    · refine (spec_ok _).2 ⟨?_, nofun⟩
      rw [GlazeJoined.Pool.framed, ← frames, Glaze.Parse.all, show (frames n.val).run _ = none from h4]; rfl
    simp only [if_true] at h4 ⊢
    rw [h5 rfl] at h4
    show (if p = b.len then ok (some v) else ok none) ⦃ _ ⦄
    split
    · rename_i c
      have c : p.val = b.val.length := by scalar_tac
      refine (spec_ok _).2 ⟨?_, fun _ e => by cases e; exact ⟨h5 rfl, c ▸ h3⟩⟩
      rw [GlazeJoined.Pool.framed, ← frames, Glaze.Parse.all, h4, List.drop_of_length_le (by simp [c])]; rfl
    · rename_i c
      have c : p.val ≠ b.val.length := by scalar_tac
      refine (spec_ok _).2 ⟨?_, nofun⟩
      obtain ⟨x, y, e⟩ := List.exists_cons_of_length_pos (l := (bytes b.val).drop p.val) (by simp; omega)
      rw [GlazeJoined.Pool.framed, ← frames, Glaze.Parse.all, h4, e]; rfl

end Refine.GlazeSamples.Beside.Own
namespace Refine.GlazeSamples
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust

theorem Beside.claim : Beside.Claim := fun w => ⟨Own.put_spec, Own.spans_spec w.max⟩
theorem Bits.holds : Bits := fun s a b =>
  spec_mono (GlazeLasting.product_bits_spec s (by omega) (by omega)) fun r h => by rw [h, GlazeLasting.bits_eq a]

end Refine.GlazeSamples
