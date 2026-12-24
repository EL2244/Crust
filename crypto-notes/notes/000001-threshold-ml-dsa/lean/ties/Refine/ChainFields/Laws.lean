import Refine.ChainFields.Main
import Refine.ChainRelay.Proof.Layout
import Rust.ChainAnnounced.Funs
/-! # Premises of the claims of other ties, proved of the translated code -/
namespace Refine.ChainFields.Laws
open Aeneas Aeneas.Std Aeneas.Std.WP chain_fields Spec
open Common (Bytes)

theorem varint_le (n : ℕ) : 1 ≤ (varint n).length ∧ (varint n).length ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih => rw [varint]; split; · simp
              have := ih (n / 128) (by omega); simp; omega
/-- The side certificate with other fields, the head and the rest against the bytes that were cut. -/
theorem cut_le {n b c h s} (e : cut n b = some (c, h, s)) (x : Bytes) :
    ({ c with fields := x } : Cert).bytes.length + h.length + s.length ≤ b.length + 2 * x.length := by
  obtain ⟨c', e1, e2⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e2
  split at e2 <;> cases e2
  unfold first at e1
  split at e1 <;> cases e1
  rename_i w _
  have := w.choose_spec.2.length_le
  have := varint_le x.length; have := varint_le w.choose.fields.length
  generalize w.choose = c at *
  simp only [Cert.bytes, List.length_append, List.length_take, List.length_drop] at *
  omega
theorem spread_le (part n : ℕ) : ∀ k b s a, spread part n k b s = some a → a.length ≤ k * part
  | 0, _, _, _, e => by cases e; simp
  | k + 1, b, s, a, e => by
    rw [spread] at e
    split at e; · cases e
    obtain ⟨r, er, rfl⟩ := Option.map_eq_some_iff.1 e
    have := spread_le part n k _ _ _ er
    simp only [zeros, List.length_append, List.length_take, List.length_replicate, Nat.succ_mul]; omega
theorem gather_le (part n : ℕ) (seeded : Bool) : ∀ k b, (gather part n seeded k b).1.length + (gather part n seeded k b).2.length ≤ b.length
  | 0, _ => by simp [gather]
  | k + 1, b => by
    have := gather_le part n seeded k (b.drop part)
    have : (kept n (b.take (part - 3309))).length ≤ (b.take (part - 3309)).length := by unfold kept; dsimp only; split <;> split <;> simp
    cases seeded <;> simp only [gather, List.length_append, List.length_take, List.length_drop, if_true, Bool.false_eq_true, if_false, List.length_nil] at * <;> omega
theorem signers_le {n count l who} (e : signers n count l = some who) : who.length ≤ 1024 := by
  unfold signers at e
  split at e <;> cases e
  rename_i w
  obtain ⟨h, -, p, m, -⟩ := w.choose_spec
  have : (w.choose.map (·.1)).Subperm (List.range n) := List.Nodup.subperm (List.pairwise_map.2 (p.imp ne_of_lt)) fun i hi => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi; exact List.mem_range.2 (m x hx).1
  have := this.length_le; simp at this ⊢; omega

/-- For parts of at most 2^29 bytes, arrange and restore keep the bounds of the relay's premise Layout.Sane. -/
theorem parts_bounded [Ext] (w : Words64) (C : Codec) (part n : Usize) (b : Slice U8) (lo : 3309 ≤ part.val) (hi : part.val ≤ 2 ^ 29) :
    parts.arrange part n b ⦃ r => ∀ a ∈ r, b.val.length < 2 ^ 32 → a.val.length ≤ 2 ^ 40 ⦄ ∧
    parts.restore part n b ⦃ r => ∀ a ∈ r, b.val.length ≤ 2 ^ 50 → a.val.length ≤ 2 ^ 60 ⦄ := by
  obtain ⟨A, R, -⟩ := parts_refine w C part n b lo (by omega)
  have some_of {r : Option (alloc.vec.Vec U8)} {x a} (e : octets r = sized n.val x) (m : a ∈ r) : x = some (Rust.bytes a.val) := by
    cases m; unfold sized at e; split at e; exacts [e.symm, nomatch e]
  refine ⟨spec_mono A fun r e a m l => ?_, spec_mono R fun r e a m l => ?_⟩
  · obtain ⟨⟨c, h, s⟩, ec, e⟩ := Option.bind_eq_some_iff.1 (some_of e m)
    obtain ⟨who, ew, e⟩ := Option.bind_eq_some_iff.1 e
    split at e; swap; · cases e
    obtain ⟨y, ey, e⟩ := Option.map_eq_some_iff.1 e
    have := cut_le ec []; have := congrArg List.length e
    have := (spread_le _ _ _ _ _ _ ey).trans (Nat.mul_le_mul (signers_le ew) hi)
    simp only [List.length_append, Rust.bytes_length, List.length_nil] at *; omega
  · obtain ⟨⟨c, h, s⟩, ec, e⟩ := Option.bind_eq_some_iff.1 (some_of e m)
    dsimp only at e
    split at e; swap; · cases e
    have := gather_le part.val n.val c.seed.isSome (ones (h.drop 2)) s
    have := cut_le ec (gather part.val n.val c.seed.isSome (ones (h.drop 2)) s).1; have := cut_le ec []
    have := congrArg List.length (Option.some.inj e)
    simp only [List.length_append, Rust.bytes_length, List.length_nil] at *; omega

/-- For a layout in the form that Announced::of gives, frame and part keep the bounds of Layout.Sane, for each n. -/
theorem announced_bounded [Ext] (w : Words64) (C : Codec) (part n : Usize) (b : Slice U8) (lo : 3309 ≤ part.val) (hi : part.val < 2 ^ 32)
    (l : b.val.length ≤ 2 ^ 40) : let x : layout.Announced := ⟨0#usize, 2#usize, 0#usize, part, 8#usize⟩
    layout.Announced.Insts.Chain_relayLayoutLayout.frame x n b ⦃ r => ∀ f ∈ r, f.val.length ≤ 2 ^ 40 ⦄ ∧
    layout.Announced.Insts.Chain_relayLayoutLayout.part x b ⦃ r => ∀ p ∈ r, p.val.length ≤ b.val.length ⦄ := by
  have lists (k m : Usize) (u : k.val < 2 ^ 32) (v : 1 ≤ m.val ∧ m.val ≤ 1024) := (ChainRelay.layouts_hold
    (System.Platform.numBits_eq.resolve_left fun e => by simp [Words64, Usize.max, Usize.numBits, e] at w)).1
    ⟨k, 2#usize, 0#usize, part, 8#usize⟩ m v.1 (by omega) (by simp) (by simp) u (by simp) hi (by simp)
  refine ⟨?_, ?_⟩
  · obtain ⟨o, e, h⟩ := spec_imp_exists (parts_refine w C part n b lo hi).2.2
    unfold layout.Announced.Insts.Chain_relayLayoutLayout.frame layout.Announced.lists
    rw [e]
    rcases o with _ | k
    · simp
    unfold sized at h
    split at h; swap; · cases h
    obtain ⟨⟨c, _⟩, ec, h⟩ := Option.bind_eq_some_iff.1 h.symm
    split at h; swap; · cases h
    have small : k.val < 2 ^ 32 := by
      obtain ⟨c', e1, e2⟩ := Option.bind_eq_some_iff.1 ec
      dsimp only at e2 h
      split at e2 <;> cases e2
      unfold first at e1
      split at e1 <;> cases e1
      rename_i v _ z
      obtain ⟨s, t, u, -⟩ := v.choose_spec.1
      have := varint_le v.choose.tail.length; have := varint_le 0
      generalize v.choose = c at *
      rw [← Option.some.inj h, Cert.bytes, show c.fields = [] from ‹_›]
      rcases e : c.seed with _ | y <;> simp only [List.length_append, List.length_cons, List.length_nil]
      · omega
      · have := s y e; omega
    obtain ⟨c, s, -⟩ := lists k n small ‹_›
    simp only [bind_tc_ok, Rust.branch_some]
    exact spec_mono (c.frame b (by omega)) fun r e f m => s.frame _ _ (by cases m; exact e.symm) l
  · obtain ⟨c, s, -⟩ := lists 0#usize 1#usize (by simp) (by simp)
    exact spec_mono (c.part b (by omega)) fun r e p m => s.part _ _ (by cases m; exact e.symm)
end Refine.ChainFields.Laws
