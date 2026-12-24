import Refine.GyreHelped.Proof.Sign
import Refine.GyreHelped.Statement.Among
/-! # Round 1 under an approved set of signers -/
noncomputable section
namespace Refine.GyreHelped.Among
open Aeneas Aeneas.Std Result Rust Classical Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open Aeneas.Std.WP ControlFlow

theorem within_spec (a b : Slice U32) : sign.among.within a b ⦃ r => r = true ↔ ∀ i ∈ nats a.val, i ∈ nats b.val ⦄ := by
  unfold sign.among.within sign.among.within_loop
  refine spec_mono (all_loop _ (fun k => ∀ h : k < a.val.length, a.val[k] ∈ b.val) _ _ _ (by simp) ?_ ?_) fun r hr => ?_
  · intro k it it' x _ hk e
    have hk : k.val < a.val.length := by simpa using hk
    simp only [sign.among.within_loop.body, e, bind_tc_ok]
    split
    · step as ⟨u, hu⟩
      step as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      simp only [decide_eq_true_eq, UScalar.lt_equiv, hw, hu, Slice.len_val, Slice.length, List.idxOf_lt_length_iff, ‹x = true›, true_and, hk,
        forall_true_left]
    · exact (spec_ok _).2 ⟨_, rfl, by simp [‹¬ x = true›]⟩
  · intro it it' x e
    simp only [sign.among.within_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [hr]
    simp only [true_and, nats, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun h u hu => ?_, fun h j _ _ hj => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      exact ⟨_, h j (by simp) (by simpa using hj) hj, rfl⟩
    · obtain ⟨w, hw, e⟩ := h _ (List.getElem_mem hj)
      exact UScalar.eq_of_val_eq e ▸ hw

variable [Wide]
theorem held_for_others_spec {O : Oracles} {P : Setting} {x} {s : Signer P} (h : IsSigner O x s) (S : Slice U32) (b : Slice U8) (hb : Small b.val) :
    sign.among.Signer.held_for_others x S b ⦃ r => r = true ↔ ForOthers s (nats S.val) (bytes b.val) ⦄ := by
  unfold sign.among.Signer.held_for_others
  step as ⟨r, hr⟩
  step with read_name_spec r hr as ⟨r1, r2, h1⟩
  rcases r1 with ⟨l, g, t⟩ | e
  swap
  · exact (spec_ok _).2 ⟨nofun, fun ⟨n, rest, _, e, _⟩ => absurd e (h1.2 n rest trivial)⟩
  obtain ⟨n, b1, hn, -, e1, -⟩ := h1
  have one : ForOthers s (nats S.val) (bytes b.val) ↔ ∃ a, s.held[s.place n]? = some a ∧ ¬ Of a.1 (nats S.val) :=
    ⟨fun ⟨n', _, a, e, k⟩ => ⟨a, (Name.bytes_append_inj (e1.symm.trans e)).1 ▸ k⟩, fun ⟨a, k⟩ => ⟨n, b1, a, e1, k⟩⟩
  rw [one]
  dsimp only
  step with find_spec as ⟨i, hi⟩
  have top : i.val ≤ x.attempts.val.length := hi ▸ List.findIdx_le_length
  rw [place_eq h hn] at hi
  have len := h.held.length_eq
  split
  · refine (spec_ok _).2 ⟨nofun, fun ⟨a, k, _⟩ => ?_⟩
    have := (List.getElem?_eq_some_iff.1 k).1
    scalar_tac
  have lt : i.val < x.attempts.val.length := by scalar_tac
  have lt' : s.place n < s.held.length := by omega
  step as ⟨a, ha⟩
  have hS : nats a.share.signers.deref.val = s.held[s.place n].1.S.map Fin.val := by
    have := ((List.forall₂_iff_get.1 h.held).2 _ (hi ▸ lt) lt').share.S
    rw [deref_val, ha]; simpa only [List.get_eq_getElem, hi] using this
  simp only [List.getElem?_eq_getElem lt', Option.some.injEq, exists_eq_left', Of, ← hS]
  step with within_spec as ⟨u, hu⟩
  split
  · step with within_spec as ⟨w, hw⟩
    rw [decide_eq_true_eq, hw]
    exact not_congr ⟨fun k i => ⟨hu.1 ‹_› i, k i⟩, fun k i => (k i).2⟩
  · simp only [bind_tc_ok, spec_ok]
    exact ⟨fun _ k => ‹¬ u = true› (hu.2 fun i => (k i).1), fun _ => by simp⟩

theorem tests : Tests := by
  intro X O P x s p S msg b h hb
  obtain ⟨r, e, hr⟩ := spec_imp_exists (held_for_others_spec h S b hb)
  unfold sign.among.Signer.round1_among
  rw [e, bind_tc_ok]
  exact if_congr hr rfl rfl

theorem binds : Binds := by
  intro X O P p x s S msg b hX hp h hb
  rw [tests O P x s p S msg b h hb]
  split
  · exact (spec_ok _).2 h
  rename_i no
  refine spec_mono (round1_spec hX hp h msg b hb) ?_
  rintro ⟨r, x'⟩ ⟨g, k⟩
  unfold Signer.round1 at g k ⊢
  rcases e : read request1 (bytes b.val) with _ | ⟨n, named⟩
  · simp only [e] at g k; rcases r with v | _; exacts [g.elim, k]
  have eb : bytes b.val = request1 (n, named) := by
    unfold read at e; split at e
    · rename_i k; rw [← Option.some.inj e]; exact k.choose_spec.symm
    · cases e
  simp only [e] at g k ⊢
  by_cases c : named = bytes msg.val
  swap
  · simp only [ne_eq, c, not_false_eq_true, if_true] at g k; rcases r with v | _; exacts [g.elim, k]
  subst c
  simp only [ne_eq, not_true, if_false] at g k ⊢
  split at g
  · rename_i a ea
    simp only [ea] at k ⊢
    rcases r with v | _
    · exact ⟨congrArg _ (Eq.symm g), k, n, a, eb, ea, by_contra fun c => no ⟨n, _, _, eb.trans (List.append_assoc ..), ea, c⟩⟩
    · exact g.elim
  · rename_i na
    rcases r with v | _
    · exact g.elim
    · split at k
      · exact (na _ ‹_›).elim
      · exact k

omit [Wide] in
theorem claim : Claim := fun _ => ⟨tests, binds⟩
end Refine.GyreHelped.Among
