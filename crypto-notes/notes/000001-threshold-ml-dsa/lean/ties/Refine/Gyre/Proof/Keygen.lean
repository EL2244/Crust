import Refine.Gyre.Proof.Attempt
import Refine.Gyre.Proof.Finishes
/-! # Key generation follows the model, and the code names the sizes -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (Circ number small nth held opens orVoid bitsOf tritsOf places keyPrepare Material)

def keyOn (κ : ℕ → Fq) : Circ Fq (Option (Material Fq)) :=
  opens 5904 (fun i => if i < 264 then (κ i, κ i, 0) else (κ (264 + (i - 264)), κ (264 + (i - 264)), κ (5904 + (i - 264))))
    >>= fun o₁ => orVoid (bitsOf 264 256 κ o₁) fun β =>
  opens 5640 (fun i => (κ (264 + i), held (o₁ (264 + i)) (κ (5904 + i)), 0)) >>= fun o₂ =>
  orVoid (tritsOf 5640 5632 (fun i => κ (264 + i)) (fun i => held (o₁ (264 + i)) (κ (5904 + i))) o₂) fun θ =>
  pure (some ⟨fun c => small θ c, fun c => small θ (1280 + c), fun j => number β (16 * j) 16⟩)
attribute [local irreducible] List.range List.ofFn places bitsOf tritsOf opens orVoid
theorem key_on (κ) : keyPrepare κ = keyOn (nth κ) := rfl
variable {s : circuit.Keygen} {κ β θ : ℕ → Fq}
theorem key_ready (hb : Reads s.bits.val 256 β) (ht : Reads s.trits.val 5632 θ) : circuit.Keygen.ready s ⦃ k =>
    MaterialIs k ⟨fun c => small θ c, fun c => small θ (1280 + c), fun j => number β (16 * j) 16⟩ ⦄ := by
  unfold circuit.Keygen.ready circuit.Keygen.ready_loop0 circuit.Keygen.ready_loop1 circuit.Keygen.ready_loop2
  have := N1_val; have := N2_val
  step as ⟨v1, e1⟩; step as ⟨v2, e2⟩; step as ⟨v3, e3⟩
  refine spec_bind (index_loop _ (fun k (y : field.Shares) => Has y.val k fun j => number β (16 * j) 16)
    (fun y : circuit.Keygen × field.Shares => y.1 = s ∧ Has y.2.val 16 fun j => number β (16 * j) 16) _ _ _ (by simp) (e1 ▸ has_nil)
    ?_ ?_) ?_
  · intro j it it' y hj e h
    have hj : j.val < 16 := hj
    simp only [circuit.Keygen.ready_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    exact spec_bind (number_spec hb.deref ei (by decide) (by show _ + 16 ≤ _; omega)) fun _ a =>
      spec_bind (push_has h a (by omega)) fun _ q => (spec_ok _).2 ⟨_, rfl, q⟩
  · intro it it' y e h
    simp only [circuit.Keygen.ready_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩
  rintro ⟨s', rho⟩ ⟨h0, h1⟩
  obtain rfl : s = s' := h0.symm
  refine spec_bind (index_loop _ (fun k (y : field.Shares) => Has y.val k (small θ))
    (fun y : circuit.Keygen × field.Shares => y.1 = s ∧ Has y.2.val 1280 (small θ)) _ _ _ (by simp) (e2 ▸ has_nil) ?_ ?_) ?_
  · intro j it it' y hj e h
    simp only [circuit.Keygen.ready_loop1.body, e, bind_tc_ok]
    exact spec_bind (small_spec ht.deref rfl (by omega)) fun _ a => spec_bind (push_has h a (by omega)) fun _ q =>
      (spec_ok _).2 ⟨_, rfl, q⟩
  · intro it it' y e h
    simp only [circuit.Keygen.ready_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, N1_val ▸ h⟩
  rintro ⟨s', s1⟩ ⟨h0, h2⟩
  obtain rfl : s = s' := h0.symm
  refine spec_bind (index_loop _ (fun k (y : field.Shares) => Has y.val k fun c => small θ (1280 + c))
    (fun y : field.Shares => Has y.val 1536 fun c => small θ (1280 + c)) _ _ _ (by simp) (e3 ▸ has_nil) ?_ ?_) fun s2 h3 =>
    (spec_ok _).2 ⟨(has_nth h1 :), (has_nth (k := 5 * 256) h2 :), (has_nth (k := 6 * 256) h3 :)⟩
  · intro j it it' y hj e h
    simp only [circuit.Keygen.ready_loop2.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    exact spec_bind (small_spec ht.deref (k := 1280 + j.val) (by omega) (by omega)) fun _ a =>
      spec_bind (push_has h a (by omega)) fun _ q => (spec_ok _).2 ⟨_, rfl, q⟩
  · intro it it' y e h
    simp only [circuit.Keygen.ready_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, N2_val ▸ h⟩
theorem key_ask {sq : ℕ → Fq} (h1 : s.taken.val = 1) (ht : Reads s.tape.val 11544 κ) (hs : Has s.square.val 5640 sq) :
    circuit.Keygen.ask s ⦃ r => Gates r 5640 fun i => (κ (264 + i), sq i, 0) ⦄ := by
  unfold circuit.Keygen.ask circuit.Keygen.ask_loop
  rw [if_neg (by scalar_tac)]
  step as ⟨i, _⟩
  refine spec_bind (round_room i fun i => (κ (264 + i), sq i, 0)) fun r hr => ?_
  step as ⟨m, hm⟩
  refine index_loop _ (fun k (y : field.Shares × field.Shares × circuit.Round) => y.1 = s.tape ∧ y.2.1 = s.square ∧
    Gates y.2.2 k fun i => (κ (264 + i), sq i, 0)) _ _ _ _ (by simp) ⟨rfl, rfl, hr⟩ ?_ ?_
  · rintro j it it' ⟨_, _, r⟩ hj e ⟨rfl, rfl, h⟩
    simp only [circuit.Keygen.ask_loop.body, e, bind_tc_ok]
    step as ⟨i1, _⟩; step as ⟨i2, _⟩
    exact spec_bind (read_vec ht (k := 264 + j.val) (by omega) (by omega)) fun _ a => spec_bind (read_vec hs.reads rfl (by omega))
      fun _ b => spec_bind (round_push h a b is_zero (by omega)) fun _ q => (spec_ok _).2 ⟨_, rfl, rfl, rfl, q⟩
  · rintro it it' ⟨_, _, r⟩ e ⟨-, -, h⟩
    simp only [circuit.Keygen.ask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm ▸ h⟩
theorem follows_key (h0 : s.taken.val = 0) (ht : Reads s.tape.val 11544 κ) :
    Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs [5904, 5640] (keyOn κ) s := by
  unfold keyOn
  refine follows_opens rfl ?_ fun o w₁ ho => ?_
  · unfold circuit.Keygen.ask
    rw [if_pos (by scalar_tac)]
    step as ⟨i, ei⟩; step as ⟨i1, e1⟩
    refine spec_mono (squares_spec ht.deref (by omega) (by omega)) fun r hr => ?_
    rw [ei, e1] at hr
    exact hr.roundIs'
  show circuit.Keygen.take s o ⦃ _ ⦄
  generalize hF : Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs = F
  unfold circuit.Keygen.take
  step as ⟨k, hk⟩
  rw [if_pos (by scalar_tac)]
  simp only [LawfulMonad.bind_assoc]
  step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
  refine spec_bind (products_spec ho.reads ht.deref (by omega) (by omega) (by omega)) fun sq hsq => ?_
  step as ⟨i6, e6⟩
  refine spec_bind (bits_of_spec (ht.deref.mono (by omega)) (ho.reads.mono (by omega)) (by omega)) fun r hr => ?_
  rw [e4, e5, show i3.val = 5904 by omega] at hsq
  rw [e6, show (256#usize).val = 256 from rfl] at hr
  try simp only [bind_tc_ok, Std.uncurry_apply_pair]
  generalize bitsOf 264 256 κ w₁ = ob at hr ⊢
  rcases ob with _ | β
  · subst hr; exact (spec_ok _).2 (orVoid_none _)
  obtain ⟨bits, rfl, hb⟩ := hr
  refine (spec_ok _).2 ?_
  subst hF
  show Follows _ _ _ _ _ (orVoid _ _) _
  rw [orVoid_some]
  have k1 : k.val = 1 := by omega
  refine follows_opens rfl (spec_mono (key_ask k1 ht hsq) fun r hr => hr.roundIs') fun o w₂ ho => ?_
  show circuit.Keygen.take _ o ⦃ _ ⦄
  generalize hF : Follows circuit.Keygen.ask circuit.Keygen.take circuit.Keygen.ready MaterialIs = F
  unfold circuit.Keygen.take
  step as ⟨k', hk'⟩
  rw [if_neg (by scalar_tac)]
  simp only [LawfulMonad.bind_assoc]
  step as ⟨j1, f1⟩
  refine spec_bind (trits_of_spec (b := 0#usize) hsq.deref ht.deref (by omega) ho.reads (by simp)) fun r hr => ?_
  rw [f1] at hr
  simp only [show (0#usize).val = 0 from rfl, zero_add] at hr
  try simp only [bind_tc_ok, Std.uncurry_apply_pair]
  generalize tritsOf (S := Fq) 5640 5632 _ _ _ = ot at hr ⊢
  rcases ot with _ | θ
  · subst hr; exact (spec_ok _).2 (orVoid_none _)
  obtain ⟨trits, rfl, hθ⟩ := hr
  refine (spec_ok _).2 ?_
  subst hF
  show Follows _ _ _ _ _ (orVoid _ _) _
  rw [orVoid_some]
  exact key_ready hb.reads hθ
theorem generates : Generates := by
  refine ⟨fun tape κ h => ?_, key_finishes⟩
  unfold circuit.Keygen.new
  step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
  exact key_on κ ▸ follows_key rfl (holds_ofFn.1 h).reads
theorem sizes_hold : Sizes := by
  have := N2_val
  refine ⟨?_, ?_, ?_, by unfold circuit.ATTEMPT_ROUNDS; rfl, by unfold circuit.KEY_ROUNDS; rfl, fun form i hi => ?_, fun i hi => ?_⟩
  · unfold circuit.attempt_values
    refine spec_bind layout_short fun l h => ?_
    have := h.group_at
    step*
  · unfold circuit.attempt_values
    refine spec_bind layout_wide fun l h => ?_
    have := h.group_at
    step*
  · unfold circuit.KEY_VALUES; step*
  · have hl : circuit.layout form ⦃ l => l.trit_mask_at.val = (sizes form).getD 0 0 ∧ 5660 + l.trits.val = (sizes form).getD 1 0 ⦄ := by
      cases form
      · exact spec_mono layout_short fun l h => ⟨h.trit_mask_at, congrArg _ h.trits_eq⟩
      · exact spec_mono layout_wide fun l h => ⟨h.trit_mask_at, congrArg _ h.trits_eq⟩
    have h1 : (sizes form).getD 1 0 < 2 ^ 20 := by cases form <;> decide
    unfold circuit.Attempt.opens
    split <;> rename_i e
    · rw [e]; exact spec_bind hl fun l h => (spec_ok _).2 h.1
    · rw [e]
      step as ⟨a, _⟩; step as ⟨b, _⟩
      refine spec_bind hl fun l h => ?_
      have := h.2
      step*
    · rw [e]; exact spec_mono SLOTS_spec fun r h => h.trans (by cases form <;> rfl)
    · rw [e]
      step as ⟨r, h⟩
      rw [h, N2_val]; cases form <;> rfl
    · obtain ⟨n0, n1, n2, n3⟩ : i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 2 ∧ i.val ≠ 3 := ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
      obtain ⟨g, n, hm, hs⟩ : ∃ g n, (i.val, g, n) ∈ [(3, 0, 10), (4, 10, 6), (5, 16, 2), (6, 18, 2), (7, 20, 2), (8, 22, 1), (9, 23, 1)] ∧
          n ≤ 10 ∧ n * 1536 = (sizes form).getD i.val 0 := by
        generalize i.val = t at *
        have : 4 ≤ t := by omega
        cases form <;> interval_cases t <;> first
          | exact ⟨10, 6, by decide⟩ | exact ⟨16, 2, by decide⟩ | exact ⟨18, 2, by decide⟩ | exact ⟨20, 2, by decide⟩
          | exact ⟨22, 1, by decide⟩ | exact ⟨23, 1, by decide⟩
      refine spec_bind (groups_of_spec rfl hm) ?_
      rintro ⟨u, c⟩ ⟨-, hc⟩
      have := hs.1
      step as ⟨r, h⟩
      rw [h, hc, N2_val, hs.2]
  · unfold circuit.Keygen.opens
    split
    · rw [show i.val = 0 by scalar_tac]
      step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨c, hc⟩
      rw [hc, ha, hb]; rfl
    · rw [show i.val = 1 by scalar_tac]; exact KEY_TRITS_spec
end Refine.Gyre
