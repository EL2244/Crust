import Refine.AllLive.Heads
import Refine.AllLive.Public
import Refine.AllLive.Witness.Own
/-! # The game with heads runs to Respond, and its counts are met -/
noncomputable section
namespace AllLive.Tie.Witness
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust all_live
open Common hiding fixed
open AllLive hiding Claim
open AllLive.Witness (row seedOf signer₀ committed₀ session₀ flagged₀)
attribute [local irreducible] deal commit load reveal flag respond
theorem through : Through := by
  let _ := calls φ₀ O₀
  obtain ⟨R, _, ⟨M, -⟩, P, -⟩ := wraps φ₀ O₀ computes₀
  let i : row.Party := ⟨0, by decide⟩
  obtain ⟨record, l, k1, e1⟩ := deals M
  obtain ⟨parcel, y, hy, e2⟩ := loads M i k1
  obtain ⟨ask, c, v, hc, e3⟩ := commits M P i hy
  obtain ⟨r, b, ⟨w, o⟩, e⟩ := reveals M P i hy hc 0
  rw [if_pos rfl] at e
  have k := at_ok (P.reveal row row_mem ⟨y⟩ _ c hy (.inl ⟨_, _, hc⟩) r blank blank) e
  split at k; · cases k
  obtain ⟨⟨w', o'⟩, ew, k⟩ := k.ok
  split at k; · cases k
  obtain ⟨_, ⟨⟩, ww, -⟩ := k
  obtain rfl : w = w' := ww
  have q : revealOf row (bytes (body r).val) = (0, 0) := by rw [b]; exact Prod.ext (funext fun _ => part_zeros ..) (wrapsAt_zeros ..)
  have j := at_ok (M.reveal row row_mem y _ c _ _ hy hc (body r) blank blank) ew
  rw [if_neg (Tie.own _), if_neg (not_not.2 ((bytes_length _).symm.trans (b ▸ List.length_replicate)))] at j
  simp only [q, Heads.blank_val, Slice.length, bytes_nil] at j
  rw [if_neg fun c => c rfl, if_neg (by decide)] at j
  obtain ⟨e', ee, _, ⟨⟩, j1, j2, -⟩ := j
  cases (reveal₀ i).symm.trans ee
  have z : dig w.session = 0 := j2
  have z2 : short (0 : Dig) 2 = List.replicate 32 0 := by decide
  have z3 : short (0 : Dig) 3 = List.replicate 32 0 := by decide
  obtain ⟨q2, h2⟩ := holds_slice (List.replicate 32 0 ++ List.replicate (48 * row.N) 0) (by
    rw [List.length_append, List.length_replicate, List.length_replicate]; decide)
  obtain ⟨out, eo, k⟩ := spec_imp_exists (P.flag row row_mem ⟨y⟩ _ w hy (.inl ⟨_, _, j1⟩) q2)
  rw [if_neg (not_not.2 (by rw [z, z2, h2]; exact List.prefix_append ..))] at k
  obtain ⟨res, er, k⟩ := k
  have j := at_ok (M.flag row row_mem y _ w _ _ _ hy j1 (body q2)) er
  have hb : bytes (body q2).val = List.replicate (48 * row.N) 0 := (body_of h2 List.length_replicate).1
  have sz : seedsOf row (bytes (body q2).val) = 0 := by rw [hb]; exact funext fun _ => part_zeros ..
  have nf : firstFalseSeed φ₀ O₀ (signer₀ i).g.gid (0 : row.Party → Seed) session₀.cms = none :=
    List.find?_eq_none.2 fun j _ => by
      rw [show run (κ := φ₀) O₀ (H (.commit (signer₀ i).g.gid j ((0 : row.Party → Seed) j)) : Code row φ₀.kem Dig) = 0 from at_commit ..]
      simp [session₀]
  rw [if_neg (Tie.own _), if_neg (not_not.2 ((bytes_length _).symm.trans (hb ▸ List.length_replicate))), sz, nf] at j
  dsimp only at j
  rw [show run O₀ _ = some flagged₀ from flag₀ i] at j
  obtain ⟨⟨fl, bits⟩, rfl, jf, -⟩ := j
  obtain ⟨⟨f2, o2⟩, rfl, hf, -⟩ := k
  obtain rfl : f2 = ⟨fl, w.session⟩ := hf
  let S : Finset (Fin row.K) := {⟨0, by decide⟩}
  have hS : wantBytes S = [0, 0] := by decide
  obtain ⟨q3, h3⟩ := holds_slice (List.replicate 32 0 ++ [0, 0]) (by decide)
  obtain ⟨out, eo3, k⟩ := spec_imp_exists (P.respond row row_mem ⟨y⟩ _ ⟨fl, w.session⟩ hy (.inl ⟨_, _, jf⟩) q3)
  rw [if_neg (not_not.2 (by rw [z, z3, h3]; exact List.prefix_append ..))] at k
  obtain ⟨res, er3, k⟩ := k
  have j := at_ok (M.respond row row_mem y _ fl _ _ hy jf (body q3)) er3
  rw [if_neg (Tie.own _)] at j
  have j := j.2 S ⟨Finset.singleton_nonempty _, by simp [S], by rw [hS]; exact (body_of h3 List.length_replicate).1⟩
  rw [if_neg (not_not.2 (show ∀ k ∈ S, flagged₀.bits k = true from fun _ _ => rfl))] at j
  obtain ⟨_, -, zz, rfl, -⟩ := j
  obtain ⟨o3, rfl, -⟩ := k
  let s₁ : Play Y₀ := ⟨true, record, fun _ => none, [], [], false⟩
  let s₂ : Play Y₀ := { s₁ with signers := Function.update s₁.signers i y }
  let s₃ : Play Y₀ := { s₂ with states := [(i, y, .committed c)] }
  let s₄ : Play Y₀ := { s₃ with states := [(i, y, .revealed w)], bound := [(i, dig w.session, bytes blank.val, bytes blank.val)] }
  let s₅ : Play Y₀ := { s₄ with states := [(i, y, .flagged fl)] }
  let nm : ℕ → Array U8 64#usize := fun _ => arr _ 0
  have r1 : Table.Reached (Y := Y₀) seedOf 0 (s₁, nm) := .step (f := 0) (y := (.deal fun _ => record, ask)) (z := (.gave l, s₁, nm)) .start
    (by simp only [serveHeads, Table.start, e1, bind_tc_ok]; rfl)
  have r2 : Table.Reached (Y := Y₀) seedOf 0 (s₂, nm) := .step (f := 0) (y := (.load i parcel, ask)) (z := (.gave [], s₂, nm)) r1
    (by simp only [serveHeads, serve, s₁, Finset.notMem_empty, not_false_eq_true, and_self, if_true, e2, bind_tc_ok]; rfl)
  have r3 : Table.Reached (Y := Y₀) seedOf 0 (s₃, nm) := .step (f := 0) (y := (.commit i, ask)) (z := (.gave [bytes v.val], s₃, nm)) r2
    (by simp only [serveHeads, s₂, s₁, Function.update_self, List.length_nil, Nat.ofNat_pos, if_true, e3, bind_tc_ok]; rfl)
  have room : Room (G := Y₀.G) s₃.bound i := Nat.one_pos
  have h₃ : s₃.states[0]? = some (i, y, .committed c) := rfl
  have r4 : Table.Reached (Y := Y₀) seedOf 0 (s₄, nm) := .step (f := 0) (y := (.reveal 0 r blank blank, ask)) (z := (.gave [bytes o.val], s₄, nm)) r3
    (by simp only [serveHeads, h₃, if_pos room, e, bind_tc_ok]; rfl)
  have h₄ : s₄.states[0]? = some (i, y, .revealed w) := rfl
  have r5 : Table.Reached (Y := Y₀) seedOf 0 (s₅, Function.update nm 0 w.session) := .step (f := 0) (y := (.flag 0 q2, ask))
    (z := (.gave [bytes o2.val], s₅, Function.update nm 0 w.session)) r4 (by simp only [serveHeads, h₄, eo, bind_tc_ok]; rfl)
  have h₅ : s₅.states[0]? = some (i, y, .flagged fl) := rfl
  exact ⟨Y₀, O₀, _, computes₀, row_mem, seedOf, 0, _, r5, 0, q3, fun f u => ⟨_, _, by
    simp only [serveHeads, h₅, Function.update_self, eo3, bind_tc_ok]; rfl⟩⟩
theorem countsHeads : CountsHeads := by
  refine ⟨⟨20 * 2 ^ 64, le_rfl, by norm_num, by norm_num⟩, fun Y => ?_⟩
  let A : QuantumHeaded Y := ⟨Witness.slot, Pi.single 0 1, fun _ => .layer Finset.univ
    (fun x => .ask (.inl (.inl (if x then [0] else [1]))) fun o : Out => .ret ((o 0).val : ZMod 2))
    (.ask (.inl (.inl [])) fun _ => .ask (.inr (.reveal 0 blank blank blank, blank)) fun _ => .ret ([], [], []))⟩
  have one : Quantum.mass A.start = 1 := by simp [A, Quantum.mass, Pi.single_apply, apply_ite]
  refine ⟨A, ⟨one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, by simp, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨one, fun _ => ⟨fun _ => trivial, by simp, le_rfl, Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun h => ?_⟩
  simpa using (h.2 fun _ => none).2.1
end AllLive.Tie.Witness
