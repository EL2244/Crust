import Refine.GlazeProof.Proof.Last
import Refine.GlazeProof.Proof.System
import Refine.GlazeProof.Proof.Pack
import Refine.GlazeProof.Proof.Known
/-! # verify -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

theorem hide {α β : Type} {x : Result α} {s : Option β} {R : α → β → Prop} (h : ∀ S, (S = s → Runs x S R)) : Runs x s R := h s rfl
theorem branch {α β : Type} {b : Bool} {c : Prop} [Decidable c] {x y : Result α} {s t : Option β} {R : α → β → Prop}
    (h : b = true ↔ ¬ c) (h1 : Runs x t R) (h2 : Runs y s R) : Runs (if b = true then x else y) (if c then s else t) R := by
  by_cases k : c
  · rwa [if_pos k, if_neg fun e => h.1 e k]
  · rwa [if_neg k, if_pos (h.2 k)]

theorem verifies : Verifies := by
  intro w64 L hmem p hp st hs pr hpr
  have hL := small hmem
  obtain ⟨_, known, hk⟩ := spec_imp_exists (known_spec p)
  rw [hk.2 ⟨L, hmem, hp⟩] at known
  rw [proof.verify, known, bind_tc_ok, if_pos rfl]
  unfold proof.verify_at verify
  with_reducible refine Runs.step ?_
  step with well_formed_spec st as ⟨b, hb⟩
  by_cases hw : WellFormed (input st)
  swap
  · rw [if_pos hw, if_neg (fun c => hw (hb.1 c))]; exact Runs.ok rfl
  rw [if_neg (not_not.2 hw), if_pos (hb.2 hw)]
  with_reducible refine Runs.step ?_
  step with setup_spec p L hL hp as ⟨su, ep, hsu⟩
  with_reducible refine Runs.step ?_
  step with decode_spec w64 su L hL hsu pr hpr as ⟨o, ho⟩
  cases hd : decode L (bytes pr.val) with
  | none =>
    rw [hd] at ho
    subst ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact Runs.ok rfl
  | some M =>
    rw [hd] at ho
    obtain ⟨m, rfl, hm⟩ := ho
    have sM := decode_shaped hd
    have hc := hs.2.2.2.2.1
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    with_reducible refine Runs.step ?_
    step with block_digest_spec su L hL hsu.p st.block_context hc m.root _ _ (Holds.deref hm.test) as ⟨d, hd1⟩
    have hh := hL.hash
    have e1 := hp.hash
    with_reducible refine Runs.step ?_
    step as ⟨s1, hs1, _⟩
    with_reducible refine Runs.step ?_
    step as ⟨s2, hs2, _⟩
    rw [ne_of_eq _ (slice_eq s1 s2), bind_tc_ok]
    have same : s1.val = s2.val ↔ digest cshake L "glaze-proof/block-commitment"
        (encodeString (input st).context ++ M.root ++ elements M.test) = (input st).block.take L.hash := by
      rw [← hm.root, show (input st).context = bytes st.block_context.val from rfl, ← hd1, hs1, hs2, e1]
      simp [used, input, ← bytes_take, List.slice]
    by_cases c : s1.val = s2.val
    swap
    · rw [if_pos (by simpa using c), if_pos (fun k => c (same.2 k))]; exact Runs.ok rfl
    rw [if_neg (by simpa using c), if_neg (not_not.2 (same.1 c))]
    have g1 := block_gamma_runs su L hL hsu st.block_context hc m.root
    rw [hm.root] at g1
    refine Runs.bind g1 fun gt γt hγt ht => ?_
    with_reducible refine Runs.step ?_
    step with system_spec su.layout hsu.layout st hs hw as ⟨sys, hsys⟩
    with_reducible refine Runs.step ?_
    step with opening_spec p L hL hp st hs m.root _ _ _ _ (Holds.deref hm.test) (Holds.deref hm.later) as ⟨t, h0⟩
    rw [hm.root] at h0
    with_reducible refine Runs.step ?_
    step as ⟨s5, e5⟩
    with_reducible refine Runs.step ?_
    step with stream_spec t s5 h0 (by simp [e5]) as ⟨s6, h6⟩
    rw [show bytes s5.val = label "combination" by rw [e5]; decide] at h6
    with_reducible refine Runs.step ?_
    step with challenges_spec sys _ hsys as ⟨n, hn⟩
    have g2 := sample_rows_runs s6 h6 p.rho n
    rw [hp.rho, hn] at g2
    refine Runs.bind g2 ?_
    rintro ⟨gamma, _⟩ γ hγ' hγ
    rw [uncurry_apply_pair]
    with_reducible refine Runs.step ?_
    step with absorb_q_spec t h0 _ _ (Rows.deref hm.q1) as ⟨t1, h1⟩
    with_reducible refine Runs.step ?_
    step with absorb_q_spec t1 h1 _ _ (Rows.deref hm.q2) as ⟨t2, h2⟩
    rw [List.append_assoc _ (M.q1.flatMap _), ← List.flatMap_append] at h2
    with_reducible refine Runs.step ?_
    step as ⟨s9, e9⟩
    with_reducible refine Runs.step ?_
    step with stream_spec t2 s9 h2 (by simp [e9]) as ⟨s10, h10⟩
    rw [show bytes s9.val = label "points" by rw [e9]; decide] at h10
    have g3 := draw_points_runs s10 h10 p.lp (by have := hL.points; have := hp.lp; omega)
    rw [hp.lp] at g3
    refine Runs.bind g3 ?_
    rintro ⟨points, _⟩ e he' he
    rw [uncurry_apply_pair]
    with_reducible refine hide fun S hS => ?_
    with_reducible refine Runs.step ?_
    step as ⟨s11, e11⟩
    with_reducible refine Runs.step ?_
    step with absorb_fps_spec t2 s11 _ _ h2 (by simp [e11]) (Holds.deref hm.v) as ⟨t3, h3⟩
    rw [show bytes s11.val = label "evaluations" by rw [e11]; decide] at h3
    with_reducible refine Runs.step ?_
    step as ⟨s13, e13⟩
    with_reducible refine Runs.step ?_
    step with absorb_fps_spec t3 s13 _ _ h3 (by simp [e13]) (Holds.deref hm.vbar) as ⟨t4, h4⟩
    rw [show bytes s13.val = label "masked evaluations" by rw [e13]; decide] at h4
    with_reducible refine Runs.step ?_
    step with grind_spec t4 h4 m.nonce p.grind hp.grind as ⟨b2, hb2⟩
    rw [hm.nonce] at hb2
    subst hS
    with_reducible refine branch (hb2.trans not_not.symm) (hide fun S hS => ?_) (Runs.ok rfl)
    with_reducible refine Runs.step ?_
    step as ⟨s15, e15⟩
    with_reducible refine Runs.step ?_
    step with absorb_number_spec' t4 s15 m.nonce h4 (by simp [e15]) as ⟨t5, h5⟩
    rw [show bytes s15.val = label "nonce" by rw [e15]; decide, hm.nonce] at h5
    with_reducible refine Runs.step ?_
    step as ⟨s16, e16⟩
    with_reducible refine Runs.step ?_
    step with stream_spec t5 s16 h5 (by simp [e16]) as ⟨s17, h17⟩
    rw [show bytes s16.val = label "positions" by rw [e16]; decide] at h17
    have g4 := draw_positions_runs s17 h17 p.queries (by have := hL.queries; have := hp.queries; omega) p.log_n hp.log_n
    rw [hp.queries] at g4
    subst hS
    refine Runs.bind g4 ?_
    rintro ⟨positions, _⟩ drawn hd' hpos
    rw [uncurry_apply_pair]
    dsimp only at hpos hγ he
    have last := last_checks_spec su L hL hsu st hs hw sys hsys m M hm sM _ _ γt γ (Rows.deref ht) (matrix_sized hγt)
      (Rows.deref hγ) (matrix_sized hγ') _ e (Holds.deref he) (points_of he') (alloc.vec.Vec.deref positions)
      (by rw [deref_val, hpos]; exact positions_of hd')
    rw [deref_val, hpos] at last
    split_ifs at last ⊢ <;> exact last

end Refine.Glaze.Argument
