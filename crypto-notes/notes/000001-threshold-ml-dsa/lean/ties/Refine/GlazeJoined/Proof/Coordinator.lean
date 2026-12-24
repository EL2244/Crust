import Refine.GlazeJoined.Proof.Steer
import Refine.GlazeJoined.Proof.Coord.Calls
/-! # The coordinator -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Coord

theorem coordinates : Coordinates := by
  intro _ g A Φ w64 h
  refine ⟨fun p b => spec_mono (head_spec p.sid b) fun _ r => r.1, fun p b x => spec_mono (new_spec w64 h p b x) fun _ r => r.1, fun d kept => ?_⟩
  have k := good w64 h kept
  exact ⟨reveal_spec w64 k, passing_spec h k, call_spec h k, fun x hx => spec_mono (score_request_spec w64 h k x hx) fun _ r => r.1,
    fun j => ⟨steer_spec w64 h k j, prove_request_spec w64 h k j⟩, fun x hx => ⟨spec_mono (take_scores_spec w64 h k x hx) fun _ r => r.1, answer_spec w64 h k x,
      fun M hM hl => spec_mono (take_seeds_spec w64 h k M hM x hl) fun _ r => r.1, fun j => combine_spec w64 h k j x hx⟩⟩
theorem accepted : Accepted := by
  intro _ g A Φ w64 h Γ pk hA d kept j x σ M cells hp hx e v hv
  obtain ⟨r, e', hr⟩ := spec_imp_exists (combine_spec w64 h (good w64 h kept) j x hx)
  obtain rfl : r = some σ := by simpa using e'.symm.trans e
  unfold Desk.combine at hr
  obtain ⟨y, hy, hr⟩ := Option.bind_eq_some_iff.1 hr.symm
  obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨u, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
  dsimp only at hr
  obtain ⟨-, -, -, ect, -⟩ := picks g.public.format A _ _ Φ (Γ.mu M) cells Γ.signers y (hp ▸ hy)
  generalize Fips204.modq (Vector.ofFn _ : Vector Fips204.R Γ.S.P.l) = Z at hr
  set W : Vector Fips204.R Γ.S.P.k := .ofFn fun r => y.w1[r.val]!
  have st : Fips204.Stock Γ.S.P := Mldsa.par_stock _
  have lp : pk.length = Γ.S.P.pkLen := (bytes_length _).trans h.key.1.pk
  have hct : y.ct.take Γ.hb = Fips204.real.h (Γ.mu M ++ Fips204.w1Encode Γ.S.P W) (Γ.S.P.lambda / 4) := by
    rw [ect]; exact List.take_left' (Fips204.h_length _ _)
  have lc : (y.ct.take Γ.hb).length = Γ.S.P.lambda / 4 := by rw [hct]; exact Fips204.h_length _ _
  have em : Fips204.real.h (Fips204.real.h pk 64 ++ (Fips204.integerToBytes 0 1 ++ Fips204.integerToBytes ([] : Bytes).length 1 ++ [] ++ M)) 64 = Γ.mu M := by
    rw [← h.key.1.tr, List.append_nil, ← List.append_assoc]
    simp only [Fips204.Xof.h, Setting.mu, Mldsa.read, Nat.zero_add]; rfl
  rw [Fips204.verify, if_neg (by simp), Fips204.verifyInternal, em] at hv
  obtain ⟨v, hw, rfl⟩ := Option.map_eq_some_iff.1 hv
  clear hv; have hv := hw
  refine congrArg some ?_
  cases hc : Fips204.sampleInBall Γ.S.P Fips204.real Mldsa.used (y.ct.take Γ.hb) with
  | some c =>
    have ec : Glaze.Steering.challenge Γ.S y.ct = c := by
      rw [Mldsa.sampleInBall_total] at hc
      split at hc
      · exact Option.some.inj hc
      · cases hc
    have : Fips204.assemble Γ.S.P Fips204.real Mldsa.used pk (y.ct.take Γ.hb) Z W = some (text σ) := by
      rw [Mldsa.Verifier.assemble_some hA hc rfl, ← hr, ← ec]; rfl
    rw [Fips204.assembleSound _ st _ _ _ (Γ.mu M) _ _ _ _ lp hct this] at hv
    exact (Option.some.inj hv).symm
  | none =>
    unfold Mldsa.assembleOn at hr
    dsimp only at hr
    split at hr
    · rename_i ok
      obtain ⟨hl, hd⟩ := Fips204.sigDecode_sigEncode st _ _ _ lc (Fips204.centre_within st ok.2.1) ok.2.2
      rw [← Option.some.inj hr, Fips204.verifyMu_eq, if_neg (by push Not; exact ⟨lp, hl⟩), hd] at hv
      simp only [Option.elim_some, show Fips204.expandA Γ.S.P Fips204.real Mldsa.used (Fips204.pkDecode Γ.S.P pk).1 = some A from hA, hc,
        Option.bind_some, Option.bind_none] at hv
      cases hv
    · cases hr

end Refine.GlazeJoined
