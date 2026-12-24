import Sylvanite.Spec.Suite
import Meta.Num
import Sylvanite.Witness.ClientFinal
import Sylvanite.Proof.Math.Live.EndNum
import Sylvanite.Proof.Math.Final.Lengths
import Sylvanite.Spec.Lemmas.Math.Final.LazyCosts
/-! The client witnesses for the suites. -/
open ENNReal
namespace Sylvanite.Suites
open Witness Consts Params Nizk

theorem resp_inj {P : Params} {C : Consts P} {N wcl wpk} (hp : P.p ≤ 256 ^ num(fpBytes)) :
    Function.Injective (C.codec N wcl wpk).resp := by
  rintro ⟨y, c⟩ ⟨y', c'⟩ e
  obtain ⟨h1, h2⟩ := List.append_inj e ((length_encFs _).trans (length_encFs _).symm)
  obtain rfl : y = y' := encFs_injective hp h1
  rcases c with _ | c <;> rcases c' with _ | c'
  · rfl
  · exact absurd ((congrArg List.length h2).trans (length_encD c')) (show 0 ≠ num(digestBytes) by decide)
  · exact absurd ((congrArg List.length h2).symm.trans (length_encD c)) (show 0 ≠ num(digestBytes) by decide)
  · rw [show c = c' from encD_injective h2]

theorem short_pk {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : ClientCfg P K} {k : KeyCfg P} (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (H pk A w m π pk')
    (e : some π ∈ (((C.full c k).pk.prove pk A w m).eval H).support) :
    Final.cut ((C.wire c k).pk (pk', π)) = (C.wire c k).pk (pk', π) :=
  have := (pk_prove_short h f s e).2
  have := s.body
  cut_of_lt (by rw [len_wire_pk]; dsimp only; omega)

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.facts (s : SuiteId) : Facts s.codec s.priv.Good where
  sup := full_supported ..
  noWrap := s.noWrap
  bounded := ⟨_, _, s.bounded⟩
  ok := s.codec_ok
  pk := codec_pk_inj s.fits.q (proofBytes s.fits s.proofFits).hw
  pk0 _ := List.cons_ne_nil _ _
  req := codec_req_inj (cl_words_inj s.fits s.proofFits)
  resp := resp_inj (by cases s <;> decide +kernel)
  prove := cl_det_prove
  verify := pk_det_verify
  key := s.keyDetermined
  yields := .of_faithful s.faithful (mem_coinsPk _ _ _)
  complete := KeyCfg.sys_complete s.keyOk _
  short := short_pk s.fits s.proofFits s.small

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.small_clientsuites (s : SuiteId) : Small s.codec s.bridge where
  card := card_bridge _ _ (by
    have := s.lazySizes.kB
    refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩ <;> cases s <;> decide +kernel)
  key f := (qb_attempt s.faithful (KeyCfg.sys_costs s.keyOk _) f).mono (by cases s <;> decide +kernel)
  full := (qb_fullKey s.faithful (KeyCfg.sys_costs s.keyOk _)).mono (by cases s <;> decide +kernel)
  main := by cases s <;> decide +kernel
  check _ _ := (qb_checkKey (KeyCfg.sys_costs s.keyOk _) ..).mono (by cases s <;> decide +kernel)
  blind _ _ _ _ := (qb_replay s.faithful (s.clOk.costs (H := s.C.hashes)) ..).mono (by cases s <;> decide +kernel)

instance : Nonempty Seven := Fintype.card_pos_iff.1 (by rw [card_seven]; exact Nat.choose_pos (by decide))

/-! Real clients: the plain suite is not verifiable, and in the others one guess wins with about 2^-39 or 2^-42. -/

/-- The number of guesses at the check slots that repeat the first main slot. -/
@[reducible] protected def _root_.Sylvanite.SuiteId.guesses : SuiteId → ℕ
  | .P192T => 1 | .V192 => 2 ^ 39 | .V192T => 2 ^ 39 | .B192 => Nat.choose 225 7

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.covers (s : SuiteId) : ∃ (Γ : Type) (_ : Fintype Γ) (_ : Nonempty Γ) (g : Γ → _),
    Covers s.seeded ⟨0, s.C.hmain⟩ g ∧ s.guesses = Fintype.card Γ := by
  cases s
  iterate 3 exact ⟨_, _, inferInstance, _, covers_all _ _, (card_all _).trans (by rfl) |>.symm⟩
  exact ⟨_, _, inferInstance, _, B192_covers, card_seven.symm⟩

protected theorem _root_.Sylvanite.SuiteId.shift (s : SuiteId) : ShiftWins s.codec s.priv.Good s.bridge s.suite.finalize (s.guesses : ℝ≥0∞)⁻¹ :=
  have ⟨_, _, _, _, h, e⟩ := s.covers
  e ▸ shiftWins_root s.facts s.small_clientsuites _ s.l_gt_one h

/-! Weakened clients. -/

protected theorem _root_.Sylvanite.SuiteId.noCheck (s : SuiteId) : ShiftWins s.codec s.priv.Good s.bridge finalizeNoCheck 1 :=
  shiftWins_noCheck s.facts s.small_clientsuites s.l_gt_one

protected theorem _root_.Sylvanite.SuiteId.noRoot (s : SuiteId) (hv : s.verifiable) :
    ShiftWins s.codec s.priv.Good s.bridge Suite.finalizeNoRoot (2 ^ s.P.nGrp)⁻¹ :=
  shiftWins_noRoot s.facts s.small_clientsuites (by cases s <;> first | exact absurd hv (by decide) | decide) s.neg_one.1

/-- Under this key a ciphertext fixes the point of the first main slot. -/
protected theorem _root_.Sylvanite.SuiteId.fixes (s : SuiteId) (hv : s.verifiable) :
    Fixes (S := s.suite) (badKey s.P s.col (s.Δ.getD · 0)) ⟨0, s.C.hmain⟩ := fun A _ _ _ _ _ _ _ a b c =>
  badKey_fixes (S := s.suite) s.bounded _ (col_first s.P s.C.hmain s.col rfl) (by cases s <;> rfl)
    (s.t_l1 ▸ s.digits hv) A a b c

end Sylvanite.Suites
