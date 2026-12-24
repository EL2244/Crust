import Rime.OpenForm.Statement.Numbers
import Rime.Proof.Bound.SmallIdle
import Rime.Proof.Costs.AskStream
import Rime.OpenForm.Proof.Numbers
import Rime.Witness.Idle
/-! # The right side of the bound with numbers can be small

At an adversary that makes no call and no move, each advantage is 0 for any primitives, and the multiples of ε remain. This
shows nothing on an adversary that plays, and nothing at the four lines with T = N, where p_pass has no lower bound. -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Common Shared.Games Rime.Keygen
open Rime.Open (setting signer)
/-- At each line with T < N and each corrupt set of fewer than T parties, a world with toy primitives meets the premises and
the caps at g runs of one party and r runs in all. For an idle adversary, at Q_h = 2^128 and Q_m = 2^93, the two right sides
are at most 2^-a and 2^-b for each win, and the three advantages under the minimum in End are 0. -/
def IdleAt (g r a b : ℕ) : Prop := ∀ ℓ ∈ lines, ℓ.t < ℓ.n → ∀ (C : Finset (Fin ℓ.n)) (h : Fin ℓ.n), #C < ℓ.t → h ∉ C →
  ∃ (W : World ℓ.n) (U : _) (i : _) (w : _) (k : Model.Counts), (W.C = C ∧ W.h = h) ∧
    (W.qG = g ∧ k.qG = g ∧ W.qRun = r ∧ k.qRun = r) ∧ Premises (W := W) U i w k ∧ Capped W ∧
    ∃ A : Adversary w, (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) ∧ Sends Sum.isLeft A q) ∧
      (∀ c, fewestTerms c U i A (unit ℓ (2 ^ 128) (2 ^ 93)) ≤ 1 / 2 ^ a ∧ partyTerms c U i (direct A) (unit ℓ (2 ^ 128) (2 ^ 93)) ≤ 1 / 2 ^ b) ∧
      ∀ m, stmsisAdv (selfTargetSolver U i m (direct A)) = 0 ∧ nmaAdv (keyOnlyForger U i m (direct A)) = 0 ∧
        stockMlweAdv (keyOnlyForger U i m (direct A)) = 0
def IdleBound : Prop := IdleAt 1 5 116 118 ∧ IdleAt (2 ^ 24) (2 ^ 24) 75 77

namespace Idle
open Rime.Bound.Idle Rime.Witness.Idle
section
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ)
theorem planted_only {B : Wide.Attacker T} (q : Quiet B) (i) : Only None (· = ([], [], [], [])) ((Wide.planted T C' ld r).run B i) := by
  refine run_quiet (Wide.planted T C' ld r) (·.1.1.params = none) i ?_ q.out fun a s _ k => ?_
  · refine (only_side _).bind fun _ _ => Only.map (P := (·.2.1.params = none))
      (Only.via (S := Rime.Bound.Idle.Below None) ?_ (streamed_only _)) fun _ e => e
    refine (only_right ((only_sample _).map (P' := Any) fun _ _ => trivial)).bind fun y _ =>
      ((upper_first C' ld r y.1).serve (K := Any) ?_ trivial).map fun _ e => e.1
    rintro (_ | e) s h -
    · obtain ⟨j, rfl⟩ := h
      exact only_right ((only_side _).map fun _ _ => trivial)
    · exact e.elim
  · refine Only.via (S := Rime.Bound.Idle.Below None) (((upper_last C' ld r (S := None) a k).serve (K := Any) (fun _ _ h => h.elim) trivial).bind
      fun y e => ?_) (streamed_only _)
    obtain ⟨o, s'⟩ := y
    obtain rfl : o = none := e.1
    exact rfl
theorem named_zero {A : Attacker T} (q : Quiet A) (j) : euf G.W.identity ((toSigner G.W.identity j).run ((Shell.toEuf T).run A)) = 0 := by
  refine euf_zero fun vk => run_quiet (P := (· = none)) _ Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (Shell.toEuf T) (fun s : Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ q.out fun a s _ k => ?_
  show Only _ _ (Shell.low (Shell.found a s))
  unfold Shell.found; rw [k.1, k.2]; exact rfl
end
variable {ℓ : Line} {W : World ℓ.n} (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n)
section
variable {B : Inner ℓ W} (q : Quiet B)
include q
theorem key_quiet : Quiet (keyStage B) := q.run _ (fun _ => trivial) fun _ _ => trivial
theorem dealt_idle (r j) : Only None (· = ([], [], [], [])) (dealtStage U i r B j) := by unfold dealtStage; exact planted_only U i r q j
theorem tries_idle (r j) : Only None Any (triesStage U i r B j) := by unfold triesStage; exact tries_only U (dealt_idle U i q r) j
theorem box_quiet (r) : Quiet (boxStage U i r B) := by
  have d := tries_idle U i q r
  unfold boxStage
  generalize triesStage U i r B = D at d ⊢
  exact ⟨fun j => ideal_only (W := W) (D := D) d j⟩
theorem end_zero (r) : stmsisAdv (selfTargetSolver U i r B) = 0 ∧ nmaAdv (keyOnlyForger U i r B) = 0 ∧ stockMlweAdv (keyOnlyForger U i r B) = 0 :=
  ⟨target_zero (frame ℓ W) (box_quiet U i q r), renamed_zero (frame ℓ W) (box_quiet U i q r)⟩
theorem msis_idle (r) : msisAdv (msisSolver U i r B) = 0 := by
  rw [← Num.msis_eq]
  refine msis_zero fun A => run_quiet _ Any A ((only_sample _).bind fun _ _ => (only_sample _).bind fun _ _ => trivial)
    (dealt_idle U i q r) fun a s e _ => ?_
  subst e
  show (_ - _, -s.A.app (_ - _)) = 0
  have z : s.A.app 0 = 0 := by
    funext p; simp [Mat.app, ringMul]
  rw [sub_self, z, neg_zero]; rfl
theorem party_eq (pass : ℓ.t < ℓ.n) (c) {ε : ℝ} (pos : 0 ≤ ε) :
    partyTerms c U i B ε = (85 + W.qRun / 2 ^ 15 + W.qG * (1001 / 1000 * W.qRun + 12)) * ε := by
  have p : Core.passRate (setting ℓ W) = 1 := if_pos (.inl pass)
  have z : (0 : ℝ) ^ power = 0 := Real.zero_rpow (by unfold power; norm_num)
  have a l : namedRndAdv W.identity (identityForger B l) = 0 := named_zero (key_quiet q) l
  have b l : namedRndAdv W.identity (identityForgerHeads B l) = 0 :=
    named_zero ((key_quiet q).run (Whole.toRec _) (fun _ => trivial) fun _ _ => trivial) l
  have d r j l : ccaAdv W.kem (kemDistinguisher c U i r B j l) = 0 := Rime.Witness.Idle.kem_zero U i r (key_quiet q) _ j l
  have e r κ : prfAdv W.prf (prfDistinguisher c U i r B κ) = 0 := Rime.Witness.Idle.prf_zero U i r (key_quiet q) _ κ
  have s r : streamsAdv W.prf (streamsDistinguisher c U i r B) = 0 :=
    ((Costs.streamsCut ℓ W _).1 _).trans (stream_zero _ (tries_idle U i q r))
  have t r j : namedRndAdv W.identity (sessionForger U i r B j) = 0 := session_zero U (dealt_idle U i q r) j
  have m r : mlweAdv ℓ.dist.exact (mlweDistinguisher c U i r B) = 0 := key_zero (frame ℓ W) (box_quiet U i q r) _ _
  have f r := end_zero U i q r
  simp only [partyTerms, identityTerms, runTerms, endTerm, a, b, d, e, s, t, m, msis_idle U i q, (f _).1, (f _).2.1, (f _).2.2, p, z,
    add_zero, zero_add, min_eq_left pos, sum_const, card_range, nsmul_eq_mul, smul_zero, mul_zero, ite_self]
  ring
end
theorem direct_quiet {w} {A : Adversary (W := W) w} (q : Quiet A) : Quiet (direct A) := by
  have a := q.run (down ℓ W (shakes w).Rep) (fun _ => trivial) fun _ _ => trivial
  have b := a.run (toBoth (Whole.codeOpen w)) (fun _ => trivial) fun _ _ => trivial
  unfold direct
  exact b.run (Wide.toWide (Whole.codeOpen w)) (fun _ => trivial) fun _ _ => trivial
theorem moved_quiet {w} {A : Adversary (W := W) w} (q : Quiet A) (h) : Quiet (moved h A) :=
  ⟨fun vk => ((q.out vk).via fun _ e => e.elim).map fun _ _ => trivial⟩
theorem sides {w} {A : Adversary (W := W) w} (q : Quiet A) (pass : ℓ.t < ℓ.n) (n5 : ℓ.n ≤ 5) (c) {x : ℝ}
    (hx : 85 + (W.qRun : ℝ) / 2 ^ 15 + W.qG * (1001 / 1000 * W.qRun + 12) ≤ x) :
    fewestTerms c U i A (unit ℓ (2 ^ 128) (2 ^ 93)) ≤ 5 * (x * (60001 / 10000 / 2 ^ 128)) ∧
      partyTerms c U i (direct A) (unit ℓ (2 ^ 128) (2 ^ 93)) ≤ x * (60001 / 10000 / 2 ^ 128) := by
  have e0 : 0 ≤ unit ℓ (2 ^ 128) (2 ^ 93) := by unfold unit; positivity
  have e1 : unit ℓ (2 ^ 128) (2 ^ 93) ≤ 60001 / 10000 / 2 ^ 128 := by
    have : (ℓ.t : ℝ) ≤ 4 := by exact_mod_cast (by omega : ℓ.t ≤ 4)
    unfold unit; push_cast
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have one := mul_le_mul hx e1 e0 x0
  refine ⟨(sum_le_card_nsmul _ _ _ fun h _ => (party_eq (W := counting W h) U i (direct_quiet (moved_quiet q h)) pass c e0).trans_le one).trans ?_,
    (party_eq U i (direct_quiet q) pass c e0).trans_le one⟩
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (card_le_univ _).trans ((Fintype.card_fin _).trans_le n5)
theorem idleAt {g r a b : ℕ} (cap : r ≤ 2 ^ 64) (x : ℝ) (hx : 85 + (r : ℝ) / 2 ^ 15 + g * (1001 / 1000 * r + 12) ≤ x)
    (ha : 5 * (x * (60001 / 10000 / 2 ^ 128)) ≤ 1 / 2 ^ a) (hb : x * (60001 / 10000 / 2 ^ 128) ≤ 1 / 2 ^ b) : IdleAt g r a b := by
  intro ℓ hℓ pass C h few hh
  have z := (Num.entry ℓ hℓ).1
  let W : World ℓ.n := ⟨C, h, Live.toyScheme, Live.toyKem, fun _ _ _ _ => 0, g, r, 2 ^ 94, 2 ^ 68, 2 ^ 64⟩
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by simp; omega)
  obtain ⟨i, lead⟩ := Live.lead_some (G := setting ℓ W) (one_le_two.trans z.t.1) pass.le ⟨D, d⟩
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  let w : Encoding.Wire (setting ℓ W) :=
    ⟨9, "rime/open-65/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
  let A : Adversary w := fun _ => pure (junk _ (0, [], []))
  have q : Quiet A := ⟨fun _ => trivial⟩
  exact ⟨W, ⟨D, d⟩, i, w, ⟨2 ^ 128, r, g, 2 ^ 93 - 1, 2 ^ 68, 2 ^ 64⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hh, s, lead, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl,
      ⟨⟨inj _, fun _ _ _ => rfl, inj _⟩, len 2560, fun _ => List.length_replicate, len 1536⟩, rfl,
      ⟨le_rfl, le_rfl, by norm_num [W], le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl, le_rfl, cap⟩,
    A, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩,
    fun c => (sides _ i q pass z.n c hx).imp (·.trans ha) (·.trans hb), end_zero _ i (direct_quiet q)⟩
end Idle
theorem idleBound : IdleBound :=
  ⟨Idle.idleAt (by norm_num) 103 (by norm_num) (by norm_num) (by norm_num),
    Idle.idleAt (by norm_num) (10011 / 10000 * 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)⟩
end Rime.Tie.OpenTie.Outer
