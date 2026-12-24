import Rime.Statement
import Rime.Proof.Bound.SmallIdleKey
import Rime.Witness.Live.KeyZero
/-! # Rime: the right side of the bound with numbers can be small

The bound with numbers of Rime/Statement.lean says something only if its right side can lie below 1. A term that is
written wrongly, and that each adversary makes large, would leave the bound true and empty. This module reads that side
at an adversary that makes no call and no move. Each reduction then returns a losing or a constant answer, so each
advantage is 0 for any primitives, and the multiples of ε remain. The witness shows nothing on the advantages of an
adversary that plays, and nothing at the four Gaussian rows with T = N, where the rate p_pass has no lower bound. -/
noncomputable section
namespace Rime.Witness
open Classical Finset Function Common
open Model (setting signer counting)

/-- The one forger of an identity key that makes no call and returns no forgery has no advantage. It hands in the fixed
signature d on the empty string, which is no formatted message. -/
def IdleForger : Prop := ∀ (L : Scheme) (d : L.Sig), identityAdv L ((Identity.strip L d).run fun _ => pure none) = 0

/-- At each row with stock pieces or with T < N, and for each corrupt set of fewer than T parties, a world with toy
primitives meets the premises, the caps and δ = 0 at g runs of one party and r runs in all. Some adversary makes no call
and no move. For this adversary, at Q_h = 2^128 and Q_m = 2^93, for each d and both wins, the right side with the sum
over the honest parties is at most 2^-a, and the right side for the fixed party is at most 2^-b. The minimum in End
hides one of its two branches, so the last clause reads both: for the fixed party, the three advantages in End are 0 in
each run. -/
def IdleAt (g r a b : ℕ) : Prop := ∀ ρ ∈ allowed, ρ.dist = .uniform ∨ ρ.t < ρ.n →
  ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C →
  ∃ (W : World ρ.n) (U : _) (i : _) (w : _) (k : Model.Counts), (W.C = C ∧ W.h = h) ∧
    (W.qG = g ∧ k.qG = g ∧ W.qRun = r ∧ k.qRun = r) ∧ Premises (W := W) U i w k ∧ Capped W ∧ GivesUp W 0 ∧
    ∃ A : Adversary w, (∀ q, Rime.Calls A q ∧ Rime.Moves A q) ∧
      (∀ d weak, let ε := unit ρ (2 ^ 128) (2 ^ 93)
        ∑ h ∈ univ \ W.C, partyTerms (W := counting W h) weak U i (inner h A) ε
          (identityTerms (W := counting W h) 0 d (inner h A) ε (2 ^ 93)) ≤ 1 / 2 ^ a ∧
        partyTerms weak U i (direct A) ε (identityTerms 0 d (direct A) ε (2 ^ 93)) ≤ 1 / 2 ^ b) ∧
      ∀ m, stmsisAdv (selfTargetSolver 480 U i m (direct A)) = 0 ∧ nmaAdv (keyOnlyForger 480 U i m (direct A)) = 0 ∧
        stockMlweAdv (keyOnlyForger 480 U i m (direct A)) = 0

/-- The right sides at the counts that the statement's text prints. At one counted run and five runs in all they are at
most 2^-116 and 2^-118. At 2^24 runs on both counts they are at most 2^-74 and 2^-77. -/
def IdleBound : Prop := IdleAt 1 5 116 118 ∧ IdleAt (2 ^ 24) (2 ^ 24) 74 77

namespace Idle
open Rime.Bound.Idle Rime.Keygen Shared.Games

section Problems
variable {I Q Q' I' Z Z₀ α α' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V₀ : Z₀ → Type}
/-- A program that returns no true proposition has probability 0 in each environment. -/
theorem env_zero (E : Env Q R) {p : Prog Q R Prop} (h : Only Any (¬ ·) p) : E.Pr p = 0 := by
  have z (s : E.σ) : (lawWith E.answer p s).map Prod.fst True = 0 := by
    induction p generalizing s with
    | ret a => rw [lawWith, PMF.pure_map]; exact (PMF.pure_apply _ _).trans (if_neg fun e : True = a => h (e ▸ trivial))
    | draw q k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
    | ask x k ih => simp only [lawWith, PMF.map_bind, PMF.bind_apply, ih _ (h.2 _), mul_zero, tsum_zero]
  simp only [Env.Pr, Env.law, PMF.bind_apply, z, mul_zero, tsum_zero, ENNReal.toReal_zero]
theorem gap_zero {x y : ℝ} (a : x = 0) (b : y = 0) : |x - y| = 0 := by rw [a, b, sub_zero, abs_zero]
theorem never {p : Prog Q R Bool} {τ : (x : Q) → Prog Q' R' (R x)} (h : Only Any (· = false) p) :
    Only Any (¬ ·) ((fun b => b = true) <$> p.via τ) := (h.via fun _ _ => only_all _).map fun _ e => by simp [e]
theorem mlweAdv_zero {χ D} (h : ∀ x, Only Any (· = false) (D x)) : mlweAdv χ D = 0 :=
  gap_zero (env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => never (h _)))
    (env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => never (h _)))
theorem stmsisAdv_zero {B} (h : ∀ x, Only Any (·.1 = []) (B x)) : stmsisAdv B = 0 :=
  env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => (h _).bind fun _ e => (only_all _).bind fun _ _ u => by
    have := u.1; rw [e] at this; cases this)
/-- ML-DSA's verifier refuses a signature with an empty commitment hash. -/
theorem refused (k m) {s : Sig} (e : s.ct = []) : Only Any (¬ ·) (accepts call 55 k m s : P Prop) :=
  ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun o u => by
    have := congrArg List.length (e.symm.trans u.1.2)
    simp only [take, List.length_take, List.length_ofFn, List.length_nil] at this; omega⟩⟩⟩⟩
theorem keyOnly_zero {D : Ladder.KeyOnly Common.World.rom} (h : ∀ x, Only Any (·.2.ct = []) (D x)) :
    nmaAdv D = 0 ∧ stockMlweAdv D = 0 := by
  have r x : Only Any (·.2.ct = []) (Ladder.withRefill D x) := fun _ => h _
  have t a t : Only Any (¬ ·) (Ladder.toMlwe Common.World.rom false 55 (Ladder.withRefill D) a t) :=
    (r _).bind fun _ e => refused _ _ e
  exact ⟨env_zero _ ((only_all _).bind fun _ _ => (r _).bind fun _ e => refused _ _ e),
    gap_zero (env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => t _ _))
      (env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => t _ _))⟩
theorem ccaAdv_zero {K : Rime.Kem} {D} (h : ∀ x, Only Any (· = false) (D x)) : ccaAdv K D = 0 :=
  gap_zero (env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => (only_all _).bind fun _ _ =>
      (never (h _)).via fun _ _ => only_all _))
    (env_zero _ ((only_all _).bind fun _ _ => (only_all _).bind fun _ _ => (only_all _).bind fun _ _ =>
      (never (h _)).via fun _ _ => only_all _))
theorem prfAdv_zero {F D} (h : Only Any (· = false) D) : prfAdv F D = 0 :=
  gap_zero (env_zero _ ((only_all _).bind fun _ _ => (never h).via fun _ _ => only_all _))
    (env_zero _ (Only.aside _ ((never h).mono (by rintro (_ | _) - <;> trivial) fun _ e => e)))
theorem identityAdv_zero {L : Scheme} (d : L.Sig) {B : Forger L} (h : ∀ vk, Only None (· = none) (B vk)) :
    identityAdv L ((Identity.strip L d).run B) = 0 := by
  have e vk : Only Any (·.1 = []) ((Identity.strip L d).run B vk) :=
    run_quiet (Identity.strip L d) Any vk trivial h fun a s e _ => by subst e; exact rfl
  refine env_zero _ ((only_all _).bind fun k _ => ((e k.1).serve (K := Any) (fun _ _ _ _ => only_all _) trivial).bind fun y u v => ?_)
  obtain ⟨z, m, -⟩ := v.1
  rw [u.1] at m; cases m

/-- The program makes no call, on any input. -/
structure Quiet (A : I → Prog Q R α) : Prop where
  out : ∀ i, Only None Any (A i)
theorem Quiet.run {A : I → Prog Q R α} (q : Quiet A) (L : Layer I R α I' R' α') (first : ∀ i, Only (Below None) Any (L.first i))
    (last : ∀ a s, Only (Below None) Any (L.last a s)) : Quiet (L.run A) :=
  ⟨fun i => run_quiet L Any i (first i) q.out fun a s _ _ => last a s⟩
theorem only_right {S : Q → Prop} {P : α → Prop} {p : Prog (Q ⊕ Z) (Two R V) α} (h : Only (Below S) P p) :
    Only (Below S) P (right (V₀ := V₀) p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => rcases x with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Problems

section Layers
variable {G : Setting} {T : Signer G} (C' : PieceSet G) (ld : Party G) (r : ℕ)
theorem upper_first (i) : Only (Below Hosts) (fun y : _ × Up T => y.2.params = none) ((upper C' ld T r).first i) := by
  refine Only.via (S := Hosts) ((only_each fun j => ?_).bind fun _ _ => rfl) fun _ h => only_call h
  split_ifs
  · exact ⟨⟨j, rfl⟩, fun _ => trivial⟩
  · trivial
theorem upper_last {S} (a) {s : Up T} (k : s.params = none) : Only S (· = none) ((upper C' ld T r).last a s) := by
  show Only _ _ (alone (OptionT.run (OptionT.mk (pure s.params) >>= _)))
  rw [k]; exact rfl
theorem streamed_only (rho z) (h : Below None z) : Only (Below None) Any (Wide.streamed (T := T) rho z) := by
  rcases z with y | e | (x | x | x | x) | c
  · exact h.elim
  · exact e.elim
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [Wide.streamed]
    split_ifs
    · exact ⟨trivial, fun _ => trivial⟩
    · exact only_each fun _ => only_each fun _ => ⟨trivial, fun _ => trivial⟩
  all_goals exact ⟨trivial, fun _ => trivial⟩
theorem planted_quiet {B : Wide.Attacker T} (q : Quiet B) : Quiet ((Wide.planted T C' ld r).run B) := by
  refine ⟨fun i => run_quiet (Wide.planted T C' ld r) (·.1.1.params = none) i ?_ q.out fun a s _ k => ?_⟩
  · refine (only_side _).bind fun _ _ => Only.map (P := (·.2.1.params = none))
      (Only.via (S := Below None) ?_ (streamed_only _)) fun _ e => e
    refine (only_right ((only_sample _).map (P' := Any) fun _ _ => trivial)).bind fun y _ =>
      ((upper_first C' ld r y.1).serve (K := Any) ?_ trivial).map fun _ e => e.1
    rintro (_ | e) s h -
    · obtain ⟨j, rfl⟩ := h
      exact only_right ((only_side _).map fun _ _ => trivial)
    · exact e.elim
  · refine Only.via (S := Below None) (((upper_last C' ld r (S := None) a k).serve (K := Any) (fun _ _ h => h.elim) trivial).bind
      fun _ _ => trivial) (streamed_only _)
variable {A : Attacker T} (q : Quiet A)
include q
theorem upper_quiet (i) : Only Hosts (· = none) ((upper C' ld T r).run A i) :=
  run_quiet (upper C' ld T r) (fun s : Up T => s.params = none) i (upper_first C' ld r i) q.out fun a _ _ k => upper_last C' ld r a k
theorem forger_zero (i d) : identityAdv G.W.identity (Identity.forger T i d A) = 0 := by
  refine identityAdv_zero d fun vk => run_quiet (P := (· = none)) _ Any vk ((only_sample _).map fun _ _ => trivial) (fun j => ?_)
    fun a s e _ => by subst e; exact rfl
  refine run_quiet (Identity.toRedraw T) (fun s : Shell.Now T => s.1.description = none ∧ s.2.forged = none) j ⟨rfl, rfl⟩ q.out
    fun a s _ k => ?_
  show Only _ _ (Shell.low (Shell.found a s))
  unfold Shell.found; rw [k.1, k.2]; exact rfl
theorem kem_zero (c j i) : ccaAdv G.W.kem ((Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j (i : Fin G.W.qRun)).run
    ((toKem T c C' ld).run ((upper C' ld T r).run A))) = 0 := by
  refine ccaAdv_zero fun y => run_quiet (P := Any) (Tool.Hyb.toPairLate G.W.kem (G.n ^ 2) j i) (·.2.2.2 = false) y rfl (fun u => ?_)
    fun a s _ k => by show (a && s.2.2.2) = false; rw [k, Bool.and_false]
  refine run_only _ Any u (only_side _) (upper_quiet C' ld r q) ?_ fun _ _ _ _ => only_side _
  rintro _ s ⟨j, rfl⟩ -
  exact Only.via (S := Below None) (only_side _) fun
    | .inl _, h => h.elim
    | .inr _, _ => only_call trivial
theorem prf_zero (c i) : prfAdv G.W.prf ((toKey G.W.prf i).run ((toPrf T c C' ld).run ((upper C' ld T r).run A)) ()) = 0 := by
  refine prfAdv_zero (run_quiet (P := (· = false)) _ Any () ((only_sample _).map fun _ _ => trivial) (fun u => ?_) fun a s e _ => e)
  refine run_only (toPrf T c C' ld) (fun s : Box' T => s.won = false) u (Only.side (S₀ := Any) ((only_sample _).bind fun _ _ => rfl))
    (upper_quiet C' ld r q) ?_ fun a s e k => ?_
  · rintro _ s ⟨j, rfl⟩ k
    show Only _ _ ((refuse C' ld 10 s (.own j .host)).via toRandom)
    unfold refuse
    split_ifs
    · exact k
    · exact ⟨trivial, fun _ => k⟩
  · subst e
    refine Only.side (S₀ := Any) ?_
    unfold boxLast
    rw [if_neg (by simp [k])]
    split_ifs <;> exact rfl
end Layers

section Box
variable (F : Core.Frame) {E : Core.Caller F.t} (q : Quiet E)
include q
theorem key_zero (χ w) : mlweAdv χ ((Core.toKey F w).run E) = 0 := by
  refine mlweAdv_zero fun x => run_quiet (Core.toKey F w) (fun s : Core.State => s.dealt = none) x
    ((only_sample _).bind fun _ _ => rfl) q.out fun a s _ k => ?_
  show Only _ _ (Hop.lower (Core.ending _ a s))
  unfold Core.ending; rw [k]; exact rfl
theorem target_zero : stmsisAdv ((Core.toSis F).run E) = 0 :=
  stmsisAdv_zero fun x => run_quiet (Core.toSis F) (fun s : Core.State => s.dealt = none) x
    ((only_sample _).bind fun _ _ => rfl) q.out fun a s _ k => by simp only [Core.toSis, k]; exact rfl
theorem renamed_zero : nmaAdv (rename ((Core.toMu F).run E)) = 0 ∧ stockMlweAdv (rename ((Core.toMu F).run E)) = 0 := by
  refine keyOnly_zero fun x => ?_
  have m : Only Any (·.2.ct = []) ((Core.toMu F).run E x) :=
    run_quiet (Core.toMu F) (fun s : Core.State => s.dealt = none) x rfl q.out fun a s _ k => by simp only [Core.toMu, k]; exact rfl
  exact (only_all _).bind fun _ _ => (m.via fun _ _ => only_all _).bind fun _ u => u
end Box

section Terms
variable {ρ : Row} {W : World ρ.n} (U : PieceSet (setting ρ W)) (i : Fin ρ.n) {B : Inner ρ W} (q : Quiet B)
include q
theorem key_quiet : Quiet (keyStage B) := q.run _ (fun _ => trivial) fun _ _ => trivial
theorem box_quiet (r) : Quiet (boxStage U i r B) :=
  ((planted_quiet U i r q).run (Share.toSums U) (fun _ => (only_sample _).map fun _ _ => trivial) fun _ _ => trivial).run
    (Core.Many.toIdeal U) (fun _ => (only_sample _).bind fun _ _ => trivial) fun _ _ => trivial
theorem mlwe_zero (χ weak r) : mlweAdv χ (mlweDistinguisher 480 weak U i r B) = 0 := key_zero (frame ρ W 480) (box_quiet U i q r) χ _
theorem end_zero (r) : stmsisAdv (selfTargetSolver 480 U i r B) = 0 ∧ nmaAdv (keyOnlyForger 480 U i r B) = 0 ∧
    stockMlweAdv (keyOnlyForger 480 U i r B) = 0 :=
  ⟨target_zero (frame ρ W 480) (box_quiet U i q r), renamed_zero (frame ρ W 480) (box_quiet U i q r)⟩
/-- With a quiet adversary and δ = 0, the terms of one party are a multiple of ε, for any primitives. -/
theorem party_eq (pass : ρ.dist = .uniform ∨ ρ.t < ρ.n) (weak d qM) {ε : ℝ} (pos : 0 ≤ ε) :
    partyTerms weak U i B ε (identityTerms 0 d B ε qM) =
      (85 + W.qRun / 2 ^ 15 + 2 * ρ.n * (1 + W.qRun / 2 ^ 22) + W.qG * (1001 / 1000 * W.qRun + 11)) * ε := by
  have p : Core.passRate (setting ρ W) = 1 := if_pos (pass.elim (fun e => .inr fun _ => by simp [Row.keeps, e]) .inl)
  have z : (0 : ℝ) ^ power = 0 := Real.zero_rpow (by unfold power; norm_num)
  have a l : identityAdv W.identity (Model.Identity.hedgedForger l d B) = 0 := forger_zero (key_quiet q) l d
  have b l : identityAdv W.identity (Model.Identity.hedgedForgerHeads l d B) = 0 :=
    forger_zero ((key_quiet q).run (Whole.toRec _) (fun _ => trivial) fun _ _ => trivial) l d
  have c r j l : ccaAdv W.kem (kemDistinguisherLate weak U i r j l B) = 0 := kem_zero U i r (key_quiet q) _ j l
  have e r κ : prfAdv W.prf (prfDistinguisher weak U i r κ B) = 0 := prf_zero U i r (key_quiet q) _ κ
  have f r := end_zero U i q r
  simp only [partyTerms, identityTerms, runTerms, endTerm, a, b, c, e, (f _).1, (f _).2.1, (f _).2.2, mlwe_zero U i q, p, z,
    add_zero, zero_add, min_eq_left pos, sum_const, card_range, nsmul_eq_mul, smul_zero, mul_zero]
  ring
end Terms

variable {ρ : Row}
theorem direct_quiet {W : World ρ.n} {w} {A : Adversary (W := W) w} (q : Quiet A) : Quiet (direct A) := by
  have a := q.run (Model.down ρ W (shakes w).Rep) (fun _ => trivial) fun _ _ => trivial
  have b := a.run (Model.toBoth (Model.code w)) (fun _ => trivial) fun _ _ => trivial
  unfold direct
  exact b.run (Wide.toWide (Model.code w)) (fun _ => trivial) fun _ _ => trivial
theorem inner_quiet {W : World ρ.n} {w} {A : Adversary (W := W) w} (q : Quiet A) (h) : Quiet (inner h A) :=
  direct_quiet (A := Model.moved h A) ⟨fun vk => ((q.out vk).via fun _ e => e.elim).map fun _ _ => trivial⟩
/-- The world of the witness: toy primitives, and the caps on offers, commitments and sessions at their largest. -/
abbrev world (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (g r : ℕ) : World ρ.n :=
  ⟨C, h, Live.toyScheme, Live.toyKem, fun _ _ _ _ => 0, g, r, 2 ^ 94, 2 ^ 68, 2 ^ 64⟩
theorem sizes : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n ∧ ρ.n ≤ 5 := by decide +kernel
theorem unit_le (t : ρ.t ≤ 5) : 0 ≤ unit ρ (2 ^ 128) (2 ^ 93) ∧ unit ρ (2 ^ 128) (2 ^ 93) ≤ 70001 / 10000 / 2 ^ 128 := by
  have : (ρ.t : ℝ) ≤ 5 := by exact_mod_cast t
  refine ⟨by unfold unit; positivity, ?_⟩
  unfold unit; push_cast
  rw [div_le_iff₀ (by norm_num)]
  linarith
theorem idleAt {g r a b : ℕ} (cap : r ≤ 2 ^ 64) (x : ℝ)
    (hx : 85 + (r : ℝ) / 2 ^ 15 + 2 * 5 * (1 + r / 2 ^ 22) + g * (1001 / 1000 * r + 11) ≤ x)
    (ha : 5 * (x * (70001 / 10000 / 2 ^ 128)) ≤ 1 / 2 ^ a) (hb : x * (70001 / 10000 / 2 ^ 128) ≤ 1 / 2 ^ b) : IdleAt g r a b := by
  intro ρ hρ pass C h few hh
  obtain ⟨t1, tn, n5⟩ := sizes ρ hρ
  obtain ⟨D, s, -, d⟩ := exists_subsuperset_card_eq (subset_univ C) (Nat.le_sub_one_of_lt few) (by simp; omega)
  obtain ⟨i, lead⟩ := Live.lead_some (G := setting ρ (world C h g r)) t1 tn ⟨D, d⟩
  have inj (k) : Injective fun x : Key => x.bytes ++ List.replicate k (0 : Fin 256) :=
    fun _ _ e => List.ofFn_injective (List.append_cancel_right e)
  have len (k) (x : Key) : (x.bytes ++ List.replicate k (0 : Fin 256)).length = 32 + k := by
    rw [List.length_append, List.length_replicate, B.bytes, List.length_ofFn]
  let w : Encoding.Wire (setting ρ (world C h g r)) :=
    ⟨1, "rime/masked-65/", fun x => x.bytes ++ .replicate 2560 0, fun _ => .replicate 1568 0, fun x => x.bytes ++ .replicate 1536 0, none⟩
  let A : Adversary w := fun _ => pure ⟨⟨0, ⟨0, 0, fun _ => (0, [], none), fun _ => 0⟩, fun _ => (([], 0), 0, [], [])⟩, [], [], []⟩
  have q : Quiet A := ⟨fun _ => trivial⟩
  obtain ⟨e0, e1⟩ := unit_le (tn.trans n5)
  have n : (ρ.n : ℝ) ≤ 5 := by exact_mod_cast n5
  have x0 : 0 ≤ x := le_trans (by positivity) hx
  have one : (85 + (r : ℝ) / 2 ^ 15 + 2 * ρ.n * (1 + r / 2 ^ 22) + g * (1001 / 1000 * r + 11)) * unit ρ (2 ^ 128) (2 ^ 93) ≤
      x * (70001 / 10000 / 2 ^ 128) := mul_le_mul (le_trans (by gcongr) hx) e1 e0 x0
  refine ⟨world C h g r, ⟨D, d⟩, i, w, ⟨2 ^ 128, r, g, 2 ^ 93 - 1, 2 ^ 68, 2 ^ 64⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨hh, s, lead, fun _ _ _ _ _ e => by cases e; exact decide_eq_true rfl,
      ⟨⟨inj _, fun _ _ _ => rfl, inj _⟩, len 2560, fun _ => List.length_replicate, len 1536⟩, .inl rfl,
      ⟨le_rfl, le_rfl, by norm_num, le_rfl, le_rfl⟩, cap.trans (by norm_num)⟩,
    ⟨le_rfl, le_rfl, le_rfl, cap⟩, ⟨le_rfl, fun _ _ _ _ => by simp [Live.toyScheme]⟩,
    A, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩, fun d weak => ⟨?_, ?_⟩, end_zero _ i (direct_quiet q)⟩
  · refine (sum_le_card_nsmul _ _ _ fun h' _ => (party_eq (W := counting (world C h g r) h') _ i (inner_quiet q h') pass weak d _ e0).trans_le
      one).trans (le_trans ?_ ha)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_le_univ _).trans ((Fintype.card_fin _).trans_le n5)
  · exact ((party_eq _ i (direct_quiet q) pass weak d _ e0).trans_le one).trans hb
end Idle

theorem idleForger : IdleForger := fun _ d => Idle.identityAdv_zero d fun _ => rfl
theorem idleBound : IdleBound :=
  ⟨Idle.idleAt (by norm_num) 112 (by norm_num) (by norm_num) (by norm_num),
    Idle.idleAt (by norm_num) (10011 / 10000 * 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)⟩
end Rime.Witness
