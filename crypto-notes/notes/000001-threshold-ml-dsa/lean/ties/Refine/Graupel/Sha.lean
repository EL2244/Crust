import Refine.Graupel.Kmac
import Refine.Graupel.Proof.Sha
/-! # The crate graupel: the term on collisions at SHA3-512 -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.Graupel.Sha
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result
open Refine.Graupel.Witness Refine.Graupel.Hash
open Fips204.Keccak (sha3)
theorem joined : Joined := fun _ _ _ _ h D W L C ε A qH M std own hL hC hε hE hA =>
  (h D L C ε A qH M own hL hC hε hE hA).2.imp fun _ u => ⟨u.1, u.2.1, u.2.2.trans (by
    have := step _ _ W D.T D.N C (D.relay A) std
    unfold bound; linarith)⟩

/-! ## Witness -/
/-- The evaluator E on blocks that are their table and streams. -/
def named (E : Evaluator) : Evaluator where
  Block := Table × Streams
  eval T a := (T, a)
  passes b := E.passes (E.eval b.1 b.2)
  ctNonce b := E.ctNonce (E.eval b.1 b.2)
  ctValue T b := E.ctValue T (E.eval b.1 b.2)
  ctReject T b := E.ctReject T (E.eval b.1 b.2)
  scaled := E.scaled
  scaled_near := E.scaled_near
theorem named_alike (E : Evaluator) : (named E).Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
set_option maxRecDepth 20000 in
theorem named_right {E : Evaluator} (alike : E.Alike) {κ : _root_.Graupel.Keys} (h : E.Right κ) : (named E).Right κ :=
  ⟨h.nonce, fun a k c i p good => by
    have := h.test a k c i p good
    rw [alike.value, alike.reject] at this
    exact this, (named_alike E).products κ⟩
/-- The streams, two bytes a residue. -/
def written (a : Streams) : Bytes := (List.ofFn (reading.symm a)).flatMap fun z => two z.val
theorem two_length (n : ℕ) : (two n).length = 2 := by simp [two, le]
theorem written_inj {a b : Streams} (h : written a = written b) : a = b :=
  reading.symm.injective (List.ofFn_injective (flatMap_inj' (fun z : ZP => two z.val) 2 (by decide) (fun _ => two_length _)
    (fun x y e => by
      have hx : x.val < 769 := ZMod.val_lt x
      have hy : y.val < 769 := ZMod.val_lt y
      exact ZMod.val_injective _ (two_inj (by omega) (by omega) e)) h))
theorem written_length (a : Streams) : (written a).length ≤ 2 ^ 24 := by
  rw [written, flatMap_length _ 2 _ fun _ _ => two_length _, List.length_ofFn]; norm_num
section
variable {C B A : Type} (K : assembled.Circuit C B A) (d : C → B → Result (Str 64#usize)) (c : Table → C)
/-- The circuit K with the digest d. -/
def rehashed : assembled.Circuit C B A := { K with digest := d }
theorem after_eq (T : Table) (β : B) : ∀ k, After (rehashed K d) c T β k = After K c T β k
  | 0 => rfl
  | k + 1 => funext fun b => by simp only [After, after_eq T β k]; rfl
theorem part_eq : PartOf (rehashed K d) c = PartOf K c := by
  funext T β k a
  simp only [PartOf, after_eq]; rfl
theorem rehashed_eq : evaluatorOf (rehashed K d) c reading = evaluatorOf K c reading := by
  simp only [evaluatorOf, GraupelFhe.evaluator, part_eq]; rfl
theorem rehashed_eval (T a) : (evaluatorOf (rehashed K d) c reading).eval T a = (evaluatorOf K c reading).eval T a := rfl
end
/-- The words of a block are one pair of strings. -/
def blocks {C B A : Type} (K : assembled.Circuit C B A) (c : Table → C) (w : B → Bytes) (f : Table → Streams → B)
    (eval : ∀ T a, (evaluatorOf K c reading).eval T a = some (f T a)) (short : ∀ b, (w b).length ≤ 2 ^ 24)
    (inj : ∀ T a b, w (f T a) = w (f T b) → a = b)
    (digest : ∀ T b, K.digest (c T) b = ok (arr 64#usize (fix 64 (sha3 64 (outer [(w b, [])] []))))) :
    Blocks (E := evaluatorOf K c reading) ⟨hashOf K c reading, standardPrf⟩ where
  words b := [(Option.elim b [] w, [])]
  bounds _ := []
  short T a := by
    rw [eval]
    exact ⟨by simp, by simp, fun _ hc => by rw [List.mem_singleton.1 hc]; exact ⟨short _, Nat.zero_le _⟩⟩
  fixes T a b h _ := by
    rw [eval, eval] at h
    rw [inj T a b (congrArg Prod.fst (List.cons.inj h).1)]
  digest T a := by
    rw [eval]
    show hashOf K c reading (.block (some (f T a))) = _
    simp only [hashOf, Hash.hashInput]
    refine (the_eq ⟨f T a, _, rfl, fun T' => digest T' _, rfl⟩ ?_).trans (fixed_arr 64#usize _)
    rintro d ⟨b, y, e, h, rfl⟩
    cases e
    exact congrArg dig (ok_inj (h T) (digest T _))
variable (E : Evaluator) (w : Streams → Bytes)
/-- The circuit of Witness/Joint, with BlockHash on these words. -/
def circuit : assembled.Circuit Table (named E).Block ((named E).Block × ℕ) :=
  rehashed (Joint.circuit (named E)) fun _ b => ok (arr 64#usize (fix 64 (sha3 64 (outer [(w b.2, [])] []))))
def returns : Returns (circuit E w) id reading :=
  let R := Joint.returns (named E)
  ⟨R.Taken, R.Part, R.evaluate, R.bounds, fun _ _ => ⟨_, fun _ => rfl⟩, R.nonces, R.attempt, R.statistic, R.reject_bit⟩
theorem same : evaluatorOf (circuit E w) id reading = Joint.copy (named E) := rehashed_eq ..
theorem eval_eq (T : Table) (a : Streams) : (evaluatorOf (circuit E w) id reading).eval T a = some ((named E).eval T a) := by
  have := Joint.eval_eq (named E) T a
  revert this
  unfold circuit Joint.copy
  generalize Joint.circuit (named E) = K
  revert K
  as_aux_lemma => exact fun K h => (rehashed_eval ..).trans h
theorem met : Met := fun T N sizes => by
  obtain ⟨E, -, alike, passes, correct⟩ := _root_.Graupel.Evaluator.witnesses.2.1
  have both : (Joint.copy (named E)).Correct (2 ^ (-130.91 : ℝ)) ∧ (Joint.copy (named E)).Passes := ⟨le_trans
    (MeasureTheory.OuterMeasure.mono _ fun κ h r => h (Joint.right (named E) (named_alike E) (named_right alike r))) correct,
    fun t => (passes t).imp fun a h => by rwa [Joint.eval_eq, Joint.passes_iff]⟩
  rw [← same E written] at both
  exact ⟨deploymentOf (circuit E written) id reading (returns E written) T N sizes, rfl, rfl,
    ⟨blocks _ id (fun b => written b.2) _ (eval_eq E written) (fun _ => written_length _) (fun _ _ _ => written_inj) fun _ _ => rfl⟩,
    hashOf_standard _ _ _, rfl, both⟩
end Refine.Graupel.Sha
