import Rime.Counted.Proof.Sums.Bind
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace Rime.Counted.Sums
open Classical Finset Cost.Val Common
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Cost.Data (code)
open scoped ENNReal
open Rime.Share (Above Tok Entry Stem box fips reads U)
open Rime.Counted.Steering (hashAt len)
open Function (update)
variable {α β : Type} {E : Library} {δ : ℝ≥0∞} {v w a : Val} {c c' c'' d d' : Code} {b j j' k m m' m'' n s N : ℕ} {ρ : Row} {x : Caps} {θ : Ghost x} {φ : Fees}
open Rime.Share (outer)

theorem each_ret {Q : Type} {R : Q → Type} : ∀ (n : ℕ) (v : Fin n → β), (each n fun i => (pure (v i) : Prog Q R β)) = pure v
  | 0, v => congrArg Prog.ret (Subsingleton.elim _ _)
  | n + 1, v => by
    show (each n fun i => (pure (v i.succ) : Prog Q R β)) >>= _ = _
    rw [each_ret n fun i => v i.succ]
    exact congrArg Prog.ret (Fin.cons_self_tail v)
abbrev Masks (x : Caps) := Fin x.ρ.n × (Fin x.ρ.n → Key) × SignerSet x.G × Dig
theorem outer_eq {Q : Type} {R : Q → Type} (y : Masks x) : (pure (outer y.1 y.2.1 y.2.2.1 y.2.2.2) : Prog Q R _) =
    (each x.ρ.n fun j => if j ∈ y.2.2.1.1.erase y.1 ∩ x.W.C then pure (maskOf (x.W₀.prf.use (y.2.1 j) (.mask (pairNumber (G := x.G) y.1 j) y.2.2.2)))
      else pure 0) >>= fun m => pure (∑ j, if y.1 < j then m j else -m j) := by
  simp only [← apply_ite (pure : _ → Prog Q R _), each_ret, mem_inter]; rfl
theorem outer_made (x : Caps) : Made 6000 fun c => ∀ E φ [Lends E x φ] δ (Q : Type) (R : Q → Type) (J : Port Q R) (y : Masks x) w,
    both (sized 4) (both (table (sized 258)) (both (sized 6) (sized 514))) y w →
    _root_.Cost.Ex E δ J w (pure (outer y.1 y.2.1 y.2.2.1 y.2.2.2)) five' c (5880000 + (x.ρ.t - 1) * (6983700 + 99 * φ.ψ)) := by
  apply Exists.intro; refine ⟨fun E φ L δ Q R J y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩; have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    have e : #(y.2.2.1.1.erase y.1 ∩ x.W.C) ≤ x.ρ.t - 1 := (card_le_card (inter_subset_right.trans L.fit.sub)).trans x.U.2.le
    have : #(y.2.2.1.1.erase y.1 ∩ x.W₀.C) * _ ≤ _ := Nat.mul_le_mul_right (6983700 + 99 * φ.ψ) e
    rw [outer_eq]
    apply within
    · apply next
      · apply Signing.Ex.members (m' := 6983700 + 99 * φ.ψ) (r := five') upParties
          fun j => (inferInstance : Ev E _ (j.a ∈ y.2.2.1.1.erase y.1 ∧ j.a ∈ x.W.C) _ _ _).test mem_inter.symm
        · intro j
          apply within
          · exact ret Ev.want
          · simp only [blockSteps, maskSteps]; omega
        · intro j; exact ret Ev.want
      · intro m; exact ret Ev.want
    · simp only [wd_eq, show Nat.size 5 = 3 by decide]; omega
  · exact Sized.out.trans (by decide +kernel)
instance (priority := 1300) evSent {W} {y : Share.Entry ρ W} {k i} [h : Ev E v y.sent (table (table (withDefault 0 (both five' five')))) c m]
    [h' : Ev E v k (sized b) c' m'] [h'' : Ev E v i (sized s) c'' m''] : Ev E v (y.sent k i) (both five' five')
      (onSome (ap .get (ap .get c c') c'') (.comp (.pair .id .id) (zeroVec_made 5).code) .snd)
      (m + m' + 1 + 2 * b + 1 + m'' + 1 + 2 * s + 1 + max 140004 1 + 11) :=
  readOr (h.op .get h' fun _ _ p p' => ⟨p'.1 ▸ p k, Nat.mul_le_mul_left 2 p'.2⟩) h'' evZeroTwo
def left (S : SignerSet x.G) (i : Fin x.ρ.n) (e : Share.Entry x.ρ x.W) (k : Fin x.ρ.K) : Vec 5 Fq :=
  ∑ h ∈ (S.1 \ x.W.C).erase i, ((e.sent k h).2 - (e.sent k h).1)
theorem left_made (x : Caps) : Made 2000 fun c => ∀ [Fact (x.ρ ∈ Rime.rows)] E (y : SignerSet x.G × Fin x.ρ.n × Share.Entry x.ρ x.W × Fin x.ρ.K) w,
    both (sized 6) (both (sized 4) (both entry (sized 9))) y w → Ev E w (left y.1 y.2.1 y.2.2.1 y.2.2.2) five' c 7220000 := by
  apply Exists.intro; refine ⟨fun E y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩
    exact (Ev.want : Ev E w (∑ h ∈ (y.1.1 \ x.W.C).erase y.2.1, ((y.2.2.1.sent y.2.2.2 h).2 - (y.2.2.1.sent y.2.2.2 h).1)) five' _ _).le
      (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
instance evLeft [Fact (x.ρ ∈ Rime.rows)] {S i e k r} [h : Ev E v (S, i, e, k) r c m] [t : _root_.Cost.Sub r (both (sized 6) (both (sized 4) (both entry (sized 9))))] :
    Ev E v (left (x := x) S i e k) five' (.comp (left_made x).code c) (m + 7220000 + 1) := h.useAs t ((left_made x).spec E (S, i, e, k))
abbrev Giving (x : Caps) := Fin x.ρ.n × (Fin x.ρ.n → Key) × SignerSet x.G × Dig × Share.Entry x.ρ x.W × (Fin x.ρ.K → Option Pick × Bool × Option (Vec 5 Fq))
abbrev giving : _root_.Cost.Rep (Giving x) := both (sized 4) (both (table (sized 258)) (both (sized 6) (both (sized 514) (both entry
  (table (both any (both (sized 2) (maybe five'))))))))
def shareAt (y : Giving x) (j : Fin x.ρ.K) : U x.ρ x.W (Option (Vec 5 Fq × Vec 5 Fq)) :=
  if (y.2.2.2.2.2 j).2.1 then Share.side (.s (.mask y.2.2.2.1 j)) >>= fun lab => pure (outer y.1 y.2.1 y.2.2.1 lab) >>= fun o =>
    (fun z => some (z, o)) <$> (y.2.2.2.2.2 j).2.2.elim (sample (unif _)) fun sum => pure (sum + o + left y.2.2.1 y.1 y.2.2.2.2.1 j)
  else pure none
abbrev shareSteps' (x : Caps) (φ : Fees) : ℕ := 14130000 + (x.ρ.t - 1) * (6983700 + 99 * φ.ψ) + φ.call + 533 * φ.bit
theorem shares_made (x : Caps) : Made 10000 fun c => ∀ E φ [Lends E x φ] δ θ y w, giving y w →
    _root_.Cost.Ex E δ (beneath θ φ) w (each x.ρ.K (shareAt (x := x) y)) (table (maybe (both five' five'))) c (x.ρ.K * shareSteps' x φ + 21) := by
  apply Exists.intro; refine ⟨fun E φ L δ θ y w h => ?_, ?_⟩
  · have : Has _ _ w := ⟨h⟩; have : Fact (x.ρ ∈ Rime.rows) := ⟨L.row⟩
    apply within
    · apply eachK (n := shareSteps' x φ - 60); intro j
      unfold shareAt
      apply within
      · apply branch
        · infer_instance
        · apply next inferInstance; intro lab
          apply next (Ex.from inferInstance ((outer_made x).spec E φ δ _ _ _ (y.1, y.2.1, y.2.2.1, lab.a))); intro o
          apply next
          · apply orNone inferInstance (five_made.spec E δ _ _ _ _); intro sum
            exact ret Ev.want
          · intro z; exact ret inferInstance
        · exact ret evNone
      · simp only [shareSteps']; omega
    · simp only [shareSteps']; rw [Nat.sub_add_cancel (by omega)]
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Sums
