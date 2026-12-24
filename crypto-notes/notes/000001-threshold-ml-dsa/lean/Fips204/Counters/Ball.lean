import Fips204.Main
import Common.OracleGames.Main
import Common.Hops.Main
import Common.Ladder.Proof.Each
/-! # SampleInBall at other bounds than 256 bytes

The games read SampleInBall on the 256 bytes of one answer of the hash and go on with a lighter challenge if these run out.
The standard sets no bound on what it reads, and its Appendix C allows a bound of 221 bytes or more. An answer is *short* at m
if its first m bytes do not suffice. This file shows that a signer or a verifier with any bound, or with none, gets the games'
challenge unless the answer is short at its bound or at 256, whatever it does when its bound is passed. It then gives the
chance that a short answer is met, for classical and for quantum adversaries of a random oracle. The step from these facts to
the bound of one game is not taken here. For a fixed hash no chance is stated, and the last claim says how seldom a random
function has a short commitment hash at all. -/
noncomputable section
namespace Fips204.LongBall
open Common
open scoped ENNReal

/-- The answers on whose first m bytes SampleInBall does not end. -/
def shortAt (m : ℕ) : Set Out := {o | sampleInBall ml65 ⟨fun _ => stream o, fun _ => stream o⟩ ⟨m, 0, 0, 0⟩ [] = none}
/-- The answers on whose 256 bytes SampleInBall does not end. -/
def short : Set Out := shortAt 256

/-- At each bound the standard's SampleInBall gives the games' challenge, unless the answer is short at this bound or at 256. -/
def SameChallenge : Prop := ∀ X b ct, X.out ct ∉ shortAt (min b.ball 256) →
  ∃ c ∈ sampleInBall ml65 X b ct, Common.sampleInBall (X.out ct) = c.get

/-- At each bound, what Verify on bytes accepts the games' verifier accepts, or the answer at the commitment hash is short. -/
def ReadsOn : Prop := ∀ X b pk M sig, pk.length = 1952 → verifyInternal ml65 X b pk M sig = some true →
  X.out (sigDecode ml65 sig).1 ∈ short ∨ ∃ A ∈ expandA ml65 X b (pkDecode ml65 pk).1, ∃ ct z h,
    sigDecode ml65 sig = (ct, z, some h) ∧
    Common.fixed X.out (Common.accepts (Common.call : Bytes → Common.P Common.Out) 55 (toPK pk A) M (toSig ct z h)) = PMF.pure True

/-- The search for a short answer, beside any other oracles. -/
def search {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Search.Game Unit V fun _ : Bytes => Out :=
  ⟨.pure (), ν, fun _ => unif Out, fun _ _ => .ret short⟩

/-- A uniform answer is short with chance at most 2^-425, which is the premise of the rules on search, classical and quantum.
A classical program with n calls finds one with chance at most n / 2^425. -/
def Seldom : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)), (search ν).Ok (fun _ => 1 / 2 ^ 425) ∧
  ∀ (A : Search.Player Unit V fun _ : Bytes => Out) (n : ℕ), Law.Calls (fun c => !c matches .other _) (A ()) n →
    Search.chance (search ν) A ≤ n / 2 ^ 425

/-- Let a game on random oracles answer an oracle call by at most k calls, and make at most n watched calls of its own. These meet a short answer with at most the
gain of a search, at the rate 2^-425 for 256 bytes and 2^-340 for 221 to 256. read takes the 256 bytes from the value of a watched call. -/
def InGames : Prop := ∀ (I Q α : Type) (R : Q → Type) (Γ : Game I R α) o watch (A : I → Prog Q R α) (v : Gains) (k n : ℕ)
  (read : (z : Γ.Z) → Γ.V z → Out), (∀ z, watch z → (Γ.ν z).map (read z) = unif Out) →
  Γ.Profile o (fun _ => false) (fun _ => k) → v.Bounds o A → Γ.Own o (onSide watch) A n →
  let met (m : ℕ) := (Γ.logged o watch fun _ _ l => ∃ a ∈ l, read a.1 a.2 ∈ shortAt m).chance A
  met 256 ≤ max 0 (v.search k n (1 / 2 ^ 425)) ∧ ∀ m, 221 ≤ m → m ≤ 256 → met m ≤ max 0 (v.search k n (1 / 2 ^ 340))

/-- The gain is linear in classical calls alone. For q calls in superposition in d layers it holds 4 d q times the rate, and it is
under 2^-166 while each count is at most 2^128. -/
def Gain : Prop := (∀ (q n : ℕ) (ε : ℝ), (Gains.counted q).search 1 n ε = (q + n) * ε) ∧
  (∀ (q d h n : ℕ) (ε : ℝ), (Gains.quantum q d h).search 1 n ε = (√((n + h) * ε) + 2 * √(d * q * ε)) ^ 2) ∧
  ∀ q ≤ 2 ^ 128, ∀ d ≤ 2 ^ 128, ∀ h ≤ 2 ^ 128, ∀ n ≤ 2 ^ 128, (Gains.quantum q d h).search 1 n (1 / 2 ^ 425) ≤ 1 / 2 ^ 166

open Classical in
/-- A uniform function on the strings of 48 bytes has a short answer at some string with chance at most 2^-41. -/
def HardlyAny : Prop := (unif (Seed → Out)).toOuterMeasure {T | ∃ ct, T ct ∈ short} ≤ 1 / 2 ^ 41

theorem ball_at (X : Xof) (b : Bound) (ct : Bytes) {m : ℕ} (hm : m ≤ 256) :
    sampleInBall ml65 X { b with ball := m } ct =
      sampleInBall ml65 ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ ⟨m, 0, 0, 0⟩ [] := by
  have h (n : ℕ) (hn : n ≤ 256) : X.h ct n = Xof.h ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ [] n := by
    unfold Xof.h
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [stream, Xof.out, dif_pos (i.2.trans_le hn)]
  unfold sampleInBall
  rw [h 8 (by norm_num), h m hm]

theorem sameChallenge : SameChallenge := by
  intro X b ct h
  have hm : min b.ball 256 ≤ 256 := min_le_right _ _
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (show sampleInBall ml65 X { b with ball := min b.ball 256 } ct ≠ none by
    rw [ball_at X b ct hm]; exact h)
  exact ⟨c, sampleInBall_keeps (p := ml65) (X := X) ct { b with ball := min b.ball 256 } b
    ⟨min_le_left _ _, le_rfl, le_rfl, le_rfl⟩ c hc, Fips204.ball_out (b := { b with ball := min b.ball 256 }) hm hc⟩

theorem ball_out (X : Xof) (b : Bound) (ct : Bytes) :
    sampleInBall ml65 X { b with ball := 256 } ct =
      sampleInBall ml65 ⟨fun _ => stream (X.out ct), fun _ => stream (X.out ct)⟩ ⟨256, 0, 0, 0⟩ [] := ball_at X b ct le_rfl

theorem readsOn : ReadsOn := by
  intro X b pk M sig hp hv
  by_cases hs : (sampleInBall ml65 X { b with ball := 256 } (sigDecode ml65 sig).1).isSome
  swap
  · left
    show _ = none
    rw [← ball_out X b]
    exact Option.not_isSome_iff_eq_none.1 hs
  right
  have keeps := (Main.monotone ml65 X pk (X.h (X.h pk 64 ++ M) 64) sig [] []).2.2.2.2.2.2
  have hA : (expandA ml65 X b (pkDecode ml65 pk).1).isSome := by
    by_contra hA
    rw [Option.not_isSome_iff_eq_none] at hA
    unfold verifyInternal verifyMu at hv
    simp only [hA] at hv
    split_ifs at hv
    · simp at hv
    · split at hv <;> simp at hv
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  have hA' : A ∈ expandA ml65 X { b with ball := 256 } (pkDecode ml65 pk).1 := hA
  have hv' : verifyInternal ml65 X { b with ball := 256 } pk M sig = some true := by
    rcases le_total b.ball 256 with h | h
    · exact keeps b { b with ball := 256 } ⟨h, le_rfl, le_rfl, le_rfl⟩ _ hv
    · obtain ⟨v, e, -⟩ := Main.checks ml65 X { b with ball := 256 } pk (X.h (X.h pk 64 ++ M) 64) sig A c hA' hc
      have := keeps { b with ball := 256 } b ⟨h, le_rfl, le_rfl, le_rfl⟩ _ e
      have hv2 : verifyMu ml65 X b pk (X.h (X.h pk 64 ++ M) 64) sig = some true := hv
      obtain rfl : true = v := Option.some.inj (hv2.symm.trans this)
      exact e
  exact ⟨A, hA, ((Main.agrees X _ pk M sig A le_rfl hp hA' hs).1 hv').2⟩

theorem shortAt_mass {m : ℕ} (h8 : 8 ≤ m) (hm : m ≤ 256) :
    (unif Out).toOuterMeasure (shortAt m) = missRate 256 (255 - ·) (m - 8) (256 - 49) 49 := by
  refine Eq.trans ?_ (Main.ballExact ml65 (.inr (.inl rfl)) ⟨m, 0, 0, 0⟩ 256 [] h8 hm).1
  rw [← PMF.toOuterMeasure_apply_singleton]
  unfold ballOn onBytes
  rw [show ∀ (f : Out → Option (Fin 256 → ℤ)) (p : PMF Out), f <$> p = p.map f from fun _ _ => rfl,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext o
  simp [shortAt]

theorem short_mass : (unif Out).toOuterMeasure short ≤ 1 / 2 ^ 425 :=
  (shortAt_mass (by norm_num) le_rfl).trans_le (Main.rare.2.1 256 le_rfl).2.1

theorem seldom : Seldom := by
  intro Z V ν
  have ok : (search ν).Ok fun _ => 1 / 2 ^ 425 := fun _ _ => ⟨trivial, short_mass⟩
  refine ⟨ok, fun A n h => (Common.games.2.2.2.2.2.2.1 _ _ _ _ _ _ _ A n ok fun () => by convert h using 2 with c; cases c <;> rfl).trans (le_of_eq ?_)⟩
  simp [search, div_eq_mul_inv]

theorem inGames : InGames := by
  intro I Q α R Γ o watch A v k n read law hP hv hn
  have step (m e : ℕ) (h : (unif Out).toOuterMeasure (shortAt m) ≤ 1 / 2 ^ e) :=
    ((Hop.collides I Q α R Γ o watch A).2 v k n hP hv).2 (fun z => read z ⁻¹' shortAt m) (1 / 2 ^ e) (by positivity)
      (fun z hz => by
        rw [← PMF.toOuterMeasure_map_apply, law z hz]
        refine h.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num)]
        simp) hn
  exact ⟨step 256 425 short_mass, fun m h1 h2 =>
    step m 340 ((shortAt_mass (by omega) h2).trans_le (Main.rare.1 m h1).2.1)⟩

set_option exponentiation.threshold 500 in
theorem gain : Gain := by
  refine ⟨fun q n ε => by simp [Gains.counted], fun q d h n ε => by simp [Gains.quantum], fun q hq d hd h hh n hn => ?_⟩
  have q' : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
  have d' : (d : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hd
  have h' : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have n' : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have a : √(((n : ℝ) + h) * (1 / 2 ^ 425)) ≤ 1 / 2 ^ 148 := Real.sqrt_le_iff.2 ⟨by positivity, by
    calc ((n : ℝ) + h) * (1 / 2 ^ 425) ≤ (2 ^ 128 + 2 ^ 128) * (1 / 2 ^ 425) := by gcongr
      _ ≤ _ := by norm_num⟩
  have b : √((d : ℝ) * q * (1 / 2 ^ 425)) ≤ 3 / 2 ^ 86 := Real.sqrt_le_iff.2 ⟨by positivity, by
    calc (d : ℝ) * q * (1 / 2 ^ 425) ≤ 2 ^ 128 * 2 ^ 128 * (1 / 2 ^ 425) := by gcongr
      _ ≤ _ := by norm_num⟩
  calc (Gains.quantum q d h).search 1 n (1 / 2 ^ 425)
      = (√(((n : ℝ) + h) * (1 / 2 ^ 425)) + 2 * √((d : ℝ) * q * (1 / 2 ^ 425))) ^ 2 := by simp [Gains.quantum]
    _ ≤ (1 / 2 ^ 148 + 2 * (3 / 2 ^ 86)) ^ 2 := by gcongr
    _ ≤ _ := by norm_num

open Classical in
theorem some_point {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β] (S : Set β) :
    (unif (ι → β)).toOuterMeasure {T | ∃ i, T i ∈ S} ≤ Fintype.card ι * (unif β).toOuterMeasure S := by
  have one (i : ι) : (unif (ι → β)).toOuterMeasure {T | T i ∈ S} = (unif β).toOuterMeasure S := by
    rw [← Ladder.unif_fst (α := β) (β := {j // j ≠ i} → β), ← unif_map_equiv (Equiv.funSplitAt i β), PMF.map_comp,
      PMF.toOuterMeasure_map_apply]
    rfl
  rw [Set.ofPred_exists]
  refine (MeasureTheory.measure_iUnion_le _).trans (le_of_eq ?_)
  simp [one]

set_option exponentiation.threshold 500 in
theorem hardlyAny : HardlyAny := by
  refine (by convert some_point (ι := Seed) short : _ ≤ (Fintype.card Seed : ℝ≥0∞) * (unif Out).toOuterMeasure short).trans ?_
  have c : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 384 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    norm_num
  rw [c]
  refine (mul_le_mul_right short_mass _).trans (le_of_eq ?_)
  rw [show (425 : ℕ) = 384 + 41 from rfl, pow_add, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, one_div]

end Fips204.LongBall
