import MoulinHelped.Adaptive.Proof.MoreHidden
import MoulinHelped.Adaptive.Proof.MoreDepositPads
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTerms
/-! # The move of pads that keeps the shares of the deposit -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {P : Finset (Party G)} {i j h : Party G} {t : Task G} {X : Scene G} {y : Moved G} {c c' : Coins G} {M : Table G}
  {v v' mac : Party G → Vals} {A : Mat} {δ o o' : OutputShares} {p p' : ReadyBatch}

/-! ## Pads -/
variable (P j) in
/-- The move of the pads among the holders outside P by v. -/
def pads (t : Task G) (v : Party G → Vals) : Table G :=
  (t.holders \ insert j P).min.elim 0 fun h => @movePads (Bad.of P) G t.holders .online h v
/-- The draws with moved streams. -/
def padded (c : Coins G) (M : Table G) : Coins G := { c with T := c.T + M }
theorem law_padded : coinLaw G (padded c M) = coinLaw G c := by
  rw [Patch.coinLaw_mass, Patch.coinLaw_mass]
  simp only [padded, PMF.uniformOfFintype_apply]
theorem padded_bij : Bijective (padded · M) :=
  bijective_iff_has_inverse.2 ⟨(padded · (-M)), fun c => by simp only [padded, add_neg_cancel_right], fun c => by simp only [padded, neg_add_cancel_right]⟩
theorem pads_congr (e : ∀ i ∈ t.holders \ P, v i = v' i) : pads P j t v = pads P j t v' := by
  let _ := Bad.of P
  unfold pads
  generalize (t.holders \ insert j P).min = m
  cases m with
  | top => rfl
  | coe h =>
    show movePads t.holders .online h v = movePads t.holders .online h v'
    funext a b u
    simp only [movePads_apply, moveArc, corrupt_of]
    split_ifs with _ q q
    · rw [e a (mem_of_mem_erase q.2.1)]
    · rw [e b (mem_of_mem_erase q.2.1)]
    · rfl
    · rfl
theorem pads_eq (hh : (t.holders \ insert j P).min = h) : pads P j t v = @movePads (Bad.of P) G t.holders .online h v := by
  unfold pads; rw [hh]; rfl
theorem lead_mem (hh : (t.holders \ insert j P).min = h) : h ∈ t.holders \ @Setup.corrupt (Bad.of P) G := by
  rw [corrupt_of]; exact sdiff_subset_sdiff subset_rfl (subset_insert j P) (mem_of_min hh)
theorem pads_off (T : Table G) : Patch.Off T (T + pads P j t v) := fun u hu => by
  let _ := Bad.of P
  refine (SameAt.refl u T).add fun a b => ?_
  unfold pads
  generalize (t.holders \ insert j P).min = m
  cases m with
  | top => rfl
  | coe h => exact Patch.Stage.pads_off v a b hu
theorem pads_rows (hh : (t.holders \ insert j P).min = h) {a b : Party G} (e : a ∉ t.holders \ P ∨ b ∉ t.holders \ P) : pads P j t v a b = 0 := by
  let _ := Bad.of P
  rw [pads_eq hh]
  exact Patch.Stage.pads_rows (lead_mem hh) v (by rwa [corrupt_of])
/-- Moves that sum to 0 reach each pad as they are. -/
theorem pad_pads (hh : (t.holders \ insert j P).min = h) (sum : ∑ i ∈ t.holders \ P, v i = 0) (short : ∀ i, cut (2 ^ 21, 2 ^ 21) (v i) = v i)
    (away : ∀ i ∉ t.holders \ P, v i = 0) (i : Party G) : padAmong (pads P j t v) t.holders i = v i := by
  let _ := Bad.of P
  by_cases hi : i ∈ t.holders \ P
  swap
  · rw [away i hi, padAmong, padOver]
    split_ifs
    · exact sum_eq_zero fun k _ => by simp only [pads_rows hh (.inl hi), pads_rows hh (.inr hi), Pi.zero_apply, nth_zero_fun, neg_zero, ite_self]
    · rfl
  let S : SessionView G := ⟨t, t.plan, fun _ => (⟨fun _ => none, 0, ∅⟩, 0)⟩
  have one (T : Table G) (z : ∀ k ∈ P, T i k = 0 ∧ T k i = 0) : padOver i t.holders (S.holds T i).streams .online = padAmong T t.holders i := by
    rw [padAmong]
    congr 1
    funext k
    simp only [SessionView.holds, S, Option.getD_none, corrupt_of]
    split_ifs with q
    · rw [(z k q).1, (z k q).2]; rfl
    · rfl
  have key := Patch.Stage.pad_even (u := .online) (lead_mem hh) (S := S) (fun _ _ _ _ _ => ⟨rfl, rfl⟩) 0 (v := v) (by rwa [corrupt_of]) (j := i) (by rwa [corrupt_of])
  have out (k) (hk : k ∈ P) : k ∉ t.holders \ P := fun q => (mem_sdiff.1 q).2 hk
  have nil (M : Table G) : (0 : Table G) + M = M := by funext a b u; simp only [Pi.add_apply, Pi.zero_apply, zero_add]
  rw [nil, ← pads_eq hh, one _ fun k hk => ⟨pads_rows hh (.inr (out k hk)), pads_rows hh (.inl (out k hk))⟩, one 0 fun _ _ => ⟨rfl, rfl⟩, short] at key
  rw [key]
  simp only [padAmong, padOver, Pi.zero_apply, nth_zero_fun, neg_zero, ite_self, sum_const_zero, zero_add]
theorem bent_pads (_due : Patch.Due P j X) (B : Patch.Bent P X c c') : Patch.Bent P X c (padded c' (pads P j X.d.task v)) := fun b => by
  obtain ⟨k, h1, h2, h3⟩ := B b
  refine ⟨k, h1, h2, fun i hi hP => ?_⟩
  have e := (pads_off (P := P) (j := j) (t := X.d.task) (v := v) c'.T).points (D := P) (X := X) c'.dith i b
  rw [← h3 i hi hP]
  exact if_congr Iff.rfl e.1 e.2
/-- No message up to the commit point and no output reads these pads. -/
theorem kept_pads (due : Patch.Due P j X) (K : Patch.Kept P j X y c c') (sum : ∑ i ∈ X.d.task.holders \ P, v i = 0)
    (short : ∀ i, cut (2 ^ 21, 2 ^ 21) (v i) = v i) (away : ∀ i ∉ X.d.task.holders \ P, v i = 0) (first : y.total .macKeys = y.first .macKeys)
    (keys : ∀ i ∈ X.d.task.holders \ P, let e := padded c' (pads P j X.d.task v)
      mac i = (X.κ.out i (Patch.holds P X.crew X.d e.T e.dith i) + zeroOn (insert j P) X.d.task.committee i • y.first) .macKeys) :
    Kept P j X y v mac c (padded c' (pads P j X.d.task v)) := by
  let _ := Bad.of P
  have off := pads_off (P := P) (j := j) (t := X.d.task) (v := v) c'.T
  obtain ⟨h₀, h0⟩ := due.lead
  have out (i) (hi : i ∈ X.d.task.holders \ P) := (off.out c'.dith i due).trans (K.out i hi)
  refine ⟨K.same, fun a b e => ?_, K.dith, fun i hi n => (off.speech c'.dith i due n).trans (K.speech i hi n), out,
    fun i hi n hn => (congrFun (off.share c'.dith i X.P) n).trans (K.share i hi n hn), fun h hh i hi => ?_, K.wide,
    fun i hi => away i fun q => (mem_sdiff.1 q).2 hi, fun i hi => ?_⟩
  · have sub : X.d.task.holders \ P ⊆ X.d.task.parties \ P := sdiff_subset_sdiff X.d.task.holders_subset subset_rfl
    show c'.T a b + pads P j X.d.task v a b = _
    rw [pads_rows h0 (e.imp (mt (@sub a)) (mt (@sub b))), add_zero, K.rows a b e]
  · have key := Patch.Stage.pad_even (u := .online) (lead_mem hh) (due.keyed.mono X.d.task.holders_subset X.d.task.holders_subset) c'.T (v := v)
      (by rwa [corrupt_of]) (j := i) (by rwa [corrupt_of])
    rw [← pads_eq hh, short] at key
    have old := K.pad h hh i hi
    dsimp only at old ⊢
    rw [← old]
    exact (congrArg (· + _) key).trans (add_right_comm _ _ _)
  · refine (keys i hi).trans ?_
    show (X.κ.out i (Patch.holds P X.crew X.d (c'.T + pads P j X.d.task v) c'.dith i) + _) .macKeys = _
    rw [out i hi]
    simp only [Pi.add_apply, Pi.smul_apply, first]
    rw [sub_smul]
    abel

/-! ## Shares of the deposit -/
/-- The number of values in a share. -/
def depositSize (t : Task G) : ℕ × ℕ := (512 + 2788 * t.attempts, (8 + 8 * #t.signers) * t.attempts)
theorem deposit_pad (x : Vals) : depositShare t i p (o + Pi.single .pad x) = depositShare t i p o + cut (depositSize t) x := by
  let _ := Bad.of (G := G) ∅
  have e : depositProducts t p (o + Pi.single .pad x) = depositProducts t p o := deposited_congr p
    ⟨by simp, by simp, fun τ => ⟨by simp, by simp, by simp⟩⟩
  simp only [depositShare, depositSize, e, Pi.add_apply, Pi.single_eq_same, ← cutL_apply, ← add_assoc, map_add]
theorem deposit_cut : cut (depositSize t) (depositShare t i p o - depositShare t i p' o') = depositShare t i p o - depositShare t i p' o' := by
  rw [← cutL_apply, map_sub, cutL_apply, cutL_apply]
  simp only [depositShare, depositSize, cut_cut, min_self]
theorem deposit_short (fit : G.Fit) (ok : t.Ok) :
    cut (2 ^ 21, 2 ^ 21) (depositShare t i p o - depositShare t i p' o') = depositShare t i p o - depositShare t i p' o' := by
  let _ := Bad.of (G := G) ∅
  have few : t.attempts ≤ 32 := by
    cases t with
    | batch S k K => exact ok.2.2.2.2.1
    | _ => exact Nat.zero_le _
  have many : (8 + 8 * #t.signers) * t.attempts ≤ (8 + 8 * 128) * 32 :=
    Nat.mul_le_mul (by have := Task.keepers_le fit ok; omega) few
  rw [← deposit_cut, cut_cut, min_eq_right (by simp only [depositSize]; omega), min_eq_right (by simp only [depositSize]; omega)]
theorem share_gap (hid : Hidden A (fun _ => 0) δ) :
    depositShare t i p o - depositShare t i p (o + δ) = -cut (depositSize t) (weightIn t.dealers.toFinset i • depositPair p t o δ) := by
  let _ := Bad.of (G := G) ∅
  have keys : (o + δ) .macKeys = o .macKeys := by rw [Pi.add_apply, hid.other .macKeys nofun nofun, add_zero]
  have pad : (o + δ) .pad = o .pad := by rw [Pi.add_apply, hid.other .pad nofun nofun, add_zero]
  have e : depositProducts t p (o + δ) = depositProducts t p o + depositPair p t o δ :=
    (depositPair_left p (o + δ) keys).trans ((lin_depositPair_right p o).1 o δ)
  simp only [depositShare, depositSize, e, pad, smul_add, ← cutL_apply, map_add]
  abel
/-- What a later move changes in a share reads the MAC keys and the matrix alone. -/
theorem deposit_diff (hid : Hidden A (fun _ => 0) δ) (e : p.A = p'.A) (keys : o .macKeys = o' .macKeys) :
    depositShare t i p o - depositShare t i p (o + δ) = depositShare t i p' o' - depositShare t i p' (o' + δ) := by
  let _ := Bad.of (G := G) ∅
  have one (τ) : authenticated t p.maskedKey τ δ = authenticated t p'.maskedKey τ δ := by
    funext k
    have z (b) : slot (fun g => (δ (.nonce τ) g).1) b k = 0 := by simp [slot, ntt, (hid.nonce τ).1]
    simp only [authenticated, z, mul_zero]
  rw [share_gap hid, share_gap hid, depositPair_left p δ keys]
  simp only [depositPair, tryPair, one, e]
theorem deposit_none (hid : Hidden A (fun _ => 0) δ) (none : t.attempts = 0) : depositShare t i p (o + δ) = depositShare t i p o := by
  refine (sub_eq_zero.1 ?_).symm
  rw [share_gap hid, neg_eq_zero]
  funext k
  simp only [cut, depositSize, none, mul_zero, add_zero, Nat.not_lt_zero, if_false, depositPair, cat, ofP, Pi.smul_apply, smul_eq_mul, Prod.fst_mul,
    hid.other .key nofun nofun, Pi.zero_apply, Prod.fst_zero]
  split_ifs <;> simp
/-- These changes are the points of a polynomial of degree 2 f that is 0 at 0 and on P. -/
theorem deposit_sum (fit : G.Fit) (bears : G.Bears (insert j P)) (ok : t.Ok) (old : t.receivers = ∅) (_plain : t.slots = 0)
    (hid : Hidden A (fun _ => 0) δ) {x : Party G → OutputShares} (k : ℕ → Vals) (m : Vals)
    (fits : ∀ i ∈ t.parties \ P, x i .macKeys = curve t.f k (G.point i) + zeroOn (insert j P) t.committee i • m) :
    ∑ i ∈ t.parties \ P, Patch.deposit P j t p x δ i = 0 := by
  have okE := fit.ok bears
  have okP := fit.ok (bears.mono (subset_insert j P))
  let _ := Bad.of P
  obtain ⟨B, hB⟩ : ∃ B : OutputShares →ₗ[Twin] OutputShares →ₗ[Twin] Vals, ∀ a b, B a b = depositPair p t a b :=
    ⟨LinearMap.mk₂ Twin (depositPair p t) (fun a b c => (lin_depositPair_left p c).1 a b) (fun a b c => (lin_depositPair_left p c).2 a b)
      (fun a => (lin_depositPair_right p a).1) (fun a b => (lin_depositPair_right p b).2 a), fun _ _ => rfl⟩
  have dE := @zAt_deg (Bad.of (insert j P)) G okE t.committee
  have d₁ := ((Deg.of_curve t.f k).add (dE.map (LinearMap.toSpanSingleton Twin Vals m))).map (LinearMap.single Twin (fun _ : Output => Vals) .macKeys)
  have d₂ := ((zAt_deg okP t.committee).sub dE).map (LinearMap.toSpanSingleton Twin OutputShares δ)
  have sum := sum_weightIn_deg okP ((dealers_subset t).trans ok.1) (by rw [(dealers_card okP ok).1]; have := dealers_ge okP ok old; omega : t.f + t.f + 1 ≤ _)
    (deg_bilinear B d₁ d₂)
  simp only [Pi.sub_apply, LinearMap.toSpanSingleton_apply, zAt_zero, @zAt_zero (Bad.of (insert j P)), sub_self, map_zero] at sum
  rw [sum_subset (dealers_subset t) fun i _ hi => by rw [weightIn, if_neg hi, zero_smul],
    ← sum_subset (sdiff_subset (t := P)) fun i hi hi' => ?_] at sum
  · unfold Patch.deposit
    rw [sum_congr rfl fun i _ => share_gap (hid.smul _), sum_neg_distrib, neg_eq_zero]
    simp only [← cutL_apply]
    rw [← map_sum, sum_congr rfl fun i hi => ?_, sum, map_zero]
    rw [hB, depositPair_left p _ (o₁ := _) ((fits i hi).trans (Pi.single_eq_same (M := fun _ : Output => Vals) Output.macKeys _).symm)]
    rfl
  · have hP : i ∈ P := not_not.1 fun q => hi' (mem_sdiff.2 ⟨hi, q⟩)
    have z₁ : zAt G t.committee (G.point i) = 0 := Z_corrupt okP (mem_inter.2 ⟨ok.1 hi, by rwa [corrupt_of]⟩)
    have z₂ : @zAt (Bad.of (insert j P)) G t.committee (G.point i) = 0 :=
      @Z_corrupt (Bad.of (insert j P)) G okE _ _ (mem_inter.2 ⟨ok.1 hi, by rw [corrupt_of]; exact mem_insert_of_mem hP⟩)
    rw [z₁, z₂, sub_self, zero_smul, map_zero, smul_zero]
end MoulinHelped.Adaptive.More
