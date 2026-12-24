import MoulinMajority.Sealed.Adaptive.Witness.BatchValues
import MoulinMajority.Sealed.Adaptive.Witness.BatchVerify
/-! # The course of a batch and a phase in one committee of any size, on the static types -/
open Common Common.Hop Shared.Gauss MoulinMajority.Correct
noncomputable section
namespace MoulinMajority.Sealed.Seen.Any
open Classical Finset Function Shared.Games Moulin.Proof
open MoulinMajority.Witness hiding honest Keys Ready Signs tq
open MoulinMajority.Witness.More MoulinMajority.Witness.Keyed
open MoulinMajority.Packed.Wit (waveQG)
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup}

variable (key : KeyInfo) (v : ℕ → Vals) (T : Table G) (r : ℕ → Broadcast G) (N : ℕ) (κ : PrepResult G) (p : Party G → ReadyBatch)
/-- The sum of the rounded values of round 3. -/
def sumAt (τ k : ℕ) : Fq := ∑ i ∈ (whole G key 4).rounders,
  ((bodies G key 4 T r 2 i).toCoordinator (2816 * candidateOf (whole G key 4) { audited := range 4 } τ + k)).2
/-- The points of party j after the commit point. -/
def points (j : Party G) : OutputShares := let o := own' (whole G key 4) T none' j
  update (κ.out j o + Pi.single .pad (padOver j univ o.streams .online)) .key (curve (whole G key 4).f v (G.point j))
/-- The steps of the load. -/
def loading (j : Party G) : PostCommit G (Option ReadyBatch) := batchQ (whole G key 4) key (D (whole G key 4) T none' r N) κ.revealed j
/-- The steps of the phase after n replies. -/
def waving (n : ℕ) : Party G → PostCommit G (Option ReadyBatch) :=
  lqW g₁ (whole G key 4) univ (points key v T κ) (waveQG g₁ p ⟨whole G key 4, []⟩ [0] msg₁) n
/-- The public part of the nonce. -/
def shown (k : ℕ) : Fq := sumAt key T r 0 k + (flat (rounded (whole G key 4) ((κ.revealed 0).getD 0) 0) k : ℤ)
/-- The batch, the load and the phase pass, and the lists of rounds 2 and 6 give a signature. -/
structure Plays (cw cz : ℕ → Vals) (P : Pick) : Prop where
  long : 4 ≤ N ∧ N ≤ 30
  calm : Calm (whole G key 4) T none' r N
  done : ∀ j, Witness.after (whole G key 4) j (L (whole G key 4) T none' r N) = .done κ
  named : ∀ n, r n = if n = 2 then { audited := range 4 } else
    if n = 3 then { word := ofQ fun k => nth (imageOf A₁ (sumAt key T r (k / 1536))) (k % 1536) } else {}
  load : LCalm g₁ (whole G key 4) univ (points key v T κ) (loading key T r N κ) 2
  ends : ∀ j, lq g₁ (whole G key 4) univ (points key v T κ) (loading key T r N κ) 2 j = .done (some (p j))
  image : ∀ j, (p j).image 0 ≠ none
  fly : ∀ n ≤ 5, ∀ j, ∃ s k, waving key v T κ p n j = .send s k
  wave : LCalmW g₁ (whole G key 4) univ (points key v T κ) (waveQG g₁ p ⟨whole G key 4, []⟩ [0] msg₁) 5
  fitW : (fit G.point univ (whole G key 4).f fun j => (bodyOf (waving key v T κ p 1 j) (points key v T κ j)).toCoordinator) = some cw
  fitZ : (fit G.point univ (whole G key 4).f fun j => (bodyOf (waving key v T κ p 5 j) (points key v T κ j)).toCoordinator) = some cz
  digits : (enc' 14 fun k : Fin (6 * 256) => (cw 0 k).2 + imageOf A₁ (shown key T r κ) k : Digits) = enc' 14 (Common.image A₁ ρ₁)
  pick : Up.Table.pick g₁ (whole G key 4).row A₁ (Up.Table.mu g₁ (key.pk A₁) msg₁) (enc' 14 (Common.image A₁ ρ₁)) = some P
  response : (fun k : Fin (5 * 256) => (cz 0 k).2 + shown key T r κ k + Correct.offset P.k k) = modq ρ₁.1 + Correct.offset P.k + scale P.c (modq s₁.1)
  picked : P = ⟨least Class.c32.row A₁ (enc' 14 (Common.image A₁ ρ₁)) 0, take 48 Live.fineOut, Live.fineBall⟩
  mask : ∃ M : ℕ → Vals, (∀ j, κ.out j (own' (whole G key 4) T none' j) .keyMask = curve (whole G key 4).f M (G.point j)) ∧ ∀ k < 2816, (M 0 k).1 = 1
  other : ∃ T' : Table G, ∀ j, ∀ k < 2816, (κ.out j ⟨fun i => (T' j i, T' i j), (own' (whole G key 4) T none' j).received, 0⟩ .keyMask k).1 = 0
theorem image_congr (A : Mat) {x y : ℕ → Fq} (h : ∀ k < 2816, x k = y k) : imageOf A x = imageOf A y := by
  have e : both x = both y := Prod.ext (funext fun k => h _ (by have := k.2; omega)) (funext fun k => h _ (by have := k.2; omega))
  rw [imageOf, imageOf, e]
theorem image_add (A : Mat) (x y : ℕ → Fq) : imageOf A (fun k => x k + y k) = imageOf A x + imageOf A y := by
  have e : (both fun k => x k + y k) = both x + both y := rfl
  rw [imageOf, imageOf, imageOf, e, Prod.fst_add, Prod.snd_add, Correct.app_add]; abel
theorem image_cancel (A : Mat) (x y : ℕ → Fq) : imageOf A x + imageOf A (fun k => -x k + y k) = imageOf A y := by
  rw [← image_add]; exact image_congr A fun k _ => by abel
theorem signW_eq (A : Mat) (x : Vals) (k : Fin (6 * 256)) :
    (cut (0, 1536 * 1) (signW A [0] (Pi.single (.nonce 0) x)) k).2 = imageOf A (fun k => (x k).2) k := by
  have := k.2
  simp only [cut, signW, ofQ, byTry_one, Nat.div_eq_of_lt (show k.val < 1536 by omega), Nat.mod_eq_of_lt (show k.val < 1536 by omega),
    if_true, nth_fin, Pi.single_eq_same, show k.val < 1536 * 1 by omega]
attribute [local irreducible] pickOffset least Up.Table.pick in
theorem plays (hG : G.Ok) (hC : G.corrupt = ∅) (all : G.members 0 = univ) (pos : 0 < G.n) (home : key.committee = 0)
    (hv : v 0 = keyAndGram (G.params 0).row s₁) : ∃ (T : Table G) (r : _) (N : ℕ) (κ : _) (p : _) (cw cz : _) (P : _), Plays key v T r N κ p cw cz P := by
  obtain ⟨-, -, -, -, gate⟩ := key_facts
  have sz {n b : ℕ} {v : Fin n → ℤ} (h : ∀ i, (v i).natAbs ≤ b) : size v ≤ b := Finset.sup_le fun i _ => h i
  have hok := whole_ok hG all pos home
  let j₀ : Party G := ⟨0, pos⟩
  have hrow : (whole G key 4).row = Class.c32.row := by
    have := ((hG.2 0).2.2.resolve_left (all ▸ univ_nonempty_iff.2 ⟨j₀⟩ |>.ne_empty)).2.2
    show (G.params key.committee).row = _
    rw [home, this]
  replace hv : v 0 = keyAndGram (whole G key 4).row s₁ := by rw [hv]; exact congrArg (fun x => keyAndGram (G.params x).row s₁) home.symm
  let μ (n : ℕ) : Fq := n
  obtain ⟨T, hT⟩ := values hG hC hok μ
  let W : Vals := ofQ fun k => nth (imageOf A₁ fun e => -μ (2816 * chosen G key (k / 1536) + e)) (k % 1536)
  obtain ⟨N, κ, long, calm, done, sums, ⟨u, hu, hux⟩, ⟨K, hK, hu0, hm0, hn0, h0, hj⟩, other⟩ := hT W
  generalize hr : replied (G := G) W = r at calm done sums
  set t := whole G key 4 with ht
  have sum (τ) (k) (c : k < 2816) : sumAt key T r τ k = -μ (2816 * chosen G key τ + k) := sums _ (by
    have := chosen_lt (G := G) key τ; show 2816 * chosen G key τ + k < _; omega)
  let own := points key v T κ
  have hown (j) : own j .key = curve t.f v (G.point j) ∧ ∀ x, x ≠ .key → x ≠ .pad → own j x = κ.out j (own' t T none' j) x :=
    ⟨by simp only [own, points, update_self]; rfl, fun x a b => by simp only [own, points, update_of_ne a, Pi.add_apply, Pi.single_eq_of_ne b, add_zero]; rfl⟩
  have many : t.f + 1 ≤ #t.parties := by have := f_bounds hG hok; omega
  have hA₁ (rho) : g₁ (Box.Ora.a rho) = A₁ := rfl
  let p (_ : Party G) := Beside.loaded g₁ t key (D t T none' r N) κ.revealed (v 0 - K 0 .keyMask)
  obtain ⟨load, ends⟩ := Beside.load_all hG g₁ hok rfl j₀ many key (D t T none' r N) κ.revealed (own := own)
    (K := fun m => v m - K m .keyMask) fun j => by rw [(hown j).1, (hown j).2 .keyMask nofun nofun, hK]; simp only [curve, smul_sub, sum_sub_distrib]
  obtain ⟨r1, r2⟩ : modq (rounded t u 0).1 = modq ρ₁.1 ∧ modq (rounded t u 0).2 = modq ρ₁.2 := by
    have := batch_made.2 key u hux
    simp only [rounded, hrow]; exact this
  have hA : ∀ j, (p j).A = A₁ := fun j => rfl
  have pick : Up.Table.pick g₁ Class.c32.row A₁ (Up.Table.mu g₁ (key.pk A₁) msg₁) (enc' 14 (Common.image A₁ ρ₁)) = _ := pick_first _ (key.pk A₁)
  generalize hP : (⟨least Class.c32.row A₁ (enc' 14 (Common.image A₁ ρ₁)) 0, take 48 Live.fineOut, Live.fineBall⟩ : Pick) = P at pick
  have Pc : Live.fineBall = P.c := congrArg (·.c) hP
  let K' (m : ℕ) : OutputShares := withKey (K m) (v m)
  let D₀ : Transcript G := ⟨t, []⟩
  have inj : Set.InjOn G.point t.parties := (point_injOn hG t.committee).mono (coe_subset.2 hok.1)
  have onK (j) (x) (hx : x ∈ [Output.cross 0, .nonce 0, .noise 0, .keyMask]) : (own j) x = curve t.f (K · x) (G.point j) :=
    ((hown j).2 x (by rintro rfl; simp at hx) (by rintro rfl; simp at hx)).trans (hK j x)
  have onc (j) : ∀ x ∈ read4, (own j) x = curve t.f (K' · x) (G.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [onK j _ (by simp), onK j _ (by simp), onK j _ (by simp), (hown j).1]
  have word : ((D t T none' r N).reply 4).word = W := by
    rw [Transcript.reply, D, List.reverse_reverse, List.getD_eq_getElem?_getD, L, replies_get _ _ _ (by omega), ← hr]; rfl
  have rho : Common.image A₁ (rounded t u 0) = Common.image A₁ ρ₁ := by simp only [Common.image, r1, r2]
  let μ₀ (k : ℕ) : Fq := μ (2816 * chosen G key 0 + k)
  let y (k : ℕ) : Fq := (flat (rounded t u 0) k : ℤ)
  have iy : imageOf A₁ y = Common.image A₁ ρ₁ := (FirstBatch.image_flat _ _).trans rho
  have pub (k) (c : k < 2816) : shown key T r κ k = -μ₀ k + y k := by rw [shown, sum 0 k c, hu]; rfl
  have img (j) : (p j).image 0 = some (imageOf A₁ fun k => -μ₀ k + y k) := by
    simp only [p, Beside.loaded, hu, word, hA₁, Option.map_some, rho, image_add, iy]
    refine congrArg some (funext fun k => congrArg (· + _) ?_)
    have := k.2
    simp only [W, ofQ, mul_zero, zero_add, Nat.div_eq_of_lt (show k.val < 1536 by omega), Nat.mod_eq_of_lt (show k.val < 1536 by omega), nth_fin, μ₀]
  have W0 (k : Fin (6 * 256)) : (cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' 0 (.nonce 0)))) k).2 = imageOf A₁ μ₀ k :=
    (signW_eq A₁ _ k).trans (congrFun (image_congr A₁ fun k hk => congrArg (·.2) (hn0 k hk)) k)
  have whole' (k : Fin (6 * 256)) : imageOf A₁ μ₀ k + imageOf A₁ (fun k => -μ₀ k + y k) k = Common.image A₁ ρ₁ k :=
    congrFun ((image_cancel A₁ μ₀ y).trans iy) k
  have hgo : ∀ j, Beside.GoesAt g₁ own p D₀ msg₁ P j := fun j => by
    refine wave_fits_at t t.parties own p (fun j => muAt g₁ (p j) msg₁) msg₁ subset_rfl inj (fun a _ => (hG.1 a).2)
      many hA (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => onc j _ (by simp [read4]))
      (fun j _ => onc j _ (by simp [read4])) (fun _ => rfl) (fun j c hc => ?_)
      (fun j _ => by rw [← Pc]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQG g₁ p D₀ [0] msg₁) (fun _ => rfl) j
    · rw [pickW_eq, hc, img j, hA j, hrow, ← pick]
      refine congrArg₂ (Up.Table.pick g₁ Class.c32.row A₁) ?_ (congrArg (enc' 14) (funext fun k => (congrArg (· + _) (W0 k)).trans (whole' k)))
      rw [muAt, hA j]; rfl
    · have e := gv_true t x₁ s₁ (m := fun k => (K 0 .keyMask k).1) (d := fun k => (cut (2816, 0) (v 0 - K 0 .keyMask) k).1) (o := K' 0) (τ := 0)
        (fun k hk => by simp only [cut, if_pos hk, Pi.sub_apply, Prod.fst_sub, hv, add_sub_cancel]; exact FirstBatch.plain_low _ _ hk)
        (fun k hk => (congrArg (·.1) (hn0 k hk)).trans (by simp only [flat, nth_eq, modP]; split_ifs <;> simp))
        hu0 (fun k hk => by
          show (v 0 (2816 + k)).1 = _
          rw [hv]; simp [keyAndGram, cut, show 2816 + k < 2944 by omega]) Live.fineBall
      simp only [gvPoints, ofP, byTry_one, Nat.zero_div, if_true, Option.getD_some]
      rw [e, show (K' 0 (.noise 0) 0).1 = _ from h0, hrow]
      exact gate x₁ (sz fun _ => by simp [x₁]) (sz fun _ => by simp [x₁])
  let qW := waveQG g₁ p D₀ [0] msg₁
  have hq : ∀ j, EveryL (Calm1L t) AnyAsk (qW j) := fun j => (waveQ_facts t j (p j) [0] msg₁ _).1
  have hkd : ∀ j, Kinds (waveKinds t) (qW j) := fun j => (waveQ_facts t j (p j) [0] msg₁ _).2
  have hfly : ∀ n ≤ 5, ∀ j, ∃ f k, lqW g₁ t univ own qW n j = .send f k :=
    fun n hn j => fly_of_nofailW t g₁ _ _ _ hq hkd _ (by show n < 6; omega) j (Packed.Wit.wave_nofailG g₁ own p D₀ [0] msg₁ j (hgo j).go n hn)
  have hcalm := lcalm_ofW t g₁ own qW 5 hq (fun n hn j _ => hfly n hn.le j) fun n _ i _ j _ _ _ _ _ hi hj => align_ofW t g₁ _ _ _ hq hkd _ n i j hi hj
  have said (j) : (bodyOf (lqW g₁ t univ own qW 1 j) (own j)).toCoordinator = cut (0, 1536 * 1) (signW (p j).A [0] (own j)) ∧
      (bodyOf (lqW g₁ t univ own qW 5 j) (own j)).toCoordinator = Keyed.zAt P.c (own j) := by
    obtain ⟨c1, c2, c3, c4, h1, h2, pk, h3, h4, a4⟩ := hgo j
    have tk := takenW_of _ pk a4
    obtain ⟨f₁, k₁, e₁, -, hb₁⟩ := wave_two_step g₁ t j (p j) [0] msg₁ (muAt g₁ (p j) msg₁) (heardAtW g₁ t univ own qW 0 j)
    obtain ⟨f₅, k₅, e₅, hb₅⟩ := wave_sends_six g₁ t j (p j) [0] msg₁ (muAt g₁ (p j) msg₁) (heardAtW g₁ t univ own qW 0 j) _ _ _ _ h1 h2
      (by rw [liveW_of _ pk]; simp) h3 h4 (by rw [tk]; simp)
    rw [(lqW_walk g₁ t univ own qW 1 j).trans e₁, (lqW_walk g₁ t univ own qW 5 j).trans e₅, bodyOf, bodyOf, hb₅, tk, Keyed.zAt]
    refine ⟨hb₁ _, congrArg ofQ (funext fun k => ?_)⟩
    rw [byTry_one, byTry_one]
    unfold signZ
    rw [chalW_of _ pk]
  have wl (j) (_ : j ∈ t.parties) : cut (0, 1536 * 1) (signW (p j).A [0] (own j)) =
      curve t.f (fun m => cut (0, 1536 * 1) (signW A₁ [0] (Pi.single (.nonce 0) (K' m (.nonce 0))))) (G.point j) := by
    rw [hA j, lin_on_curve (lin_signW A₁ [0]) (.nonce 0) (signW_reads A₁) (onc j _ (by simp [read4]))]
    exact map_curve (cutL _) ..
  obtain ⟨cw, hcw⟩ := fit_of_curve wl
  have cw0 := fit_unique inj (fun a _ => (hG.1 a).2) many hcw wl 0 (Nat.zero_le _)
  have zl (j) (_ : j ∈ t.parties) : Keyed.zAt P.c (own j) = curve t.f (fun m => Keyed.zAt P.c (K' m)) (G.point j) :=
    lin_keep (lin_signZs _ _) (zAt_reads _) (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = Keyed.zAt P.c (K' 0) := fit_unique inj (fun a _ => (hG.1 a).2) many hcz zl 0 (Nat.zero_le _)
  refine ⟨T, r, N, κ, p, cw, cz, P, long, calm, done, fun n => ?_, load, ends, fun j => by rw [img j]; nofun, hfly, hcalm,
    (congrArg _ (funext fun j => (said j).1)).trans hcw, (congrArg _ (funext fun j => (said j).2)).trans hcz, ?_, hrow ▸ pick, funext fun k => ?_, hP.symm, ⟨(K · .keyMask), fun j => hK j _, hm0⟩, other⟩
  · have e : W = ofQ fun k => nth (imageOf A₁ (sumAt key T r (k / 1536))) (k % 1536) :=
      congrArg ofQ (funext fun k => by rw [image_congr A₁ (sum (k / 1536))])
    rw [← e, ← hr]; rfl
  · rw [cw0, image_congr A₁ pub]
    exact congrArg (enc' 14) (funext fun k => (congrArg (· + _) (W0 k)).trans (whole' k))
  · have lt := k.2
    have e : (fun k : Fin (5 * 256) => (K' 0 .key k).2) = modq s₁.1 := funext fun k => by
      show (v 0 k).2 = _
      have := k.2
      rw [hv]; simp [keyAndGram, cut, flat, show k.val < 1280 by omega, show k.val < 2816 by omega, nth_fin, modq]
    have ey : y k = modq ρ₁.1 k := by
      rw [← r1]; simp only [y, flat, if_pos (show k.val < 1280 by omega), nth_fin]; rfl
    simp only [Pi.add_apply]
    rw [cz0, zAt_at, e, show (K' 0 (.nonce 0) k).2 = μ₀ k from congrArg (·.2) (hn0 k (by omega)), pub k (by omega), ey]; ring
end MoulinMajority.Sealed.Seen.Any
