import Ml87.Nilas.Proof.CorrectAlgebra
import Ml87.Common.Tools.Prog
-- A copy of `Nilas.Proof.CorrectOutputs` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The coordinator's outputs: signatures, certificates and blame -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Function
variable {Z Z' α β ι : Type} {V : Z → Type} {V' : Z' → Type}

/-! ## Programs that return one value under fixed functions -/
theorem sure_bind {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V β} {x : α} (h : fixed g p = .pure x) :
    fixed g (p >>= f) = fixed g (f x) := by
  have key : ∀ p : Prog Z V α, fixed g (p.bind f) = (fixed g p).bind fun a => fixed g (f a) := fun p => by
    induction p with
    | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
    | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
    | ask z k ih => exact ih _
  exact (key p).trans (by rw [h, PMF.pure_bind])
theorem sure_pure (g : (z : Z) → V z) (x : α) : fixed g (pure x : Prog Z V α) = .pure x := rfl
theorem sure_call (g : (z : Z) → V z) (z : Z) : fixed g (call z : Prog Z V (V z)) = .pure (g z) := rfl
theorem sure_mapM {g : (z : Z) → V z} (f : ι → Prog Z V α) (v : ι → α) (l : List ι) (h : ∀ i ∈ l, fixed g (f i) = .pure (v i)) :
    fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.mapM_cons, sure_bind (h i (by simp)), sure_bind (ih fun j hj => h j (by simp [hj]))]; rfl
/-- A program on `H` alone, run through `hashH`. -/
theorem fixed_via_hashH {IK : Type} {b : ℕ} (O : Oracles IK b) (p : Prog Bytes (fun _ => Out) α) :
    fixed O (p.via hashH) = fixed (hashOf O) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask z k ih => exact ih _
theorem accepts_via {IK : Type} {b : ℕ} (ω : ℕ) (k : PK) (m : Bytes) (σ : Sig) :
    (accepts hashH ω k m σ : Code IK b Prop) = (accepts call ω k m σ).via hashH := rfl

/-- What FIPS 204's verifier tests, under a fixed function for `H`. -/
theorem fixed_accepts (g : Bytes → Out) (ω : ℕ) (k : PK) (m : Bytes) (σ : Sig) :
    fixed g (accepts call ω k m σ : Prog Bytes (fun _ => Out) Prop) = .pure ((size (centred σ.z) < 524288 - 120 ∧
      σ.ct = take 64 (g (take 64 (g (take 64 (g k.encode) ++ m)) ++ w1Encode fun i =>
        useHint (σ.h i) ((k.A.app σ.z - scale (sampleInBall (g σ.ct)) (scaleUp k.t1)) i)))) ∧ weight σ.h ≤ ω) := rfl

/-! ## Blame -/
theorem firstBad_some {S : List ℕ} {replies : List α} {ok : ℕ → α → Prop} {p : ℕ} (h : firstBad S replies ok = some p) :
    ∃ j x, S[j]? = some p ∧ replies[j]? = some x ∧ ¬ ok j x := by
  obtain ⟨⟨⟨p', x⟩, j⟩, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have h1 := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hx)
  have h2 := List.find?_some hx
  rw [List.getElem?_zip_eq_some] at h1
  exact ⟨j, x, h1.1, h1.2, by simpa using h2⟩
theorem firstBad_none {S : List ℕ} {replies : List α} {ok : ℕ → α → Prop} :
    firstBad S replies ok = none ↔ ∀ j p x, S[j]? = some p → replies[j]? = some x → ok j x := by
  rw [firstBad, Option.map_eq_none_iff, List.find?_eq_none]
  refine ⟨fun h j p x h1 h2 => ?_, fun h ⟨⟨p, x⟩, j⟩ hm => ?_⟩
  · simpa using h ((p, x), j) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨h1, h2⟩))
  · have h1 := List.getElem?_zip_eq_some.1 (List.mem_zipIdx_iff_getElem?.1 hm)
    simpa using h j p x h1.1 h1.2
/-- A blamed place among the values read at the openings. -/
theorem firstBad_openings {S : List ℕ} {ops : List Seed} {f : ℕ → Seed → Dig × α} {ds : List Dig} {p : ℕ}
    (h : firstBad S ((S.zip ops).map fun x => f x.1 x.2) (fun j x => ds[j]? = some x.1) = some p) :
    ∃ (j : ℕ) (op : Seed), S[j]? = some p ∧ ops[j]? = some op ∧ ds[j]? ≠ some (f p op).1 := by
  obtain ⟨j, x, h1, h2, h3⟩ := firstBad_some h
  rw [List.getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨⟨p', op⟩, h4, rfl⟩ := h2
  rw [List.getElem?_zip_eq_some] at h4
  obtain rfl : p = p' := Option.some.inj (h1.symm.trans h4.1)
  exact ⟨j, op, h1, h4.2, h3⟩

theorem blames : Blames := by
  intro IK IS P O a L k p why
  refine ⟨fun S offers salt terms h => ?_, fun cms salt ctx M h => ?_, fun o ops h => ?_, fun ivf vouches h => ?_,
    fun e ops h => ?_, fun Bd q zs h => ?_⟩
  · simp only [Opening.new] at h
    split_ifs at h <;> cases h
  · simp only [KeyState.reveal] at h
    split_ifs at h <;> cases h
  · simp only [Opening.finish] at h
    split_ifs at h
    · cases h
    split at h
    · next p' hp => cases h; exact ⟨rfl, firstBad_openings (f := fun i op => O (.share (O (.list L)) i op)) hp⟩
    · cases h
  · simp only [KeyState.certificate] at h
    split_ifs at h
    · cases h
    split at h
    · next p' hp =>
      cases h
      obtain ⟨j, σ, h1, h2, h3⟩ := firstBad_some hp
      refine ⟨rfl, j, σ, h1, h2, fun ⟨key, hk, hv⟩ => h3 ⟨key, ?_, hv⟩⟩
      rw [h1]; exact hk
    · cases h
  · simp only [Session.answer] at h
    split_ifs at h
    · cases h
    split at h
    · next p' hp => cases h; exact ⟨rfl, firstBad_openings (f := fun i op => O (.nonce k.kid i op)) hp⟩
    · cases h
  · simp only [KeyState.combine] at h
    split_ifs at h
    · cases h
    · split at h
      · next p' hp => cases h; exact ⟨rfl, firstBad_some hp⟩
      · cases h
    · cases h

theorem firstBad_openings_none {S : List ℕ} {ops : List Seed} {f : ℕ → Seed → Dig × α} {ds : List Dig} {j p : ℕ} {op : Seed}
    (h : firstBad S ((S.zip ops).map fun x => f x.1 x.2) (fun j x => ds[j]? = some x.1) = none) (hp : S[j]? = some p)
    (ho : ops[j]? = some op) : ds[j]? = some (f p op).1 :=
  firstBad_none.1 h j p (f p op) hp (by rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (p, op))).2 ⟨hp, ho⟩]; rfl)

theorem names : Names := by
  intro IK IS P O a L k j p
  refine ⟨fun o ops x op h hp ho => ?_, fun ivf vouches c σ h hp hσ => ?_, fun e ops x op h hp ho => ?_,
    fun Bd q zs z h hp hz => ?_⟩
  · simp only [Opening.finish] at h
    split_ifs at h
    split at h
    · cases h
    · next hn => exact firstBad_openings_none (f := fun i op => O (.share (O (.list L)) i op)) hn hp ho
  · simp only [KeyState.certificate] at h
    split_ifs at h
    split at h
    · cases h
    · next hn =>
      obtain ⟨key, hk, hv⟩ := firstBad_none.1 hn j p σ hp hσ
      rw [hp] at hk
      exact ⟨key, hk, hv⟩
  · simp only [Session.answer] at h
    split_ifs at h
    split at h
    · cases h
    · next hn => exact firstBad_openings_none (f := fun i op => O (.nonce k.kid i op)) hn hp ho
  · simp only [KeyState.combine] at h
    split_ifs at h
    · cases h
    · split at h
      · cases h
      · next hn => exact firstBad_none.1 hn j p z hp hz

/-! ## Signatures -/
theorem combineSucceeds : CombineSucceeds := by
  intro P a Bd k q zs V z w hw hl hb hn hz hh
  have reach : ∀ i, useHint (hintsFor w q.w1 i) (w i) = q.w1 i := fun i => by
    have := congrFun (useHint_makeHint_vec (r := w) hn) i
    rw [add_sub_cancel] at this
    simpa only [hw, hintsFor, makeHint_form, add_sub_cancel] using this
  simp only [KeyState.combine]
  rw [if_neg (not_not.2 hl), if_neg (not_not.2 hb), if_pos ⟨reach, hz, hh⟩]

theorem combineVerifies : CombineVerifies := by
  intro IK P O a Bd k cm salt ctx M e rq ops ops' q ledger zs σ hr ha hc
  have hmu : e.mu = take 64 (hashOf O (take 64 (hashOf O (PK.of a k.t).encode) ++ formatted ctx M)) := by
    simp only [KeyState.reveal] at hr
    split_ifs at hr
    cases hr; rfl
  have hq : q.ct = take 64 (hashOf O (e.mu ++ w1Encode q.w1)) ∧ q.c = sampleInBall (hashOf O q.ct) := by
    simp only [Session.answer] at ha
    split_ifs at ha
    split at ha
    · cases ha
    · cases ha; dsimp only; exact ⟨Eq.refl _, Eq.refl _⟩
  simp only [KeyState.combine] at hc
  split_ifs at hc with h1 h2 h3
  · obtain ⟨reach, hz, hh⟩ := h3
    cases hc
    have hw := funext reach
    rw [Passes, fixed_accepts]
    dsimp only [PK.of] at hmu ⊢
    rw [← hq.2, hw, ← hmu, ← hq.1]
    exact congrArg PMF.pure (eq_true ⟨⟨hz, Eq.refl _⟩, hh⟩)
  · split at hc <;> cases hc

theorem sessionSigns : SessionSigns := by
  intro IK P O a Bd k cm salt ctx M e rq ops ops' q s y ledger r W zs E hr ha ht hκ hw hb hE hz hh
  have he : a.2.app (modq (zs.sum + unit q.kappa)) - scale q.c (scaleUp (high k.t)) = W + rot q.kappa.val (column a.2) - E := by
    rw [ht]; exact honestSum a.2 q.c q.kappa q.g r k.S s y W
  have hc := combineSucceeds P a Bd { k with ledger := ledger } q zs (W + rot q.kappa.val (column a.2))
    (by rw [hw, steered, ← hκ]) (by simp only [zs, responses, List.length_map, List.length_zipIdx]) hb
    (by dsimp only; rw [he, sub_sub_cancel]; exact hE) hz (by dsimp only; rw [he]; exact hh)
  exact ⟨_, hc, combineVerifies IK P O a Bd k cm salt ctx M e rq ops ops' q ledger zs _ hr ha hc⟩

theorem wireFits : WireFits := by unfold WireFits testRows; decide

theorem place_unique {S : List ℕ} (hN : S.Nodup) {j j' p : ℕ} (h : S[j]? = some p) (h' : S[j']? = some p) : j' = j := by
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h'
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h
  exact (hN.getElem_inj_iff (hi := l1) (hj := l2)).1 (e1.trans e2.symm)

theorem honestKept : HonestKept := by
  intro IK IS P O a L k j p why
  obtain ⟨-, -, b1, b2, b3, b4⟩ := blames IK IS P O a L k p why
  refine ⟨fun o ops op hN hp ho hd h => ?_, fun hN hp => ⟨fun ivf vouches σ hσ hv h => ?_, fun e ops op ho hd h => ?_,
    fun Bd q zs r s y hs ho hz hP h => ?_⟩⟩
  · obtain ⟨-, j', op', h1, h2, h3⟩ := b1 o ops h
    obtain rfl := place_unique hN hp h1
    obtain rfl := Option.some.inj (h2.symm.trans ho)
    exact h3 hd
  · obtain ⟨-, j', σ', h1, h2, h3⟩ := b2 ivf vouches h
    obtain rfl := place_unique hN hp h1
    obtain rfl := Option.some.inj (h2.symm.trans hσ)
    exact h3 hv
  · obtain ⟨-, j', op', h1, h2, h3⟩ := b3 e ops h
    obtain rfl := place_unique hN hp h1
    obtain rfl := Option.some.inj (h2.symm.trans ho)
    exact h3 hd
  · obtain ⟨-, j', z, h1, h2, h3⟩ := b4 Bd q zs h
    obtain rfl := place_unique hN hp h1
    obtain rfl : z = response q.g r q.c y s j' := Option.some.inj (h2.symm.trans hz)
    rw [ho, hs, Option.getD_some, Option.getD_some, honestGap P.b a.2 q.c s y q.g r j'] at h3
    exact h3 hP

theorem room : Room := by
  intro IK P a Bd k q zs r
  refine ⟨?_, fun hs hl h => ?_, fun n m hn hl hc hq ζ => ?_⟩
  · simp only [KeyState.combine]
    by_cases h1 : zs.length = k.S.length
    · by_cases h2 : ∀ ζ, k.ledger ζ + charge q.c ζ ≤ P.B * 2 ^ 32
      · rw [if_neg (not_not.2 h1), if_neg (not_not.2 h2), if_pos (And.intro h1 h2)]
        split_ifs <;> rfl
      · rw [if_neg (not_not.2 h1), if_pos h2, if_neg fun h => h2 h.2]
    · rw [if_pos h1, if_neg fun h => h1 h.1]
  · simp only [KeyState.combine] at h
    split_ifs at h with h1 h2 h3
    · cases h
    · split at h <;> cases h
    · exact h2 fun ζ => (hl ζ).trans (hs.2.2 ζ)
  · have h1 : (3602 * n + 550) * 2 ^ 32 ≤ P.B * 2 ^ 32 - Finset.univ.sup k.ledger :=
      (Nat.le_div_iff_mul_le (by norm_num)).1 hn
    have h2 : k.ledger ζ ≤ Finset.univ.sup k.ledger := Finset.le_sup (Finset.mem_univ ζ)
    have h3 := hl ζ
    have h4 := hq ζ
    have h5 : worst * (r.count - r.answered - 1) + worst * m ≤ 3602 * 2 ^ 32 * n := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ hc
    omega

/-! ## Certificates -/
theorem certificatePasses : CertificatePasses := by
  intro P I O a L k vouches made
  refine ⟨fun hl hv => ?_, fun c now ctx M sigs hc hL ht hS hR hT h1 h2 hctx hs => ?_⟩
  · simp only [made, KeyState.certificate]
    rw [if_neg (not_not.2 hl), firstBad_none.2 fun j p σ hp hσ => ?_]
    · exact ⟨_, rfl⟩
    · obtain ⟨key, hk, hk'⟩ := hv (p, σ) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hp, hσ⟩))
      exact ⟨key, by rw [hp]; exact hk, hk'⟩
  · simp only [made, KeyState.certificate] at hc
    split_ifs at hc with hl
    split at hc
    · cases hc
    next hn =>
    cases hc
    have hpk : Certificate.pk a (⟨k.S, a.1, a.2, high k.t, k.terms, vouches⟩ : Certificate I.Sig) = PK.of a k.t := by
      simp only [Certificate.pk, if_true, PK.of]
    unfold Gives verifier
    simp only [hpk]
    rw [if_neg (not_not.2 ⟨hS, (not_not.1 hl).trans hS⟩), G, sure_bind (sure_call O _), 
      sure_bind (sure_mapM _ (fun _ => True) _ fun x hx => ?_), sure_bind (sure_mapM _ (fun _ => True) _ fun σ hσ => ?_)]
    · refine congrArg PMF.pure (eq_true ⟨⟨hL, ht, hS, hR.1, hR.2, (not_not.1 hl).trans hS, ?_⟩, ⟨h1, h2, hT.2⟩, hctx, ?_⟩) <;> simp
    · rw [accepts_via, fixed_via_hashH]; exact hs σ hσ
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
      rw [List.getElem?_zip_eq_some] at hj
      obtain ⟨key, hk, hk'⟩ := firstBad_none.1 hn j x.1 x.2 hj.1 hj.2
      rw [hj.1] at hk
      have hk : L.key x.1 = some key := hk
      simp only [hk]
      rw [onH, fixed_via_hashH]; exact hk'
end Nilas
