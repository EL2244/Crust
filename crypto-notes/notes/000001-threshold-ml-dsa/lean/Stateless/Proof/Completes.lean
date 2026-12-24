import Stateless.Statement
import Stateless.Proof.Signs.Pass
import Stateless.Proof.Sessions.Tags
/-! # Honest sessions sign

Proofs of `OneSignature`, `TakesTrue` and `Completes`. With two honest evaluators, every message of steps 6 to 9 is the honest one, and
each honest party reads the true values. So what `E₁` and `E₂` find of an attempt is its true view: `E₁` finds that it passes
(T1) and (T2) exactly when `E₂` finds that it opened, and `E₂` finds a failure of (T3) exactly when `E₁` does. The session
lists each lower nonce up to its first pass or to its end, so the lower nonces all fail in it, and step 9 signs. A release
on true values is an accepted attempt, so for a short key its signature passes the checks of step 9 (Lemma 2). -/
noncomputable section
namespace Stateless.Sessions
open Classical Finset Function Common
open Nunatak (G NoncePiece View cOf ctOf dither signature)

theorem oneSignature : OneSignature := by
  intro H A s J F mu σ σ' h h'
  obtain ⟨⟨ν, a⟩, hs, hlow, he⟩ := h
  obtain ⟨⟨ν', a'⟩, hs', hlow', he'⟩ := h'
  have hν : ν = ν' := by
    rcases lt_trichotomy ν ν' with h | h | h
    · exact absurd hs (hlow' ν h a)
    · exact h
    · exact absurd hs' (hlow ν' h a')
  subst hν
  have ha : a = a' := by
    rcases lt_trichotomy a a' with h | h | h
    · exact absurd hs.2.1 (hs'.1 a h)
    · exact h
    · exact absurd hs'.2.1 (hs.1 a' h)
  subst ha
  rw [he] at he'
  exact Option.some.inj he'

namespace Honest

theorem low_polys (x : Vec 5 Fq) (y : Vec 6 Fq) : (polys x y).low = y := by
  funext k; simp only [Polys.low, polys]; congr 1; exact finProdFinEquiv.apply_symm_apply k
theorem resp_polys (x : Vec 5 Fq) (y : Vec 6 Fq) : (polys x y).resp = x := by
  funext k; simp only [Polys.resp, polys]; congr 1; exact finProdFinEquiv.apply_symm_apply k
theorem seen_low (V : Values) (P W : Party) (i : Item) (ps : Finset Poly) (h : ∀ p, Sum.inr p ∈ ps) :
    (seen V W i (claimOf V P W i ps)).low = (V.total i).low := by
  funext k; simp [Polys.low, seen, claimOf, h]
theorem seen_resp (V : Values) (P W : Party) (i : Item) (ps : Finset Poly) (h : ∀ p, Sum.inl p ∈ ps) :
    (seen V W i (claimOf V P W i ps)).resp = (V.total i).resp := by
  funext k; simp [Polys.resp, seen, claimOf, h]
theorem ok_true (H : Bytes → Out) (A : Mat) (s : Pair) (key : Party → KeyPiece) (F : Pieces) (κ : Party → Party → TagKey)
    (mu : Bytes) (P W : Party) (i : Item) (ps : Finset Poly) :
    (trueValues H A s key F κ mu).ok P W i (claimOf (trueValues H A s key F κ mu) P W i ps) := by
  simp only [trueValues, claimOf, expectedTag]
  exact Finset.sum_congr rfl fun p hp => by simp [hp]
theorem low_mem (p : Fin 6) : (Sum.inr p : Poly) ∈ lowPolys := by simp [lowPolys]
theorem resp_mem (p : Fin 5) : (Sum.inl p : Poly) ∈ respPolys := by simp [respPolys]
theorem univ_ne_low : (univ : Finset Poly) ≠ lowPolys := by
  intro h
  have : (Sum.inl 0 : Poly) ∈ lowPolys := h ▸ mem_univ _
  simp [lowPolys] at this
/-- The polynomials that a failing attempt's claim at step 7 covers are never all eleven. -/
theorem lowSet_ne_univ (o : Option (Fin 6)) : (o.elim lowPolys fun p => ({.inr p} : Finset Poly)) ≠ univ := by
  intro h
  have : (Sum.inl 0 : Poly) ∈ o.elim lowPolys fun p => ({.inr p} : Finset Poly) := h ▸ mem_univ _
  cases o <;> simp [lowPolys] at this
theorem seen_low_at (V : Values) (P W : Party) (i : Item) (ps : Finset Poly) {k : Fin (6 * 256)}
    (h : Sum.inr k.divNat ∈ ps) : (seen V W i (claimOf V P W i ps)).low k = (V.total i).low k := by
  simp [Polys.low, seen, claimOf, h]
theorem seen_resp_at (V : Values) (P W : Party) (i : Item) (ps : Finset Poly) {k : Fin (5 * 256)}
    (h : Sum.inl k.divNat ∈ ps) : (seen V W i (claimOf V P W i ps)).resp k = (V.total i).resp k := by
  simp [Polys.resp, seen, claimOf, h]
theorem divNat_pair {m : ℕ} (p : Fin m) (k : Fin 256) : (finProdFinEquiv (p, k)).divNat = p :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (p, k))
theorem firstLow_some {v : Vec 6 Fq} {p : Fin 6} (h : firstLow v = some p) :
    ∃ k : Fin 256, ¬ InLowWindow (v (finProdFinEquiv (p, k))) := by
  have := List.find?_some h
  simpa using this
theorem firstLow_none {v : Vec 6 Fq} (h : firstLow v = none) (k : Fin (6 * 256)) : InLowWindow (v k) := by
  have := List.find?_eq_none.1 h k.divNat (List.mem_finRange _)
  simp only [decide_eq_true_eq, not_exists, not_not] at this
  have e : finProdFinEquiv (k.divNat, k.modNat) = k := finProdFinEquiv.apply_symm_apply k
  rw [← e]; exact this k.modNat
theorem firstResp_some {v : Vec 5 Fq} {p : Fin 5} (h : firstResp v = some p) :
    ∃ k : Fin 256, ¬ InResponseWindow (v (finProdFinEquiv (p, k))) := by
  have := List.find?_some h
  simpa using this
theorem firstResp_none {v : Vec 5 Fq} (h : firstResp v = none) (k : Fin (5 * 256)) : InResponseWindow (v k) := by
  have := List.find?_eq_none.1 h k.divNat (List.mem_finRange _)
  simp only [decide_eq_true_eq, not_exists, not_not] at this
  have e : finProdFinEquiv (k.divNat, k.modNat) = k := finProdFinEquiv.apply_symm_apply k
  rw [← e]; exact this k.modNat

/-- Among the listed attempts of one nonce with a property, the least. -/
theorem first_of (S : Session) (P : Item → Prop) (ν a : Index) (hl : S.Lists (ν, a)) (hp : P (ν, a)) :
    ∃ a' ≤ a, S.Lists (ν, a') ∧ P (ν, a') ∧ ∀ b < a', S.Lists (ν, b) → ¬ P (ν, b) := by
  classical
  let Q : ℕ → Prop := fun n => ∃ h : n < 1024, S.Lists (ν, ⟨n, h⟩) ∧ P (ν, ⟨n, h⟩)
  have hQ : ∃ n, Q n := ⟨a, a.isLt, hl, hp⟩
  obtain ⟨hlt, h2, h3⟩ := Nat.find_spec hQ
  refine ⟨⟨Nat.find hQ, hlt⟩, show Nat.find hQ ≤ a from Nat.find_min' hQ ⟨a.isLt, hl, hp⟩, h2, h3, fun b hb hl' hp' => ?_⟩
  exact Nat.find_min hQ (show (b : ℕ) < Nat.find hQ from hb) ⟨b.isLt, hl', hp'⟩

/-- `UpTo` with the property "the first to have `P`" is `UpTo` with `P`. -/
theorem upTo_first (S : Session) (P : Item → Prop) (i : Item) :
    UpTo S (fun j => UpTo S P j ∧ P j) i ↔ UpTo S P i := by
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun a ha hla hp => ?_⟩
    obtain ⟨a0, ha0, hl0, hp0, hmin⟩ := first_of S P i.1 a hla hp
    exact h a0 (lt_of_le_of_lt ha0 ha) hl0 ⟨⟨hl0, hmin⟩, hp0⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, fun a ha hla ho => h a ha hla ho.2⟩
end Honest

namespace Honest
section Generic
variable (H : Bytes → Out) (pk : PK) (t : Vec 6 Fq) (V : Values) (S : Session) (T : Item → View)

/-- The attempt passes (T1) and (T2) on its true view. -/
def LowT (i : Item) : Prop := PassesLow t (cOf H (muOf H pk S.msg) (T i).1) (T i).1 (T i).2.1
/-- The attempt passes (T3) on its true view. -/
def RespT (i : Item) : Prop := ∀ k, InResponseWindow ((T i).2.2 k)

variable {H pk t V S T}
variable (hw : ∀ i, V.w1 i = (T i).1) (ht : ∀ i, V.total i = polys (T i).2.2 (T i).2.1)
  (hok : ∀ P W i ps, V.ok P W i (claimOf V P W i ps))
include ht in
theorem low6_eq {i : Item} (hl : S.Lists i) : low6 V S (send6 V S) i = (T i).2.1 := by
  have h6 : send6 V S i = some (claimOf V S.E₂ S.E₁ i lowPolys) := by simp [send6, hl]
  simp only [low6, h6, Option.elim]
  rw [seen_low _ _ _ _ _ (fun p => low_mem p), ht, low_polys]

include hw ht in
theorem pass7_iff {i : Item} (hl : S.Lists i) : Pass7 H pk t V S (send6 V S) i ↔ LowT H pk t S T i := by
  unfold Pass7 LowT chal
  rw [low6_eq ht hl, hw]

theorem send7_eq (i : Item) : send7 H pk t V S (send6 V S) i =
    if UpTo S (Pass7 H pk t V S (send6 V S)) i then
      some (claimOf V S.E₁ S.E₂ i (if Pass7 H pk t V S (send6 V S) i then univ else
        (firstLow (low6 V S (send6 V S) i)).elim lowPolys fun p => {.inr p})) else none := rfl

theorem opens_iff (i : Item) : Opens (send7 H pk t V S (send6 V S)) i ↔
    UpTo S (Pass7 H pk t V S (send6 V S)) i ∧ Pass7 H pk t V S (send6 V S) i := by
  unfold Opens
  rw [send7_eq]
  by_cases hu : UpTo S (Pass7 H pk t V S (send6 V S)) i
  · by_cases hp : Pass7 H pk t V S (send6 V S) i
    · simp [hu, hp, claimOf]
    · simp only [hu, hp, if_true, if_false, true_and, iff_false]
      rintro ⟨cl, hcl, hps⟩
      rw [Option.mem_def] at hcl; obtain rfl := Option.some.inj hcl
      simp only [claimOf] at hps
      exact lowSet_ne_univ (firstLow (low6 V S (send6 V S) i)) hps
  · simp [hu]

theorem opens_eq : Opens (send7 H pk t V S (send6 V S)) =
    fun i => UpTo S (Pass7 H pk t V S (send6 V S)) i ∧ Pass7 H pk t V S (send6 V S) i :=
  funext fun i => propext (opens_iff i)

theorem upTo_opens (i : Item) : UpTo S (Opens (send7 H pk t V S (send6 V S))) i ↔ UpTo S (Pass7 H pk t V S (send6 V S)) i := by
  rw [opens_eq]; exact upTo_first S _ i

include ht in
theorem fails8_iff {i : Item} (ho : Opens (send7 H pk t V S (send6 V S)) i) :
    Fails8 V S (send7 H pk t V S (send6 V S)) i ↔ ¬ RespT T i := by
  have hu := (opens_iff i).1 ho
  have h7 : send7 H pk t V S (send6 V S) i = some (claimOf V S.E₁ S.E₂ i univ) := by rw [send7_eq, if_pos hu.1, if_pos hu.2]
  unfold Fails8 RespT
  rw [h7]
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  rw [seen_resp _ _ _ _ _ (fun p => mem_univ _), ht, resp_polys]
  simp only [not_forall]

theorem send8_eq (i : Item) : send8 V S (send7 H pk t V S (send6 V S)) i =
    if UpTo S (Opens (send7 H pk t V S (send6 V S))) i ∧ Opens (send7 H pk t V S (send6 V S)) i then
      if Fails8 V S (send7 H pk t V S (send6 V S)) i then
        some (claimOf V S.E₂ S.E₁ i ((firstResp (resp8 V S (send7 H pk t V S (send6 V S)) i)).elim respPolys
          fun p => {.inl p}), none)
      else if LowerFailed S (Opens (send7 H pk t V S (send6 V S))) (Fails8 V S (send7 H pk t V S (send6 V S))) i.1 then
        some (claimOf V S.E₂ S.E₁ i respPolys, some (V.opens S.E₁ i))
      else none
    else none := rfl

include ht in
/-- On an opened attempt, `ψ` as `E₂` finds it is the true one. -/
theorem resp8_eq {i : Item} (ho : Opens (send7 H pk t V S (send6 V S)) i) :
    resp8 V S (send7 H pk t V S (send6 V S)) i = (T i).2.2 := by
  have hu := (opens_iff i).1 ho
  have h7 : send7 H pk t V S (send6 V S) i = some (claimOf V S.E₁ S.E₂ i univ) := by rw [send7_eq, if_pos hu.1, if_pos hu.2]
  simp only [resp8, h7, Option.elim]
  rw [seen_resp _ _ _ _ _ (fun p => mem_univ _), ht, resp_polys]

include ht in
theorem fails9_iff (i : Item) : Fails9 V S (send8 V S (send7 H pk t V S (send6 V S))) i ↔
    (send8 V S (send7 H pk t V S (send6 V S)) i).isSome ∧ ¬ RespT T i := by
  have hr : (seen V S.E₁ i (claimOf V S.E₂ S.E₁ i respPolys)).resp = (T i).2.2 := by
    rw [seen_resp _ _ _ _ _ (fun p => resp_mem p), ht, resp_polys]
  have key : ∀ e, send8 V S (send7 H pk t V S (send6 V S)) i = some e →
      (Fails9 V S (send8 V S (send7 H pk t V S (send6 V S))) i ↔
        ∃ k : Fin (5 * 256), Sum.inl k.divNat ∈ e.1.ps ∧ ¬ InResponseWindow ((seen V S.E₁ i e.1).resp k)) := by
    intro e he
    unfold Fails9; rw [he]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  have knone : send8 V S (send7 H pk t V S (send6 V S)) i = none →
      ¬ Fails9 V S (send8 V S (send7 H pk t V S (send6 V S))) i := by
    intro h; unfold Fails9; rw [h]; simp
  by_cases h1 : UpTo S (Opens (send7 H pk t V S (send6 V S))) i ∧ Opens (send7 H pk t V S (send6 V S)) i
  · by_cases h2 : Fails8 V S (send7 H pk t V S (send6 V S)) i
    · -- (T3) fails: the claim is on the first polynomial that fails
      have h8 : send8 V S (send7 H pk t V S (send6 V S)) i =
          some (claimOf V S.E₂ S.E₁ i ((firstResp (resp8 V S (send7 H pk t V S (send6 V S)) i)).elim respPolys
            fun p => {.inl p}), none) := by
        rw [send8_eq, if_pos h1, if_pos h2]
      rw [key _ h8, h8]
      have hn : ¬ RespT T i := (fails8_iff ht h1.2).1 h2
      simp only [Option.isSome_some, true_and, hn, not_false_eq_true, iff_true]
      rw [resp8_eq ht h1.2]
      rcases hf : firstResp (T i).2.2 with _ | p
      · exact absurd (fun k => firstResp_none hf k) hn
      · obtain ⟨k0, hk0⟩ := firstResp_some hf
        refine ⟨finProdFinEquiv (p, k0), by rw [divNat_pair]; simp [claimOf], ?_⟩
        rw [seen_resp_at _ _ _ _ _ (by rw [divNat_pair]; simp), ht, resp_polys]
        exact hk0
    · by_cases h3 : LowerFailed S (Opens (send7 H pk t V S (send6 V S))) (Fails8 V S (send7 H pk t V S (send6 V S))) i.1
      · -- the release: a claim on all of ψ
        have h8 : send8 V S (send7 H pk t V S (send6 V S)) i =
            some (claimOf V S.E₂ S.E₁ i respPolys, some (V.opens S.E₁ i)) := by
          rw [send8_eq, if_pos h1, if_neg h2, if_pos h3]
        rw [key _ h8, h8]
        simp only [Option.isSome_some, true_and, RespT, not_forall]
        rw [hr]
        simp [claimOf, resp_mem]
      · have h8 : send8 V S (send7 H pk t V S (send6 V S)) i = none := by
          rw [send8_eq, if_pos h1, if_neg h2, if_neg h3]
        rw [h8]; simp [knone h8]
  · have h8 : send8 V S (send7 H pk t V S (send6 V S)) i = none := by rw [send8_eq, if_neg h1]
    rw [h8]; simp [knone h8]

include ht in
theorem lower_of {ν : Index} (h : LowerFailed S (Pass7 H pk t V S (send6 V S)) (Fails9 V S (send8 V S (send7 H pk t V S (send6 V S)))) ν) :
    LowerFailed S (Opens (send7 H pk t V S (send6 V S))) (Fails8 V S (send7 H pk t V S (send6 V S))) ν := by
  intro ν' hν' r hr
  rcases h ν' hν' r hr with ⟨a, hu, hp, hf⟩ | ⟨hn, hr2⟩
  · have ho : Opens (send7 H pk t V S (send6 V S)) (ν', a) := (opens_iff _).2 ⟨hu, hp⟩
    exact Or.inl ⟨a, (upTo_opens _).2 hu, ho, (fails8_iff ht ho).2 ((fails9_iff ht _).1 hf).2⟩
  · exact Or.inr ⟨fun a hl ho => hn a hl ((opens_iff _).1 ho).2, hr2⟩

include ht hok in
theorem takes8 : Takes8 H pk t V S (send6 V S) (send8 V S (send7 H pk t V S (send6 V S))) := by
  intro i hu hp
  have hu' := (upTo_opens i).2 hu
  have ho : Opens (send7 H pk t V S (send6 V S)) i := (opens_iff i).2 ⟨hu, hp⟩
  by_cases hf : Fails8 V S (send7 H pk t V S (send6 V S)) i
  · obtain ⟨ps, h8⟩ : ∃ ps, send8 V S (send7 H pk t V S (send6 V S)) i = some (claimOf V S.E₂ S.E₁ i ps, none) :=
      ⟨_, by rw [send8_eq, if_pos ⟨hu', ho⟩, if_pos hf]⟩
    refine ⟨fun e he => ?_, fun _ => by rw [h8]; rfl⟩
    rw [Option.mem_def, h8] at he; obtain rfl := Option.some.inj he
    exact ⟨hok .., Or.inl ((fails9_iff ht i).2 ⟨by rw [h8]; rfl, (fails8_iff ht ho).1 hf⟩)⟩
  · by_cases hl : LowerFailed S (Opens (send7 H pk t V S (send6 V S))) (Fails8 V S (send7 H pk t V S (send6 V S))) i.1
    · have h8 : send8 V S (send7 H pk t V S (send6 V S)) i =
          some (claimOf V S.E₂ S.E₁ i respPolys, some (V.opens S.E₁ i)) := by
        rw [send8_eq, if_pos ⟨hu', ho⟩, if_neg hf, if_pos hl]
      refine ⟨fun e he => ?_, fun _ => by rw [h8]; rfl⟩
      rw [Option.mem_def, h8] at he; obtain rfl := Option.some.inj he
      exact ⟨hok .., Or.inr ⟨rfl, rfl⟩⟩
    · have h8 : send8 V S (send7 H pk t V S (send6 V S)) i = none := by
        rw [send8_eq, if_pos ⟨hu', ho⟩, if_neg hf, if_neg hl]
      refine ⟨fun e he => ?_, fun h => absurd (lower_of ht h) hl⟩
      rw [Option.mem_def, h8] at he; cases he

include hok in
theorem takes6 : Takes6 V S (send6 V S) := fun i hi => ⟨_, by simp [send6, hi]; rfl, rfl, hok ..⟩

include hw ht hok in
theorem takes7 : Takes7 H pk t V S (send7 H pk t V S (send6 V S)) := by
  intro i hu
  have hu' := (upTo_opens i).1 hu
  by_cases hp : Pass7 H pk t V S (send6 V S) i
  · refine ⟨claimOf V S.E₁ S.E₂ i univ, by rw [Option.mem_def, send7_eq, if_pos hu', if_pos hp], hok .., ?_⟩
    have h := (pass7_iff hw ht hu'.1).1 hp
    dsimp only
    rw [if_pos (show (claimOf V S.E₁ S.E₂ i univ).ps = univ from rfl), seen_low _ _ _ _ _ (fun p => mem_univ _), ht,
      low_polys]
    unfold chal
    rw [hw]
    exact h
  · refine ⟨claimOf V S.E₁ S.E₂ i ((firstLow (low6 V S (send6 V S) i)).elim lowPolys fun p => {.inr p}),
      by rw [Option.mem_def, send7_eq, if_pos hu', if_neg hp], hok .., ?_⟩
    have hn : ¬ LowT H pk t S T i := fun h => hp ((pass7_iff hw ht hu'.1).2 h)
    dsimp only
    have hne : ¬ (claimOf V S.E₁ S.E₂ i ((firstLow (low6 V S (send6 V S) i)).elim lowPolys
        fun p => {.inr p})).ps = univ := by
      simp only [claimOf]; exact lowSet_ne_univ (firstLow (low6 V S (send6 V S) i))
    simp only [hne, if_false]
    rw [low6_eq ht hu'.1]
    unfold chal
    rw [hw]
    rcases hf : firstLow (T i).2.1 with _ | p
    · -- (T1) holds everywhere, so (T2) fails, and the claim is on all six
      simp only [Option.elim]
      rw [seen_low _ _ _ _ _ (fun p => low_mem p), ht, low_polys]
      exact Or.inr ⟨subset_rfl, fun hf' => hn ⟨firstLow_none hf, hf'⟩⟩
    · -- the claim is on the first polynomial in which (T1) fails
      obtain ⟨k0, hk0⟩ := firstLow_some hf
      simp only [Option.elim]
      refine Or.inl ⟨finProdFinEquiv (p, k0), by rw [divNat_pair]; simp [claimOf], ?_⟩
      rw [seen_low_at _ _ _ _ _ (by rw [divNat_pair]; simp), ht, low_polys]
      exact hk0
end Generic
end Honest

/-- The checks of step 9 hold of the signature of an accepted attempt, for a short key: `ψ + g - U` is divisible by 8,
UseHint gives `w₁`, and the stock verifier accepts (Lemma 2). -/
theorem sound_of_passes {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {X : Party → NoncePiece} {P : Party → AttemptPiece}
    (m : Bytes) (hs : Gyre.Online.Short s)
    (ok : Passes (image a.2 s) (cOf H (muOf H (PK.of a (image a.2 s)) m) (w1At a.2 X P))
      (w1At a.2 X P, psi'At a.2 X P (cOf H (muOf H (PK.of a (image a.2 s)) m) (w1At a.2 X P)) s,
        psiAt X (cOf H (muOf H (PK.of a (image a.2 s)) m) (w1At a.2 X P)) s)) :
    let mu := muOf H (PK.of a (image a.2 s)) m
    let c := cOf H mu (w1At a.2 X P)
    let σ := signature a.2 (image a.2 s) (ctOf H mu (w1At a.2 X P)) c (gOf X)
      (w1At a.2 X P, psi'At a.2 X P c s, psiAt X c s) (ditherSum fun j => dither (X j)) (maskSum P)
    (∀ k, (8 : ℤ) ∣ ((psiAt X c s k).val : ℤ) + ((gOf X k).val : ℤ) - ditherSum (fun j => dither (X j)) k) ∧
    (∀ k, useHint (σ.h k) ((a.2.app σ.z - scale c (scaleUp (high (image a.2 s)))) k) = w1At a.2 X P k) ∧
    LowerBounds.Exact.law (accepts (LowerBounds.Exact.fixedHash H) 55 (PK.of a (image a.2 s)) m σ) True = 1 := by
  intro mu c σ
  have F := facts (c := c) (Gyre.Online.bounds _ hs _) ok
  refine ⟨fun k => Dvd.intro (centred (nonceOf X P + scale c (modq s.1)) k + maskSum P k + G) ?_, fun k => ?_, ?_⟩
  · have := F.psi k
    linarith
  · have e1 : a.2.app σ.z - scale c (scaleUp (high (image a.2 s))) =
        a.2.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image a.2 s))) := by
      simp only [σ, F.signature_eq]
      rw [Gyre.Online.rounded_key, Gyre.Online.rest_eq]
    have e2 : σ.h = makeHint (-scale c (modq (low (image a.2 s))))
        (a.2.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image a.2 s)))) := by
      simp only [σ, F.signature_eq]
    rw [e1, e2]
    have := congrFun (useHint_makeHint_vec (z := -scale c (modq (low (image a.2 s))))
      (r := a.2.app (nonceOf X P) - scale c (modq s.2) + scale c (modq (low (image a.2 s))))
      ((size_neg _).trans_lt F.carry)) k
    rw [add_neg_cancel_right, F.high] at this
    exact this
  · have hp : Gyre.Online.passOut H a.2 s mu (nonceOf X P) = some σ := by
      unfold Gyre.Online.passOut
      dsimp only
      rw [F.nonce]
      exact (if_pos ⟨F.short, F.small, F.carry, F.weight_le⟩).trans (congrArg some (F.signature_eq _).symm)
    rw [Gyre.Online.passOut_valid (a := a) (m := m) hs hp, Gyre.Online.law_pure]; simp

open Honest in
/-- The checks of step 9 hold of the true messages, for a short key: the release is an accepted attempt. -/
theorem sound9_true (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (key : Party → KeyPiece) (F : Pieces)
    (κ : Party → Party → TagKey) (S : Session) (hs : Gyre.Online.Short s) :
    Sound9 H a.2 (PK.of a (image a.2 s)) (image a.2 s) (trueValues H a.2 s key F κ (muOf H (PK.of a (image a.2 s)) S.msg)) S
      (send6 (trueValues H a.2 s key F κ (muOf H (PK.of a (image a.2 s)) S.msg)) S)
      (send8 (trueValues H a.2 s key F κ (muOf H (PK.of a (image a.2 s)) S.msg)) S
        (send7 H (PK.of a (image a.2 s)) (image a.2 s) (trueValues H a.2 s key F κ (muOf H (PK.of a (image a.2 s)) S.msg)) S
          (send6 (trueValues H a.2 s key F κ (muOf H (PK.of a (image a.2 s)) S.msg)) S))) := by
  set t := image a.2 s with ht'
  set pk := PK.of a t with hpk
  set mu := muOf H pk S.msg with hmu
  set V := trueValues H a.2 s key F κ mu with hV
  have hw : ∀ j, V.w1 j = (trueView H a.2 s F mu j).1 := fun _ => rfl
  have ht : ∀ j, V.total j = polys (trueView H a.2 s F mu j).2.2 (trueView H a.2 s F mu j).2.1 := fun _ => rfl
  intro i cl u m hm hu hp _ _ _
  by_cases h1 : UpTo S (Opens (send7 H pk t V S (send6 V S))) i ∧ Opens (send7 H pk t V S (send6 V S)) i
  swap
  · rw [send8_eq, if_neg h1] at hm; cases hm
  by_cases h2 : Fails8 V S (send7 H pk t V S (send6 V S)) i
  · rw [send8_eq, if_pos h1, if_pos h2] at hm; simp at hm
  by_cases h3 : LowerFailed S (Opens (send7 H pk t V S (send6 V S))) (Fails8 V S (send7 H pk t V S (send6 V S))) i.1
  swap
  · rw [send8_eq, if_pos h1, if_neg h2, if_neg h3] at hm; cases hm
  rw [send8_eq, if_pos h1, if_neg h2, if_pos h3] at hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, hum⟩ := hm
  have hu' : u = (V.opens S.E₁ i).1 := by rw [hum]
  have hm' : m = (V.opens S.E₁ i).2 := by rw [hum]
  subst hu' hm'
  have hLi : S.Lists i := hu.1
  have hR : RespT (trueView H a.2 s F mu) i := by
    by_contra hc; exact h2 ((fails8_iff ht h1.2).2 hc)
  have hL := (pass7_iff hw ht hLi).1 hp
  obtain ⟨hdiv, hhint, hacc⟩ := sound_of_passes (H := H) (a := a) (s := s)
    (X := (F (label mu) i.1).1) (P := (F (label mu) i.1).2 i.2) S.msg hs ⟨hL, hR⟩
  have hr9 : (seen V S.E₁ i (claimOf V S.E₂ S.E₁ i respPolys)).resp = (trueView H a.2 s F mu i).2.2 := by
    rw [seen_resp _ _ _ _ _ (fun p => resp_mem p), ht, resp_polys]
  have hsig : sig9 H a.2 pk t V S (send6 V S) i (claimOf V S.E₂ S.E₁ i respPolys) (V.opens S.E₁ i).1 (V.opens S.E₁ i).2 =
      signature a.2 t (ctOf H mu (V.w1 i)) (chal H pk V S i) (V.g i.1)
        (V.w1 i, (trueView H a.2 s F mu i).2.1, (trueView H a.2 s F mu i).2.2)
        (ditherSum fun j => (V.opens j i).1) (fun k => ∑ j, (V.opens j i).2 k) := by
    unfold sig9
    rw [low6_eq ht hLi, hr9, update_eq_self S.E₁ (fun j => (V.opens j i).1),
      update_eq_self S.E₁ (fun j => (V.opens j i).2)]
  dsimp only
  rw [hsig, hr9, update_eq_self S.E₁ (fun j => (V.opens j i).1)]
  exact ⟨fun k => mask_range _ k, hR, hdiv, hhint, hacc⟩

open Honest in
theorem takesTrue : TakesTrue := by
  intro H a s J key F κ held S b hs1 hs2 hb t pk mu V r m6 m7 m8
  have hw : ∀ j, V.w1 j = (trueView H a.2 s F mu j).1 := fun _ => rfl
  have ht : ∀ j, V.total j = polys (trueView H a.2 s F mu j).2.2 (trueView H a.2 s F mu j).2.1 := fun _ => rfl
  have hok : ∀ P W j ps, V.ok P W j (claimOf V P W j ps) := fun P W j ps => ok_true H a.2 s key F κ mu P W j ps
  refine ⟨fun h2 => ?_, fun h1 => ?_, fun h2 => ?_, fun h1 => ?_, fun P W i ps => ?_⟩
  · show (if S ∈ b.passed ∧ S.E₂ ≠ J then some (send6 V S) else none) = _
    rw [if_pos ⟨hb, h2⟩]
  · simp only [r, respond, m6, V, mu, ite_self]
    rw [if_pos ⟨hb, h1, takes6 hok⟩]
  · simp only [r, respond, m7, m6, V, mu, ite_self]
    rw [if_pos ⟨hb, h2, takes7 hw ht hok⟩]
  · simp only [r, respond, m8, m7, m6, V, mu, ite_self]
    rw [if_pos ⟨hb, h1, takes6 hok, takes8 ht hok, sound9_true H a s key F κ S ⟨hs1, hs2⟩⟩]
  · exact expectedTag_true _ _ _ _ _ _ _ _ fun p _ => rfl

namespace Honest
theorem lists_iff {S : Session} {i : Item} {hi : Index → ℕ} (hS : ∀ ν, S.items ν = if ν ≤ i.1 then some (0, hi ν) else none)
    (j : Item) : S.Lists j ↔ j.1 ≤ i.1 ∧ (j.2 : ℕ) < hi j.1 := by
  unfold Session.Lists
  rw [hS]
  split_ifs with h <;> simp [h]
end Honest

open Honest in
theorem completes : Completes := by
  intro H a s J key F κ held S i hi hs1 hs2 hD h1 h2 hS hii mu hsig hlow hreach
  unfold Outputs
  intro t pk r b
  have hw : ∀ j, (trueValues H a.2 s key F κ mu).w1 j = (trueView H a.2 s F mu j).1 := fun _ => rfl
  have ht : ∀ j, (trueValues H a.2 s key F κ mu).total j =
      polys (trueView H a.2 s F mu j).2.2 (trueView H a.2 s F mu j).2.1 := fun _ => rfl
  have hok : ∀ P W j ps, (trueValues H a.2 s key F κ mu).ok P W j (claimOf (trueValues H a.2 s key F κ mu) P W j ps) :=
    fun P W j ps => ok_true H a.2 s key F κ mu P W j ps
  set V := trueValues H a.2 s key F κ mu with hV
  set T := trueView H a.2 s F mu with hT
  have hL := lists_iff hS
  -- the book
  have hst : Starts H pk J (r (.nonces S.nonces) ⟨∅, ∅, ∅⟩).2 S := by
    refine ⟨hD, fun e he heJ ν => ⟨fun rr hr => ⟨Or.inl ?_, fun x hx => absurd hx ?_⟩, fun hn ⟨ν', hν', h⟩ => ?_⟩⟩
    · simp only [r, respond, if_pos (show S.nonces.Distinct from hD), Set.empty_union, Set.mem_setOf_eq]
      refine ⟨by simpa [Session.nonces] using he, heJ, rfl, ν, rfl, ?_⟩
      rw [Option.mem_def] at hr; simp [Session.nonces, hr]
    · have hle : ν ≤ i.1 := by
        by_contra hc
        rw [Option.mem_def, hS, if_neg hc] at hr
        cases hr
      rw [Option.mem_def, hS, if_pos hle] at hr
      obtain rfl := Option.some.inj hr
      exact Nat.not_lt_zero _
    · have h1' : ¬ ν ≤ i.1 := by intro hc; rw [hS, if_pos hc] at hn; cases hn
      have h2' : ν' ≤ i.1 := by
        by_contra hc
        rw [hS, if_neg hc] at h
        cases h
      exact (h1' (le_of_lt (lt_of_lt_of_le hν' h2'))).elim
  have key : ∀ b0 : Book, Starts H pk J b0 S → S ∈ (r (.attempts S) b0).2.passed := fun b0 h => by
    simp only [r, respond]
    rw [if_pos h]
    simp
  have hb : S ∈ b.passed := key _ hst
  -- attempt i
  have hLi : S.Lists i := (hL i).2 ⟨le_rfl, hii⟩
  have hUi : UpTo S (Pass7 H pk t V S (send6 V S)) i :=
    ⟨hLi, fun x hx hlx hp => hsig.1 x hx ((pass7_iff hw ht hlx).1 hp)⟩
  have hPi : Pass7 H pk t V S (send6 V S) i := (pass7_iff hw ht hLi).2 hsig.2.1
  have hRi : RespT T i := hsig.2.2
  have hOi : Opens (send7 H pk t V S (send6 V S)) i := (opens_iff i).2 ⟨hUi, hPi⟩
  have hUOi : UpTo S (Opens (send7 H pk t V S (send6 V S))) i := (upTo_opens i).2 hUi
  -- the lower nonces fail
  have lower : ∀ ν' < i.1, ∀ rr ∈ S.items ν', (∃ x, UpTo S (Pass7 H pk t V S (send6 V S)) (ν', x) ∧
      Pass7 H pk t V S (send6 V S) (ν', x) ∧ ¬ RespT T (ν', x)) ∨
      ((∀ x, S.Lists (ν', x) → ¬ Pass7 H pk t V S (send6 V S) (ν', x)) ∧ 1024 ≤ rr.2) := by
    intro ν' hν' rr hrr
    have hle : ν' ≤ i.1 := le_of_lt hν'
    have hrr' : rr = (0, hi ν') := by
      rw [Option.mem_def, hS, if_pos hle] at hrr
      exact (Option.some.inj hrr).symm
    by_cases hex : ∃ x, S.Lists (ν', x) ∧ Pass7 H pk t V S (send6 V S) (ν', x)
    · obtain ⟨x, hlx, hx⟩ := hex
      obtain ⟨a0, -, hl0, hp0, hmin⟩ := first_of S (Pass7 H pk t V S (send6 V S)) ν' x hlx hx
      refine Or.inl ⟨a0, ⟨hl0, hmin⟩, hp0, fun hr0 => hlow ν' hν' a0 ⟨fun y hy hy' => ?_, (pass7_iff hw ht hl0).1 hp0, hr0⟩⟩
      have hly : S.Lists (ν', y) := (hL _).2 ⟨hle, lt_trans (show (y : ℕ) < a0 from hy) ((hL _).1 hl0).2⟩
      exact hmin y hy hly ((pass7_iff hw ht hly).2 hy')
    · push Not at hex
      refine Or.inr ⟨hex, ?_⟩
      rcases hreach ν' hν' with h | ⟨x, hx, hp⟩
      · rw [hrr']; exact h
      · have hlx : S.Lists (ν', x) := (hL _).2 ⟨hle, hx⟩
        exact absurd ((pass7_iff hw ht hlx).2 hp) (hex x hlx)
  have hlowO : LowerFailed S (Opens (send7 H pk t V S (send6 V S))) (Fails8 V S (send7 H pk t V S (send6 V S))) i.1 := by
    intro ν' hν' rr hrr
    rcases lower ν' hν' rr hrr with ⟨x, hu, hp, hr⟩ | ⟨hn, h24⟩
    · have ho : Opens (send7 H pk t V S (send6 V S)) (ν', x) := (opens_iff _).2 ⟨hu, hp⟩
      exact Or.inl ⟨x, (upTo_opens _).2 hu, ho, (fails8_iff ht ho).2 hr⟩
    · exact Or.inr ⟨fun x hl ho => hn x hl ((opens_iff _).1 ho).2, h24⟩
  have hlowP : LowerFailed S (Pass7 H pk t V S (send6 V S)) (Fails9 V S (send8 V S (send7 H pk t V S (send6 V S)))) i.1 := by
    intro ν' hν' rr hrr
    rcases lower ν' hν' rr hrr with ⟨x, hu, hp, hr⟩ | ⟨hn, h24⟩
    · have ho : Opens (send7 H pk t V S (send6 V S)) (ν', x) := (opens_iff _).2 ⟨hu, hp⟩
      have hf8 := (fails8_iff ht ho).2 hr
      obtain ⟨ps, h8⟩ : ∃ ps, send8 V S (send7 H pk t V S (send6 V S)) (ν', x) = some (claimOf V S.E₂ S.E₁ (ν', x) ps, none) :=
        ⟨_, by rw [send8_eq, if_pos ⟨(upTo_opens _).2 hu, ho⟩, if_pos hf8]⟩
      exact Or.inl ⟨x, hu, hp, (fails9_iff ht _).2 ⟨by rw [h8]; rfl, hr⟩⟩
    · exact Or.inr ⟨hn, h24⟩
  have hnf8 : ¬ Fails8 V S (send7 H pk t V S (send6 V S)) i := fun h => (fails8_iff ht hOi).1 h hRi
  have h8i : send8 V S (send7 H pk t V S (send6 V S)) i =
      some (claimOf V S.E₂ S.E₁ i respPolys, some (V.opens S.E₁ i)) := by
    rw [send8_eq, if_pos ⟨hUOi, hOi⟩, if_neg hnf8, if_pos hlowO]
  have hnf9 : ¬ Fails9 V S (send8 V S (send7 H pk t V S (send6 V S))) i := fun h => ((fails9_iff ht i).1 h).2 hRi
  -- the signature
  obtain ⟨σ, hσ⟩ : ∃ σ, (settle H a.2 s J (F (label mu) i.1).1 ((F (label mu) i.1).2 i.2) mu).2 = some σ := by
    unfold settle; dsimp only; rw [if_pos (by exact hsig.2)]; exact ⟨_, rfl⟩
  have hval := Gyre.Online.passOut_valid (a := a) (m := S.msg) ⟨hs1, hs2⟩ (passOut_of_settle ⟨hs1, hs2⟩ hσ)
  have hl6 : low6 V S (send6 V S) i = (T i).2.1 := low6_eq ht hLi
  have hr9 : (seen V S.E₁ i (claimOf V S.E₂ S.E₁ i respPolys)).resp = (T i).2.2 := by
    rw [seen_resp _ _ _ _ _ (fun p => resp_mem p), ht, resp_polys]
  have e : signature a.2 t (ctOf H (muOf H pk S.msg) (V.w1 i)) (chal H pk V S i) (V.g i.1)
      (V.w1 i, low6 V S (send6 V S) i, (seen V S.E₁ i (claimOf V S.E₂ S.E₁ i respPolys)).resp)
      (ditherSum (update (fun j => (V.opens j i).1) S.E₁ (V.opens S.E₁ i).1))
      (fun k => ∑ j, update (fun j => (V.opens j i).2) S.E₁ (V.opens S.E₁ i).2 j k) = σ := by
    rw [hl6, hr9, update_eq_self S.E₁ (fun j => (V.opens j i).1), update_eq_self S.E₁ (fun j => (V.opens j i).2)]
    unfold settle at hσ; dsimp only at hσ; rw [if_pos (by exact hsig.2)] at hσ
    exact Option.some.inj hσ
  -- steps 6 to 8 answer, and keep the session in the book
  have keep7 : ∀ (m : Claims) (b0 : Book), S ∈ b0.passed → S ∈ (r (.step7 S m) b0).2.passed := fun m b0 h => by
    simp only [r, respond]
    split_ifs <;> exact h
  have keep8 : ∀ (m : Claims) (b0 : Book), S ∈ b0.passed → S ∈ (r (.step8 S m) b0).2.passed := fun m b0 h => by
    simp only [r, respond]
    split_ifs <;> exact h
  have hb6 : S ∈ (r (.step6 S) b).2.passed := hb
  have hb7 := keep7 (send6 V S) _ hb6
  have hb8 := keep8 (send7 H pk t V S (send6 V S)) _ hb7
  refine ⟨send6 V S, send7 H pk t V S (send6 V S), send8 V S (send7 H pk t V S (send6 V S)),
    send9 H a.2 pk t V S (send6 V S) (send8 V S (send7 H pk t V S (send6 V S))), σ, ?_,
    (takesTrue H a s J _ F κ held S _ hs1 hs2 hb6).2.1 h1, (takesTrue H a s J _ F κ held S _ hs1 hs2 hb7).2.2.1 h2,
    (takesTrue H a s J _ F κ held S _ hs1 hs2 hb8).2.2.2.1 h1, ?_, ⟨i, hsig, hlow, hσ⟩, ?_⟩
  · show (if S ∈ b.passed ∧ S.E₂ ≠ J then some (send6 V S) else none) = _
    rw [if_pos ⟨hb, h2⟩]
  · unfold send9
    rw [h8i]
    dsimp only
    rw [e, if_pos]
    refine ⟨hUi, hPi, rfl, hnf9, hlowP, ?_⟩
    rw [hval, Gyre.Online.law_pure]; simp
  · rw [hval, Gyre.Online.law_pure]; simp
end Stateless.Sessions
