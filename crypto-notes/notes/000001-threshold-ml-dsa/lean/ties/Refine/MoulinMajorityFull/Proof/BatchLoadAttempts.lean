import Refine.MoulinMajorityFull.Proof.BatchLoadLoop
import Refine.MoulinMajorityFull.Proof.BatchLoadParts
open Common Refine.MoulinMajorityFull.Online Moulin MoulinMajority
open moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
open Refine.MoulinMajorityFull.Steer (TableIs)

def poolOf {G : Setup} (t : MoulinMajority.Task G) (key : KeyInfo) (A : Mat) (dv : ℕ → Fp) (word : Vals) (told : ℕ → Option (ℕ → Fp)) :
    ReadyBatch :=
  ⟨key, A, dv, fun τ => (told τ).map fun x => fun m => (word (1536 * τ + m)).2 + Common.image A (rounded t x 0) m⟩

theorem attempts_is {G : Setup} (t : MoulinMajority.Task G) {key : KeyInfo} {A : Mat} {dv : ℕ → Fp} {word : Vals}
    {told : ℕ → Option (ℕ → Fp)} {o : Option OutputShares} {dz : ℕ → ℕ → Fq} {zn : ℕ} {sh : ℕ → ℕ → Fp} {im : ℕ → ℕ → Fq}
    (hsum : ∀ τ x, told τ = some x → ∀ m : Fin (256 * 6),
      (word (1536 * τ + m)).2 + Common.image A (rounded t x 0) m = im τ m + Common.image A (rounded t (sh τ) 0) m)
    {pk : fips.PublicKey} (hpk : PublicKeyIs pk key.rho A key.t) {tb : pick.OffsetTable} (htb : TableIs tb A)
    {c : params.Params} (hc : ClassReads c (G.params t.committee)) {slots : alloc.vec.Vec field.Fp}
    {gm : secret.Secret (alloc.vec.Vec field.Fp)} {sq : secret.Secret (alloc.vec.Vec field.Fq)}
    (hsl : Audit.Tab IsP slots.val 2816 fun n => slot dv (n / 256) (n % 256))
    (hgm : match (generalizing := false) o with
      | some o => Audit.Tab IsP gm.val 128 (fun j => (o .key (2816 + j)).1) | none => gm.val = [])
    (hsq : match (generalizing := false) o with | some o => Audit.Tab IsQ sq.val 1280 (fun j => (o .key j).2) | none => sq.val = [])
    {made : alloc.vec.Vec (Option (Usize × alloc.vec.Vec field.Fp × Attempt))} {r : alloc.vec.Vec (Option Attempt)}
    (hr1 : ∀ j (hj : j < made.val.length) τ shown tr, made.val[j] = some (τ, shown, tr) →
      ∃ tr', r.val[τ.val]? = some (some tr') ∧
        LoadedIs A t.row sh im dz zn τ.val tr tr')
    (hr2 : ∀ n, (∀ j (hj : j < made.val.length), numAt made.val[j] ≠ n) → r.val[n]? = none ∨ r.val[n]? = some none)
    (hO : ∀ j (hj : j < made.val.length), ∃ τ shown tr, made.val[j] = some (τ, shown, tr) ∧
      (told τ.val).isSome ∧ ∀ o', o = some o' → PointsIs tr τ.val o')
    (hcover : ∀ τ, (told τ).isSome → ∃ k, ∃ hk : k < made.val.length, (made.val[k]).map (·.1.val) = some τ)
    (hzn : zn = if o.isSome then 0 else 1280) :
    AttemptsIs ⟨⟨{ key := pk, table := tb, params := c, slots, gm, sq }⟩, r⟩ (poolOf t key A dv word told)
      (G.params t.committee) o (fun τ m => dz τ m + nth (rounded t (sh τ) 0).1 m) := by
  have hnum : ∀ n, (∃ tr, r.val[n]? = some (some tr)) →
      ∃ j, ∃ hj : j < made.val.length, numAt made.val[j] = n := by
    intro n ⟨tr, htr⟩
    by_contra hno
    simp only [not_exists] at hno
    rcases hr2 n fun j hj => hno j hj with h | h <;> rw [h] at htr <;> cases htr
  have hat : ∀ τ, (told τ).isSome → ∃ j, ∃ hj : j < made.val.length, ∃ τ' shown tr, made.val[j] = some (τ', shown, tr) ∧
      τ'.val = τ := by
    intro τ hτ
    obtain ⟨j, hj, hm⟩ := hcover τ hτ
    obtain ⟨τ', shown, tr, e, -, -⟩ := hO j hj
    rw [e] at hm
    exact ⟨j, hj, τ', shown, tr, e, Option.some.inj hm⟩
  refine ⟨⟨hpk, htb, hc, hsl, by cases o <;> exact hgm, by cases o <;> exact hsq⟩, fun τ => ?_, fun τ tr img htr himg => ?_⟩
  · simp only [poolOf, Option.isSome_map]
    constructor
    · intro h
      obtain ⟨j, hj, hn⟩ := hnum τ h
      obtain ⟨τ', shown, tr, e, ht, -⟩ := hO j hj
      rw [e] at hn
      have : τ'.val = τ := hn
      rw [← this]; exact ht
    · intro h
      obtain ⟨j, hj, τ', shown, tr, e, rfl⟩ := hat τ h
      obtain ⟨tr', h1, -⟩ := hr1 j hj τ' shown tr e
      exact ⟨tr', h1⟩
  · simp only [poolOf] at himg
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 himg
    obtain ⟨j, hj, τ', shown, tr0, e, hτ⟩ := hat τ (by rw [hx]; rfl)
    subst hτ
    obtain ⟨tr', h1, hL⟩ := hr1 j hj τ' shown tr0 e
    rw [h1] at htr
    obtain rfl : tr' = tr := Option.some.inj (Option.some.inj htr)
    obtain ⟨τ'', shown'', tr'', e'', -, hp⟩ := hO j hj
    rw [e] at e''
    simp only [Option.some.injEq, Prod.mk.injEq] at e''
    obtain ⟨rfl, rfl, rfl⟩ := e''
    obtain ⟨hrec, him, hz⟩ := hL
    refine ⟨?_, ?_, fun o' ho' => ?_⟩
    · rw [imageOf_rounded t A (sh τ'.val)] at him
      refine him.congr fun m hm => ?_
      simp only [nth, dif_pos hm]
      exact (hsum _ x hx ⟨m, hm⟩).symm
    · cases o with
      | some o0 =>
        simp only [Option.isSome_some, if_true] at hzn; subst hzn
        exact List.eq_nil_of_length_eq_zero hz.1
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, if_false] at hzn; subst hzn
        refine hz.congr fun m hm => ?_
        rw [roundedAt_first t (sh τ'.val) m hm]
    · rw [hrec]
      have h := hp o' ho'
      exact ⟨h.gate, h.coin, h.mq⟩

end Refine.MoulinMajorityFull.Batch
