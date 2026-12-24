import Nunatak.Band.Proof.Outputs.Defs
/-! # Each step of the ideal parties keeps the invariant: tools -/
noncomputable section
namespace Nunatak.Band.Protocol.Outs
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta Challenge)
open LowerBounds.Exact (fixedHash law)

variable {M : Mac}

theorem signer_eq (i : Signer) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem upd_other {α : Type} (f : Signer → α) (v : α) : update f 1 v 0 = f 0 := update_of_ne (by decide) _ _

theorem upd_self {α : Type} (f : Signer → α) (v : α) : update f 0 v 0 = v := update_self _ _ _

section Helpers
variable {H : Bytes → Out} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}

theorem inv_set {st : State M} (hI : InvS H c a s piece st) {j : ℕ} {t t' : AttemptRec M}
    (ht : st.attempts[j]? = some t) (T : Table) {log : Log} (hl : ∀ e ∈ st.log, e ∈ log)
    (h' : AttInv H c a s piece log t') : InvS H c a s piece ⟨T, st.attempts.set j t', log⟩ := by
  intro k u hk
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  by_cases e : k = j
  · subst e
    change (st.attempts.set k t')[k]? = some u at hk
    rw [List.getElem?_set_self hlt] at hk
    cases hk; exact h'
  · change (st.attempts.set j t')[k]? = some u at hk
    rw [List.getElem?_set_ne (Ne.symm e)] at hk
    exact (hI k u hk).mono hl

theorem inv_put {st : State M} (hI : InvS H c a s piece st) {j : ℕ} {t t' : AttemptRec M}
    (ht : st.attempts[j]? = some t) (h' : AttInv H c a s piece st.log t') : InvS H c a s piece (st.put j t') :=
  inv_set hI ht st.table (fun _ h => h) h'

theorem inv_append {st : State M} (hI : InvS H c a s piece st) {t : AttemptRec M}
    (ht : AttInv H c a s piece st.log t) : InvS H c a s piece { st with attempts := st.attempts ++ [t] } := by
  intro k u hk
  change (st.attempts ++ [t])[k]? = some u at hk
  by_cases hlt : k < st.attempts.length
  · rw [List.getElem?_append_left hlt] at hk; exact hI k u hk
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hk
    rcases h : k - st.attempts.length with _ | n
    · rw [h] at hk; simp at hk; subst hk; exact ht
    · rw [h] at hk; simp at hk

theorem grows_set {st : State M} {j : ℕ} {t t' : AttemptRec M} (ht : st.attempts[j]? = some t)
    (hm : ∀ m, t.message 0 = some m → t'.message 0 = some m) (T : Table) {log : Log}
    (hl : ∀ e ∈ st.log, e ∈ log) : Grows st ⟨T, st.attempts.set j t', log⟩ := by
  refine ⟨hl, fun k u hk => ?_⟩
  have hlt : j < st.attempts.length := (List.getElem?_eq_some_iff.1 ht).1
  by_cases e : k = j
  · subst e
    rw [ht] at hk; cases hk
    exact ⟨t', List.getElem?_set_self hlt, hm⟩
  · refine ⟨u, ?_, fun _ h => h⟩
    change (st.attempts.set j t')[k]? = _
    rw [List.getElem?_set_ne (Ne.symm e)]; exact hk

theorem grows_put {st : State M} {j : ℕ} {t t' : AttemptRec M} (ht : st.attempts[j]? = some t)
    (hm : ∀ m, t.message 0 = some m → t'.message 0 = some m) : Grows st (st.put j t') :=
  grows_set ht hm st.table fun _ h => h

theorem grows_append (st : State M) (t : AttemptRec M) : Grows st { st with attempts := st.attempts ++ [t] } :=
  ⟨fun _ h => h, fun _ u e => ⟨u, by
    change (st.attempts ++ [t])[_]? = _
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, fun _ h => h⟩⟩

/-- An attempt that is not settled has seen, banded and judged nothing at the first signer. -/
theorem blank_of {log : Log} {t : AttemptRec M} (h : AttInv H c a s piece log t) (hs : ¬ Settled c t) :
    t.seen 0 = none ∧ t.band 0 = none ∧ t.verdict 0 ≠ some true := by
  have e0 : t.seen 0 = none := by
    cases e : t.seen 0 with
    | none => rfl
    | some p => obtain ⟨ch, ζ⟩ := p; exact absurd (h.seen ch ζ e).1 hs
  refine ⟨e0, ?_, fun ev => ?_⟩
  · cases e : t.band 0 with
    | none => rfl
    | some π => obtain ⟨ch, ζ, _, e', -⟩ := h.band π e; rw [e0] at e'; cases e'
  · obtain ⟨ch, ζ, _, _, _, e', -⟩ := h.verdict ev; rw [e0] at e'; cases e'

theorem AttInv.blank {log : Log} {t : AttemptRec M} (hg : t.g = gOf t.X)
    (hw : t.maskedW1 = highOf a.2 t.X t.u + (t.own 0).1 + (t.own 1).1)
    (hset : ¬ c.At t.roles (roleOf 0) → Settled c t →
      ∃ msg, t.message 0 = some msg ∧ (msg, outOf H c a s piece t msg) ∈ log)
    (h0 : t.seen 0 = none) (h1 : t.band 0 = none) (h2 : t.verdict 0 ≠ some true) : AttInv H c a s piece log t :=
  ⟨hg, hw, hset, fun _ _ e => (by rw [h0] at e; cases e), fun _ e => (by rw [h1] at e; cases e), fun e => absurd e h2⟩

theorem not_settled_fresh {t : AttemptRec M} {i : Signer} (hc : ¬ c.At t.roles (roleOf i)) (hm : t.message i = none) :
    ¬ Settled c t := fun hs => (hs i hc).1 hm

/-- The invariant holds for an attempt that agrees with one that keeps it on all that the invariant reads. -/
theorem AttInv.congr {log : Log} {t t' : AttemptRec M} (h : AttInv H c a s piece log t)
    (e1 : t'.roles = t.roles) (e2 : t'.g = t.g) (e3 : t'.X = t.X) (e4 : t'.u = t.u) (e5 : t'.own = t.own)
    (e6 : t'.maskedW1 = t.maskedW1) (e7 : t'.trueOffsets = t.trueOffsets) (e8 : t'.message = t.message)
    (e9 : t'.seen 0 = t.seen 0) (e10 : t'.topHeard 0 = t.topHeard 0) (e11 : t'.band 0 = t.band 0)
    (e12 : t'.fineHeard 0 = t.fineHeard 0) (e13 : t'.verdict 0 = t.verdict 0) : AttInv H c a s piece log t' := by
  obtain ⟨ro, g, X, u, own, mw, key, tag, tof, me, se, th, ba, fh, ve, sp⟩ := t
  obtain ⟨ro', g', X', u', own', mw', key', tag', tof', me', se', th', ba', fh', ve', sp'⟩ := t'
  simp only at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
  subst e1 e2 e3 e4 e5 e6 e7 e8
  obtain ⟨hg, hw, hset, hseen, hband, hver⟩ := h
  refine ⟨hg, hw, hset, fun ch ζ e => hseen ch ζ (e9.symm.trans e), fun π e => ?_, fun e => ?_⟩
  · obtain ⟨ch, ζ, hh, x1, x2, x3⟩ := hband π (e11.symm.trans e)
    exact ⟨ch, ζ, hh, e9.trans x1, e10.trans x2, x3⟩
  · obtain ⟨ch, ζ, hh, π, f, x1, x2, x3, x4, x5, x6⟩ := hver (e13.symm.trans e)
    exact ⟨ch, ζ, hh, π, f, e9.trans x1, e10.trans x2, e11.trans x3, e12.trans x4, x5, x6⟩

theorem AttInv.stop {log : Log} {t : AttemptRec M} (h : AttInv H c a s piece log t) (i : Signer) :
    AttInv H c a s piece log (t.stop i) :=
  h.congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- On true values that pass the test, the attempt gives a signature. -/
theorem gives_of_accepts {t : AttemptRec M} (hsum : ∑ p, piece p = (modq s.1, modq s.2)) (hg : t.g = gOf t.X)
    (J : Piece) (ζ : Offsets) (msg : Bytes)
    (ok : Accepts (sharedAt a.2 (image a.2 s) piece t (chOf H a s t msg) ζ)
      (topsOf (sentAt a.2 piece t (chOf H a s t msg).2.2 ζ))
      (finesOf (sharedAt a.2 (image a.2 s) piece t (chOf H a s t msg) ζ) (sentAt a.2 piece t (chOf H a s t msg).2.2 ζ))) :
    ∃ σ, Gives H a s piece t J ζ msg σ := by
  obtain ⟨o, ho⟩ : ∃ o, o = settleOut H a.2 s (namedOf piece t J ζ) (t.X J) (t.u J) ζ
      (fixedMu H (.of a (image a.2 s)) msg) := ⟨_, rfl⟩
  have hne : o.2 ≠ none := by
    have eX : update (namedOf piece t J ζ).X (namedOf piece t J ζ).J (t.X J) = t.X := update_eq_self J t.X
    have eu : update (namedOf piece t J ζ).u (namedOf piece t J ζ).J (t.u J) = t.u := update_eq_self J t.u
    subst ho
    unfold settleOut
    dsimp only
    rw [eX, eu]
    unfold chOf at ok
    dsimp only at ok
    generalize fixedMu H (.of a (image a.2 s)) msg = mu at ok ⊢
    generalize cOf H mu (highOf a.2 t.X t.u) = c at ok ⊢
    have ep : (namedOf piece t J ζ).parts a.2 c (highOf a.2 t.X t.u, psi'Of (commit a.2 t.X t.u) c s, psiOf t.X c s) =
        partAt a.2 piece t c := Nunatak.Protocol.complete_eq J _ _ _ (sum_partAt a.2 piece t c s hsum hg).symm
          fun _ _ => rfl
    rw [ep, shownOf_eq]
    dsimp only
    split_ifs with h'
    · simp
    · exact absurd ok h'
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.1 hne
  refine ⟨σ, o.1, ?_⟩
  rw [settle_fixed, ← ho, ← hσ]
end Helpers
end Nunatak.Band.Protocol.Outs
