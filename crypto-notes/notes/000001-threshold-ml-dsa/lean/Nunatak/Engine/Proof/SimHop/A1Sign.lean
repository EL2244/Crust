import Nunatak.Engine.Proof.SimHop.Rename
/-! # What a step of signing leaves as it is

A step of signing reads no batch record (`parties_batches`). Under a fitting renaming, a step on a listed attempt keeps the
batches, the counts of nonces and attempts, the roles, pieces and rounding of each nonce, each unlisted attempt, and each
unlisted nonce that no signer serves (`parties_framed`). -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {M : EtaMac}

/-- The state of signing with the batch records `b` in place of its own. -/
def setB (st : Protocol.State M) (b : List Protocol.BatchRec) : Protocol.State M := { st with batches := b }
/-- The fields of a nonce record that no step of signing changes: its roles, pieces and rounding. -/
def fixedOf (n : Protocol.NonceRec) : Roles × (Piece → NoncePiece) × Vec 5 (ZMod 8) := (n.roles, n.X, n.g)

/-- The second state of signing keeps, of the first, the batches, the counts of nonces and attempts, the fixed fields of each
nonce, each nonce outside `nn` that no signer serves, and each attempt outside `na`. -/
structure Framed (nn na : List ℕ) (st st' : Protocol.State M) : Prop where
  batches : st'.batches = st.batches
  nonces : st'.nonces.length = st.nonces.length
  attempts : st'.attempts.length = st.attempts.length
  fixed : ∀ k : ℕ, st'.nonces[k]?.map fixedOf = st.nonces[k]?.map fixedOf
  idle : ∀ k ∉ nn, ∀ n, st.nonces[k]? = some n → (∀ i, n.live i = none) → st'.nonces[k]? = some n
  other : ∀ j ∉ na, st'.attempts[j]? = st.attempts[j]?

section
variable {nn na : List ℕ} {st st' st'' : Protocol.State M}

theorem Framed.refl : Framed nn na st st := ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ _ h _ => h, fun _ _ => rfl⟩

theorem Framed.trans (h : Framed nn na st st') (h' : Framed nn na st' st'') : Framed nn na st st'' :=
  ⟨h'.batches.trans h.batches, h'.nonces.trans h.nonces, h'.attempts.trans h.attempts,
    fun k => (h'.fixed k).trans (h.fixed k), fun k hk n e l => h'.idle k hk n (h.idle k hk n e l) l,
    fun j hj => (h'.other j hj).trans (h.other j hj)⟩

theorem endBy_idle {n : Protocol.NonceRec} (h : ∀ i, n.live i = none) (p : Party) : n.endBy p = n := by
  obtain ⟨r, X, g, l, s⟩ := n
  obtain rfl : l = fun _ => none := funext h
  simp [NonceRec.endBy]

theorem framed_endSession (p : Party) : Framed nn na st (st.endSession p) := by
  refine ⟨rfl, by simp [State.endSession], rfl, fun k => ?_, fun k _ n e l => ?_, fun _ _ => rfl⟩
  · simp only [State.endSession, List.getElem?_map, Option.map_map]; rfl
  · simp [State.endSession, e, endBy_idle l]

theorem framed_abort (c : Corruption) (roles : Roles) (i : Signer) : Framed nn na st (st.abort c roles i) := by
  unfold State.abort; split_ifs
  · exact Framed.refl
  · exact framed_endSession _

theorem framed_put {j : ℕ} {t : Protocol.AttemptRec M} {n : Protocol.NonceRec} (hj : j ∈ na) (ht : t.nonce ∈ nn)
    (hn : st.nonces[t.nonce]? = some n) (t' : Protocol.AttemptRec M) (ht' : t'.nonce = t.nonce) {n' : Protocol.NonceRec}
    (hn' : fixedOf n' = fixedOf n) (more : Log) : Framed nn na st (st.put j t' n' more) := by
  refine ⟨rfl, by simp [State.put], by simp [State.put], fun k => ?_, fun k hk m e _ => ?_, fun j' hj' => ?_⟩
  · by_cases e : t.nonce = k
    · subst e
      rw [hn]
      simp [State.put, ht', hn', (List.getElem?_eq_some_iff.1 hn).1]
    · simp [State.put, ht', List.getElem?_set_ne e]
  · have : t.nonce ≠ k := fun h => hk (h ▸ ht)
    simp [State.put, ht', List.getElem?_set_ne this, e]
  · have : j ≠ j' := fun h => hj' (h ▸ hj)
    simp [State.put, List.getElem?_set_ne this]

theorem find_setB (b : List Protocol.BatchRec) (j : ℕ) : (setB st b).find j = st.find j := by cases st; rfl
theorem put_setB (b : List Protocol.BatchRec) (j : ℕ) (t : Protocol.AttemptRec M) (n : Protocol.NonceRec) (more : Log) :
    (setB st b).put j t n more = setB (st.put j t n more) b := by cases st; rfl
theorem abort_setB (b : List Protocol.BatchRec) (c : Corruption) (roles : Roles) (i : Signer) :
    (setB st b).abort c roles i = setB (st.abort c roles i) b := by
  unfold State.abort; split_ifs <;> rfl
end

variable [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- **A step of signing reads no batch record.** -/
theorem parties_batches (x : Protocol.Ask M) (hx : IsStep x) (st : Protocol.State M) (b : List Protocol.BatchRec) :
    Protocol.parties W c a s piece (.inr x) (setB st b) =
      (fun r => (r.1, setB r.2 b)) <$> Protocol.parties W c a s piece (.inr x) st := by
  cases x
  case batch => exact hx.elim
  case nonce => exact hx.elim
  case prepare => exact hx.elim
  case abandon => rfl
  all_goals
    simp only [Protocol.parties, find_setB]
    split
    · rfl
    · simp only [put_setB, abort_setB]
      split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split_ifs) <;>
        simp only [map_bind, map_pure', map_ite']

/-- **What a step on a listed attempt keeps.** -/
theorem parties_framed {nn na : List ℕ} {st : Protocol.State M} (hf : Fits nn na st) {x y : Protocol.Ask M}
    (hy : toIdeal (fun j => na[j]?) x = some y) :
    Leaves (fun r => Framed nn na st r.2) (Protocol.parties W c a s piece (.inr y) st) := by
  cases x
  case batch => simp [toIdeal] at hy
  case nonce => simp [toIdeal] at hy
  case prepare => simp [toIdeal] at hy
  case abandon => simp only [toIdeal, Option.some.injEq] at hy; subst hy; exact leaves_pure (framed_endSession _)
  all_goals
    simp only [toIdeal, Option.map_eq_some_iff] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨t, n, hfd, -, hn, htn, -⟩ := hf.at hj
    have hm := List.mem_of_getElem? hj
    simp only [Protocol.parties, hfd]
    all_goals (repeat' (first | (apply leaves_bind_all; intro) | (refine leaves_pure ?_) | split_ifs | split))
    all_goals (first
      | exact Framed.refl
      | exact framed_abort _ _ _
      | (refine framed_put hm htn hn _ ?_ ?_ _ <;> rfl)
      | (refine (framed_put hm htn hn _ ?_ ?_ _).trans (framed_abort _ _ _) <;> rfl))
end Nunatak.Engine.SimHop
