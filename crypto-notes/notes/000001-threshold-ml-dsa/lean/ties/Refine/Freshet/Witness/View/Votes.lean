import Refine.Freshet.Witness.View.Layout
import Refine.Freshet.Witness.View.Assemble
import Refine.Freshet.Proof.Game.Dealt.Laid
/-! # Both votes of a view, from holdings that are written from true parts -/
noncomputable section
namespace Refine.Freshet.View
open Common Rust Spec Progress Classical Polynomial
open Refine.RangeKeys.Spec (Vals cut pack zeros subVals)

theorem place_lt {T : Table} {M : Bytes} {p : ℕ} (e : T.placeOf M = .ok p) : p < T.terms.views := by
  unfold Table.placeOf Table.place Terms.place at e
  generalize T.terms.viewOf M = r at e
  rcases r with _ | v
  · cases e
  simp only [bind, Except.bind] at e
  split_ifs at e with c
  dsimp only at e
  split_ifs at e
  cases e
  omega
theorem mark_fresh {n p : ℕ} (h : p < n) (v : Bytes) : mark (.replicate n (zeros 64)) p v = .ok ((List.replicate n (zeros 64)).set p v) :=
  if_neg fun c => c.1 (by simp [h])
variable [Lock] {O : Oracles} {T : Table}
/-- The coefficients of the first lock under the multipliers of a digest. -/
def mixed (O : Oracles) {s : Setting} (ψ : Fin 4 → Fin s.t → Fin (s.f + 1) → F) (dig : Bytes) : Fin s.t → Fin (s.f + 1) → F :=
  fun l e => ψ 0 l e + ψ 1 l e * multiplier O dig 0 + ψ 2 l e * multiplier O dig 1
theorem mix_rows {s : Setting} (ψ : Fin 4 → Fin s.t → Fin (s.f + 1) → F) (dig : Bytes) (i : ℕ) :
    mix O (rowFor (ψ 0) i ++ rowFor (ψ 1) i ++ rowFor (ψ 2) i) (s.f + 1) dig = rowFor (mixed O ψ dig) i := by
  rw [Dealt.mix_append O (by exact List.length_ofFn) (by exact List.length_ofFn)]
  refine List.ext_getElem (by simp [rowFor]) fun k h1 h2 => ?_
  have hk : k < s.f + 1 := by simpa using h1
  simp only [rowFor, mixed, List.getElem_map, List.getElem_range, getElem!_pos, List.length_ofFn, hk, List.getElem_ofFn,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem mix_columns (hT : T.Ok) (ψ : Fin 4 → Fin T.s.t → Fin (T.s.f + 1) → F) (dig : Bytes) (i : ℕ) :
    mix O (columnFor T (ψ 0) i ++ columnFor T (ψ 1) i ++ columnFor T (ψ 2) i) T.s.t dig = columnFor T (mixed O ψ dig) i := by
  have l (c) : (columnFor T c i).length = T.s.t := (List.length_map _).trans hT.2.2.1
  rw [Dealt.mix_append O (l _) (l _)]
  refine List.ext_getElem (by simp [l]) fun k h1 h2 => ?_
  have hk : k < T.base.length := by simpa [columnFor] using h2
  simp only [columnFor, lockAt, mixed, List.getElem_map, List.getElem_range, getElem!_pos, List.length_map, hk, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by ring

/-- The steps of a view on the specification. For each challenge c, the shares of the response lie on polynomials with z c at the slots. -/
theorem both_votes (hs : T.s.Ok) (hT : T.Ok) {M : Bytes} {p : ℕ} (hp : T.placeOf M = .ok p) (P : Fin T.s.n → Parts T.s)
    (fit : ∀ i, (P i).Fit) (ψ : Fin 4 → Fin T.s.t → Fin (T.s.f + 1) → F) (rows : ∀ i k, (P i).row p k = rowFor (ψ k) (i + 1))
    (columns : ∀ i k, (P i).column p k = columnFor T (ψ k) (i + 1)) (z : (Fin 256 → ℤ) → Vec 5 Fq)
    (shares : ∀ c, ∃ r : ℕ → Fq[X], (∀ k, (r k).natDegree ≤ T.s.degree) ∧
      (∀ i : Fin (5 * 256), (r (256 * (i.divNat / T.s.slots) + i.modNat)).eval (slot (i.divNat % T.s.slots)) = z c i) ∧
      ∀ i k, ((P i).nonce p + scale c ((P i).key (p / T.terms.span))) k = (r k).eval ((i.val + 1 : ℕ) : Fq))
    {who : List (Fin T.s.n)} (nd : who.Nodup) (hl : who.length = T.s.t) (coins : Bytes) :
    ∃ (h h' h'' : Fin T.s.n → Holding) (u v : Fin T.s.n → Bytes) (r : Rows) (head : Bytes) (c : Claim) (x : Shares) (ch : Challenge),
      (∀ i, load T ((P i).bytes (i + 1)) = .ok (h i) ∧ (h i).notarize O T M = .ok (u i, h' i) ∧
        (h' i).finalize O T M c.accept = .ok (v i, h'' i)) ∧
      who.foldlM (fun r i => r.add T.s (i + 1) (u i)) (Rows.new O T.s T.tab M) = .ok r ∧
      ((r.open O T.s (who.map (·.val + 1))).1.map (·.1)) = some head ∧ readClaim O T.s M head = .ok c ∧
      (∀ i ∈ who, c.body O (i + 1) = statement T.tab ((u i).take 32) M) ∧
      who.foldlM (fun x i => x.add T.s (i + 1) (v i)) (Shares.new O T.s T.tab M) = .ok x ∧ c.accept.challenge O T = .ok ch ∧
      ∀ σ ∈ signed (T.terms.keyFor p) ch (z ch.c + shiftOf ch.entry.shift),
        (x.assemble O T c.accept coins (who.map (·.val + 1))).1 = some (c.salt ++ σ, []) := by
  have hv := place_lt hp
  have hκ : p / T.terms.span < T.terms.count := (Dealt.count_ok hs hT.1.2.2.1).2.2.2 p hv
  have tab : T.tab.length = 64 := (fit ⟨0, by have := hs.1; omega⟩).tab
  let dig := digest O T.tab M
  let fresh := List.replicate T.terms.views (zeros 64)
  let held (first second : List Bytes) (i : Fin T.s.n) : Holding := ⟨i + 1, T.tab, (P i).bytes (i + 1), first, second⟩
  let u (i : Fin T.s.n) := (held fresh fresh i).ballot O T 0 dig (rowFor (mixed O ψ dig) (i + 1)) (columnFor T (mixed O ψ dig) (i + 1))
  have on (a b i) : (held a b i).on T = .ok () := if_pos rfl
  have parts (a b i) := (fit i).parts hv (x := held a b i) rfl
  simp only [rows, columns] at parts
  have first (i) : (held fresh fresh i).notarize O T M = .ok (u i, held (fresh.set p dig) fresh i) := by
    simp only [Holding.notarize, on, hp, (parts _ _ i).1, bind, Except.bind, mix_rows, mix_columns hT]
    rw [mark_fresh hv]; rfl
  obtain ⟨r, hr, rt, got⟩ := fold_ok (f := fun (r : Rows) (i : Fin T.s.n) => r.add T.s (i + 1) (u i))
    (I := fun l r => r.tab = T.tab ∧ Got O T.s (mixed O ψ dig) 0 dig l r.tally) (fun l i r hi ⟨e, g⟩ => by
      obtain ⟨y, a, g'⟩ := g.add hs hT (Nat.zero_le 1) hi (h := held fresh fresh i) rfl []
      rw [List.append_nil] at a
      refine ⟨{ r with tally := y }, ?_, e, g'⟩
      rw [Rows.add, if_neg (by rw [ballot_length, rowFor, List.length_ofFn]; exact not_not.2 rfl), a]; rfl)
    (x := Rows.new O T.s T.tab M) ⟨rfl, got_new _⟩ nd
  obtain ⟨y1, y2, -⟩ := got.opens hs nd hl
  generalize hφ : (r.tally.open O T.s (who.map (·.val + 1))).opened = φ at y1 y2
  let c : Claim := ⟨T.tab, dig, φ, salt O dig φ, M⟩
  obtain ⟨ch, hc, rfl⟩ : ∃ ch, c.accept.challenge O T = .ok ch ∧ ch.place = p :=
    ⟨_, by rw [Opened.challenge, if_neg (by exact not_not.2 rfl), show c.accept.message = M from rfl, hp]; rfl, rfl⟩
  obtain ⟨w, w1, w2, w3⟩ := shares ch.c
  let V (i : Fin T.s.n) : Vals := .ofFn fun k : Fin (T.s.groups * 256) =>
    (pad O dig (i + 1) (lockAt T.s (ψ 3) 0 (i + 1)) T.s.width)[k.val]! + (w k).eval ((i.val + 1 : ℕ) : Fq)
  let v (i : Fin T.s.n) := (held fresh fresh i).ballot O T 1 dig (rowFor (ψ 3) (i + 1)) (columnFor T (ψ 3) (i + 1)) ++ pack (V i)
  have second (i) : (held (fresh.set ch.place dig) fresh i).finalize O T M c.accept =
      .ok (v i, held (fresh.set ch.place dig) (fresh.set ch.place ch.mu) i) := by
    have e (a b) : (held a b i).nonceShare T ch.place + scale ch.c ((held a b i).keyShare T ch.place) =
        fun k => (w k.val).eval ((i.val + 1 : ℕ) : Fq) := by
      rw [Holding.nonceShare, Holding.keyShare, (fit i).nonce_share hv, (fit i).key_share hκ]
      exact funext (w3 i)
    simp only [Holding.finalize, on, hc, (parts _ _ i).2, bind, Except.bind, across_column hs hT, e]
    rw [if_neg (by exact not_not.2 rfl), mark_fresh hv]; rfl
  have wide (i) : (V i).length = T.s.width := List.length_ofFn.trans (Nat.mul_comm ..)
  obtain ⟨x, hx, g⟩ := fold_ok (f := fun (x : Shares) (i : Fin T.s.n) => x.add T.s (i + 1) (v i)) (I := Held O dig T (ψ 3) V)
    (fun l i x hi g => g.add hs hT hi (h := held fresh fresh i) rfl (wide i)) (held_new T.tab M) nd
  refine ⟨held fresh fresh, _, _, u, v, r, T.tab ++ encs φ, c, x, ch,
    fun i => ⟨(fit i).load (mem_parties.2 ⟨by omega, i.isLt⟩), first i, second i⟩, hr, ?_, ?_, fun i _ => ?_, hx, hc,
    g.assemble hs nd hl rfl rfl hc w1 w2 (fun i => ?_) coins⟩
  · simp only [Rows.open, hφ, rt]
    rw [if_neg (List.ne_nil_of_length_pos (by omega))]; rfl
  · rw [readClaim, if_neg (by rw [List.length_append, tab, encs_length, y1]; exact not_not.2 rfl), readElems_ok.2 ⟨y1, by
      rw [cut, List.drop_left' tab, List.take_of_length_le (by rw [encs_length, y1])]⟩, List.take_left' tab]
    rfl
  · simp only [u, Holding.ballot, across_column hs hT, List.append_assoc]
    rw [List.take_left' (by exact List.length_ofFn), Claim.body, y2]
  · have l : (pad O dig (i + 1) (lockAt T.s (ψ 3) 0 (i + 1)) T.s.width).length = T.s.width := by simp [pad, valsG]
    refine List.ext_getElem (by simp [subVals, wide, l]) fun k h1 h2 => ?_
    have hk : k < T.s.width := by simpa using h2
    simp only [subVals, V, List.getElem_zipWith, List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [getElem!_pos _ k (by omega), add_sub_cancel_left]

end Refine.Freshet.View
