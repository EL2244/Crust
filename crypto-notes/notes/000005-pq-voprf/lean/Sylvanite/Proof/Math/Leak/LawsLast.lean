import Sylvanite.Proof.Math.Leak.Laws
/-! Direct evaluation and its last query, with the leakage of the code. -/
namespace Sylvanite.Final
open Function (partialInv)
open Suite Seeding Bridge Consts Hash Params _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

namespace Setting
variable {T : Setting C N} {L : N.Shows} {H : ∀ q, TR C N q}

/-- What `afterTag` returns. -/
noncomputable def tagged (T : Setting C N) (H : ∀ q, TR C N q) (kid : Digest) (t : Bytes) (n : ℕ)
    (l : Words) : Leak.Shown × Bool :=
  match partialInv T.W.tag t with
  | some t' =>
    let r := zf H (.inl (.inl (.ht kid t')))
    let ok := (C.hashes.toH r).isSome && n < 65535
    ((0, Leak.tagShown r ++ if ok then l else []), ok)
  | none => ((0, []), false)

theorem afterTag_gives (kid : Digest) (t n l) :
    Gives H (Leak.afterTag T.W (kref C kid) t n l) (T.tagged H kid t n l) := by
  unfold Leak.afterTag tagged
  rw [Function.partialInv_left kref_inj]
  cases partialInv T.W.tag t with
  | none => rfl
  | some t' => exact gives_map _ (gives_liftR (eval_induced ..))

theorem input_none {x : Bytes} : partialInv T.W.input x = none ↔ 65535 ≤ x.length := by
  rw [partialInv_none]
  exact ⟨fun h => not_lt.1 fun c => h ⟨⟨x, c⟩, rfl⟩, fun h ⟨y, e⟩ => (e ▸ h).not_gt y.2⟩

theorem evaluate_leak (sk t x) : ∃ l, Gives H ((T.SL L).evaluate sk t x) (l, T.valOf H sk.1 t x) ∧
    ((T.tagged H sk.1.kid t x.length [[0], [0]]).2 = (T.valOf H sk.1 t x).isSome →
      (T.tagged H sk.1.kid t x.length [[0], [0]]).1 = l) := by
  classical
  suffices ∃ l o, Gives (zf H) (Leak.evaluate T.W sk.1 t x) (l, o) ∧
      o.map encD = T.valOf H sk.1 t x ∧ ((T.tagged H sk.1.kid t x.length [[0], [0]]).2 = o.isSome →
      (T.tagged H sk.1.kid t x.length [[0], [0]]).1 = l) by
    obtain ⟨l, o, g, e, h⟩ := this
    exact ⟨l, e ▸ gives_map _ (gives_liftR g), fun c => h (by rw [c, ← e, Option.isSome_map])⟩
  unfold Leak.evaluate tagged valOf pointOf
  cases partialInv T.W.tag t with
  | none => exact ⟨_, _, rfl, rfl, fun _ => rfl⟩
  | some t' =>
    simp only [Gives, eval_induced, eval_bind, eval_hash, PMF.pure_bind, symAt, Option.bind_some]
    rw [show induced (zf H) (.inl (.ht sk.1.kid t')) = zf H (.inl (.inl (.ht sk.1.kid t'))) from rfl]
    erw [show ∀ r, (C.suite N).H.toH r = C.hashes.toH r from fun _ => rfl]
    cases C.hashes.toH (zf H (.inl (.inl (.ht sk.1.kid t')))) with
    | none => exact ⟨_, _, rfl, by cases partialInv T.W.input x <;> rfl, fun _ => by simp⟩
    | some h =>
      cases hx : partialInv T.W.input x with
      | none => exact ⟨_, _, rfl, rfl, fun _ => by simp [not_lt.2 (input_none.1 hx)]⟩
      | some x' =>
        have hl : x.length < 65535 := not_le.1 fun c => by simp [input_none.2 c] at hx
        simp only [eval_bind, eval_hash, PMF.pure_bind, Option.bind_some]
        simp only [Option.isSome_some, hl, decide_true, Bool.and_self, if_true]
        split_ifs with c1 c2
        · exact ⟨_, _, rfl, by erw [Option.bind_some, if_pos (.inl c1)]; rfl, fun e => by cases e⟩
        · exact ⟨_, _, rfl, by erw [Option.bind_some, if_pos (.inr c2)]; rfl, fun e => by cases e⟩
        · exact ⟨_, _, (eval_map ..).trans (PMF.pure_map ..),
            by erw [Option.bind_some, if_neg (not_or.2 ⟨c1, c2⟩)]; rfl, fun _ => rfl⟩

theorem exists_encD {y : Bytes} (h : y.length = num(digestBytes)) : ∃ d, encD d = y := by
  let f : Digest → List.Vector Byte num(digestBytes) := fun d => ⟨encD d, length_encD d⟩
  have : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun _ _ e => encD_injective (congrArg Subtype.val e), by
      have b (n) : Fintype.card (BitVec n) = 2 ^ n :=
        (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)
      simp only [card_vector, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [show Fintype.card Word = _ from b 64, show Fintype.card Byte = _ from b 8, ← pow_mul,
        ← pow_mul]⟩
  obtain ⟨d, e⟩ := this.2 ⟨y, h⟩
  exact ⟨d, congrArg Subtype.val e⟩

theorem encD_none {y : Bytes} : partialInv encD y = none ↔ y.length ≠ num(digestBytes) := by
  rw [partialInv_none]
  refine ⟨fun h c => h ?_, fun h ⟨d, e⟩ => h (e ▸ length_encD d)⟩
  exact exists_encD c

theorem verify_leak (sk t x y) : Gives H ((T.SL L).verify sk t x y)
    (if y.length = num(digestBytes) ∧ x.length < 65535 then (T.tagged H sk.1.kid t x.length
      (Words.bit (¬ decide (T.valOf H sk.1 t x = some y)))).1 else (0, []),
      decide (T.valOf H sk.1 t x = some y)) := by
  classical
  have w : Gives (zf H) _ _ := T.wPrf_gives (zf H) sk.1.kid sk.1.coins.k t x
  have v : ∀ o, Gives (zf H) ((C.seeding N).wPrf T.W sk.1.kid sk.1.coins.k t x) o →
      o.map encD = T.valOf H sk.1 t x := fun o g => by
    cases eq_of_pure (g.symm.trans w); exact Option.map_map ..
  refine gives_liftR ?_
  show Gives _ (Leak.verify T.W sk.1 t x y) _
  unfold Leak.verify tagged
  cases ht : partialInv T.W.tag t with
  | none => simp [Gives, valOf, pointOf, ht]
  | some t' =>
  cases hx : partialInv T.W.input x with
  | none => simp [Gives, valOf, pointOf, ht, hx, not_lt.2 (input_none.1 hx)]
  | some x' =>
  have hl : x.length < 65535 := not_le.1 fun c => by simp [input_none.2 c] at hx
  cases hy : partialInv encD y with
  | none =>
    have : T.valOf H sk.1 t x ≠ some y := fun e => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact encD_none.1 hy (length_encD _)
    simp [Gives, encD_none.1 hy, this]
  | some d =>
  have h48 : y.length = num(digestBytes) := by_contra fun c => by simp [encD_none.2 c] at hy
  simp only [Gives, eval_induced, eval_bind, eval_hash, PMF.pure_bind, h48, hl, and_self, if_true]
  rw [show induced (zf H) (.inl (.ht sk.1.kid t')) = zf H (.inl (.inl (.ht sk.1.kid t'))) from rfl]
  cases hh : C.hashes.toH (zf H (.inl (.inl (.ht sk.1.kid t')))) with
  | none =>
    have : T.valOf H sk.1 t x = none := by
      simp only [valOf, pointOf, ht, hx, symAt, Option.bind_some]
      erw [hh]; rfl
    simp [this]
  | some h =>
    simp only [eval_bind]
    rw [w, PMF.pure_bind, v _ w]
    simp [Words.bit]
    congr

theorem verifies_leak : (T.SL L).Verifies H := fun sk t x y => by
  obtain ⟨l, g, -⟩ := evaluate_leak (L := L) (H := H) sk t x
  rw [g, verify_leak, PMF.pure_map, PMF.pure_map]

theorem lastLaws_leak (hH : T.Ok H) : (T.SL L).LastLaws (T.LL L) H where
  name ref := ⟨ref, rfl⟩
  point sk t x := by
    obtain ⟨o, h1, h2, l₀, l₀', ok, h3, h4, h5, -⟩ := (lastLaws hH).point sk t x
    have e := (Prod.mk.inj (eq_of_pure (h3.symm.trans (evaluate₀ sk t x)))).2
    have i : (T.valOf H sk.1 t x).isSome = o.isSome := by rw [← e, Option.isSome_map]
    obtain ⟨l, g, hl⟩ := evaluate_leak (L := L) (H := H) sk t x
    refine ⟨o, h1, h2, l, _, _, e ▸ g, afterTag_gives sk.1.kid t x.length _, fun ho => ?_,
      fun c => hl (c.trans i.symm), fun y => ⟨_, e ▸ verify_leak sk t x y, fun _ => ?_⟩⟩
    · have := (Prod.mk.inj (eq_of_pure (h4.symm.trans (permit_gives sk.1.kid t x.length)))).2
      have := this ▸ h5 ho
      cases ht : partialInv T.W.tag t with
      | none => simp [ht] at this
      | some t' => simp [tagged, ht, and_comm] at this ⊢; exact this
    · dsimp only [LL, Leak.lastT]
      split_ifs
      · exact e ▸ gives_map _ (afterTag_gives sk.1.kid t x.length _)
      · rfl

theorem startLaw_leak (hL : L.Ok) (h0 : 0 < P.blindTries) :
    (T.SL L).StartLaw (T.LL L) (T.XL L) H := fun ck t lens l ⟨req, st⟩ h => by
  obtain ⟨t', r, z, ht, hn, hl, hd, -, -⟩ := of_start (start_may hL h0 h)
  obtain ⟨hv, -, hh, -⟩ := dummyFacts hd
  refine ⟨hn, fun n m => ⟨_, (afterTag_gives ck.kid t n _).trans (congrArg _ (Prod.ext rfl ?_))⟩⟩
  simp only [tagged, ht, hl n m, decide_true, Bool.and_true]
  exact Option.isSome_iff_exists.2 ⟨hv, hh⟩

end Setting
end Sylvanite.Final
