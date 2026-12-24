import Refine.Chain.Witness.Vectors.Model
import Refine.Chain.Witness.Vectors.Run.Hashes
import Refine.Chain.Witness.Vectors.Run.Final9
import Refine.Chain.Witness.Vectors.Run.Attest9
import Refine.Chain.Witness.Vectors.Run.Final10
import Refine.Chain.Witness.Vectors.Run.Changed
import Refine.Chain.Witness.Vectors.Run.Moved
import Refine.Chain.Witness.Vectors.Run.Attest10
import Refine.Chain.Witness.Vectors.Run.Skip
import Refine.Chain.Witness.Vectors.Run.Others
/-! # The walk and the planted changes -/
namespace Refine.Chain.Witness.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_core Refine.Chain
open Fips204 (Bytes part)
open _root_.Consensus (Term Cert Signs ascii be)
set_option maxRecDepth 100000

attribute [local instance] realExt

theorem bump_length (i : ℕ) (x : Bytes) : (bump i x).length = x.length := List.length_modify ..
theorem lengths : (id0.length = 48 ∧ id1.length = 48 ∧ id2.length = 48 ∧ id3.length = 48 ∧ id4.length = 48 ∧ id5.length = 48) ∧
    (keyA0.length = 1952 ∧ keyA1.length = 1952 ∧ keyA2.length = 1952 ∧ keyA3.length = 1952) ∧
    (keyB2.length = 1952 ∧ keyB3.length = 1952 ∧ keyB4.length = 1952 ∧ keyB5.length = 1952) ∧
    (final9By0.length = 3309 ∧ final9By2.length = 3309 ∧ final9By3.length = 3309) ∧
    (attest9By0.length = 3309 ∧ attest9By1.length = 3309 ∧ attest9By2.length = 3309) ∧
    (final10By3.length = 3309 ∧ final10By4.length = 3309 ∧ final10By5.length = 3309) ∧
    (attest10By3.length = 3309 ∧ attest10By4.length = 3309 ∧ skip11By2.length = 3309 ∧ skip12By2.length = 3309) ∧
    (stray0.length = 3309 ∧ stray1.length = 3309 ∧ stray2.length = 3309 ∧ strayClaim0.length = 3309 ∧
      strayClaim2.length = 3309) ∧
    header0.length = 200 ∧ header9.length = 200 ∧ header10.length = 200 :=
  ⟨⟨hex_length .., hex_length .., hex_length .., hex_length .., hex_length .., hex_length ..⟩,
    ⟨hex_length .., hex_length .., hex_length .., hex_length ..⟩, ⟨hex_length .., hex_length .., hex_length .., hex_length ..⟩,
    ⟨hex_length .., hex_length .., hex_length ..⟩, ⟨hex_length .., hex_length .., hex_length ..⟩,
    ⟨hex_length .., hex_length .., hex_length ..⟩, ⟨hex_length .., hex_length .., hex_length .., hex_length ..⟩,
    ⟨hex_length .., hex_length .., hex_length .., hex_length .., hex_length ..⟩, hex_length .., hex_length .., hex_length ..⟩
theorem lenA : committeeA.length ≤ 10000 := by simp [committeeA, lengths]
theorem lenB : committeeB.length ≤ 10000 := by simp [committeeB, lengths]
theorem fits {count l c} (h : Listed 4 count l c) (hc : count ≤ 3) : l.length ≤ 10000 := by
  have := (Coding.listed_shape h).2.1; omega

theorem heads : ascii "simplex-lists/header" ≠ [] := by decide
theorem seats : ascii "simplex-lists/committee" ≠ [] := by decide
def zero : Bytes := List.replicate 48 0

/-! ## The lists -/

theorem three (m : Fin 256) (i j k : ℕ) (x y z : Bytes) (hb : bitmap 4 [i, j, k] = [m] := by decide)
    (hp : [i, j, k].Pairwise (· < ·) := by decide) (h4 : ∀ t ∈ [i, j, k], t < 4 := by decide)
    (hx : ∀ s ∈ [x, y, z], s.length = 3309 := by simp [lengths, bump_length]) :
    Listed 4 3 (listOf m [x, y, z]) [(i, x), (j, y), (k, z)] := listed [(i, x), (j, y), (k, z)] m hb hp h4 hx
theorem listFinal9 : Listed 4 3 final9 [(0, final9By0), (2, final9By2), (3, final9By3)] := three ..
theorem listAttest9 : Listed 4 3 attest9 [(0, attest9By0), (1, attest9By1), (2, attest9By2)] := three ..
theorem listFinal10 : Listed 4 3 final10 [(1, final10By3), (2, final10By4), (3, final10By5)] := three ..
theorem listTwo : Listed 4 2 (listOf 0x03 [attest9By0, attest9By1]) [(0, attest9By0), (1, attest9By1)] :=
  listed [(0, attest9By0), (1, attest9By1)] _ (by decide) (by decide) (by decide) (by simp [lengths])
theorem listTen {x : Bytes} (h : x.length = 3309) : Listed 4 2 (listOf 0x06 [attest10By3, x]) [(1, attest10By3), (2, x)] :=
  listed [(1, attest10By3), (2, x)] _ (show bitmap 4 [1, 2] = _ by decide) (show [1, 2].Pairwise _ by decide)
    (show ∀ i ∈ [1, 2], _ by decide) (by simp [lengths, h])

variable {T : Term}
abbrev InA (T : Term) : Prop := Seats T digest0 [keyA0, keyA1, keyA2, keyA3]
abbrev InB (T : Term) : Prop := Seats T digest9 [keyB2, keyB3, keyB4, keyB5]

theorem goodFinal9 (h : InA T) : Good T 3 vote9 final9 := good listFinal9 (by
  simp only [List.forall_mem_cons, h.signs rfl vote9By0, h.signs rfl vote9By2, h.signs rfl vote9By3]; simp)
theorem goodAttest9 (h : InA T) : Good T 3 claim9 attest9 := good listAttest9 (by
  simp only [List.forall_mem_cons, h.signs rfl claim9By0, h.signs rfl claim9By1, h.signs rfl claim9By2]; simp)
theorem goodTwo (h : InA T) : Good T 2 claim9 (listOf 0x03 [attest9By0, attest9By1]) := good listTwo (by
  simp only [List.forall_mem_cons, h.signs rfl claim9By0, h.signs rfl claim9By1]; simp)
theorem goodFinal10 (h : InB T) : Good T 3 vote10 final10 := good listFinal10 (by
  simp only [List.forall_mem_cons, h.signs rfl vote10By3, h.signs rfl vote10By4, h.signs rfl vote10By5]; simp)
theorem goodTen (h : InB T) : Good T 2 claim10 attest10 := good (listTen (by simp [lengths])) (by
  simp only [List.forall_mem_cons, h.signs rfl claim10By3, h.signs rfl claim10By4]; simp)
/-- A list of three passes only with 9,930 bytes, the count 4, no bit set from place 4 on and three bits set below. -/
theorem shape {s l} (h : Good T 3 s l) :
    l.length = 9930 ∧ l.take 2 = [0, 4] ∧ (∀ i, 4 ≤ i → i < 8 → Coding.bitAt l i = false) ∧ (Coding.seats 4 l).length = 3 := by
  obtain ⟨_, h, -⟩ := h
  obtain ⟨-, h1, h2, h3, h4⟩ := Coding.listed_shape h
  exact ⟨h1, h2.symm, h3, h4⟩

/-! ## The run -/

theorem walked : ∃ a b c, Walked a b c ∧ Refuses a b c ∧ Also a b := by
  obtain ⟨h0, r0, e0⟩ := read_ok header0 (by simp [lengths])
  obtain ⟨h9, r9, e9⟩ := read_ok header9 (by simp [lengths])
  obtain ⟨h10, r10, e10⟩ := read_ok header10 (by simp [lengths])
  obtain ⟨h9', r9', e9'⟩ := read_ok (bump 199 header9) (by simp [lengths, bump_length])
  have i0 : Is (toHeader h0) 0 zero (part header0 104 48) digest0 :=
    is_of e0 (by decide +kernel) (by decide +kernel) rfl (labelled_of heads hash0)
  have i9 : Is (toHeader h9) 9 digest0 digestB digest9 :=
    is_of e9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (labelled_of heads hash9)
  have i10 : Is (toHeader h10) 10 digest9 zero digest10 :=
    is_of e10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (labelled_of heads hash10)
  have i9' : Is (toHeader h9') 9 digest0 digestB _ :=
    is_of e9' (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  have n0 : h0.height.val = 0 := congrArg Fin.val i0.height
  have n9 : h9.height.val = 9 := congrArg Fin.val i9.height
  have n10 : h10.height.val = 10 := congrArg Fin.val i10.height
  have dA := labelled_of seats hashA
  have dB := labelled_of seats hashB
  have AB : part header0 104 48 ≠ digestB := by decide +kernel
  have d09 : digest0 ≠ digest9 := by decide +kernel
  have t9 : digestB ≠ List.replicate 48 0 := by decide +kernel
  obtain ⟨nA, sA⟩ := names i0 (by decide +kernel) rfl dA (by simp [lengths]) (by simp [lengths]) (by decide +kernel)
  obtain ⟨nB, sB⟩ := names i9 t9 rfl dB (by simp [lengths]) (by simp [lengths]) (by decide +kernel)
  obtain ⟨a, ra, KA, eA, ha⟩ := start_some r0 lenA nA
  have A := sA KA eA ha.2.2.2.2.2.2
  have qA : _root_.Consensus.quorum (Term.size ⟨toHeader h0, KA⟩) = 3 := by rw [A.2.2]; rfl
  have fin9 := (finalizes_iff A i9 12 11).2 ⟨rfl, goodFinal9 A⟩
  have att9 := (attests_iff A i9).2 ⟨by omega, le_rfl, rfl, goodAttest9 A⟩
  obtain ⟨b, rb, KB, eB, hb⟩ := turn_true ha r9 (fits listAttest9 le_rfl) lenB ⟨qA ▸ att9, nB⟩
  have B := sB KB eB hb.2.2.2.2.2.2
  have fin10 := (finalizes_iff B i10 1 0).2 ⟨rfl, goodFinal10 B⟩
  obtain ⟨c, rc, hc⟩ := step_true hb r10 (fits listFinal10 le_rfl) 1#u64 0#u64
    ⟨fin10, by omega, fun z => (turn_iff i10).1 z rfl⟩
  have at_ {c T top n d keys} (h : InTerm S c 10 T top) (e : top = n) (hT : Seats T d keys) : At c n d :=
    ⟨h.2.2.1.trans e, (congrArg Subtype.val h.2.2.2.1).trans hT.1⟩
  have no {x y l n d k g} {v u : U64} (r : read x = ok y) (i : Is (toHeader y) n d k g) (hl : l.length ≤ 10000)
      (h : ¬ Good ⟨toHeader h0, KA⟩ 3 (.finalize ⟨.ofNat _ (n / 10), num v, num u, g⟩) l) : finalized a x v u l = ok false :=
    finalized_eq ha r hl v u false ⟨nofun, fun z => absurd ((finalizes_iff A i _ _).1 z).2 h⟩
  have not {l K} (hl : l.length ≤ 10000) (hK : K.length ≤ 10000) (h : ¬ Good ⟨toHeader h0, KA⟩ 3 claim9 l) :
      turn a header9 l K = ok (false, a) :=
    turn_false ha r9 hl hK fun z => h ((attests_iff A i9).1 (qA ▸ z.1)).2.2.2
  have off {j s key sig} (hk : [keyA0, keyA1, keyA2, keyA3][j]? = some key)
      (e : Fips204.Witness.verifies Fips204.ml65 key (signed digest0 j s) sig [] false = true) :
      ¬ Signs S ⟨toHeader h0, KA⟩ j s sig := fun z => nomatch (A.signs hk e).1 z
  have l1 := three 0x0d 0 2 3 final9By0 final9By2 (bump 100 final9By3)
  have l2 := three 0x0b 0 1 3 final9By0 final9By2 final9By3
  have l3 := three 0x07 0 1 2 attest9By0 attest9By1 (bump 100 attest9By2)
  have l5 := three 0x0d 0 2 3 (bump 100 final9By0) final9By2 final9By3
  have l6 := three 0x0e 1 2 3 final10By3 final10By4 (bump 100 final10By5)
  have m9 (m) : (listOf m [final9By0, final9By2, final9By3]).length ≤ 10000 := by simp [listOf, lengths]
  have f9 := fits listFinal9 le_rfl
  have a9 := fits listAttest9 le_rfl
  have f10 := fits listFinal10 le_rfl
  refine ⟨a, b, c, ⟨⟨ra, at_ ha n0 A⟩, finalized_eq ha r9 f9 _ _ _ (iff_of_true rfl fin9),
    attested_eq ha r9 (fits listTwo (by omega)) _ _
      (iff_of_true rfl ((attests_iff A i9).2 ⟨by decide, by decide, rfl, goodTwo A⟩)),
    ⟨rb, at_ hb n9 B⟩, rc, at_ hc n10 B⟩, ?_, ?_⟩
  swap
  · have l4 := listTen (x := bump 100 attest10By4) (by simp [lengths, bump_length])
    obtain ⟨c', rc', hc'⟩ := told_true hb r10 (l := attest10) (fits (listTen (by simp [lengths])) (by omega)) 2#usize
      ⟨(attests_iff B i10).2 ⟨by decide, by decide, rfl, goodTen B⟩, by omega, fun z => (turn_iff i10).1 z rfl⟩
    have s11 : skip11By2.length ≤ 10000 := by simp [lengths]
    have s12 : skip12By2.length ≤ 10000 := by simp [lengths]
    have s2 : final9By2.length ≤ 10000 := by simp [lengths]
    exact {
      climbs := ⟨c', rc', at_ hc' n10 B⟩
      one := told_false hb r10 (by simp [listOf, lengths]) _ fun z => absurd ((attests_iff B i10).1 z.1).1 (by decide)
      changed := told_false hb r10 (fits l4 (by omega)) _ fun z => bad l4 (.tail _ (.head _))
        (fun w => nomatch (B.signs rfl otherClaim10).1 w) ((attests_iff B i10).1 z.1).2.2.2
      turn := told_false ha r9 a9 _ fun z => z.2.2 ((turn_iff i9).2 t9)
      caught := accuses_eq ha _ _ s12 s2 _ (iff_of_true rfl
        ⟨⟨0, rfl, rfl, rfl⟩, (A.signs rfl skip12).2 rfl, (A.signs rfl vote9By2).2 rfl⟩)
      apart := accuses_eq ha _ _ s11 s2 false ⟨nofun, fun ⟨⟨_, z⟩, _⟩ => absurd z.2.2 (by decide)⟩
      moved := accuses_eq ha _ _ s11 s2 false ⟨nofun, fun z => absurd z.2.1 (off rfl movedSkip)⟩
      byte := accuses_eq ha _ _ ((bump_length ..).trans_le s12) s2 false ⟨nofun, fun z => absurd z.2.1 (off rfl otherSkip)⟩
      second := accuses_eq ha _ _ s12 ((bump_length ..).trans_le s2) false
        ⟨nofun, fun z => absurd z.2.2 (off rfl otherSecond)⟩
      again := repeats_false ha _ s2
      member := accuses_eq ha _ _ s12 s2 false ⟨nofun, fun z => absurd z.2.2 (off rfl otherMember)⟩
      outside := accuses_eq ha _ _ s12 s2 false ⟨nofun, fun ⟨_, ⟨_, z, _⟩, _⟩ =>
        nomatch (List.getElem?_eq_none A.2.2.le).symm.trans z⟩ }
  exact {
    committee := start_none r0 lenB (not_names i0 (dB ▸ AB.symm))
    key := start_none r0 ((bump_length ..).trans_le lenA) (not_names i0 (of_decide_eq_true ((labelledT_eq seats ..).symm.trans hashA')))
    longer := start_none r0 (by simp [committeeA, lengths])
      (not_names i0 (of_decide_eq_true ((labelledT_eq seats ..).symm.trans hashA'')))
    plain := start_none r10 lenA fun ⟨_, _, z⟩ => (turn_iff i10).1 z.1 rfl
    view := no r9 i9 f9 (bad listFinal9 List.mem_cons_self (off rfl otherView))
    parent := no r9 i9 f9 (bad listFinal9 List.mem_cons_self (off rfl otherParent))
    first := no r9 i9 (fits l5 le_rfl) (bad l5 List.mem_cons_self (off rfl otherFirst))
    nobody := no r9 i9 (m9 _) fun z => absurd (shape z).2.2.2 (by decide +kernel)
    fewer := no r9 i9 (m9 _) fun z => absurd (shape z).2.2.2 (by decide +kernel)
    beyond := no r9 i9 (m9 _) fun z => absurd ((shape z).2.2.1 4 le_rfl (by omega)) (by decide +kernel)
    padded := no r9 i9 (m9 _) fun z => absurd ((shape z).2.2.1 4 le_rfl (by omega)) (by decide +kernel)
    high := no r9 i9 (m9 _) fun z => absurd ((shape z).2.2.1 7 (by omega) (by omega)) (by decide +kernel)
    all := no r9 i9 (m9 _) fun z => absurd (shape z).2.2.2 (by decide +kernel)
    size := no r9 i9 ((bump_length ..).trans_le f9) fun z => absurd (shape z).2.1 (by decide +kernel)
    trailing := no r9 i9 (by simp [final9, listOf, lengths]) fun z => absurd (shape z).1 (by simp [final9, listOf, lengths])
    unsigned := not (by simp [listOf, lengths]) lenB fun z => absurd (shape z).2.2.2 (by decide +kernel)
    thin := not (by simp [listOf, lengths]) lenB fun z => absurd (shape z).1 (by simp [listOf, lengths])
    stray := step_false ha r10 (by simp [listOf, lengths]) _ _ fun z => d09 ((finalizes_iff A i10 _ _).1 z.1).1.symm
    strayed := attested_eq ha r10 (by simp [listOf, lengths]) _ false
      ⟨nofun, fun z => absurd ((attests_iff A i10).1 z).2.2.1.symm d09⟩
    later := step_false hb r10 (fits l6 le_rfl) _ _ fun z => bad l6 (.tail _ (.tail _ (.head _)))
      (fun w => nomatch (B.signs rfl otherLater).1 w) ((finalizes_iff B i10 _ _).1 z.1).2
    body := no r9' i9' f9 (bad listFinal9 List.mem_cons_self (off rfl ((labelledT_eq heads ..).symm.trans otherBody)))
    vote := no r9 i9 (fits l1 le_rfl) (bad l1 (.tail _ (.tail _ (.head _))) (off rfl otherVote))
    member := no r9 i9 (fits l2 le_rfl) (bad l2 (.tail _ (.head _)) (off rfl otherMember))
    short := no r9 i9 (by simp [listOf, lengths]) fun z => absurd (shape z).1 (by simp [listOf, lengths])
    few := attested_eq ha r9 (by simp [listOf, lengths]) _ false ⟨nofun, fun z => absurd ((attests_iff A i9).1 z).1 (by decide)⟩
    claims := no r9 i9 a9 (bad listAttest9 List.mem_cons_self (off rfl claimAsVote))
    votes := not f9 lenB (bad listFinal9 List.mem_cons_self (off rfl voteAsClaim))
    claim := not (fits l3 le_rfl) lenB (bad l3 (.tail _ (.tail _ (.head _))) (off rfl otherClaim))
    next := turn_false ha r9 a9 lenA fun z => not_names i9 (dA ▸ AB) z.2
    climb := step_false ha r9 f9 _ _ fun z => z.2.2 ((turn_iff i9).2 t9)
    early := step_false ha r10 f10 _ _ fun z => d09 ((finalizes_iff A i10 _ _).1 z.1).1.symm
    late := finalized_eq hb r9 f9 _ _ false ⟨nofun, fun z => absurd ((finalizes_iff B i9 _ _).1 z).1 d09⟩
    twice := step_false hc r10 f10 _ _ fun z => lt_irrefl _ z.2.1 }

theorem pinned_holds : Pinned := by
  have names : ascii "simplex-lists/identity" ≠ [] := by decide
  refine ⟨shake_of shakeA, shake_of shakeFinal9, shake_of shakeAttest9, shake_of shakeSkip, labelled_of seats hashB,
    labelled_of heads hash0, labelled_of heads hash9, labelled_of heads hash10, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_⟩
  simp only [List.map_cons, List.map_nil, labelled_of names name0, labelled_of names name1, labelled_of names name2,
    labelled_of names name3, labelled_of names name4, labelled_of names name5]

end Refine.Chain.Witness.Vectors
