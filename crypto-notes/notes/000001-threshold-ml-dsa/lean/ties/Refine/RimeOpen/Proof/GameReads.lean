import Refine.RimeOpen.Statement.Game
import Refine.RimeOpen.Proof.GroupBytes
import Refine.RimeOpen.Proof.Wraps
import Refine.Rime.Proof.Unique
import Refine.Rime.Proof.Judged
/-! # The game's readings are unique, and its judge reads what FIPS 204's Verify accepts -/
noncomputable section
namespace Rime.Tie.OpenTie.Code
attribute [local instance] plainForm
open Classical Function Common Rime.Encoding
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n}

theorem reply_unique {i n b} {y y' : Reply (G φ κ)} (a : ReadsReply i n b y) (a' : ReadsReply i n b y') : y = y' := by
  have e : (parties _).map (Reply.listed y) ++ Reply.parcels i y = (parties _).map (Reply.listed y') ++ Reply.parcels i y' := by
    rw [← cuts_flatten (_ ++ Reply.parcels i y), ← cuts_flatten (_ ++ Reply.parcels i y'), reply_lengths a.1.1, reply_lengths a'.1.1,
      ← reply_flatten, ← reply_flatten, a.1.2, a'.1.2]
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have l (j) := map_same e1 (List.mem_finRange j)
  obtain ⟨⟨f, -⟩, z⟩ := a
  obtain ⟨⟨f', -⟩, z'⟩ := a'
  cases y <;> cases y' <;> simp only [Fits] at f f' <;> try omega
  · exact congrArg _ (funext fun j => one_inj (φ := φ) (κ := κ) (l j))
  · exact congrArg _ (funext fun j => signed_inj (l j))
  · refine congrArg₂ _ (funext fun j => three_inj (f.2.1 j) (f'.2.1 j) (l j)) (funext fun j => ?_)
    by_cases c : j ∈ below (G := G φ κ) i
    · obtain ⟨p1, p2⟩ := List.append_inj (map_same e2 c) (by simp)
      exact Prod.ext (inj_B.1 p1) (by rw [← keys_flat (Prod.snd _), p2, keys_flat])
    · exact (z _ _ rfl j c).trans (z' _ _ rfl j c).symm
  · exact congrArg _ (funext fun j => four_inj (f.2 j) (f'.2 j) (l j))
set_option maxRecDepth 20000 in
theorem public_unique {P P' : Public (G φ κ)} (h : ∀ j, Listed j (P.ids j).2.1 (P.ids j).2.2) (h' : ∀ j, Listed j (P'.ids j).2.1 (P'.ids j).2.2)
    (e : publicBytes (wire φ κ) P = publicBytes (wire φ κ) P') : P = P' := by
  obtain ⟨-, a1, a2, a3, a4⟩ := public_parts h rfl
  obtain ⟨-, b1, b2, b3, b4⟩ := public_parts h' e
  obtain ⟨rho, sid, ids, img⟩ := P
  obtain ⟨rho', sid', ids', img'⟩ := P'
  congr
  · exact inj_B.1 (a1.symm.trans b1)
  · exact inj_B.1 (a2.symm.trans b2)
  · funext j
    obtain ⟨p1, p2⟩ := List.append_inj (map_same (a3.symm.trans b3) (List.mem_finRange j)) (by simp)
    obtain ⟨c1, v, c2⟩ := listed_iff.1 (h j)
    obtain ⟨c3, v', c4⟩ := listed_iff.1 (h' j)
    dsimp only at c1 c2 c3 c4 p2
    rw [c2, c4] at p2
    have p3 : v = v' := (inj_B (n := 2592)).1 p2
    exact Prod.ext (inj_B.1 p1) (Prod.ext (c1.trans c3.symm) (c2.trans (p3 ▸ c4.symm)))
  · funext C i
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (mem_pieceSets C)
    exact ZMod.val_injective _ ((a4 m hm i).symm.trans (b4 m hm i))
theorem record_unique {p : Description (G φ κ)} {b y y'} (a : IsRecord p b y) (a' : IsRecord p b y') : y = y' := by
  obtain ⟨c, e, -, a1, a2, a3⟩ := a.parts
  obtain ⟨c', e', -, b1, b2, b3⟩ := a'.parts
  obtain rfl : c = c' := List.append_cancel_left (e.symm.trans e')
  obtain ⟨v, P, s⟩ := y
  obtain ⟨v', P', s'⟩ := y'
  congr
  · exact inj_B.1 (a1.symm.trans b1)
  · exact public_unique (fun j => (a.1 j).1) (fun j => (a'.1 j).1) (a2.symm.trans b2)
  · funext j
    obtain ⟨p1, p2⟩ := List.append_inj' (map_same (a3.symm.trans b3) (List.mem_finRange j)) (by simp)
    obtain ⟨p3, p4⟩ := List.append_inj' p1 (by simp)
    exact Prod.ext (Prod.ext p3 (inj_B.1 p4)) (inj_B.1 p2)
theorem commit_unique (hℓ : ℓ ∈ lines) {hd i b} {y y'} (a : ReadsCommit (φ := φ) (κ := κ) hd i b y) (a' : ReadsCommit hd i b y') : y = y' := by
  have e := a.1.symm.trans a'.1
  simp only [commitRequestBytes, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj (List.append_cancel_left e) (by rw [length_B, length_B])
  have n : ℓ.n ≤ 5 := (by decide : ∀ ℓ ∈ lines, ℓ.n ≤ 5) ℓ hℓ
  have l (T : Finset (Fin ℓ.n)) : setNo T < 256 := (setNo_lt T).trans_le ((Nat.pow_le_pow_right two_pos n).trans (by decide))
  have := congrArg Fin.val (List.cons.inj e2).1
  have := l y.2.1; have := l y'.2.1
  exact Prod.ext (inj_B.1 e1) (Subtype.ext (setNo_injective (by simp only [Fin.val_ofNat] at *; omega)))
theorem ask_unique (hℓ : ℓ ∈ lines) {hd} {S : SignerSet (G φ κ)} {b y y'} (a : ReadsAsk hd S b y) (a' : ReadsAsk hd S b y') : y = y' := by
  have e := a.1.2.symm.trans a'.1.2
  obtain ⟨pick, cms, sum, ctx, msg⟩ := y
  obtain ⟨pick', cms', sum', ctx', msg'⟩ := y'
  simp only [revealRequestBytes, List.append_assoc, List.cons_append] at e
  obtain ⟨e1, e⟩ := List.append_inj (List.append_cancel_left e) (by simp)
  rw [members_eq, members_eq] at e
  obtain ⟨e3, e⟩ := List.append_inj e (by rw [row_length, row_length])
  obtain ⟨e4, e⟩ := List.append_inj e (by rw [wraps_len_t, wraps_len_t])
  obtain ⟨e5, e⟩ := List.cons.inj e
  have l : ctx.length = ctx'.length := by
    have := congrArg Fin.val e5; have : ctx.length < 256 := a.1.1; have : ctx'.length < 256 := a'.1.1; simp only [Fin.val_ofNat] at *; omega
  obtain ⟨rfl, rfl⟩ := List.append_inj e l
  rw [inj_B.1 e1, wraps_inj_t ((by decide : ∀ ℓ ∈ lines, bits ℓ.t ≤ 25) ℓ hℓ) e4, show cms = cms' from funext fun j =>
    if c : j ∈ S.1 then row_same e3 ((mem_listOf ..).2 c) else (a.2 j c).trans (a'.2 j c).symm]
theorem sign_unique {hd} {S : SignerSet (G φ κ)} {i b y y'} (a : ReadsSign hd S i b y) (a' : ReadsSign hd S i b y') : y = y' := by
  have e := a.1.symm.trans a'.1
  simp only [signRequestBytes, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj (List.append_cancel_left e) (by rw [row_length, row_length])
  exact Prod.ext (funext fun j => if c : j ∈ S.1 then row_same e1 ((mem_listOf ..).2 c) else (a.2.1 j c).trans (a'.2.1 j c).symm)
    (funext fun j => if c : j ∈ S.1.erase i then row_same e2 ((mem_listOf ..).2 c) else (a.2.2 j c).trans (a'.2.2 j c).symm)
theorem unique : Unique := fun _ _ hℓ _ _ => ⟨fun _ _ _ a _ a' => reply_unique a a', fun _ _ a _ a' => record_unique a a',
  fun _ _ _ => ⟨fun _ a _ a' => commit_unique hℓ a a', fun _ a _ a' => ask_unique hℓ a a', fun _ a _ a' => sign_unique a a'⟩⟩
open Fips204 Refine.Mldsa Shared.Games in
theorem points_of : Points := by
  intro φ ℓ κ O g ctx msg sig hA acc
  rw [Fips204.verify] at acc
  split at acc
  · cases acc
  rename_i hc
  rw [show integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ msg = format ctx msg by simp [integerToBytes, format]] at acc
  have acc : verifyInternal ml65 (xof O) used g.pk.encode (format ctx msg) sig = some true := by simpa using acc
  obtain ⟨B, hB⟩ : ∃ B, Fips204.expandA ml65 (xof O) used (pkDecode ml65 g.pk.encode).1 = some B := by
    by_contra n
    have := Option.eq_none_iff_forall_ne_some.2 (not_exists.1 n)
    unfold verifyInternal verifyMu at acc; simp only [this] at acc; revert acc; split_ifs <;> (try split) <;> simp
  have hs : (Fips204.sampleInBall ml65 (xof O) used (sigDecode ml65 sig).1).isSome := by
    by_contra n
    have := Option.not_isSome_iff_eq_none.1 n
    unfold verifyInternal verifyMu at acc; simp only [this, hB] at acc; revert acc; split_ifs <;> (try split) <;> simp
  obtain ⟨l, ct, z, h, e, a⟩ := (Fips204.agrees (xof O) used _ _ sig B le_rfl g.pk.length_encode hB hs).1 acc
  have rho : (pkDecode ml65 g.pk.encode).1 = g.rho.bytes := by
    have := (PK.encode_inj (encode_toPK g.pk.length_encode B)).1
    rw [← rho_toPK g.pk.length_encode B]; exact congrArg (fun x : Key => x.bytes) this
  rw [Combine.toPK_encode g.pk ((Combine.matrix_out O _ (rho ▸ hB)).trans hA.symm), still_law (xof O).out () _ (by
    simp only [Common.accepts, Common.verify, recompute, digest]; exact fun _ _ _ _ => trivial)] at a
  have a := (PMF.mem_support_pure_iff ..).1 (a ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  refine ⟨by omega, ?_⟩
  simp only [Common.accepts, Common.verify, recompute, digest, value_bind, value_pure, value_call] at a
  simp only [pointOf, strong_decode l e, Option.elim_some, Common.verify, recompute, digest, value_bind, value_pure, 
    show ∀ y, value (oracle O) () (stockHash y) = (xof O).out y from fun y => by
      funext i; show O.shake256 y (0 + i) = _; rw [Nat.zero_add]; rfl]
  rw [if_pos (of_eq_true a).1]; rfl
end Rime.Tie.OpenTie.Code
