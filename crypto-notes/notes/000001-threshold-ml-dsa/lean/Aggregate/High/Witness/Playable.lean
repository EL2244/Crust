import Aggregate.Built.Witness.Playable
import Aggregate.High.Proof.Games
import Aggregate.More.Witness
open Aggregate.Iop.Fields Aggregate.Iop.Keccak Aggregate.Iop.KeyLists

/-! # Controls for the scheme near category 3 -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Iop Aggregate.Reader Fips204 Digest.Family
open Aggregate.Iop.Fields (K)

/-- A published key is taken by registration, and digits in range unpack to a valid signature under it. At matrices of
zeros, where the bounds give nothing, a submission on that key and the empty message is admitted and meets the relation.
The two parts share the key alone. -/
def Playable : Prop := ∃ pk M X, InRange (shown 1024) X ∧ ∀ E b,
  (∀ F, Valid (mldsa65 real b) pk M ((form F E b).unpack pk M X)) ∧
  ∃ F T lists o w, (form F E b).admitted T lists o ∧ Relation F (o.claim F T) w ∧ (pk, []) ∈ (form F E b).asserts o

theorem some_pair : ∃ x : source.X, (source.read x).isSome := by
  have gen (n : ℕ) : ((List.ofFn fun _ : Fin n => (0 : Fin (2 ^ 48)).val % 2 ^ 46).filter (· < Digest.P)).length = n := by
    rw [List.ofFn_const, List.filter_replicate_of_pos (by decide), List.length_replicate]
  have some (n m : ℕ) (h : m ≤ n) : (valuesOf m fun _ : Fin n => 0).isSome := by
    rw [valuesOf, if_neg (by rw [keptIn, gen]; omega), Option.isSome_some]
  have read (x : Draws 8600) : (source.read x).isSome = (valuesOf 8192 x).isSome := by
    simp only [source, Streams.pairs, Option.isSome_map]
  exact ⟨_, (read _).trans (some 8600 8192 (by norm_num))⟩

/-- At matrices of zeros each statement has a witness. -/
theorem zero_witness (y : More.Pinned) (hy : y ∈ More.highs) (st : List K) :
    ∃ W, (y.system 0 (fun _ _ _ _ => 0) st).sys.Witness W := by
  obtain ⟨-, -, -, -, r1, r2, -⟩ := More.room y (List.mem_append_right _ hy)
  change 64 * 2 ^ y.ly.lu * (y.ly.nb + y.ly.na) ≤ y.ly.top - 2 ^ y.ly.sl at r1
  change y.ly.top - 2 ^ y.ly.sl < y.ly.top at r2
  let W (u : ℕ) : K := if u < 64 * 2 ^ y.ly.lu * (y.ly.nb + y.ly.na) then Wit.tableOf β y.ly Wit.honest u
    else if h : ∃ i < 2 ^ y.ly.sl, y.ly.phys (y.ly.top - 2 ^ y.ly.sl + i) = u then st.getD h.choose 0 else 0
  have up (u : ℕ) (hu : y.ly.top - 2 ^ y.ly.sl ≤ u) : ¬ y.ly.phys u < 64 * 2 ^ y.ly.lu * (y.ly.nb + y.ly.na) :=
    not_lt.2 (CoreWit.le_phys _ (r1.trans hu))
  refine ⟨W, fun u hu => ?_, ⟨⟨fun x _ _ => ?_, fun xh _ => ?_⟩, fun x _ => ?_, fun i hi => ?_⟩,
    CoreWit.item5_congr (fun u hu => if_pos hu) (Wit.honest_item5 β y.ly)⟩
  · change y.ly.top ≤ u at hu
    refine (if_neg (up u (by omega))).trans (dif_neg ?_)
    rintro ⟨i, hi, e⟩
    have : y.ly.top - 2 ^ y.ly.sl + i = u := Front.phys_injective y.ly e
    have : 2 ^ y.ly.sl ≤ y.ly.top := (by decide : ∀ y ∈ More.highs, 2 ^ y.ly.sl ≤ y.ly.top) y hy
    omega
  iterate 3 simp [Sys.MW, More.System.sys, More.Pinned.system]
  · have h : ∃ j < 2 ^ y.ly.sl, y.ly.phys (y.ly.top - 2 ^ y.ly.sl + j) = y.ly.phys (y.ly.top - 2 ^ y.ly.sl + i) :=
      ⟨i, hi, rfl⟩
    refine (if_neg (up _ (Nat.le_add_right _ _))).trans ((dif_pos h).trans ?_)
    exact congrArg (st.getD · 0) (Nat.add_left_cancel (Front.phys_injective y.ly h.choose_spec.2))

theorem playable : Playable := by
  obtain ⟨pk, M, sig, hv⟩ := Built.some_signature
  obtain ⟨X, -, hX, hu⟩ := Digest.Main.packing real .least pk M sig hv
  have parts : pk.length = 1952 ∧ ∃ A, expandA ml65 real .least (pkDecode ml65 pk).1 = some A := by
    simp only [verifyInternal, verifyMu, bind, pure] at hv
    split_ifs at hv with hl
    · cases hv
    refine ⟨(not_not.1 (not_or.1 hl).1).trans (by decide +kernel), ?_⟩
    split at hv
    · exact (Option.bind_eq_some_iff.1 hv).imp fun A a => a.1
    · cases hv
  obtain ⟨len, A, hA⟩ := parts
  have ends : ∃ b, (expandA ml65 real b (pkDecode ml65 pk).1).isSome := ⟨_, by rw [hA]; rfl⟩
  have same : expandA ml65 real (reach real pk) (pkDecode ml65 pk).1 = some A := by
    rw [reach, dif_pos ends]
    obtain ⟨A', hA'⟩ := Option.isSome_iff_exists.1 ends.choose_spec
    rw [hA', (expandA_keeps _).unique hA' hA]
  obtain ⟨i1, i2⟩ := (Digest.Main.ringInterleaving 1024).1 X hX
  refine ⟨pk, M, interleave (limit := 1024) X, i1, fun E b => ⟨fun F => ⟨.least, ?_⟩, ?_⟩⟩
  · have : signatureOf real pk M X = sig := by
      rw [← hu, signatureOf]
      simp only [Digest.unpack, same, hA]
    show verifyInternal ml65 real .least pk M (signatureOf real pk M (spread (interleave X))) = _
    rw [i2, this]; exact hv
  obtain ⟨x, hx⟩ := some_pair
  let F : Fixed := ⟨fun _ _ _ => 0, 0, fun _ _ _ _ _ => 0⟩
  let com := build F (fun _ => x) [(pk, 1)] 0
  let o : Sub := ⟨[(pk, 1)], 0, com, [], 61 :: 1 :: List.replicate 17888 0⟩
  have n1 : listSize com = 1 := seats_build (by simp)
  have sg (c : Claim) (h1 : c.shown = com) (h2 : c.bytes = o.bytes) : c.signers = {0} := by
    rw [Claim.signers, h1, h2, n1]
    ext j
    simp only [mem_filter, mem_range, mem_singleton]
    refine ⟨fun h => ?_, fun h => by subst h; exact ⟨by norm_num, show ((1 : Fin 256) : ℕ).testBit 0 = true by decide⟩⟩
    obtain ⟨a, h⟩ := h
    rw [show j / 8 = 0 by omega, Nat.mod_eq_of_lt (by omega)] at h
    exact Nat.testBit_one_eq_true_iff_self_eq_zero.1 h
  have ws : (o.claim F fun _ => x).words = List.replicate 2236 0 := by
    show wordsOf (o.bytes.drop (1 + (listSize com + 7) / 8)) = _
    rw [n1]
    exact (by decide +kernel : wordsOf (List.replicate 17888 0) = List.replicate 2236 0)
  obtain ⟨y, hy, h8, hm⟩ : ∃ y ∈ systems.lookup 61, y.1 = 8 ∧ y.2 ∈ More.highs := ⟨_, rfl, rfl, List.mem_cons_self⟩
  obtain ⟨W, hW⟩ := zero_witness y.2 hm (((o.claim F fun _ => x).statement F y.2).map fun w => Fields.word w.val)
  refine ⟨F, fun _ => x, [(o.list, o.salt)], o, W, ⟨List.mem_singleton.2 rfl, ?_, by simp [o], fun k hk => ?_⟩,
    ⟨rfl, y, hy, ?_, hW, ?_⟩, ?_⟩
  · simp [o, Refuses, len]
  · obtain rfl := List.mem_singleton.1 hk
    exact ⟨hx, ends⟩
  · have n2 : listSize (o.claim F fun _ => x).shown = 1 := n1
    rw [Claim.Fits, n2, sg (o.claim F fun _ => x) rfl rfl, ws, h8, List.length_replicate]
    exact ⟨le_rfl, by norm_num, rfl, singleton_nonempty _, by simp, Nat.zero_le _, le_rfl⟩
  · have z (i : ℕ) : (o.claim F fun _ => x).words.getD i 0 = 0 := by
      rw [ws, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    obtain rfl := Option.some.inj hy
    simp only [Claim.AccTrue, Claim.acc, z]
    refine Eq.trans (by simp [Sys.tab, Claim.system, More.System.sys, More.Pinned.system, F]) (Eq.symm (b := 0) ?_)
    exact (congrArg e4 (by decide +kernel)).trans (show e4 0 = 0 by simp [e4_apply, of4, Fields.word])
  · show (pk, []) ∈ (o.seen.signers.sort (· ≤ ·)).map fun j => (key o.list j, o.msg)
    rw [sg o.seen rfl rfl]
    simp [o, key, keys]

end Aggregate.High
