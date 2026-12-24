import Refine.Ogive.Witness.Keygen.Board
/-! # A party's side of key generation under the toy functions -/
noncomputable section
namespace Refine.Ogive.Witness.Gen
open Classical Rust
open Common hiding fixed part
open Fips204 (part)
set_option maxRecDepth 100000
variable {τ : Terms} {i : ℕ}

/-- Party i after its message of round k, and after the reply to it. -/
def run (τ : Terms) (k i : ℕ) (b : ℕ := k) : KeyRun := ⟨board τ b, seed i, i, ones 64, ones 64, if k = 1 then zeros 64 else ones 64,
  if b ≤ 3 then [] else ones (32 * (i - 1)), if k ≤ 2 then [] else ones (32 * (τ.N - i)),
  if b ≤ 3 then [] else (below i).map fun j => ones (32 * (τ.sent j i).length), listed τ k i⟩
theorem key_toy (h : Tame τ) (hi : i ∈ τ.parties) : identityKey toy (seed i) = .ok (List.replicate 2592 (.ofNat 256 i)) := by
  have hN := h.fit.N
  have hi' := Terms.mem_parties.1 hi
  unfold identityKey
  rw [need_pos fun z => ?_, ok_bind, need_pos (by rfl), ok_bind, identitySeed, seed, HK_identity]
  · exact congrArg _ (List.ofFn_const ..)
  · have := congrArg (fun b : Bytes => (b.getD 0 0).val) z
    simp [seed, zeros] at this; omega
theorem party_toy (h : Tame τ) (hi : i ∈ τ.parties) : (desc τ).partyOf toy (seed i) = .ok i := by
  have hN := h.fit.N
  have hi' := Terms.mem_parties.1 hi
  have inj (a b : ℕ) (ha : a ∈ τ.parties) (hb : b ∈ τ.parties)
      (z : List.replicate 2592 (Fin.ofNat 256 a) = List.replicate 2592 (Fin.ofNat 256 b)) : a = b := by
    have := congrArg (fun b : Bytes => (b.getD 0 0).val) z
    rw [Terms.mem_parties] at ha hb
    simp at this; omega
  have l : i - 1 < (keys τ).length := by simp [keys, Terms.parties]; omega
  have g := party_at hi fun i => List.replicate 2592 (.ofNat 256 i)
  erw [getElem!_pos (keys τ) (i - 1) l] at g
  have n : (keys τ).Nodup := (List.nodup_map_iff_inj_on (List.nodup_range' 1)).2 fun a ha b hb => inj a b ha hb
  refine then_ok (key_toy h hi) (then_ok (need_pos (show _ ∈ keys τ from List.mem_map_of_mem hi)) (congrArg Except.ok ?_))
  show (keys τ).idxOf _ + 1 = i
  rw [← g]; erw [List.Nodup.idxOf_getElem n]; omega
theorem sign_toy (s c m r) : identitySign toy s c m r = .ok (ones 4627) := congrArg Except.ok (List.ofFn_const ..)
theorem start_toy (h : Tame τ) (hi : i ∈ τ.parties) : KeyRun.start toy (seed i) (described τ) (ones 32) = .ok (run τ 1 i, msg τ 1 i) := by
  refine then_ok h.read (then_ok (party_toy h hi) (then_ok (need_pos ⟨by decide, fun z => ?_⟩) ?_))
  · have := congrArg (fun b : Bytes => (b.getD 0 0).val) z
    have := Terms.mem_parties.1 hi; have := h.fit.N
    simp [seed, ones] at *; omega
  have e : msg τ 1 i = ones 32 ++ ones τ.coinLen ++ ones (64 * (τ.above i).length) := by
    simp [msg, listed, Terms.entryLen, ones_append, Terms.above]
  simp only [KeyRun.draw, Board.coinDigest, Board.dealDigest, HK_toy "draw", HK_toy "run", H_toy _ "dkg/coin", H_toy _ "dkg/deal",
    flat_same _ 64 fun _ _ => rfl, pure_ok]
  erw [start_eq, ← e]
  simp [run, msg]
theorem take_toy (h : Tame τ) (hi : i ∈ τ.parties) {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) :
    (run τ k i).take toy (rep τ k i) = .ok (run τ k i (k + 1)) := by
  have hi' := Terms.mem_parties.1 hi
  obtain ⟨S, eS⟩ : ∃ S, S = if k = 3 then below i else [] := ⟨_, rfl⟩
  have hS : ∀ j ∈ S, k = 3 ∧ 1 ≤ j ∧ j < i ∧ S = below i := fun j hj => by
    by_cases k3 : k = 3
    · rw [eS, if_pos k3] at hj ⊢
      rw [below, List.mem_range'_1] at hj
      exact ⟨k3, by omega, by omega, rfl⟩
    · rw [eS, if_neg k3] at hj; cases hj
  obtain ⟨P, eP⟩ : ∃ P, P = τ.parties.map (listed τ k) ++ S.map (priv τ · i) := ⟨_, rfl⟩
  have lp : (τ.parties.map (listed τ k)).length = τ.N := by simp [Terms.parties]
  have low (j : ℕ) (hj : j ∈ τ.parties) : P[j - 1]! = listed τ k j := by
    have := Terms.mem_parties.1 hj
    rw [← party_at hj (listed τ k), eP]
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega)]
  have high (j : ℕ) (hj : j ∈ S) : P[τ.N + j - 1]! = priv τ j i := by
    obtain ⟨-, a, b, c⟩ := hS j hj
    rw [eP, c, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), lp, below, List.getElem?_map,
      List.getElem?_range' (by omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1; omega
  have sp : split (τ.parties.map (board τ k).listedLen ++ S.map (τ.privateLen · i)) (rep τ k i) = some P := by
    have : rep τ k i = P.flatten := by
      rw [rep, eP, eS, List.flatten_append]
      split <;> simp [List.flatMap_def]
    rw [this]
    refine split_flatten _ ?_
    rw [eP, List.map_append, List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun j _ => ones_length _
    · exact List.map_congr_left fun j _ => priv_length j i
  have pad (j : ℕ) (hj : j ∈ S) (ps : Bytes) : padded toy ps (P[τ.N + j - 1]!.drop 1568) = ones (32 * (τ.sent j i).length) := by
    rw [high j hj, priv, List.drop_left' (ones_length _), padded, HK_toy "pad", zeros_length, xor_zeros']
  subst eS
  unfold KeyRun.take
  refine then_ok (congrArg (must _) sp) (then_ok (need_pos (low i hi)) (then_ok (need_pos fun j hj => ?_) (then_ok (need_pos fun j hj => ?_)
    (then_ok (a := board τ (k + 1)) ?_ ?_))))
  · obtain ⟨rfl, a, b, -⟩ := hS j hj
    rw [low j (Terms.mem_parties.2 (by omega)), dealTag, HK_toy "tag"]
    refine part_ones ?_
    show 64 * (i - j - 1) + 64 ≤ τ.entryLen 3 j + _
    simp only [Terms.entryLen]; omega
  · obtain ⟨rfl, a, b, -⟩ := hS j hj
    erw [entry_at (by omega) (Terms.mem_parties.2 (by omega)), deal_at (by rw [Terms.above, List.mem_range'_1]; show j + 1 ≤ i ∧ i < j + 1 + (τ.N - j); omega)]
    exact (H_toy _ "dkg/deal" _ _).symm
  · erw [eP, List.take_left' lp]
    exact close_toy h hk
  · by_cases k3 : k = 3
    · subst k3
      erw [pure_ok, if_pos rfl, flat_same _ 32 fun j _ => H_toy _ "dkg/pairkey" _ _, List.map_congr_left fun j hj => pad j hj _]
      simp [run, below, board_round]
    · erw [pure_ok, if_neg k3]
      obtain ⟨h1, h4⟩ := hk
      interval_cases k <;> first | rfl | exact absurd rfl k3
theorem reply_one (h : Tame τ) (hi : i ∈ τ.parties) [ogive.Ext] :
    (run τ 1 i).reply toy (rep τ 1 i) = .ok (.round (run τ 2 i) (msg τ 2 i)) := by
  refine then_ok (take_toy h hi (by omega)) (then_ok (sign_toy ..) ?_)
  have e : ∀ d, (toy.rime.ek d).bytes = ones 1568 := fun _ => List.ofFn_const ..
  simp only [KeyRun.draw, KeyRun.coin, KeyRun.deal, HK_toy "draw", H_toy _ "dkg/draw", e, ones_append, pure_ok]
  simp [run, msg, listed, Terms.entryLen]
theorem pack_zero : packQ 0 = zeros 4416 := by
  obtain ⟨l, el⟩ : ∃ l, l = (upTo 1536 (entry (0 : Vec 6 Fq))).flatMap (lowBits 23) := ⟨_, rfl⟩
  have z : ∀ b ∈ l, b = false := fun b hb => by
    obtain ⟨v, hv, hb⟩ := List.mem_flatMap.1 (el ▸ hb)
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hv
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hb
    have : entry (0 : Vec 6 Fq) p = 0 := by unfold entry; split <;> rfl
    rw [this, Nat.zero_testBit]
  have n : l.length = 35328 := by
    rw [el, List.length_flatMap]
    simp only [lowBits, upTo, List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [packQ, pack, ← el, bitString, n]
  refine List.eq_replicate_iff.2 ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hb
  rw [Finset.sum_eq_zero fun e _ => if_neg ?_]
  · rfl
  · rw [List.getD_eq_getElem?_getD]
    cases k : l[8 * m + e]? with
    | none => simp
    | some b => simp [z b (List.mem_of_getElem? k)]
theorem hidden_toy (h : Tame τ) : (run τ 2 i 3).hidden toy = .ok (ones (τ.hiddenLen i)) := by
  have p : (τ.dealt i).mapM (fun U => piece toy τ ((run τ 2 i 3).seedOf toy U) (board τ 3).sid U) = some ((τ.dealt i).map fun _ => 0) := by
    simp only [piece_toy h.stock]
    induction τ.dealt i with
    | nil => rfl
    | cons a l ih => rw [List.mapM_cons, ih]; rfl
  obtain ⟨A, eA⟩ : ∃ A, matrix (ones 32) = .ok A := by
    obtain ⟨B, eB⟩ := ones_expand
    exact ⟨Fips204.toMat B, by rw [matrix, show ones 32 = List.replicate 32 255 from rfl, eB, Option.map_some, must_some]⟩
  have z : (((τ.dealt i).map fun _ => (0 : Pair)).flatMap fun x => packQ (image A x)) = zeros (4416 * (τ.dealt i).length) := by
    rw [List.flatMap_map]
    exact flat_zeros _ 4416 fun _ _ => (congrArg packQ (Common.image_zero A)).trans pack_zero
  have t : (run τ 2 i 3).τ = τ := rfl
  have u : (run τ 2 i 3).i = i := rfl
  refine then_ok eA (then_ok (congrArg (must _) p) ?_)
  simp only [t, u, z, pure_ok, zeros_append, Board.imagePad, H_toy _ "dkg/image"]
  exact congrArg Except.ok (xor_zeros _)
theorem reply_two (h : Tame τ) (hi : i ∈ τ.parties) [ogive.Ext] :
    (run τ 2 i).reply toy (rep τ 2 i) = .ok (.round (run τ 3 i) (msg τ 3 i)) := by
  have hi' := Terms.mem_parties.1 hi
  refine then_ok (take_toy h hi (by omega)) (then_ok (hidden_toy h) ?_)
  have e : ∀ a b, (toy.rime.enc a b).1.bytes = ones 1568 := fun _ _ => List.ofFn_const ..
  have d (l : ℕ) : (run τ 2 i 3).dealTo toy l = ones (32 * (τ.sent i l).length) := flat_same _ 32 fun _ _ => H_toy _ "dkg/draw" _ _
  have la : (τ.above i).length = τ.N - i := by simp [Terms.above]
  have s (a b c) : seedId toy τ.form a b c = ones 64 := by rw [seedId, H_toy _ "piece/key", drop_ones]
  have k (a b c d) : keyId toy τ.form a b c d = ones 64 := F_toy _ _ _ (by decide) (by decide)
  have t : (run τ 2 i 3).τ = τ := rfl
  have u : (run τ 2 i 3).i = i := rfl
  simp only [t, u, e, d, s, k, padded, dealTag, pairKey, HK_toy "pad", HK_toy "tag", H_toy _ "dkg/pairkey", ones_length, xor_ones,
    flat_same _ 64 fun _ _ => rfl, flat_same _ 32 fun _ _ => rfl, la, ones_append, pure_ok]
  have : (ones (64 * (τ.N - i)) ++ if τ.form = .three then ones (64 * (τ.dealt i).length) else ones (64 + 64 * (τ.N - i))) ++
      ones (τ.hiddenLen i) = listed τ 3 i := by
    rw [listed, Terms.entryLen, Terms.idsLen]
    split <;> simp only [ones_append] <;> congr 1 <;> simp <;> omega
  rw [this]
  simp [run, msg, List.flatMap_def]
  rfl
theorem reply_three (h : Tame τ) (hi : i ∈ τ.parties) [ogive.Ext] :
    (run τ 3 i).reply toy (rep τ 3 i) = .ok (.round (run τ 4 i) (msg τ 4 i)) := by
  refine then_ok (take_toy h hi (by omega)) ?_
  show pure (Keying.round { run τ 3 i 4 with mine := _ } _) = _
  simp only [KeyRun.opening, KeyRun.deal, H_toy _ "dkg/draw", pure_ok]
  simp [run, msg, listed, Terms.entryLen, board, desc]
theorem load_toy [ogive.Ext] (h : Tame τ) (hi : i ∈ τ.parties) (secret : Bytes) : ∃ s, load toy (grp τ) i secret = .ok s := by
  have hi' := Terms.mem_parties.1 hi
  refine ⟨_, then_ok (need_pos ?_) (then_ok (need_pos fun U hU => ⟨0, piece_toy h.stock .., ?_⟩) (then_ok (need_pos ?_) rfl))⟩
  · split <;> rename_i f
    · intro U hU
      have b : U ∈ τ.blocks := List.mem_of_mem_filter hU
      have m : U ∈ τ.dealt (dealer U) := List.mem_filter.2 ⟨b, by simp⟩
      have := List.idxOf_lt_length_of_mem m
      rw [seedId, H_toy _ "piece/key", Group.seedId, show (grp τ).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl,
        party_at (h.fit.dealer U b), part_ones, drop_ones]
      rw [Terms.idsLen, if_pos (show τ.form = .three from f)]
      exact (by show 64 * (τ.dealt (dealer U)).idxOf U + 64 ≤ _; omega)
    · intro l hl
      have hl' := Terms.mem_parties.1 hl
      have hn : l ≤ τ.N := hl'.2
      rw [keyId, F_toy _ _ _ (by decide) (by decide), Group.keyId, show (grp τ).ids = τ.parties.map fun j => ones (τ.idsLen j) from rfl,
        party_at (τ := τ) (j := min i l) (Terms.mem_parties.2 (by omega)), part_ones]
      rw [Terms.idsLen, if_neg (show ¬ τ.form = .three from f)]; omega
  · have : τ.blocks.idxOf U < τ.blocks.length := List.idxOf_lt_length_of_mem (List.mem_of_mem_filter hU)
    rw [Common.image_zero]; simp [grp, this]
  · have z := h.zero
    unfold Signer.Checked
    simp only [Signer.triple, Signer.scaled, piece_toy (τ := (grp τ).τ) h.stock, Option.getD_some]
    split <;> rename_i f
    · rw [if_pos (show τ.form = .three from f)] at z; intro S m _ _ _ _; simpa [grp] using z
    · rw [if_neg (show ¬ τ.form = .three from f)] at z; rwa [show Rime.scaled 0 = 0 by ext i <;> simp [Rime.scaled]]
theorem open_toy (a b c) (n : ℕ) : openBox toy a b c (zeros n ++ ones 64) = .ok (ones n) := by
  have l : (zeros n ++ ones 64).length - 64 = n := by simp
  unfold openBox
  simp only [HK_toy "mac", HK_toy "box", l, List.drop_left' (zeros_length n), List.take_left' (zeros_length n), xor_zeros']
  exact then_ok (need_pos trivial) rfl
theorem secret_toy (h : Tame τ) (hi : i ∈ τ.parties) : (run τ 4 i 5).secret toy = ones (τ.secretLen i) := by
  have hi' := Terms.mem_parties.1 hi
  have s (U : ℕ) (hU : U ∈ τ.held i) : (run τ 4 i 5).heldSeed toy U = ones 32 := by
    unfold KeyRun.heldSeed
    split
    · exact H_toy _ "dkg/draw" _ _
    · rename_i ne
      obtain ⟨b, out⟩ := List.mem_filter.1 hU
      have out : ¬ has U i := by simpa using out
      obtain ⟨d1, -, -, d4⟩ := dealer_le U
      have lt : dealer U < i := lt_of_le_of_ne (not_lt.1 fun k => out (d4 i hi'.1 k)) ne
      have m : U ∈ τ.sent (dealer U) i := List.mem_filter.2 ⟨List.mem_filter.2 ⟨b, by simp⟩, by simpa using out⟩
      have := List.idxOf_lt_length_of_mem m
      have e : (run τ 4 i 5).deals[dealer U - 1]! = ones (32 * (τ.sent (dealer U) i).length) := by
        show ((below i).map fun j => ones (32 * (τ.sent j i).length))[dealer U - 1]! = _
        rw [List.getElem!_eq_getElem?_getD, below, List.getElem?_map, List.getElem?_range' (by omega)]
        simp only [Option.map_some, Option.getD_some, show 1 + 1 * (dealer U - 1) = dealer U by omega]
      rw [e]
      exact part_ones (by show 32 * (τ.sent (dealer U) i).idxOf U + 32 ≤ _; omega)
  unfold KeyRun.secret
  erw [flat_same _ 32 s]
  show (if τ.form = .three then [] else toy.H _ "dkg/draw" _ 32 ++ ones (32 * (i - 1)) ++ ones (32 * (τ.N - i))) ++ _ = _
  rw [H_toy _ "dkg/draw", Terms.secretLen, Terms.boxedKeys]
  split
  · simp
  · simp only [ones_append]; congr 1; omega
theorem reply_four (h : Tame τ) (hi : i ∈ τ.parties) [ogive.Ext] :
    (run τ 4 i).reply toy (rep τ 4 i) = .ok (.certified (msg τ 5 i)) := by
  obtain ⟨s, es⟩ := load_toy h hi (ones (τ.secretLen i))
  have b : closeBox toy (run τ 4 i 5).seed (grp τ).gid (run τ 4 i 5).i ((run τ 4 i 5).secret toy) = zeros (τ.secretLen i) ++ ones 64 := by
    simp only [closeBox, HK_toy "mac", HK_toy "box", secret_toy h hi, ones_length, xor_ones]
  refine then_ok (take_toy h hi (by omega)) (then_ok group_toy ?_)
  rw [b]
  exact then_ok (open_toy ..) (then_ok es (then_ok (sign_toy ..) rfl))
theorem flat_at (f : ℕ → Bytes) {j : ℕ} (hj : j ∈ τ.parties) {a n : ℕ} (h : a + n ≤ (f j).length) :
    part (τ.parties.map f).flatten (before j (fun l => (f l).length) + a) n = part (f j) a n := by
  rw [Terms.mem_parties] at hj
  have e : τ.parties = List.range' 1 (j - 1) ++ j :: List.range' (j + 1) (τ.N - j) := by
    have := List.range'_append_1 (s := 1) (m := j - 1) (n := τ.N - j + 1)
    rw [show 1 + (j - 1) = j by omega, List.range'_succ, show j - 1 + (τ.N - j + 1) = τ.N by omega] at this
    exact this.symm
  have l : before j (fun l => (f l).length) = ((List.range' 1 (j - 1)).map f).flatten.length := by
    rw [before, List.length_flatten, List.map_map]; rfl
  rw [e, l, List.map_append, List.flatten_append, part_skip, List.map_cons, List.flatten_cons, part_head _ _ h]
theorem check_made (h : Tame τ) : ∃ box, check toy (described τ) (made τ) = .ok (desc τ, grp τ, box) ∧
    ∀ j ∈ τ.parties, box j = zeros (τ.secretLen j) ++ ones 64 := by
  have lp : (published τ).length = τ.publicLen := by simp [published, Terms.publicLen]; omega
  have lc : (fun l => (cert τ l).length) = τ.certLen := funext cert_length
  generalize hh : le 4 (described τ).length ++ described τ = head
  have d : made τ = head ++ (ones 64 ++ (published τ ++ (τ.parties.map (cert τ)).flatten)) := by
    rw [← hh, made]; simp only [List.append_assoc]
  have v : part (made τ) head.length 64 = ones 64 := by
    rw [d, ← Nat.add_zero head.length, part_skip, part_head _ _ (by simp), part_all _ (by simp)]
  have p : part (made τ) (head.length + 64) τ.publicLen = published τ := by
    rw [d, part_skip]
    exact (part_skip (ones 64) _ 0 _).trans (by rw [part_head _ _ (by omega), part_all _ lp.symm])
  have c (j : ℕ) (hj : j ∈ τ.parties) (a n : ℕ) (hn : a + n ≤ τ.certLen j) :
      part (made τ) (head.length + 64 + τ.publicLen + before j τ.certLen + a) n = part (cert τ j) a n := by
    rw [d, show head.length + 64 + τ.publicLen + before j τ.certLen + a =
      head.length + ((ones 64).length + ((published τ).length + (before j τ.certLen + a))) by simp [lp]; omega,
      part_skip, part_skip, part_skip, ← lc, flat_at _ hj (by rw [cert_length]; exact hn)]
  refine ⟨fun j => part (made τ) (head.length + 64 + τ.publicLen + before j τ.certLen) (τ.secretLen j + 64), ?_, fun j hj => ?_⟩
  · unfold check
    simp only [h.read, ok_bind, hh]
    refine then_ok (need_pos (d ▸ List.prefix_append _ _)) (then_ok (need_pos ?_) ?_)
    · rw [d, ← lc]; simp [lp, List.length_flatten, Function.comp_def]; omega
    rw [v, p]
    refine then_ok (need_pos fun j hj => ⟨?_, rfl⟩) (then_ok group_toy rfl)
    rw [c j hj _ _ (by rw [Terms.certLen]), part, List.length_take, List.length_drop, cert_length, Terms.certLen]; omega
  · refine (c j hj 0 _ (by rw [Terms.certLen]; omega)).trans ?_
    rw [cert, part_head _ _ (by simp), part_all _ (by simp)]
theorem recover_made [ogive.Ext] (h : Tame τ) (hi : i ∈ τ.parties) : ∃ s, recover toy (seed i) (described τ) (made τ) = .ok s := by
  obtain ⟨box, e, hb⟩ := check_made h
  obtain ⟨s, es⟩ := load_toy h hi (ones (τ.secretLen i))
  refine ⟨s, then_ok e (then_ok (party_toy h hi) ?_)⟩
  show (openBox toy _ _ _ (box i) >>= _) = _
  rw [hb i hi]
  exact then_ok (open_toy ..) es
end Refine.Ogive.Witness.Gen
