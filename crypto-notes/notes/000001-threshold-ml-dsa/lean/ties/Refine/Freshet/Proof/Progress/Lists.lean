import Refine.Freshet.Proof.Progress.Open
/-! # Gathered votes make a notarization, and a party's ballot is read back -/
noncomputable section
namespace Refine.Freshet.Progress
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (cut)
variable {O : Oracles} {s : Setting}

theorem blocks_length {α β : Type} {l : List α} {f : α → List β} {m : ℕ} (h : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem cut_blocks {α β : Type} [Inhabited α] {l : List α} {f : α → List β} {m j : ℕ} (h : ∀ a ∈ l, (f a).length = m)
    (hj : j < l.length) : cut (l.flatMap f) (m * j) m = f l[j]! := by
  conv_lhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [cut, List.flatMap_append, List.drop_left' (by
    rw [blocks_length fun e he => h e (List.mem_of_mem_take he), List.length_take, min_eq_left hj.le]), List.flatMap_cons,
    List.take_left' (h _ (List.getElem_mem hj)), getElem!_pos l j hj]
theorem cut_middle {α : Type} (a b c : List α) {m n : ℕ} (hm : a.length = m) (hn : b.length = n) : cut (a ++ (b ++ c)) m n = b := by
  rw [cut, List.drop_left' hm, List.take_left' hn]

theorem bits_sum (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : (∑ k ∈ Finset.range n, if p k then 2 ^ k else 0) < 2 ^ n ∧
    ∀ j < n, ((∑ k ∈ Finset.range n, if p k then 2 ^ k else 0).testBit j ↔ p j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_range_succ, Nat.add_comm]
    refine ⟨by split_ifs <;> omega, fun j hj => ?_⟩
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | lt <;> split_ifs with e
    · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h1, e]
    · simp [Nat.testBit_lt_two_pow h1, e]
    · rw [Nat.testBit_two_pow_add_gt lt, h2 j lt]
    · rw [Nat.zero_add, h2 j lt]
theorem listHead_length (who : List ℕ) : (listHead s who).length = s.listLen 0 := by simp [listHead, Setting.listLen]; omega
theorem marked_head {who : List ℕ} (hw : s.Rising who) (rest : Bytes) : marked s (listHead s who ++ rest) = who := by
  have bit : ∀ i < 8 * ((s.n + 7) / 8), ((listHead s who ++ rest)[2 + i / 8]!.val.testBit (i % 8) ↔ i + 1 ∈ who) := fun i hi => by
    have lt : i / 8 < (s.n + 7) / 8 := by omega
    obtain ⟨b1, b2⟩ := bits_sum (fun k => 8 * (i / 8) + k + 1 ∈ who) 8
    have e : (listHead s who ++ rest)[2 + i / 8]!.val = ∑ k ∈ Finset.range 8, if 8 * (i / 8) + k + 1 ∈ who then 2 ^ k else 0 := by
      rw [listHead, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp), List.getElem?_map, List.getElem?_range (by simpa using lt)]
      simp only [List.length_append, List.length_singleton, le_length, Nat.reduceAdd, Nat.add_sub_cancel_left, Option.map_some,
        Option.getD_some, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt b1
    rw [e, b2 _ (Nat.mod_lt i (by norm_num)), Nat.div_add_mod]
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ((List.pairwise_lt_range.filter _).map _ fun _ _ h => by omega) hw.1 fun a => ?_
  simp only [marked, List.mem_map, List.mem_filter, List.mem_range]
  refine ⟨fun ⟨i, ⟨h1, h2⟩, e⟩ => e ▸ (bit i h1).1 h2, fun h => ?_⟩
  have := hw.2 a h
  have e : a - 1 + 1 = a := by omega
  exact ⟨a - 1, ⟨by omega, (bit _ (by omega)).2 (e.symm ▸ h)⟩, e⟩
/-- The head of a list, with one signature for each signer, names these signers. -/
theorem signers_head (hs : s.Ok) {who : List ℕ} (hw : s.Rising who) {k : ℕ} (hk : who.length = k) (hn : k ≤ s.n) {rest : Bytes}
    (hr : rest.length = 3309 * k) : signers s k (listHead s who ++ rest) = some who := by
  rw [signers, marked_head hw, if_pos]
  refine ⟨hn, by rw [List.length_append, listHead_length, hr]; simp [Setting.listLen], rfl, ?_, hk, fun i hi => (hw.2 i hi).2⟩
  have := hs.2
  simp [listHead, le]
  omega

theorem rising_length {who : List ℕ} (hw : s.Rising who) : who.length ≤ s.n := by
  have := (List.subperm_of_subset (hw.1.imp ne_of_lt) fun i hi => mem_parties.2 (hw.2 i hi)).length_le
  rwa [Setting.parties, List.length_range'] at this
theorem signature_head {who : List ℕ} {σ : ℕ → Bytes} (long : ∀ i ∈ who, (σ i).length = 3309) {j : ℕ} (hj : j < who.length) :
    signature s (listHead s who ++ who.flatMap σ) j = σ who[j]! := by
  rw [← cut_blocks long hj, signature, cut, cut, Setting.listLen, ← List.drop_drop,
    List.drop_left' (i := 2 + (s.n + 7) / 8) (listHead_length _)]
theorem cut_take {α : Type} (x r : List α) {e a n : ℕ} (h : a + n ≤ e) (he : e ≤ x.length) : cut (x.take e ++ r) a n = cut x a n := by
  have l : (x.take e).length = e := List.length_take_of_le he
  rw [cut, cut, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega),
    List.drop_take, List.take_take, min_eq_left (by omega)]
/-- The reader of terms looks at no byte after the terms. -/
theorem readTerms_take {x : Bytes} {a e : ℕ} {τ : Terms} (h : readTerms s x a = .ok (τ, e)) (r : Bytes) :
    a < e ∧ e ≤ x.length ∧ readTerms s (x.take e ++ r) a = .ok (τ, e) := by
  simp only [readTerms] at h
  split_ifs at h with c
  cases hk : keyCount s (numberAt x (a + 1 + x[a]!.val) 8) (numberAt x (a + 1 + x[a]!.val + 8) 4)
    (numberAt x (a + 1 + x[a]!.val + 12) 2) with
  | error _ => rw [hk] at h; cases h
  | ok k =>
    simp only [hk, bind, Except.bind, pure, Except.pure] at h
    split_ifs at h with c'
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Except.ok.inj h)
    have he : e ≤ x.length := by omega
    have l : e ≤ (x.take e ++ r).length := by rw [List.length_append, List.length_take_of_le he]; omega
    have g : (x.take e ++ r)[a]! = x[a]! := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_take_of_le he]; omega), List.getElem?_take_of_lt (by omega)]
    have num (u n : ℕ) (h : u + n ≤ e) : numberAt (x.take e ++ r) u n = numberAt x u n := by
      rw [numberAt, numberAt, cut_take x r h he]
    refine ⟨by omega, he, ?_⟩
    simp only [readTerms, g]
    rw [if_neg (fun z => c (z.imp (by omega) (Or.imp_right (by omega)))), num _ 8 (by omega), num _ 4 (by omega), num _ 2 (by omega), hk]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [if_neg (by omega), cut_take x r (by omega) he, cut_take x r (by omega) he, e1, e2]

variable [Lock]
theorem paths' (O : Oracles) (s : Setting) : Paths O s := by
  intro m x who σ hs hw long
  have named := signers_head hs hw rfl (rising_length hw) (blocks_length long)
  refine ⟨fun M c hc len sigs => ?_, fun c hc len sigs => ?_⟩
  · have read : readClaim O s M x = .ok c := by
      cases e : readClaim O s M x <;> rw [e] at hc <;> cases hc
      rfl
    have hh : x.length = s.claimLen := by
      by_contra ne
      rw [readClaim, if_pos ne] at read; cases read
    rw [checkClaim, List.append_assoc, if_neg (by rw [List.length_append, hh]; omega), List.take_left' hh, List.drop_left' hh, read]
    simp only [bind, Except.bind, pure, Except.pure, ← len, named]
    exact if_pos fun j hj => by rw [signature_head long hj]; exact sigs _ (Refine.QuorumLock.get_mem hj)
  · cases e : readTerms s x 64 with
    | error _ => rw [readCard, e] at hc; cases hc
    | ok y =>
      obtain ⟨τ, a⟩ := y
      simp only [readCard, e, bind, Except.bind, pure, Except.pure] at hc
      split_ifs at hc with ex
      · cases hc
        obtain ⟨h1, h2, h3⟩ := readTerms_take e (listHead s who ++ who.flatMap σ)
        have l : (x.take a).length = a := List.length_take_of_le h2
        have front : (x.take a ++ (listHead s who ++ who.flatMap σ)).take 64 = x.take 64 := cut_take x _ (a := 0) (by omega) h2
        simp only [checkCard, readCard, List.append_assoc, h3, bind, Except.bind, pure, Except.pure, if_pos ex, front,
          List.drop_left' l]
        exact if_pos ⟨who, named, len, fun j hj => by
          rw [signature_head long hj]; exact sigs _ (Refine.QuorumLock.get_mem hj)⟩
      · cases hc

/-- A call leaves a settled tally settled. -/
theorem open_settled {x : Tally} (h : Settled O s x) (order : List ℕ) : Settled O s (x.open O s order) := by
  by_cases h0 : x.opened = []
  · refine or_iff_not_imp_left.2 fun ne => ?_
    obtain ⟨J, -, k, e⟩ := open_opened h0 ne
    exact ⟨by rw [e, guess_length],
      k.trans_eq (congrArg _ (List.filter_congr fun i _ => decide_eq_decide.2 (open_fits e i).symm))⟩
  · rwa [Tally.open, if_pos (.inl h0)]
theorem notarizes' (O : Oracles) (s : Setting) : Notarizes O s := by
  intro x m M head order who σ hs ht hl hd h0 h sigs
  simp only [Rows.open] at h
  split_ifs at h with ne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨wide, many⟩ := (open_settled h0 order).resolve_left ne
  obtain ⟨e1, e2, e3⟩ := open_keeps (O := O) (s := s) x.tally order
  generalize x.tally.open O s order = y at *
  generalize hw : (s.parties.filter (y.Fits O)).take s.t = who at *
  have sub : who.Sublist (s.parties.filter (y.Fits O)) := hw ▸ List.take_sublist ..
  have len : who.length = s.t := by rw [← hw, List.length_take, min_eq_left many]
  have rising : s.Rising who := ⟨(List.pairwise_lt_range' 1).sublist (sub.trans List.filter_sublist),
    fun i hi => mem_parties.1 ((sub.trans List.filter_sublist).subset hi)⟩
  have elems : readElems (x.tab ++ encs y.opened) 64 (s.f + 1) = .ok y.opened :=
    readElems_ok.2 ⟨wide, by rw [cut, List.drop_left' ht, List.take_of_length_le (by rw [encs_length, wide])]⟩
  have read : readClaim O s M (x.tab ++ encs y.opened) = .ok ⟨x.tab, x.tally.dig, y.opened, salt O x.tally.dig y.opened, M⟩ := by
    rw [readClaim, if_neg (not_not.2 (by rw [List.length_append, ht, encs_length, wide]; rfl)), elems]
    simp only [bind, Except.bind, pure, Except.pure, List.take_left' ht, ← hd]
  refine (paths' O s m _ who σ hs rising fun i hi => (sigs i hi).1).1 M _ (by rw [read]; rfl) len fun i hi => ?_
  obtain ⟨-, b, hb, c⟩ := of_decide_eq_true (List.mem_filter.1 (sub.subset hi)).2
  rw [Claim.body, ← hl, ← e1, ← e2, ← c]
  exact (sigs i hi).2 b (by rwa [Tally.ballot, ← e3])

/-- The values of a column at the base give its value at each number. -/
theorem across_column {T : Table} (hs : T.s.Ok) (hT : T.Ok) (c : Fin T.s.t → Fin (T.s.f + 1) → F) (i a : ℕ) :
    T.across (T.base.map fun b => lockAt T.s c b i) a = lockAt T.s c a i := by
  rw [Table.across, lockAt_column]
  exact carry_sum (hT.2.1.1.imp ne_of_lt) (fun i hi => (hT.2.1.2 i hi).2.trans hs.2) _ hT.2.2.1.ge _
    (fun k hk => by rw [← lockAt_column]; simp [hk]) a
/-- A ballot is read back from its four parts. -/
theorem readBallot_parts {lock : ℕ} {chk sp tags : Bytes} {row : List F} (kl : chk.length = if lock = 0 then 32 else 24)
    (pl : sp.length = 16) (rl : row.length = s.f + 1) (gl : tags.length = 10 * s.n) (rest : Bytes) :
    readBallot s lock (chk ++ sp ++ encs row ++ tags ++ rest) = .ok ⟨chk, sp, row, tags⟩ := by
  have e1 : readElems (chk ++ sp ++ encs row ++ tags ++ rest) (chk.length + 16) (s.f + 1) = .ok row :=
    readElems_ok.2 ⟨rl, by
      rw [List.append_assoc, List.append_assoc, cut_middle _ _ _ (by rw [List.length_append, pl]) (by rw [encs_length, rl])]⟩
  have e2 : (chk ++ sp ++ encs row ++ tags ++ rest).take chk.length = chk := by
    simp only [List.append_assoc, List.take_left']
  have e3 : cut (chk ++ sp ++ encs row ++ tags ++ rest) chk.length 16 = sp := by
    simp only [List.append_assoc]; exact cut_middle _ _ _ rfl pl
  have e4 : cut (chk ++ sp ++ encs row ++ tags ++ rest) (chk.length + 16 + s.rowLen) (10 * s.n) = tags := by
    rw [List.append_assoc]; exact cut_middle _ _ _ (by simp [pl, rl, Setting.rowLen, Nat.add_assoc]) gl
  simp only [readBallot, ← kl, e1, e2, e3, e4, bind, Except.bind, pure, Except.pure]

theorem ballotsCast' (O : Oracles) : BallotsCast O := by
  intro h T c x rest hs hT hm hx hn new
  obtain ⟨m1, m2⟩ := mem_parties.1 hm
  simp only [Holding.ballot, across_column hs hT]
  generalize hr : (List.ofFn fun e => ∑ l, c l e * (h.me : F) ^ l.val) = row
  have rl : row.length = T.s.f + 1 := hr ▸ List.length_ofFn
  generalize hk : check O x.dig x.lock h.me (lockAt T.s c 0 h.me) = chk
  have kl : chk.length = if x.lock = 0 then 32 else 24 := by
    rw [← hk, check]; split_ifs <;> exact List.length_ofFn
  generalize hp : spice O (cut h.bytes 65 32) x.lock x.dig = sp
  have pl : sp.length = 16 := hp ▸ List.length_ofFn
  have short : ∀ j ∈ T.s.parties, (tag O x.dig x.lock sp h.me j (lockAt T.s c j h.me)).length = 10 := fun _ _ => List.length_ofFn
  generalize hg : (T.s.parties.flatMap fun j => tag O x.dig x.lock sp h.me j (lockAt T.s c j h.me)) = tags
  have gl : tags.length = 10 * T.s.n := by rw [← hg, blocks_length short, Setting.parties, List.length_range']
  rw [Tally.add, if_neg (by omega), if_neg new, readBallot_parts kl pl rl gl]
  have got : Tally.ballot { x with ballots := x.ballots.set (h.me - 1) (some ⟨chk, sp, row, tags⟩) } h.me =
      some ⟨chk, sp, row, tags⟩ := by
    rw [Tally.ballot, if_neg (by omega), Refine.QuorumLock.get_set (by omega), if_pos rfl]
  refine ⟨_, rfl, ⟨_, got, hr.symm⟩, _, got, hk.symm, fun j hj => ?_⟩
  obtain ⟨j1, j2⟩ := mem_parties.1 hj
  have lt : j - 1 < T.s.parties.length := by rw [Setting.parties, List.length_range']; omega
  have : T.s.parties[j - 1]! = j := by rw [getElem!_pos T.s.parties _ lt]; simp only [Setting.parties, List.getElem_range']; omega
  show cut tags _ _ = _
  rw [← hg, cut_blocks short lt, this]

end Refine.Freshet.Progress
