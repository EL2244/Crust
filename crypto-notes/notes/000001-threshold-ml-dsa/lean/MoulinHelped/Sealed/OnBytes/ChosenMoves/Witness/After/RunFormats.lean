import MoulinHelped.Sealed.OnBytes.ChosenMoves.Witness.After.RunFormatsBase
/-! # The formats read the replies of the run on bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.RunSix
open MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Byte
open MoulinHelped.ByteMove.Six (Tri Sit S1 tb commonOf privateOf zeros handOf listOf listed heard)
open MoulinHelped.ByteMove.Six.Walk (cutOf cut_eq handed_eq heard_eq mem_ps pieceAt listed_eq First nth_zero kept_zero unpack_pack')

open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {key : KeyInfo} {N : Setting Tri Unit} {b : Sit → Message Tri}

/-- The rounds of the batch, one by one. -/
theorem rd_cases (key : KeyInfo) (P : ℕ → List (Field Tri) → Prop) (h : let t := tb key; let S := t.partyList; let R := t.rounders.sort (· ≤ ·)
    P 0 [.nonces, .octets R] ∧ P 1 [.deal false, .deal true, .octets S, .word 64] ∧
    P 2 [.sum t.dealers [(false, 62716 * 4)], .echo "dealt" S S, .toCoordinator R [(true, 5632 * 4)], .word 64] ∧
    P 3 [.sum t.dealers [(false, 3136 * 4)], .octets R, .toCoordinator S [(false, 40), (true, 40)], .image (1536 * 4)] ∧
    (∀ n m, 4 ≤ n → n ≤ 13 → m ≤ 2 ^ 20 → P n [.sum t.dealers [(false, m)]]) ∧ P 10 [.list [(false, 8), (true, 16)]] ∧ P 12 [.list [(false, 8)]] ∧ P 14 [.list [(false, 8)]] ∧
    P 15 [.echo "gate" S S [(false, 8), (true, 16)] [(false, 24), (false, 8)]] ∧ P 16 [.echo "locked" S S] ∧
    P 17 [.batched "load" (false, 2816)] ∧ P 18 [.echo "loaded" S S [(false, t.groups 2816)]]) (hk : key.committee = 1) : ∀ n < 19, P n (rd key n) := by
  have sz := (planned Tri MoulinHelped.ByteMove.Six.six_ok _ (tb_ok hk) rfl).sized.2.2.2
  obtain ⟨a0, a1, a2, a3, a4, a10, a12, a14, a15, a16, a17, a18⟩ := h
  intro n hn
  interval_cases n
  exacts [a0, a1, a2, a3, a4 4 _ (by omega) (by omega) (by decide), a4 5 _ (by omega) (by omega) (by decide), a4 6 _ (by omega) (by omega) (by decide),
    a4 7 _ (by omega) (by omega) (by decide), a4 8 _ (by omega) (by omega) (by decide), a4 9 _ (by omega) (by omega) (by decide), a10,
    a4 11 (16 * (tb key).plan.k1 - 16) (by omega) (by omega) (by omega), a12, a4 13 (16 * (tb key).plan.k2) (by omega) (by omega) (by omega), a14, a15, a16, a17, a18]
theorem groups_tb (key : KeyInfo) (n : ℕ) : (tb key).groups n = (n + 1) / 2 := by
  rw [Task.groups, show (tb key).f = 1 from rfl]; simp [Check.ceilDiv]
theorem rd_facts (hk : key.committee = 1) : ∀ n < 19, ((rd key n).map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ rd key n → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ rd key n) ∧ (1 ≤ n → Field.nonces ∉ rd key n) := by
  refine rd_cases key (fun n F => (F.map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ F → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ F) ∧ (1 ≤ n → Field.nonces ∉ F)) ?_ hk
  refine ⟨?_, ?_, ?_, ?_, fun n m _ _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, by simp +contextual, by simp, by simp⟩ <;>
    simp [cap, Form.size, width, groups_tb]
  omega
theorem signers_tb (key : KeyInfo) : (tb key).signers = S1 := by
  show ({j ∈ S1 | Tri.point j ∈ ({1, 2, 3} : Finset ℕ)} : Finset Sit) = _; decide
theorem signers_card (key : KeyInfo) : #(tb key).signers = 3 := by rw [signers_tb]; decide
/-- The forms of the four rounds. -/
def formAt (n : ℕ) : MoulinHelped.Form := [[(true, 1536)], [(false, 1), (true, 8)], [(false, 4), (true, 24)], [(false, 1280)]].getD n []
theorem bf_eq (key : KeyInfo) : ∀ n < 4, bf key n = [.sum ((tb key).signers.sort (· ≤ ·)) (formAt n)] := by
  intro n hn
  interval_cases n <;> simp [bf, fastRounds, formAt, signers_card]
theorem span_at : ∀ n < 4, Form.span (formAt n) = wide n := by decide
theorem round_at (key : KeyInfo) (n : ℕ) : roundAt (tb key) n = (tb key, rd key n) := by
  have : ¬ ((tb key).slots ≠ 0 ∧ 18 ≤ n) := fun h => h.1 rfl
  simp only [roundAt, if_neg this]; rfl
theorem link_at (key : KeyInfo) (n : ℕ) (j : Sit) : (linkAt (tb key) n j).task = tb key ∧ (linkAt (tb key) n j).fields = rd key n := by
  have := round_at key n
  exact ⟨congrArg (·.1) this, congrArg (·.2) this⟩
theorem common_run (hk : key.committee = 1) (n) (b rid) (h1 : 1 ≤ n) (hn : n < 19) : ∃ r, N.wire.common (tb key) n rid 0 (commonOf (tb key) (rd key n) b ν) = some r ∧
    ByteMove.Six.Fits (tb key) (rd key n) b r ∧ r.request.1 = [] := by
  let j : Sit := ⟨0, by decide⟩
  obtain ⟨-, -, c, d⟩ := rd_facts hk n hn
  have cu := (cut_parts (cut_run (b := b) (link_at key n j).1 (link_at key n j).2 c)).1
  rw [(link_at key n j).1, (link_at key n j).2] at cu
  let l : Link Tri := { party := j, task := tb key, parts := [], runBelow := .inl 0, first := 0, keys := 0 }
  have h := heard_eq (l := l) (w := { pk := fun _ => [] }) (i := j) (b := b) (ν := ν) (ct := ct) (F := rd key n) (first := none) rfl rfl ⟨Nat.zero_ne_one, d h1⟩ rfl
  show ∃ r, commonAt _ _ _ _ _ = some r ∧ _
  unfold commonAt
  dsimp only
  rw [round_at, cu]
  refine ⟨_, rfl, ⟨congrArg (·.sum) h, congrArg (·.list) h, ?_, congrArg (·.rows) h, congrArg (·.word) h⟩, rfl⟩
  exact (if_neg fun u => u.2 (served_zero _ _ _ (Nat.le_add_left ..))).trans (congrArg (·.audited) h)
theorem own_run (hk : key.committee = 1) (n) (b : Sit → Message Tri) (j) (hn : n < 19) :
    N.wire.own (tb key) n j ((b j).entry j) (privateOf (tb key) (rd key n) b ct j) = some (handOf (tb key) (rd key n) b j, 0) := by
  let l : Link Tri := { linkAt (tb key) n j with last := { entry := fun _ => (b j).entry j } }
  have cu := (cut_parts (cut_run (l := l) (b := b) (link_at key n j).1 (link_at key n j).2 (rd_facts hk n hn).2.2.1)).2
  show (ownCut l _).map _ = _
  erw [cu]
  exact congrArg some (Prod.ext (received_run (l := l) _ rfl (link_at key n j).1 rfl rfl rfl) (tags_zero _ rfl))
theorem first_run (hk : key.committee = 1) (b j) : N.wire.nonces (tb key) (commonOf (tb key) (rd key 0) b ν) = some 0 ∧ privateOf (tb key) (rd key 0) b ct j = [] := by
  refine ⟨?_, by simp [privateOf, rd, ByteMove.Six.at', Task.rounds, Field.sources, Field.targets]⟩
  have cu := (cut_parts (cut_run (b := b) (link_at key 0 j).1 (link_at key 0 j).2 (rd_facts hk 0 (by omega)).2.2.1)).1
  rw [(link_at key 0 j).1, (link_at key 0 j).2] at cu
  have e : commonCut (tb key) [.nonces] = commonCut (tb key) (rd key 0) := by
    funext y; simp [commonCut, rd, ByteMove.Six.at', Task.rounds, Field.common]
  show (commonCut _ _ _).map _ = _
  rw [e, cu]
  refine congrArg some (funext fun i => ?_)
  have := listed_eq (t := tb key) (F := rd key 0) (b := b) (ν := ν) (ct := ct) (linkAt (tb key) 0 j).party i
  show block 64 (Option.elim (Cut.listed _ i) _ _) 0 = _
  erw [this]
  rcases x : List.find? _ (rd key 0) with _ | f
  · exact block_zeros (m := 0)
  · have m := List.mem_of_find?_eq_some x; have w := List.find?_some x
    have m' : f = .nonces ∨ f = .octets ((tb key).rounders.sort (· ≤ ·)) := by simpa [rd, ByteMove.Six.at', Task.rounds] using m
    rcases m' with rfl | rfl
    · exact block_zeros
    · simp [ByteBlame.Road.isList] at w
/-- The entry of party i in a round whose one list is an echo among all. -/
theorem list_echo {F w Φ more} {i : Sit} (k : i ∈ (tb key).dealers) (h : listed (tb key) F i = some (.echo w (tb key).partyList (tb key).partyList Φ more)) :
    listOf (tb key) F b i = cut (Form.span (Φ ++ more)) ((b i).entry i) := by
  rw [listOf, h]; simp only [Option.elim, Field.entry, show (tb key).slots = 0 from rfl, if_true, k]
theorem hand_spread {w x} {i j : Sit} (hi : i ∈ (tb key).partyList) (hj : j ∈ (tb key).partyList) (ne : i ≠ j) :
    handOf (tb key) [.batched w x] b j false i = cut (Form.span [(x.1, (tb key).groups x.2)]) ((b i).entry j) := by
  rw [handOf, if_neg ne, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, hi, List.mem_erase_of_ne (Ne.symm ne), hj])]
  simp only [Option.elim, reduceCtorEq, if_false]; rfl
theorem said_run (hk : key.committee = 1) (f : Face Tri) (n b i) (hi : i ∈ S1) (j) (hj : j ∈ S1) (ht : f.task = tb key) (hl : f.past.length = n) (hr : ∀ r ∈ f.past, r.request.1 = []) (hn : n < 19)
    (tg : ((rd key n).find? Linking.Field.Tags).isSome) (ne : i ≠ j) :
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) (rd key n) b j false i else listOf (tb key) (rd key n) b i)) := by
  have o := (tb_mem key).2 hi; have d : i ∈ (tb key).dealers := tb_dealers ▸ o
  have fs : (linkOf f i).fields = rd key n := by rw [(linkOf_batch hr i).1, ht, hl]; rfl
  have tk := (linkOf_task f i).trans ht; have pk := (linkOf_batch hr i).2
  revert tg fs
  refine rd_cases key (fun n F => (F.find? Linking.Field.Tags).isSome → (linkOf f i).fields = F →
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) F b j false i else listOf (tb key) F b i))) ?_ hk n hn
  refine ⟨nofun, nofun, fun _ e => ?_, nofun, fun _ _ _ _ _ => nofun, nofun, nofun, nofun, fun _ e => ?_, fun _ e => ?_, fun _ e => ?_, fun _ e => ?_⟩
  · rw [if_neg (by omega), list_echo d (w := "dealt") (Φ := []) (more := []) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "dealt") (Φ := []) (Ψ := [(false, 0)]) (by simp [taggedAt, e, pk, Field.entry]) pack_nil span_nil
      (form_p 0 (by decide) (by decide) (by decide)) (by decide) (by decide)
  · rw [if_neg (by omega), list_echo d (w := "gate") (Φ := [(false, 8), (true, 16)]) (more := [(false, 24), (false, 8)]) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "gate") (Ψ := [(false, 8), (true, 16)] ++ [(false, 24), (false, 8)]) (by simp [taggedAt, e, pk, tk, Field.entry, show (tb key).slots = 0 from rfl, d]) (fun _ => rfl) rfl
      (by rw [formOf, if_neg (by decide), if_pos rfl]; simp [Form.size, width]) (by decide) (by decide)
  · rw [if_neg (by omega), list_echo d (w := "locked") (Φ := []) (more := []) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "locked") (Φ := []) (Ψ := [(false, 0)]) (by simp [taggedAt, e, pk, Field.entry]) pack_nil span_nil
      (form_p 0 (by decide) (by decide) (by decide)) (by decide) (by decide)
  · rw [if_pos rfl, hand_spread o ((tb_mem key).2 hj) ne]
    exact spelt_of (nm := text "load") (Ψ := [(false, (tb key).groups 2816)]) (by simp [taggedAt, e, pk, tk, Field.piece]) (fun _ => rfl) rfl
      (form_p _ (by decide) (by decide) (by decide)) (by decide) (by rw [groups_tb]; decide)
  · rw [if_neg (by omega), list_echo d (w := "loaded") (Φ := [(false, (tb key).groups 2816)]) (more := []) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "loaded") (Ψ := [(false, (tb key).groups 2816)]) (by simp [taggedAt, e, pk, Field.entry]) (fun _ => rfl) rfl
      (form_p _ (by decide) (by decide) (by decide)) (by decide) (by rw [groups_tb]; decide)
theorem phase_at (key : KeyInfo) (n : ℕ) (j : Sit) : (phaseAt (tb key) n j).task = tb key ∧ (phaseAt (tb key) n j).party = j ∧ (phaseAt (tb key) n j).fields = bf key n :=
  ⟨(link_at key 0 j).1, rfl, by
    have e : (phaseAt (tb key) n j).task = tb key := (link_at key 0 j).1
    rw [Link.fields, e]; rfl⟩
theorem body_sum {l : Link Tri} {n j} (lt : l.task = tb key) (e : l.fields = bf key n) (hj : l.party = j) (hn : n < 4) (b : Message Tri) (o tags) :
    body l b o tags = if j ∈ (tb key).signers then pack (formAt n) b.sum else [] := by
  rw [body, e, bf_eq key n hn, hj, lt]
  by_cases u : j ∈ (tb key).signers <;> simp [Field.senders, u, show (tb key).receivers = ∅ from rfl]
theorem sum_run (f n) (b : Sit → Message Tri) (j) (h : Phased key f n) (hn : n < 3) :
    N.wire.sum f j (commonOf (tb key) (bf key n) b ν) (privateOf (tb key) (bf key n) b ct j) = some (cut (wide n) (∑ i ∈ (tb key).signers, (b i).sum)) := by
  have e := bf_eq key n (by omega)
  have cu := cut_run (l := linkOf f j) (b := b) (h j).1 (h j).2 (by rw [e]; simp)
  rw [linkOf_party] at cu
  let l' : Link Tri := { party := j, task := tb key, parts := [], runBelow := .inl 0, first := 0, keys := 0 }
  have u := heard_eq (l := l') (w := { pk := fun _ => [] }) (i := j) (b := b) (ν := ν) (ct := ct) (F := bf key n) (first := none) rfl rfl ⟨Nat.zero_ne_one, by rw [e]; simp⟩ rfl
  show ((linkOf f j).cut _ _).map _ = _
  rw [cu]
  refine congrArg some ((congrArg (·.sum) u).trans ?_)
  show ByteMove.Six.sumOf _ _ = _
  rw [ByteMove.Six.sumOf, e, ← span_at n (by omega)]
  simp
theorem pack_zero : ∀ f : MoulinHelped.Form, pack f 0 = zeros f.size
  | [] => rfl
  | x :: l => by
    rw [pack, show skip (span x) (0 : Vals) = 0 from rfl, pack_zero l, show x :: l = [x] ++ l from rfl, size_append]
    simp only [zeros, ← List.replicate_append_replicate]
    refine congrArg (· ++ _) ?_
    rw [sum_eq_zero fun _ _ => by simp]
    simp [le]
theorem deal_small (hk : key.committee = 1) (d : Bool) : (dealForm (tb key) d).size ≤ 2 ^ 30 := by
  have sz := (planned Tri MoulinHelped.ByteMove.Six.six_ok _ (tb_ok hk) rfl).sized.2.2.2
  have w : (tb key).width = 2 := by rw [Task.width, tb_dealers, tb_three]; rfl
  have a : (tb key).plan.signs = 62716 * 4 ∧ (tb key).plan.masks ≤ 2 ^ 21 ∧ (tb key).plan.kept ≤ 2 ^ 21 ∧ (tb key).plan.keptModQ ≤ 2 ^ 21 := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [Task.plan, Task.macCount, signers_card, Task.attempts]
  cases d <;> simp only [dealForm, w, Plan.count, Form.size, width, Check.ceilDiv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true, Bool.false_eq_true, if_false] <;> omega
theorem rd_private (hk : key.committee = 1) : ∀ n < 19, (∀ m, .packed m ∉ rd key n) ∧ ((rd key n).map (pcap (tb key))).sum < 2 ^ 40 := by
  have three := tb_three key
  have ro : ((tb key).rounders.sort (· ≤ ·)).length ≤ 6 := by rw [length_sort]; exact card_le_univ _
  have d0 := deal_small hk false; have d1 := deal_small hk true
  refine rd_cases key (fun n F => (∀ m, .packed m ∉ F) ∧ (F.map (pcap (tb key))).sum < 2 ^ 40) ?_ hk
  refine ⟨?_, ?_, ?_, ?_, fun n m _ _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨by simp, ?_⟩ <;>
    simp only [pcap, Field.senders, Field.piece, tb_dealers, three, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil, List.length_append, groups_tb,
      Task.receiverList, show (tb key).receivers = ∅ from rfl, sort_empty, show MoulinHelped.Form.size [] = 0 from rfl] <;> first | omega | decide
theorem framed_le (t : Task Tri) (F b j) : (framed t F b j).length = 4 + (commonOf t F b ν).length + (privateOf t F b ct j).length := by
  simp only [framed, List.length_append, le_length]; rfl
theorem small_run (hk : key.committee = 1) (n b j) : (framed (tb key) (rd key n) b j).length < 2 ^ 59 := by
  rw [framed_le]
  by_cases hn : n < 19
  · have := common_le (b := b) (rd_facts hk n hn).2.1; have := (rd_facts hk n hn).1
    have := private_le (t := tb key) (b := b) (rd_private hk n hn).1 j; have := (rd_private hk n hn).2
    omega
  by_cases u : n = 19
  · have e : rd key 19 = [.sum ((tb key).partyList.filter (· ∉ (tb key).signers)) [(false, 512 + 2788 * 4), (true, (8 + 8 * #(tb key).signers) * 4)]] := rfl
    rw [u, e, signers_card]
    simp [commonOf, privateOf, Field.sources, Field.targets]
    erw [pack_length]; decide
  · have e : rd key n = [] := List.getD_eq_default _ _ (by show 20 ≤ n; omega)
    rw [e]; simp [commonOf, privateOf]
theorem small_phase (n b j) : (framed (tb key) (bf key n) b j).length < 2 ^ 59 := by
  rw [framed_le]
  by_cases hn : n < 4
  · rw [bf_eq key n hn]
    interval_cases n <;> simp [commonOf, privateOf, Field.sources, Field.targets, formAt] <;> (erw [pack_length]; decide)
  · have e : bf key n = [] := List.getD_eq_default _ _ (by show 4 ≤ n; omega)
    rw [e]; simp [commonOf, privateOf]
theorem formats : Formats := fun N key hk => by
  refine ⟨fun n b j _ hn => unframe_at ((common_le (rd_facts hk n hn).2.1).trans_lt (rd_facts hk n hn).1),
    fun n b j _ hn => unframe_at ((common_le (by rw [bf_eq key n (by omega)]; simp)).trans_lt ?_), fun b j _ => first_run hk b j,
    common_run hk, fun n b j _ _ => own_run hk n b j, fun f n b i hi j hj a c d _ => said_run hk f n b i hi j hj a c d, fun f n b j _ => sum_run f n b j, fun f n b j h hn => ?_,
    fun b j u => ?_, fun b j u => ?_, small_run hk, small_phase⟩
  · rw [bf_eq key n (by omega)]; interval_cases n <;> simp [cap, formAt, Form.size, width]
  · exact (body_sum (h j).1 (h j).2 (linkOf_party f j) hn ..).trans (body_sum (phase_at key n j).1 (phase_at key n j).2.2 rfl hn ..).symm
  · exact (body_sum (phase_at key 0 j).1 (phase_at key 0 j).2.2 rfl (by decide) ..).trans (if_pos u)
  · exact (body_sum (phase_at key 3 j).1 (phase_at key 3 j).2.2 rfl (by decide) ..).trans (if_pos u)
end MoulinHelped.Sealed.OnBytes.RunSix
