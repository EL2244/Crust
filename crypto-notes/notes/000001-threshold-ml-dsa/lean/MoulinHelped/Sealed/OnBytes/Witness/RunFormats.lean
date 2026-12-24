import MoulinHelped.Sealed.OnBytes.Witness.RunFormatsBase
/-! # The formats read the replies of the run on bytes -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority MoulinHelped.Byte
open MoulinHelped.ByteMove.Two (Tri Sit tb commonOf privateOf zeros handOf listOf listed heard)
open MoulinHelped.ByteMove.Two.Walk (cutOf cut_eq handed_eq heard_eq mem_ps pieceAt listed_first First nth_zero kept_zero unpack_pack')
open MoulinHelped.ByteMove.Two.Script (Kind)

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
    P 17 [.batched "load" (false, 2816)] ∧ P 18 [.echo "loaded" S S [(false, t.groups 2816)]]) (hk : key.committee = 0) : ∀ n < 19, P n (rd key n) := by
  have sz := (planned Tri MoulinHelped.ByteMove.Two.trio_ok _ (Kind.ok (.inr ⟨key, hk, rfl⟩)) rfl).sized.2.2.2
  obtain ⟨a0, a1, a2, a3, a4, a10, a12, a14, a15, a16, a17, a18⟩ := h
  intro n hn
  interval_cases n
  exacts [a0, a1, a2, a3, a4 4 _ (by omega) (by omega) (by decide), a4 5 _ (by omega) (by omega) (by decide), a4 6 _ (by omega) (by omega) (by decide),
    a4 7 _ (by omega) (by omega) (by decide), a4 8 _ (by omega) (by omega) (by decide), a4 9 _ (by omega) (by omega) (by decide), a10,
    a4 11 (16 * (tb key).plan.k1 - 16) (by omega) (by omega) (by omega), a12, a4 13 (16 * (tb key).plan.k2) (by omega) (by omega) (by omega), a14, a15, a16, a17, a18]
theorem groups_tb (key : KeyInfo) (n : ℕ) : (tb key).groups n = (n + 1) / 2 := by
  rw [Task.groups, show (tb key).f = 1 from rfl]; simp [Check.ceilDiv]
theorem rd_facts (hk : key.committee = 0) : ∀ n < 19, ((rd key n).map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ rd key n → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ rd key n) ∧ (1 ≤ n → Field.nonces ∉ rd key n) := by
  refine rd_cases key (fun n F => (F.map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ F → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ F) ∧ (1 ≤ n → Field.nonces ∉ F)) ?_ hk
  refine ⟨?_, ?_, ?_, ?_, fun n m _ _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, by simp +contextual, by simp, by simp⟩ <;>
    simp [cap, Form.size, width, groups_tb]
  omega
theorem signers_tb (key : KeyInfo) : (tb key).signers = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
  show ({j ∈ univ | Tri.point j ∈ ({1, 2} : Finset ℕ)} : Finset Sit) = _; decide
theorem signers_card (key : KeyInfo) : #(tb key).signers = 2 := by rw [signers_tb]; rfl
/-- The forms of the four rounds. -/
def formAt (n : ℕ) : MoulinHelped.Form := [[(true, 1536)], [(false, 1), (true, 8)], [(false, 4), (true, 16)], [(false, 1280)]].getD n []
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
theorem common_run (hk : key.committee = 0) (n) (b rid) (h1 : 1 ≤ n) (hn : n < 19) : ∃ r, N.wire.common (tb key) n rid 0 (commonOf (tb key) (rd key n) b ν) = some r ∧
    ByteMove.Two.Fits (tb key) (rd key n) b r ∧ r.request.1 = [] := by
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
theorem own_run (hk : key.committee = 0) (n) (b : Sit → Message Tri) (j) (hn : n < 19) :
    N.wire.own (tb key) n j ((b j).entry j) (privateOf (tb key) (rd key n) b ct j) = some (handOf (tb key) (rd key n) b j, 0) := by
  let l : Link Tri := { linkAt (tb key) n j with last := { entry := fun _ => (b j).entry j } }
  have cu := (cut_parts (cut_run (l := l) (b := b) (link_at key n j).1 (link_at key n j).2 (rd_facts hk n hn).2.2.1)).2
  show (ownCut l _).map _ = _
  erw [cu]
  exact congrArg some (Prod.ext (received_run (l := l) _ rfl (link_at key n j).1 rfl rfl rfl) (tags_zero _ rfl))
theorem first_run (hk : key.committee = 0) (b j) : N.wire.nonces (tb key) (commonOf (tb key) (rd key 0) b ν) = some 0 ∧ privateOf (tb key) (rd key 0) b ct j = [] := by
  have k : Kind (tb key) := .inr ⟨key, hk, rfl⟩
  refine ⟨?_, by simp [privateOf, rd, ByteMove.Two.at', Task.rounds, Field.sources, Field.targets]⟩
  have cu := (cut_parts (cut_run (b := b) (link_at key 0 j).1 (link_at key 0 j).2 (rd_facts hk 0 (by omega)).2.2.1)).1
  rw [(link_at key 0 j).1, (link_at key 0 j).2] at cu
  have e : commonCut (tb key) [.nonces] = commonCut (tb key) (rd key 0) := by
    funext y; simp [commonCut, rd, ByteMove.Two.at', Task.rounds, Field.common]
  show (commonCut _ _ _).map _ = _
  rw [e, cu]
  refine congrArg some (funext fun i => ?_)
  have := (listed_first (t := tb key) (F := rd key 0) (b := b) (ν := ν) (ct := ct) ⟨⟨_, rfl, by simp [ByteBlame.Road.isList]⟩,
    fun j => List.mem_append_left _ (k.olds j)⟩ (linkAt (tb key) 0 j).party i).1
  show block 64 (Option.elim (Cut.listed _ i) _ _) 0 = _
  erw [this]
  exact block_zeros
/-- The entry of party i in a round whose one list is an echo among all. -/
theorem list_echo {t : Task Tri} (k : Kind t) {F w Φ more} (i : Sit) (h : listed t F i = some (.echo w t.partyList t.partyList Φ more)) :
    listOf t F b i = cut (Form.span (Φ ++ more)) ((b i).entry i) := by
  rw [listOf, h]; simp only [Option.elim, Field.entry, k.k, if_true, k.dealers i]
theorem hand_spread {t : Task Tri} (k : Kind t) {w x} {i j : Sit} (ne : i ≠ j) :
    handOf t [.batched w x] b j false i = cut (Form.span [(x.1, t.groups x.2)]) ((b i).entry j) := by
  rw [handOf, if_neg ne, List.find?_cons_of_pos (by simp [Field.sources, Field.senders, Field.targets, Task.partyList, k.old, Ne.symm ne])]
  simp only [Option.elim, reduceCtorEq, if_false]; rfl
theorem said_run (hk : key.committee = 0) (f : Face Tri) (n b i j) (ht : f.task = tb key) (hl : f.past.length = n) (hr : ∀ r ∈ f.past, r.request.1 = []) (hn : n < 19)
    (tg : ((rd key n).find? Linking.Field.Tags).isSome) (ne : i ≠ j) :
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) (rd key n) b j false i else listOf (tb key) (rd key n) b i)) := by
  have k : Kind (tb key) := .inr ⟨key, hk, rfl⟩
  have o := k.olds i; have d := k.dealers i
  have fs : (linkOf f i).fields = rd key n := by rw [(linkOf_batch hr i).1, ht, hl]; rfl
  have tk := (linkOf_task f i).trans ht; have pk := (linkOf_batch hr i).2
  revert tg fs
  refine rd_cases key (fun n F => (F.find? Linking.Field.Tags).isSome → (linkOf f i).fields = F →
    Spelt (N.wire.said f i (if n = 17 then handOf (tb key) F b j false i else listOf (tb key) F b i))) ?_ hk n hn
  refine ⟨nofun, nofun, fun _ e => ?_, nofun, fun _ _ _ _ _ => nofun, nofun, nofun, nofun, fun _ e => ?_, fun _ e => ?_, fun _ e => ?_, fun _ e => ?_⟩
  · rw [if_neg (by omega), list_echo k i (w := "dealt") (Φ := []) (more := []) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "dealt") (Φ := []) (Ψ := [(false, 0)]) (by simp [taggedAt, e, pk, Field.entry]) pack_nil span_nil
      (form_p 0 (by decide) (by decide) (by decide)) (by decide) (by decide)
  · rw [if_neg (by omega), list_echo k i (w := "gate") (Φ := [(false, 8), (true, 16)]) (more := [(false, 24), (false, 8)]) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "gate") (Ψ := [(false, 8), (true, 16)] ++ [(false, 24), (false, 8)]) (by simp [taggedAt, e, pk, tk, Field.entry, k.k, d]) (fun _ => rfl) rfl
      (by rw [formOf, if_neg (by decide), if_pos rfl]; simp [Form.size, width]) (by decide) (by decide)
  · rw [if_neg (by omega), list_echo k i (w := "locked") (Φ := []) (more := []) (by simp [listed, Field.senders, o])]
    exact spelt_of (nm := text "locked") (Φ := []) (Ψ := [(false, 0)]) (by simp [taggedAt, e, pk, Field.entry]) pack_nil span_nil
      (form_p 0 (by decide) (by decide) (by decide)) (by decide) (by decide)
  · rw [if_pos rfl, hand_spread k ne]
    exact spelt_of (nm := text "load") (Ψ := [(false, (tb key).groups 2816)]) (by simp [taggedAt, e, pk, tk, Field.piece]) (fun _ => rfl) rfl
      (form_p _ (by decide) (by decide) (by decide)) (by decide) (by rw [groups_tb]; decide)
  · rw [if_neg (by omega), list_echo k i (w := "loaded") (Φ := [(false, (tb key).groups 2816)]) (more := []) (by simp [listed, Field.senders, o])]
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
  show ByteMove.Two.sumOf _ _ = _
  rw [ByteMove.Two.sumOf, e, ← span_at n (by omega)]
  simp
theorem pack_zero : ∀ f : MoulinHelped.Form, pack f 0 = zeros f.size
  | [] => rfl
  | x :: l => by
    rw [pack, show skip (span x) (0 : Vals) = 0 from rfl, pack_zero l, show x :: l = [x] ++ l from rfl, size_append]
    simp only [zeros, ← List.replicate_append_replicate]
    refine congrArg (· ++ _) ?_
    rw [sum_eq_zero fun _ _ => by simp]
    simp [le, List.eq_replicate_iff]
theorem deposit_run (past : List (Broadcast Tri)) (j) (b : Message Tri) (h : past.length = 18) :
    List.ofFn (N.wire.code (tb key) j past (b, fun _ => none, 0)) = if j ∈ (tb key).signers then [] else pack termForm b.sum := by
  have e (b : Message Tri) (o) : body (linkAt (tb key) (past.length + 1) j) b o 0 = if j ∈ (tb key).signers then [] else pack termForm b.sum := by
    rw [body, (link_at key _ j).2, h, show rd key (18 + 1) = [.sum ((tb key).partyList.filter (· ∉ (tb key).signers))
      [(false, 512 + 2788 * 4), (true, (8 + 8 * #(tb key).signers) * 4)]] from rfl, signers_card]
    have o : j ∈ (tb key).partyList := by simp [Task.partyList, Task.parties]
    by_cases u : j ∈ (tb key).signers
    · rw [List.filter_cons_of_neg (by simp [Field.senders, linkAt, u]), if_pos u]; rfl
    · rw [List.filter_cons_of_pos (by simp [Field.senders, linkAt, u, o]), if_neg u]
      simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact if_pos (by rw [(link_at key _ j).1]; rfl)
  have len (b : Message Tri) : (if j ∈ (tb key).signers then [] else pack termForm b.sum).length = if j ∈ (tb key).signers then 0 else 64428 := by
    split_ifs
    · rfl
    · rw [Byte.pack_length]; decide
  have s : N.wire.size (tb key) j past = if j ∈ (tb key).signers then 0 else 64428 := by
    show min (body _ _ _ _).length _ = _
    rw [e, len]; split_ifs <;> omega
  refine List.ext_getElem (by rw [List.length_ofFn, s, len]) fun k h1 h2 => ?_
  rw [List.getElem_ofFn]
  show (body _ _ _ _).getD _ 0 = _
  rw [e]; exact List.getD_eq_getElem _ _ h2
theorem formats : Formats := fun N key hk => by
  have k : Kind (tb key) := .inr ⟨key, hk, rfl⟩
  refine ⟨fun n b j hn => unframe_at ((common_le k (rd_facts hk n hn).2.1).trans_lt (rd_facts hk n hn).1),
    fun n b j hn => unframe_at ((common_le k (by rw [bf_eq key n (by omega)]; simp)).trans_lt ?_), first_run hk,
    common_run hk, fun n b j _ => own_run hk n b j, fun f n b i j a c d _ => said_run hk f n b i j a c d, sum_run, fun f n b j h hn => ?_,
    fun b j u => ?_, fun b j u => ?_, deposit_run⟩
  · rw [bf_eq key n (by omega)]; interval_cases n <;> simp [cap, formAt, Form.size, width]
  · exact (body_sum (h j).1 (h j).2 (linkOf_party f j) hn ..).trans (body_sum (phase_at key n j).1 (phase_at key n j).2.2 rfl hn ..).symm
  · exact (body_sum (phase_at key 0 j).1 (phase_at key 0 j).2.2 rfl (by decide) ..).trans (if_pos u)
  · exact (body_sum (phase_at key 3 j).1 (phase_at key 3 j).2.2 rfl (by decide) ..).trans (if_pos u)
end MoulinHelped.Sealed.OnBytes.Run
