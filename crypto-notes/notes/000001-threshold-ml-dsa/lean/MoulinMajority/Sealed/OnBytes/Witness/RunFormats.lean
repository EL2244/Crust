import MoulinMajority.Sealed.OnBytes.Witness.RunFormatsBase
/-! # The formats read the replies of the run on bytes -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Run
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Byte
open MoulinMajority.ByteMove.Run (Tri Sit commonOf privateOf zeros handOf listOf listed heard)
open MoulinMajority.ByteMove.Run.Walk (cutOf cut_eq handed_eq heard_eq mem_ps pieceAt listed_first First nth_zero kept_zero unpack_pack')
open MoulinMajority.ByteMove.Run.Script (Kind)
open MoulinMajority.ByteMove.Run.Sign (wf)
open MoulinMajority.Witness (tb)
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
  have sz := (planned Tri (Witness.trio_ok 1) _ (Witness.tb_ok key hk) rfl).sized.2.2.2
  obtain ⟨a0, a1, a2, a3, a4, a10, a12, a14, a15, a16, a17, a18⟩ := h
  intro n hn
  interval_cases n
  exacts [a0, a1, a2, a3, a4 4 _ (by omega) (by omega) (by decide), a4 5 _ (by omega) (by omega) (by decide), a4 6 _ (by omega) (by omega) (by decide),
    a4 7 _ (by omega) (by omega) (by decide), a4 8 _ (by omega) (by omega) (by decide), a4 9 _ (by omega) (by omega) (by decide), a10,
    a4 11 (16 * (tb key).plan.k1 - 16) (by omega) (by omega) (by omega), a12, a4 13 (16 * (tb key).plan.k2) (by omega) (by omega) (by omega), a14, a15, a16, a17, a18]
theorem groups_tb (key : KeyInfo) (n : ℕ) : (tb key).groups n = (n + 1) / 2 := by simp [Task.groups, Witness.tb_f, Check.ceilDiv]
theorem rd_facts (hk : key.committee = 0) : ∀ n < 19, ((rd key n).map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ rd key n → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ rd key n) ∧ (1 ≤ n → Field.nonces ∉ rd key n) := by
  refine rd_cases key (fun n F => (F.map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ F → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ F) ∧ (1 ≤ n → Field.nonces ∉ F)) ?_ hk
  refine ⟨?_, ?_, ?_, ?_, fun n m _ _ _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, by simp +contextual, by simp, by simp⟩ <;>
    simp [cap, Form.size, width, groups_tb]
  omega
theorem wf_facts (key : KeyInfo) : ∀ n < 5, ((wf (tb key) n).map cap).sum < 2 ^ 32 ∧ (∀ w s s' f m, .echo w s s' f m ∈ wf (tb key) n → s = (tb key).partyList) ∧
    (∀ a a', Field.ciphertexts a a' ∉ wf (tb key) n) ∧ Field.nonces ∉ wf (tb key) n := by
  intro n hn
  interval_cases n <;> refine ⟨?_, by simp +contextual [wf, onlineRounds], by simp [wf, onlineRounds], by simp [wf, onlineRounds]⟩ <;>
    simp [wf, onlineRounds, cap, Form.size, width, groups_tb]
theorem round_at (key : KeyInfo) (n : ℕ) : roundAt (tb key) n = (tb key, rd key n) := by
  have : ¬ ((tb key).slots ≠ 0 ∧ 18 ≤ n) := fun h => h.1 rfl
  simp only [roundAt, if_neg this]; rfl
theorem link_at (key : KeyInfo) (n : ℕ) (j : Sit) : (linkAt (tb key) n j).task = tb key ∧ (linkAt (tb key) n j).fields = rd key n := by
  have := round_at key n
  exact ⟨congrArg (·.1) this, congrArg (·.2) this⟩
theorem common_run (hk : key.committee = 0) (n) (b rid) (h1 : 1 ≤ n) (hn : n < 19) : ∃ r, N.wire.common (tb key) n rid 0 (commonOf (tb key) (rd key n) b ν) = some r ∧
    ByteMove.Run.Fits (tb key) (rd key n) b r ∧ r.request.1 = [] := by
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
  refine ⟨?_, by simp [privateOf, rd, ByteMove.Run.at', Task.rounds, Field.sources, Field.targets]⟩
  have cu := (cut_parts (cut_run (b := b) (link_at key 0 j).1 (link_at key 0 j).2 (rd_facts hk 0 (by omega)).2.2.1)).1
  rw [(link_at key 0 j).1, (link_at key 0 j).2] at cu
  have e : commonCut (tb key) [.nonces] = commonCut (tb key) (rd key 0) := by
    funext y; simp [commonCut, rd, ByteMove.Run.at', Task.rounds, Field.common]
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
theorem named {w : String} {y : Bytes} {a c : Fin 256} {r : Bytes} (e : text w = a :: c :: r) (h : a ≠ 84 ∧ (a = 103 → c ≠ 97)) :
    text w ++ y ≠ text "T" ∧ text w ++ y ≠ text "gate" := by
  rw [e]
  exact ⟨fun u => h.1 (List.cons.inj (u.trans (show text "T" = [84] by decide))).1, fun u => by
    have := List.cons.inj (u.trans (show text "gate" = [103, 97, 116, 101] by decide))
    exact h.2 this.1 (List.cons.inj this.2).1⟩
theorem entries_run (hk : key.committee = 0) (f n) (b : Sit → Message Tri) (j) (h : Phased key f n) (hn : n < 5) :
    let x := if n = 1 then handOf (tb key) (wf (tb key) n) b j false else listOf (tb key) (wf (tb key) n) b
    N.wire.entries f j ((b j).entry j) (commonOf (tb key) (wf (tb key) n) b ν) (privateOf (tb key) (wf (tb key) n) b ct j) = some (x, 0) ∧
    (2 ≤ n → N.wire.unlisted f.task f.depth (N.wire.listed f x) = x) ∧ (n ≤ 1 → listOf (tb key) (wf (tb key) n) b = 0) ∧
    ∀ i ≠ j, Spelt (N.wire.said f i (x i)) := by
  intro x
  have k : Kind (tb key) := .inr ⟨key, hk, rfl⟩
  obtain ⟨ht, hd, -, -, fs, sp⟩ := h
  obtain ⟨-, -, c, d⟩ := wf_facts key n hn
  have tk (i) := (linkOf_task f i).trans ht
  have pk (i) (w : String) (hw : (text w).length ≤ 16) : (text w ++ (linkOf f i).picks).length < 2 ^ 64 := by
    have := picks_short f i; rw [List.length_append]; omega
  have one (n w h m) (e : wf (tb key) n = [.echo w (tb key).partyList (tb key).partyList [(h, m)]]) (i) :
      listOf (tb key) (wf (tb key) n) b i = cut (Form.span [(h, m)]) ((b i).entry i) := by
    rw [e]; exact list_echo k i (F := [.echo w _ _ [(h, m)]]) (w := w) (Φ := [(h, m)]) (more := []) (by simp [listed, Field.senders, k.olds i])
  refine ⟨?_, fun h2 => ?_, fun h1 => ?_, fun i ne => ?_⟩
  · let l : Link Tri := { linkOf f j with last := { entry := fun _ => (b j).entry j } }
    have lf : l.fields = wf (tb key) n := fs j
    have cu := cut_run (l := l) (b := b) (tk j) lf c
    have pj : l.party = j := linkOf_party f j
    rw [pj] at cu
    show (if l.fields.any _ then none else (l.cut _ _).map _) = _
    rw [lf]
    refine (if_neg (by interval_cases n <;> exact Bool.false_ne_true)).trans ?_
    rw [cu]
    refine congrArg some (Prod.ext ?_ (tags_zero _ rfl))
    by_cases u : n = 1
    · simp only [sp, u, decide_true, if_true, x]
      exact congrFun (received_run (l := l) (F := wf (tb key) 1) (b := b) _ rfl (tk j) pj rfl rfl) false
    · simp only [sp, u, decide_false, Bool.false_eq_true, if_false, x]
      let l' : Link Tri := { party := j, task := tb key, parts := [], runBelow := .inl 0, first := 0, keys := 0 }
      have h := heard_eq (l := l') (w := { pk := fun _ => [] }) (i := j) (b := b) (ν := ν) (ct := ct) (F := wf (tb key) n) (first := none) rfl rfl ⟨Nat.zero_ne_one, d⟩ rfl
      rw [tk j]
      exact congrArg (·.list) h
  · obtain ⟨w, h, m, e, fm⟩ : ∃ w h m, wf (tb key) n = [.echo w (tb key).partyList (tb key).partyList [(h, m)]] ∧
        (if n = 2 then (true, 8 * Form.size [(h, m)] / 23) else (false, 8 * Form.size [(h, m)] / 44)) = (h, m) := by
      interval_cases n
      exacts [⟨_, _, _, rfl, by rw [if_pos rfl, size_q]⟩, ⟨_, _, _, rfl, by rw [if_neg (by omega), size_p]⟩, ⟨_, _, _, rfl, by rw [if_neg (by omega), size_p]⟩]
    have xe (i) : x i = cut (Form.span [(h, m)]) ((b i).entry i) := by simp only [x, if_neg (show n ≠ 1 by omega)]; exact one n w h m e i
    have le : N.wire.listed f x = (tb key).partyList.flatMap fun i => pack [(h, m)] (x i) := by
      show f.task.partyList.flatMap _ = _
      rw [ht]
      refine List.flatMap_congr fun i _ => ?_
      simp only [fs i, e, tk i, List.flatMap_cons, List.flatMap_nil, List.append_nil, Field.entry, ite_self]
    have ln : (N.wire.listed f x).length / #(tb key).parties = Form.size [(h, m)] := by
      have three : (tb key).partyList.length = 3 := by rw [olds_three k]; rfl
      rw [le, List.length_flatMap, k.old, card_fin]
      rw [List.map_congr_left (g := fun _ => Form.size [(h, m)]) fun _ _ => pack_length .., List.map_const', List.sum_replicate, three, smul_eq_mul]
      show _ / 3 = _; omega
    funext i
    show (if i ∈ f.task.parties then unpack [if f.depth = 2 then (true, 8 * (_ / #f.task.parties) / 23) else (false, 8 * (_ / #f.task.parties) / 44)]
      ((List.drop (_ / #f.task.parties * f.task.partyList.idxOf i) _).take (_ / #f.task.parties)) else 0) = _
    rw [ht, ln, hd, fm, if_pos (k.old ▸ mem_univ i), le, piece_at _ _ (fun _ => pack_length ..) _ (k.olds i), unpack_pack, xe, cut_cut]
  · funext i
    interval_cases n
    · rw [show wf (tb key) 0 = [.echo "sign" (tb key).partyList (tb key).partyList] from rfl, list_echo k i (w := "sign") (Φ := []) (more := []) (by simp [listed, Field.senders, k.olds i])]
      funext u; simp [cut, Form.span]
    · simp [listOf, listed, wf, onlineRounds]
  · have e := fs i
    obtain rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    · simp only [x, if_neg (show 0 ≠ 1 by omega)]
      rw [show wf (tb key) 0 = [.echo "sign" (tb key).partyList (tb key).partyList] from rfl] at e ⊢
      rw [list_echo k i (w := "sign") (Φ := []) (more := []) (by simp [listed, Field.senders, k.olds i])]
      have nm := named (w := "sign") (y := (linkOf f i).picks) rfl (by decide)
      exact spelt_of (Φ := []) (Ψ := [(false, 0)]) (by simp [taggedAt, e, Field.entry]) pack_nil span_nil
        (form_p 0 nm.1 nm.2 (by show [_] ≠ _; decide)) (pk i "sign" (by decide)) (by decide)
    · simp only [x, if_true]
      rw [show wf (tb key) 1 = [.batched "w" (true, 1536 * 1)] from rfl] at e ⊢
      rw [hand_spread k ne]
      refine spelt_of (Ψ := [(true, (tb key).groups (1536 * 1))]) (by simp [taggedAt, e, tk, Field.piece]) (fun _ => rfl) rfl
        (form_q _ (fun u => ?_) (fun u => ?_) rfl) (pk i "w" (by decide)) (by rw [groups_tb]; decide)
      all_goals exact absurd (congrArg (·.take 1) u) (by show [_] ≠ _; decide)
    · simp only [x, if_neg (show 2 ≠ 1 by omega)]
      rw [one 2 _ _ _ rfl]
      have nm := named (w := "w listed") (y := (linkOf f i).picks) rfl (by decide)
      exact spelt_of (by simp [taggedAt, e, wf, onlineRounds, Field.entry]) (fun _ => rfl) rfl
        (form_q _ nm.1 nm.2 rfl) (pk i "w listed" (by decide)) (by rw [groups_tb]; decide)
    · simp only [x, if_neg (show 3 ≠ 1 by omega)]
      rw [one 3 _ _ _ rfl]
      have nm := named (w := "gv") (y := (linkOf f i).picks) rfl (by decide)
      exact spelt_of (by simp [taggedAt, e, wf, onlineRounds, Field.entry]) (fun _ => rfl) rfl
        (form_p _ nm.1 nm.2 (by show [_] ≠ _; decide)) (pk i "gv" (by decide)) (by decide)
    · simp only [x, if_neg (show 4 ≠ 1 by omega)]
      rw [one 4 _ _ _ rfl]
      have nm := named (w := "acc") (y := (linkOf f i).picks) rfl (by decide)
      exact spelt_of (by simp [taggedAt, e, wf, onlineRounds, Field.entry]) (fun _ => rfl) rfl
        (form_p _ nm.1 nm.2 (by show [_] ≠ _; decide)) (pk i "acc" (by decide)) (by decide)
theorem formats : Formats := fun N key hk => by
  have k : Kind (tb key) := .inr ⟨key, hk, rfl⟩
  refine ⟨fun n b j hn => unframe_at ((common_le k (rd_facts hk n hn).2.1).trans_lt (rd_facts hk n hn).1),
    fun n b j hn => unframe_at ((common_le k (wf_facts key n hn).2.1).trans_lt (wf_facts key n hn).1), first_run hk,
    common_run hk, fun n b j _ => own_run hk n b j, fun f n b i j a c d _ => said_run hk f n b i j a c d, entries_run hk, fun f b j tags h => ?_, fun f b j tags h => ?_⟩
  · show unpack _ (body (linkOf f j) b [] tags) = _
    rw [body, h.2.2.2.2.1 j, linkOf_task, linkOf_party, h.1, show wf (tb key) 1 = [.batched "w" (true, 1536)] from rfl,
      List.filter_cons_of_pos (by exact decide_eq_true (k.olds j))]
    simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, unpack_append, unpack_pack']; rfl
  · show body (linkOf f j) b [] tags = _
    rw [body, h.2.2.2.2.1 j, linkOf_task, linkOf_party, h.1, show wf (tb key) 5 = [.toCoordinator (tb key).partyList [(true, 1280)]] from rfl,
      List.filter_cons_of_pos (by exact decide_eq_true (k.olds j))]
    simp only [List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
end MoulinMajority.Sealed.OnBytes.Run
