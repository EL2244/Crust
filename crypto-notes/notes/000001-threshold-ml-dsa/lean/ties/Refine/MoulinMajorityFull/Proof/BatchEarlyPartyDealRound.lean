import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyDealSizes
import Refine.MoulinMajorityFull.Proof.BatchEarlyPartyRound
import Refine.MoulinMajorityFull.Proof.ReshareDealPartyTrade
open _root_.Rust MoulinMajority MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

theorem deal_formed {H : Here G} (hn : H.l.n = 1) (htr : H.l.attempts = 0) {rest : List (MoulinMajority.Field G)}
    (hfl : H.l.task.rounds.getD 1 [] = .deal false :: .deal true :: rest)
    (hrT : ∀ f ∈ rest, Tagged f = false) (hrS : ∀ f ∈ rest, ∀ w x, f ≠ .batched w x)
    (hrN : ∀ f ∈ rest, f ≠ .nonces ∧ ∀ a b, f ≠ .ciphertexts a b)
    {f more : alloc.vec.Vec wire.Field} (hf : List.Forall₂ (FieldIs H.l.task 1 false) f.val [.deal false, .deal true])
    (hmore : List.Forall₂ (FieldIs H.l.task 1 false) more.val rest)
    {dl data : alloc.vec.Vec (alloc.vec.Vec U8)} (hdl : dl.val.length = 2) (hlen : data.val.length = rest.length)
    (hdeal : H.l.party ∈ H.l.task.dealers → ∀ b : Bool,
      Yields X.toTables (H.entry (dealBody H.l.task H.l.party H.own) (.deal b)) (bytes (dl.val[if b then 1 else 0]!).val))
    (hsent : ∀ k (hk : k < rest.length), H.l.party ∈ rest[k].senders H.l.task →
      Yields X.toTables (H.entry (dealBody H.l.task H.l.party H.own) rest[k]) (bytes (data.val[k]'(hlen ▸ hk)).val))
    {fs' : alloc.vec.Vec wire.Field} {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} (hfs : fs'.val = f.val ++ more.val)
    (hdt : dt'.val = dl.val ++ data.val) :
    Round X.toTables fs' dt' H (dealBody H.l.task H.l.party H.own) ∅ false false .other := by
  wlog hf0 : H.staged .other = H generalizing H with W
  · refine round_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  have hF : H.l.fields = .deal false :: .deal true :: rest := by rw [Link.fields, if_pos htr, hn]; exact hfl
  have h2 : f.val.length = 2 := by simpa using hf.length_eq
  have hm := hmore.length_eq
  have hlen' : dt'.val.length = fs'.val.length := by
    rw [hdt, hfs, List.length_append, List.length_append]; omega
  refine round_of_formed X.toTables ⟨false, by rw [hf0, hF, hfs, hn]; exact List.rel_append hf hmore⟩ hlen' ?_ ?_ ?_ ?_ ?_
  · intro k hk g hg hs
    rw [hf0] at hg ⊢
    rw [hF] at hg
    have hat : ∀ j (hj : j < dl.val.length) (hj' : j < dt'.val.length), dt'.val[j] = dl.val[j]! := by
      intro j hj hj'
      rw [List.getElem_of_eq hdt, List.getElem_append_left hj, getElem!_pos dl.val j hj]
    rcases k with _ | _ | k
    · simp at hg; subst hg
      have hd : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hs
      rw [hat 0 (by omega) _]
      simpa using hdeal hd false
    · simp at hg; subst hg
      have hd : H.l.party ∈ H.l.task.dealers := by simpa [Field.senders] using hs
      rw [hat 1 (by omega) _]
      simpa using hdeal hd true
    · have hk' : k < rest.length := by
        simp only [List.getElem?_cons_succ] at hg; exact (List.getElem?_eq_some_iff.1 hg).1
      have hg' : rest[k] = g := by
        simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hk', Option.some.injEq] at hg; exact hg
      subst hg'
      have e : dt'.val[k + 2] = data.val[k]'(hlen ▸ hk') := by
        rw [List.getElem_of_eq hdt, List.getElem_append_right (by omega)]
        congr 1; omega
      rw [e]
      exact hsent k hk' hs
  · refine ⟨fun h => ?_, fun a b h => ?_, fun a h => ?_, fun a h => ?_⟩ <;> rw [hf0, hF] at h
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · rcases List.mem_cons.1 h with h | h
        · cases h
        · exact absurd rfl (hrN _ h).1
    · rcases List.mem_cons.1 h with h | h
      · cases h
      · rcases List.mem_cons.1 h with h | h
        · cases h
        · exact absurd rfl ((hrN _ h).2 a b)
    · intro _ hn0; omega
    · intro _ hn2; omega
  · intro k g hg _ htc
    rw [hf0, hF] at hg
    have hm := List.mem_of_getElem? hg
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [tagCount] at htc
    rcases List.mem_cons.1 hm with rfl | hm
    · simp [tagCount] at htc
    have := hrT g hm
    cases g <;> simp_all [Tagged, tagCount]
  · intro cr k hk w xf hg
    rw [hf0, hF] at hg
    have hm := List.mem_of_getElem? hg
    rcases List.mem_cons.1 hm with h | hm
    · cases h
    rcases List.mem_cons.1 hm with h | hm
    · cases h
    exact absurd rfl (hrS _ hm w xf)
  · intro k hk g hg hm'
    rw [hf0, hF] at hg
    have hm := List.mem_of_getElem? hg
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hm'
    rcases List.mem_cons.1 hm with rfl | hm
    · cases hm'
    have := hrT g hm
    cases g <;> simp_all [Tagged]

theorem deal_round (hG : G.Ok) (h64 : System.Platform.numBits = 64) {s : Stage} {x : link.Link} {H : Here G} (hx : LinkIs x H s) (hn : H.l.n = 1)
    (hfit : LinkFits H.l.task) (htr : H.l.attempts = 0) (hsh : H.l.task.attempts ≠ 0 → H.bare = false → s = .shows)
    (hlen : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
    (hruns : s = .shows → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64) (hnew : H.l.task.receivers = ∅)
    (hc21 : ∀ b, ceilDiv (H.l.task.plan.count H.l.task b).1 H.l.task.width ≤ 2 ^ 21 ∧
      ceilDiv (H.l.task.plan.count H.l.task b).2 H.l.task.width ≤ 2 ^ 21)
    {rest : List (MoulinMajority.Field G)} (hrest : rest = [] ∨ rest = [.octets H.l.task.partyList, .word 64])
    (hfl : H.l.task.rounds.getD 1 [] = .deal false :: .deal true :: rest)
    {f more : alloc.vec.Vec wire.Field} (hf : List.Forall₂ (FieldIs H.l.task 1 false) f.val [.deal false, .deal true])
    (hmore : List.Forall₂ (FieldIs H.l.task 1 false) more.val rest) (hthin : ∀ c ∈ more.val, c.other_entry.val.length ≤ 4)
    {dl data : alloc.vec.Vec (alloc.vec.Vec U8)} (hdl : dl.val.length = 2) (hlen' : data.val.length = rest.length)
    (hdeal : H.l.party ∈ H.l.task.dealers → ∀ b : Bool,
      Yields X.toTables (H.entry (dealBody H.l.task H.l.party H.own) (.deal b)) (bytes (dl.val[if b then 1 else 0]!).val))
    (hsent : ∀ k (hk : k < rest.length), H.l.party ∈ rest[k].senders H.l.task →
      Yields X.toTables (H.entry (dealBody H.l.task H.l.party H.own) rest[k]) (bytes (data.val[k]'(hlen' ▸ hk)).val))
    {fs' : alloc.vec.Vec wire.Field} {dt' : alloc.vec.Vec (alloc.vec.Vec U8)} (hfs : fs'.val = f.val ++ more.val)
    (hdt : dt'.val = dl.val ++ data.val) :
    LinkRoundK s fs' dt' H (dealBody H.l.task H.l.party H.own) ∅ false false .other := by
  wlog hf0 : H.staged .other = H generalizing H with W
  · refine linkRoundK_staged ?_
    apply W <;> first | exact staged_idem _ _ | exact LinkIs.staged (by assumption) _ | assumption | (rw [staged_idem]; assumption)
  have hF : H.l.fields = .deal false :: .deal true :: rest := by rw [Link.fields, if_pos htr, hn]; exact hfl
  have hall := allParties_length_le hG hfit.task
  have big := showUsizeBig
  have hFl := deal_formed hn htr hfl
    (by rcases hrest with rfl | rfl <;> simp [Tagged])
    (by rcases hrest with rfl | rfl <;> simp)
    (by rcases hrest with rfl | rfl <;> simp)
    hf hmore hdl hlen' hdeal hsent hfs hdt
  have hcf : ∀ c ∈ fs'.val, c.from ≠ .New := by
    intro c hc
    rw [hfs] at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ((List.Forall₂.get hf hk (by simpa [hf.length_eq] using hk)).2.1 hnew).1
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
      exact ((List.Forall₂.get hmore hk (by simpa [hmore.length_eq] using hk)).2.1 hnew).1
  have hne := olds_ne_nil hfit.task
  have h2 : f.val.length = 2 := by simpa using hf.length_eq
  obtain ⟨c0, c1, hc01, hc0, hc1⟩ : ∃ c0 c1, f.val = [c0, c1] ∧ FieldIs H.l.task 1 false c0 (.deal false) ∧
      FieldIs H.l.task 1 false c1 (.deal true) := by
    generalize f.val = u at hf
    rcases hf with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
    cases hnil
    exact ⟨_, _, rfl, h0, h1⟩
  refine linkRoundK_of hx hfit hsh hlen hruns (by omega) hFl ?_ ?_ ?_ ?_ ?_ (fun h => by cases h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · unfold HasReply; rw [hf0, hF]; rcases hrest with rfl | rfl <;> rfl
  · rw [hf0, hF]; rcases hrest with rfl | rfl <;> simp [Tagged]
  · rw [hf0, hF]; rcases hrest with rfl | rfl <;> simp [Listed]
  · intro g hg htg; rw [hf0, hF] at hg
    rcases hrest with rfl | rfl <;> simp at hg <;> rcases hg with rfl | rfl | rfl | rfl <;> cases htg
  · simp [ListsPass, sentRun]
  ·
    intro c hc
    have hcl : c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4 := by
      rw [hfs, hc01] at hc
      rcases List.mem_append.1 hc with hc | hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · obtain ⟨-, -, -, h1, h2, -⟩ := hc0
          rw [h2]; have := h1.length_eq; simp [dealForm] at this; omega
        · obtain ⟨-, -, -, h1, h2, -⟩ := hc1
          rw [h2]; have := h1.length_eq; simp [dealForm] at this; omega
      · refine ⟨?_, hthin c hc⟩
        rcases hrest with rfl | rfl
        · rw [List.forall₂_nil_right_iff.1 hmore] at hc; simp at hc
        · obtain ⟨m0, m1, hv, h0, h1⟩ : ∃ m0 m1, more.val = [m0, m1] ∧
              FieldIs H.l.task 1 false m0 (.octets H.l.task.partyList) ∧ FieldIs H.l.task 1 false m1 (.word 64) := by
            generalize more.val = u at hmore
            rcases hmore with _ | ⟨h0, _ | ⟨h1, hnil⟩⟩
            cases hnil
            exact ⟨_, _, rfl, h0, h1⟩
          rw [hv] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · obtain ⟨-, -, -, ⟨v, hv', -⟩, -⟩ := h0; rw [hv']; simp
          · obtain ⟨-, -, -, ⟨v, hv', -⟩, -⟩ := h1; rw [hv']; simp
    have : (allParties H.l.task).length * (c.entry.val.length + c.other_entry.val.length + 33) ≤ 256 * 41 :=
      Nat.mul_le_mul hall (by omega)
    omega
  · intro g _; exact .inr hnew
  ·
    rw [hf0, hF]
    have dd : ∀ b, (if H.l.party ∈ (Field.deal b : MoulinMajority.Field G).senders H.l.task then
        entrySize H.l H.l.party (.deal b) + 32 * tagCount H.l.task H.l.party (.deal b) else 0) ≤ 2 ^ 37 := fun b => by
      split_ifs
      · have := deal_entry_le hG hfit.task hc21 (l := H.l) H.l.party b
        simp only [entrySize, tagCount]; omega
      · omega
    have hp : (H.l.task.partners H.l.party).length ≤ 256 := by
      unfold Task.partners
      refine List.length_erase_le.trans ?_
      split
      · simpa [allParties] using hall
      · refine le_trans ?_ hall
        unfold Task.dealers; split
        · rename_i heq; simp [allParties, Task.partyList, Task.parties, heq]
        · refine (List.length_take_le' _ _).trans ?_; simp [allParties, Task.partyList, Task.parties]
    have doct : (if H.l.party ∈ (Field.octets H.l.task.partyList : MoulinMajority.Field G).senders H.l.task then
        entrySize H.l H.l.party (.octets H.l.task.partyList) + 32 * tagCount H.l.task H.l.party (.octets H.l.task.partyList) else 0) ≤ 2 ^ 16 := by
      split_ifs with hs
      · simp only [entrySize, tagCount, ByteBlame.sentForm, if_neg (not_not.2 hs), hn, if_true, Nat.one_ne_zero, if_false]
        rw [Coordinator.sizeOf'_const]
        simp only [Form.size, List.map_nil, List.sum_nil]
        omega
      · omega
    have a0 := dd false
    have a1 := dd true
    have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, h64]
    rcases hrest with rfl | rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; rw [umax]; omega
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      simp only [Field.senders, List.not_mem_nil, if_false] at a0 a1 doct ⊢
      rw [umax]; omega
  ·
    refine ⟨c0, by rw [hfs, hc01]; simp, fun h => ?_⟩
    have e := hc0.1
    rw [h] at e
    have hdn : H.l.task.dealers ≠ [] := by
      unfold Task.dealers
      split
      · rename_i S k ρ heq
        rw [heq] at hne; simpa [Task.partyList, Task.parties] using hne
      · intro e; rw [List.take_eq_nil_iff] at e; rcases e with e | e
        · omega
        · exact hne (by simpa [Task.partyList] using e)
    simp [sideParties, Field.senders] at e
    exact hdn e
  · rintro ⟨c, hc, hcn⟩; exact absurd hcn (hcf c hc)
  ·
    have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, h64]
    intro bare
    rw [hf0, hF]
    have e : replyFieldsOf bare (Field.deal false :: Field.deal true :: rest) = Field.deal false :: Field.deal true :: rest := by
      rcases hrest with rfl | rfl <;> cases bare <;> simp [replyFieldsOf]
    rw [e]
    have hp := private_small hG hfit.task hc21 (j := H.l.party) hrest
    constructor
    · rcases hrest with rfl | rfl <;> simp [Field.common, Loops.piecesCount, umax]
    · refine (piecesCount_le (a := 3) fun x hx => by have := (hp.1 x hx).1; omega).trans ?_
      rw [umax]; have := hp.2; omega
  ·
    have umax : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, UScalarTy.numBits, Usize.numBits, h64]
    intro bare
    rw [hf0, hF]
    have e : replyFieldsOf bare (Field.deal false :: Field.deal true :: rest) = Field.deal false :: Field.deal true :: rest := by
      rcases hrest with rfl | rfl <;> cases bare <;> simp [replyFieldsOf]
    rw [e]
    have hp := private_small hG hfit.task hc21 (j := H.l.party) hrest
    constructor
    · rcases hrest with rfl | rfl <;> simp [Field.common, formsOf, sizeOf', Form.size] <;> rw [umax] <;> omega
    · have := sizeOf'_le (b := 2 ^ 29) fun x hx => (hp.1 x hx).2
      have := hp.2
      have : (formsOf (privateForms H.l.task H.l.party) (Field.deal false :: Field.deal true :: rest)).length * 2 ^ 29 ≤
          1024 * 2 ^ 29 := Nat.mul_le_mul_right _ hp.2
      rw [umax]; omega
  · intro k g hg htg; rw [hf0, hF] at hg
    have hm := List.mem_of_getElem? hg
    rcases hrest with rfl | rfl <;> simp at hm <;> rcases hm with rfl | rfl | rfl | rfl <;> cases htg
  · intro _ g hg htg; rw [hf0, hF] at hg
    rcases hrest with rfl | rfl <;> simp at hg <;> rcases hg with rfl | rfl | rfl | rfl <;> cases htg
  · intro _ g hg htg; rw [hf0, hF] at hg
    rcases hrest with rfl | rfl <;> simp at hg <;> rcases hg with rfl | rfl | rfl | rfl <;> cases htg
  · intro g hg htg; rw [hf0, hF] at hg
    rcases hrest with rfl | rfl <;> simp at hg <;> rcases hg with rfl | rfl | rfl | rfl <;> cases htg
end Refine.MoulinMajorityFull
