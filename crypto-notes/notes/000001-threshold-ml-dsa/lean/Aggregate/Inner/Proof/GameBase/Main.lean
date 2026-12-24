import Aggregate.Inner.Proof.BoolHalf.Wit
import Aggregate.Inner.Proof.Verifier.All
import Aggregate.Inner.Statement.GameBase
import Aggregate.Outer.Proof.Oracle.End
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Iop.MessageClaim

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.InnerGame

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner
open Aggregate.Iop.Fields (K E4)

theorem chunks8_eq (n : ℕ) : ∀ m : List Octet, m.length = n →
    MessageClaim.chunks8 m = Circ.Slot.chunks8 m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hm
    cases m with
    | nil => rw [MessageClaim.chunks8, Circ.Slot.chunks8]
    | cons b rest =>
      rw [MessageClaim.chunks8, Circ.Slot.chunks8,
        ih _ (by simp only [List.length_drop, List.length_cons] at hm ⊢; omega) _ rfl]
      rfl

theorem sw_eq (m : List Octet) (i : ℕ) : MessageClaim.sw m i = Circ.Slot.sw m i := by
  unfold MessageClaim.sw Circ.Slot.sw MessageClaim.selWords Circ.Slot.selWords
  rw [chunks8_eq _ _ rfl]
  rfl

theorem messages (h : Head) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ)
    (hl : ρ.length = h.M.bm.card) : (h.on ρ R).Messages := by
  intro i hi k _
  have hlt : #{j ∈ h.M.bm | j < i} < h.M.bm.card :=
    card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)
  show MessageClaim.word ρ (16 + #{j ∈ h.M.bm | j < i}) k = _
  rw [MessageClaim.word, if_pos (by omega), sw_eq]
  rfl

theorem inner_rules_of (hw : WalkRulesStmt) (ht : InnerTreeStmt) (hs : InnerShapeStmt) :
    InnerRulesStmt := by
  intro T U Y _ _ _ _ L F G hU hB hL
  refine hw T U Y _ (reading L F) G nums (by norm_num [nums, FoldGame.tableOne]) hU ?_
  intro st hst
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨hreg, hleaf, hnode, hall⟩ := hL
  obtain ⟨-, hP, hcode, hM, hq⟩ := hall st h hh
  have etrees : (reading L F).trees st = trees L.labels (h.on [] 0) := by simp [reading, hh]
  have erounds : (reading L F).rounds st = innerRounds (h.on [] 0) := by simp [reading, hh]
  have eroom : (reading L F).room st = 2 ^ h.pins.n - 16 := by simp [reading, hh]
  obtain ⟨-, -, -, -, hnum, hlater⟩ :=
    hs.1 T T.Ws (wordOfCell F) L.e4 L.labels (h.on [] 0) hP
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnum
  have hn : h.pins.n ≤ 12 := by
    have : (h.on [] 0).pins.n ≤ 12 := by omega
    exact this
  rw [etrees, erounds, eroom]
  refine ⟨fun j hj => ?_, ?_, ?_, fun r => ?_, fun t ht' => ?_, fun ρ ρ' h1 h2 he => ?_,
    fun ρ => ⟨(hq ρ).1, ?_, ?_, fun c₀ c₁ hf => ?_, fun ws hfit hd hnf => ?_⟩⟩
  · interval_cases j <;> exact ⟨_, rfl, rfl⟩
  · show _ ≤ 911
    omega
  · show _ ≤ 41243424
    omega
  · show _ ≤ 160
    by_cases hr : r = 0
    · subst hr; omega
    · have := hlater r hr; omega
  · simp only [trees, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map] at ht'
    rcases ht' with (rfl | rfl | rfl | rfl) | ⟨x, -, rfl⟩
    · exact hreg _
    all_goals exact ⟨hleaf, hnode⟩
  · have h16 : 2 ^ h.pins.n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
    have fits : ∀ σ : List T.Txt, σ.length ≤ 2 ^ h.pins.n - 16 → Fits (σ.map F.bytes) :=
      fun σ hσ => ⟨by rw [List.length_map]; omega, fun m hm => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm; exact hB.2 t⟩
    have := message_code _ _ (fits ρ h1) (fits ρ' h2)
      (by rw [← hcode ρ h1, ← hcode ρ' h2, he])
    exact List.map_injective_iff.2 hB.1 this
  · show (L.q st ρ).iop.Ordered 2
    rw [(hq ρ).2]
    exact (hs.1 T T.Ws (wordOfCell F) L.e4 L.labels (h.on (ρ.map F.bytes) 0) hP).1
  · show Timed _ (L.q st ρ).iop 0
    rw [(hq ρ).2]
    exact (hs.1 T T.Ws (wordOfCell F) L.e4 L.labels (h.on (ρ.map F.bytes) 0) hP).2.1
  · intro h' hh' R Z hc
    obtain ⟨a, ha, hg⟩ := hf h' hh' R hc
    exact ⟨a, ha.1, hg⟩
  · have hlen : ρ.length = h.M.bm.card := by
      have := hfit.2.2 hst
      simpa [Reading.game, reading, hh] using this
    have hnf' : ∃ R, IsC0 (wordOfCell F) (h.on (ρ.map F.bytes) R) (ws 0) ∧
        ∀ a ∈ (h.on (ρ.map F.bytes) R).list fun x => column (wordOfCell F) h.ids₁ (ws 1 x),
          ¬ (h.on (ρ.map F.bytes) R).l.Good ((h.on (ρ.map F.bytes) R).slotsOf a) := by
      by_contra hc
      refine hnf fun h' hh' R hc0 => ?_
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans hh')
      by_contra hno
      exact hc ⟨R, hc0, fun a ha hg => hno ⟨a, ha, hg⟩⟩
    obtain ⟨R, hc0, hbad⟩ := hnf'
    have hb := base_sound (h.on (ρ.map F.bytes) R) _ hP.1
      (fun hc => ⟨hM _ R hc, messages h _ R (by rw [List.length_map, hlen])⟩) hbad
    have := (ht T.Ws (wordOfCell F) L.e4 h (ρ.map F.bytes) R ws _ _ hP hc0).1 hb
    show Doomed _ _ ((L.q st ρ).iop.tree ws)
    rw [(hq ρ).2]
    exact this.mono le_rfl fun out ho => ho h hh

theorem nums_ok : nums.Ok := FoldGame.fold_pins.1 _ (by norm_num)

theorem inner_end_of (hr : InnerRulesStmt) : InnerEndStmt := by
  intro T U Y Mem _ _ _ _ _ _ _ L F G hU hL hF g
  have hG := hr T U Y L F G hU hF.bytes hL
  have hF' : F.Ok (innerGame L F G) nums := ⟨hF.uniform, hF.bytes, hF.keys, hF.systems⟩
  refine ⟨FoldGame.fold_rules T E4 _ F nums hG hF', fun k luck P ψ q d n hC hP hψ =>
    ⟨fun a e ha he => ?_, fun hq => ?_⟩⟩
  · exact OracleEnd.fold_whole.1 T E4 _ F nums Mem k luck P ψ q d n a e hG hF' nums_ok hC hP hψ
      ha he
  · refine ((FoldGame.fold_define T E4 _ F nums hG hF' nums_ok Mem k luck P ψ q d n hC hP hψ).2
      hq).trans (le_of_eq ?_)
    simp only [nums, FoldGame.tableOne]
    push_cast
    rw [pow_succ (2 : ℝ) 448]
    generalize (2 : ℝ) ^ 448 = x
    ring

end Aggregate.Iop.InnerGame
