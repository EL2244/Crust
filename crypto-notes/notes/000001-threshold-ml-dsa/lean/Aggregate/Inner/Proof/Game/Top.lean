import Aggregate.Inner.Proof.Game.Fold
import Aggregate.Inner.Proof.Game.Shape
import Aggregate.Inner.Proof.GameBase.Main
open Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.InnerGame.FoldProof Aggregate.Iop.Mod.Scheme


open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Oracle Aggregate.Iop.WalkGame
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt leafVal leafItem packB frontB leafCol Checks FrontBStmt itemLen StepStmt MachineStmt BaseStmt machine_sound front_all step_checks base_sound
open Aggregate.Iop.InnerGame hiding half IsC0 trees Pinned Head Reader reading counts outline_eq runs_r7 runs_machine_of runs_machine runs_link1 messages

namespace Aggregate.Iop.Mod.InnerGame

open Aggregate.Iop.Fields (K E4)

theorem messages (h : Head) (ρ : MsgList) (R : ℕ → ℕ → ℕ → ℕ → ℤ) (hl : ρ.length = #h.bm) :
    (h.on ρ R).Messages := by
  intro i hi k _
  have hlt : #{j ∈ h.bm | j < i} < #h.bm := card_lt_card (filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)
  show Scheme.word ρ (64 + #{j ∈ h.bm | j < i}) k = _
  rw [Scheme.word, if_pos (by omega), sw_eq, Nat.add_sub_cancel_left]
  rfl

theorem inner_rules : InnerRulesStmt := by
  intro T U Y _ _ _ _ L F G hU hB hL
  refine walk_rules T U Y _ (reading L F) G nums (by norm_num [nums, FoldGame.tableOne]) hU ?_
  intro st hst
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨hreg, hleaf, hnode, hall⟩ := hL
  obtain ⟨-, hP, hcode, hq⟩ := hall st h hh
  have etrees : (reading L F).trees st = trees L.labels (h.on [] 0) := by simp [reading, hh]
  have erounds : (reading L F).rounds st = innerRounds (h.on [] 0).old := by simp [reading, hh]
  have eroom : (reading L F).room st = 2 ^ h.pins.n - 64 := by simp [reading, hh]
  obtain ⟨-, -, -, -, hnum, hlater⟩ :=
    inner_shape T T.Ws (wordOfCell F) L.e4 L.labels h [] 0 hP
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnum
  have hn : h.pins.n ≤ 12 := by omega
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
  · simp only [trees, Iop.InnerGame.trees, List.cons_append, List.modifyHead_cons, List.nil_append,
      List.mem_cons, List.mem_map] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | ⟨x, -, rfl⟩
    · exact hreg _
    all_goals exact ⟨hleaf, hnode⟩
  · have h16 : 2 ^ h.pins.n ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hn
    have fits : ∀ σ : List T.Txt, σ.length ≤ 2 ^ h.pins.n - 64 → Fits (σ.map F.bytes) :=
      fun σ hσ => ⟨by rw [List.length_map]; omega, fun m hm => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hm; exact hB.2 t⟩
    have := message_code _ _ (fits ρ h1) (fits ρ' h2)
      (by rw [← hcode ρ h1, ← hcode ρ' h2, he])
    exact List.map_injective_iff.2 hB.1 this
  · show (L.q st ρ).iop.Ordered 2
    rw [(hq ρ).2]
    exact (inner_shape T T.Ws (wordOfCell F) L.e4 L.labels h (ρ.map F.bytes) 0 hP).1
  · show Timed _ (L.q st ρ).iop 0
    rw [(hq ρ).2]
    exact (inner_shape T T.Ws (wordOfCell F) L.e4 L.labels h (ρ.map F.bytes) 0 hP).2.1
  · intro h' hh' R Z hc
    obtain ⟨a, ha, hg⟩ := hf h' hh' R hc
    exact ⟨a, ha.1, hg⟩
  · have hlen : ρ.length = #h.bm := by
      have := hfit.2.2 hst
      simpa [Reading.game, reading, hh] using this
    have hnf' : ∃ R, IsC0 (wordOfCell F) (h.on (ρ.map F.bytes) R) (ws 0) ∧
        ∀ a ∈ (h.on (ρ.map F.bytes) R).old.list fun x => column (wordOfCell F) h.ids₁ (ws 1 x),
          ¬ Serves (h.on (ρ.map F.bytes) R) a := by
      by_contra hc
      refine hnf fun h' hh' R hc0 => ?_
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans hh')
      by_contra hno
      exact hc ⟨R, hc0, fun a ha hg => hno ⟨a, ha, hg⟩⟩
    obtain ⟨R, hc0, hbad⟩ := hnf'
    have hb := base_sound (h.on (ρ.map F.bytes) R) _ (hP.tables _ R).1
      (fun hc => ⟨((hP.tables _ R).2 hc).1, messages h _ R (by rw [List.length_map, hlen])⟩) hbad
    have := (inner_tree T.Ws (wordOfCell F) L.e4 h (ρ.map F.bytes) R ws _ _ hP hc0).1 hb
    show Doomed _ _ ((L.q st ρ).iop.tree ws)
    rw [(hq ρ).2]
    exact this.mono le_rfl fun out ho => ho h hh

theorem inner_end : EndStmt := by
  intro T U Y Mem _ _ _ _ _ _ _ L F G hU hL hF g
  have hG := inner_rules T U Y L F G hU hF.bytes hL
  have hF' : F.Ok (innerGame L F G) nums := ⟨hF.uniform, hF.bytes, hF.keys, hF.systems⟩
  refine ⟨rules_fold hG hF', fun k luck P ψ q d n hC hP hψ => ?_⟩
  have h := bounds hG hF' nums_ok luck P ψ q d n hC hP hψ
  refine ⟨h.1, fun hq => (h.2 hq).trans (le_of_eq ?_)⟩
  simp only [nums, FoldGame.tableOne]
  push_cast
  rw [pow_succ (2 : ℝ) 448]
  generalize (2 : ℝ) ^ 448 = x
  ring

end Aggregate.Iop.Mod.InnerGame
