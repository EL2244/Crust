import Aggregate.Unregistered.Proof.Games.InnerShape
import Aggregate.Unregistered.Proof.Games.Walk
open Aggregate.Iop.Fields

open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Circuit.Unregistered.KDefine (Entry GameK RulesK yK)

namespace Aggregate.Iop.InnerGame.Any

open Aggregate.Iop.Oracle Aggregate.Iop.WalkGame Aggregate.Iop.Inner.Open
open Aggregate.Iop.Inner hiding Parts Rm leafItem packB
open Aggregate.Iop.Inner.Any (Parts Rm leafItem packB pinnedClasses cols₁ any6 any8 any10)
open Aggregate.Iop.FoldGame.Any (Pair caps foldGame Rooms)
open Aggregate.Iop.Fields (K E4)

theorem Pinned.on {h : Head} (hP : Pinned h.blank) {ρ : List FoldGame.Any.Pair} (hl : ρ.length = h.M.s - 16)
    (a b : ℕ → ℕ → ℤ) : Pinned (h.on ρ a b) := by
  have e : (h.on ρ a b).l.s = h.blank.l.s := by
    show 16 + ρ.length = 16 + (List.replicate (h.M.s - 16) _).length
    rw [hl, List.length_replicate]
  exact ⟨⟨hP.1.pin, hP.1.ok, hP.1.sizes, hP.1.lines, hP.1.items, e ▸ hP.1.count, hP.1.cols⟩, hP.2⟩

theorem inner_rules_of (hb : Any.BaseStmt) : InnerRulesStmt := by
  intro T U Y _ _ _ _ L F G hU hC hL hK
  refine WalkGame.Any.walk_rules T U Y _ (reading L F) G caps 1008 (by norm_num [caps]) hU
    ⟨hL.1, fun ρ ρ' h1 h2 he => hC.inj h1 h2 he, fun st hst => ?_⟩
  obtain ⟨h, hh⟩ := Option.ne_none_iff_exists'.1 hst
  obtain ⟨-, hlab, hall⟩ := hL
  obtain ⟨-, hq⟩ := hall st h hh
  obtain ⟨hP, hM⟩ := hK st h hh
  have etrees : (reading L F).frame.trees st = trees L.labels h.blank := by simp [reading, hh]
  have erounds : (reading L F).frame.rounds st = innerRounds h.blank := by simp [reading, hh]
  have eroom : (reading L F).frame.room st = 2 ^ h.pins.n - 16 := by simp [reading, hh]
  have hs := fun ρ => inner_shape.1 T T.Ws (wordOfCell F) L.e4 L.labels h ρ 0 0 hP
  obtain ⟨-, -, -, -, hnum, hlater⟩ := hs []
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnum
  rw [etrees, erounds, eroom]
  refine ⟨fun j hj => ?_, ?_, ?_, fun r => ?_, ?_, fun t ht' lab hl => ?_,
    fun ρ => ⟨(hq ρ).1, ?_, ?_, fun c₀ c₁ hf => ?_, fun ws hfit _ hd hnf => ?_⟩⟩
  · interval_cases j <;> exact ⟨_, rfl, rfl⟩
  · show _ ≤ 905
    omega
  · show _ ≤ 60117792
    omega
  · show _ ≤ 160
    by_cases hr : r = 0
    · subst hr; omega
    · have := hlater r hr; omega
  · have h10 : 2 ^ h.pins.n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · refine hlab h.pins.n lab ?_
    simp only [trees, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at ht' hl ⊢
    rcases ht' with (rfl | rfl | rfl | rfl) | ⟨x, -, rfl⟩
    · exact hl.elim Or.inl fun e => Or.inr (Or.inl e)
    all_goals exact Or.inr (Or.inr hl)
  · show (L.q st ρ).iop.Ordered 2
    rw [(hq ρ).2]
    exact (hs _).1
  · show Timed _ (L.q st ρ).iop 0
    rw [(hq ρ).2]
    exact (hs _).2.1
  · intro h' hh' a b Z hc
    obtain ⟨t, ht, hg⟩ := hf h' hh' a b hc
    exact ⟨t, ht.1, hg⟩
  · have hlen : (F.pairs ρ).length = h.M.s - 16 := by
      have := hfit.2.2 hst
      simpa [WalkGame.Any.Reading.game, WalkGame.Reading.game, reading, hh, FoldGame.Any.Reader.pairs] using this
    have hnf' : ∃ a b, IsC0 (wordOfCell F) (h.on (F.pairs ρ) a b) (ws 0) ∧
        ∀ t ∈ (h.on (F.pairs ρ) a b).list fun x => column (wordOfCell F) h.ids₁ (ws 1 x),
          ¬ (h.on (F.pairs ρ) a b).l.Good ((h.on (F.pairs ρ) a b).slotsOf t) := by
      by_contra hc
      refine hnf fun h' hh' a b hc0 => ?_
      obtain rfl : h = h' := Option.some.inj (hh.symm.trans hh')
      by_contra hno
      exact hc ⟨a, b, hc0, fun t ht hg => hno ⟨t, ht, hg⟩⟩
    obtain ⟨a, b, hc0, hbad⟩ := hnf'
    have hd := hb (h.on (F.pairs ρ) a b) _ (hP.on hlen a b).1 hM hbad
    have := (inner_tree T.Ws (wordOfCell F) L.e4 h (F.pairs ρ) a b ws _ _ (hP.on hlen a b) hc0).1 hd
    show Doomed _ _ ((L.q st ρ).iop.tree ws)
    rw [(hq ρ).2]
    exact this.mono le_rfl fun out ho => ho h hh

theorem pinned_shapes : ∀ c ∈ pinnedClasses, (c.2.n, c.2.lr, c.2.le, c.2.lc, c.2.lmc, c.2.lm) ∈ shapes := by
  intro c hc
  simp only [pinnedClasses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide +kernel

theorem inner_pins_of (ht : Any.PinnedTablesStmt) : InnerPinsStmt := by
  intro T U Y L hL st h hh
  obtain ⟨c, hc, s, h16, hs, e1, e2, e3⟩ := hL st h hh
  obtain ⟨pins, M, ids, clear⟩ := h
  simp only at e1 e2 e3
  subst e1 e2 e3
  have el : (Head.blank ⟨c.1, c.2.rm β s, cols₁, clear⟩).l.s = s := by
    show 16 + (List.replicate (s - 16) _).length = s
    rw [List.length_replicate]; omega
  have hl : Any.Listed c.1.n (Head.blank ⟨c.1, c.2.rm β s, cols₁, clear⟩).l := by
    constructor <;> (show _ ≤ _; simp only [Head.blank, Head.on, Any.Pin.Tabs.rm, List.length_replicate]; omega)
  have := ht.2.2 c hc cols₁ _ hl ht.2.1
  simp only [Any.pinnedInner, el] at this
  exact ⟨⟨this.1, pinned_shapes c hc⟩, this.2.1⟩

theorem inner_end_of (hr : InnerRulesStmt) (hp : InnerPinsStmt) : InnerEndStmt := by
  intro T U Y Mem _ _ _ _ _ _ _ L F G hU hL hA hF g
  obtain ⟨hG, hW⟩ := hr T U Y L F G hU hF.coded hL (hp T U Y L hA)
  have hF' : F.Ok (innerGame L F G) caps 1008 := ⟨hF.uniform, hF.coded, hF.keys, hF.systems⟩
  refine ⟨FoldGame.Any.fold_rules T E4 _ F caps 1008 hG hW hF', fun k luck P ψ q d n hC hP hψ => ?_⟩
  have := FoldGame.Any.fold_define T E4 _ F caps 1008 hG hW hF' FoldGame.Any.caps_ok Mem k luck P ψ q d n hC hP hψ
  refine ⟨this.1, fun hq => (this.2 hq).trans (le_of_eq ?_)⟩
  simp only [caps]
  push_cast
  rw [pow_succ (2 : ℝ) 448]
  generalize (2 : ℝ) ^ 448 = x
  ring

end Aggregate.Iop.InnerGame.Any
