import Refine.MoulinMajorityFull.Proof.PackedProgFrame
import Refine.MoulinMajorityFull.Proof.PackedProgNamedBase
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms mw' : Prog} {c : packed.program.Packed} {k : ℕ}

structure NamesShow (c c' : packed.program.Packed) (t : MoulinMajority.Task G) (V : Dealt) (mw mw' : Prog) (e : Usize × packed.reveal.Reveal ×
    packed.program.Ends) : Prop where
  wide : Prog.Is c'.wide mw' ∧ mw.claims <+: mw'.claims
  records : c.wide.claims.val <+: c'.wide.claims.val ∧ c'.wide.received = c.wide.received ∧ ∀ r ∈ c'.wide.claims.val, 0 < r.len.val
  place : e.1.val = mw.count ∧ 0 < e.2.1.covers.val.length ∧ mw.count + e.2.1.covers.val.length ≤ mw'.count
  kind : e.2.1.kind ≠ .Square ∧ EndsFit e.2.1.kind e.2.2
  covers : (e.2.1.covers.val.map (·.val)).Nodup ∧ ∀ x ∈ e.2.1.covers.val,
    x.val < Packed.width t * (mixing t + tied t) ∧ x.val ∉ namedCovers c
  served : c'.served.val.length = c.served.val.length ∧
    ∀ x, servedBit c' x = (servedBit c x || decide (x ∈ e.2.1.covers.val.map (·.val)))
  outs : (outNumber e.2.2 = none ∧ c'.outs = c.outs) ∨
    (outNumber e.2.2 = some c.outs.val.length ∧ ∃ z : program.Wires, c'.outs.val = c.outs.val ++ [z] ∧
      z.len.val = 0 ∧ z.listed.val = 0)
  ties : c'.ties.val = c.ties.val + if e.2.1.kind = .Tie then e.2.1.covers.val.length else 0
  named : c'.named.val = c.named.val ++ [e]
  tieReg : ∀ x ∈ e.2.1.covers.val, Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates ≤ x.val →
    x.val < Packed.width t * (mixing t + tied t) →
      x.val < Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates + c'.ties.val
  rest : c' = { c with wide := c'.wide, named := c'.named, served := c'.served, outs := c'.outs, ties := c'.ties }
  ext : Ext c.wide c'.wide
  masks : ∀ m, e.2.2 = .Mixed m → IsW c'.wide m (wv m) ∧
    mw'.Has (wv m) e.2.1.covers.val.length (fun _ j => V false (e.2.1.covers.val.getD j 0#u32).val) ∧
    ∀ a ∈ e.2.1.covers.val, a.val < Packed.width t * mixing t

theorem Is.addNamed (h : Is c t seat keeps V vq cov γ n mw ms) {c' : packed.program.Packed} {e}
    (hs : NamesShow c c' t V mw mw' e) (hg : mw.Grows mw' k) (hf : mw'.Fine (ptsW t V)) :
    Is c' t seat keeps V vq cov γ n mw' ms := by
  have h' := h.withWide hs.wide.1 hg hf hs.wide.2 hs.records hs.ext
  obtain ⟨hpl, hlen, hle⟩ := hs.place
  have hLc : mw.landed ≤ mw.count := by
    have h1 := h.wide.1.landed.2; have h2 := h.wide.1.claims
    rw [← h1]; simp only [Prog.count, ← List.length_map (f := CW.shape), ← h2]
    exact List.Sublist.length_le ((List.take_sublist _ _).flatMap _)
  have hnext : c.next.val ≤ c.named.val.length := h.named.1
  have htake : (c.named.val ++ [e]).take c.next.val = c.named.val.take c.next.val := List.take_append_of_le_length hnext
  have hdrop : (c.named.val ++ [e]).drop c.next.val = c.named.val.drop c.next.val ++ [e] := List.drop_append_of_le_length hnext
  have hold_lt : ∀ x ∈ c.named.val, x.1.val < e.1.val := fun x hx => by
    have := h.inWide x hx; omega
  have hplaces : c.places.val = mw.landed := by rw [h.places.1, h.places.2.1]
  have houtlen : c.outs.val.length ≤ c'.outs.val.length := by
    rcases hs.outs with ⟨-, ho⟩ | ⟨-, z, ho, -, -⟩ <;> simp [ho]
  have houtW : ∀ q < c.outs.val.length, outW c' q = outW c q := by
    intro q hq
    rcases hs.outs with ⟨-, ho⟩ | ⟨-, z, ho, -, -⟩
    · simp [outW, ho]
    · simp only [outW, ho, List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
  rw [hs.rest]
  rw [hs.rest] at houtW
  refine { h' with
    ties := ?ties, served := ?served, named := ?named, outs := ?outs, inWide := ?inWide, boarded := ?boarded,
    plain := ?plain, squares := ?squares, tieCovers := ?tieCovers, masks := ?masks }
  case masks =>
    intro x hx m hm
    rw [show c'.named = _ from rfl, hs.named] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h'.masks x hx m hm
    · rw [List.mem_singleton.1 hx] at hm ⊢
      exact hs.masks m hm
  case tieCovers =>
    intro x hx y hy h1 h2
    rw [show c'.named = _ from rfl, hs.named] at hx
    rcases List.mem_append.1 hx with hx | hx
    · have := h.tieCovers x hx y hy h1 h2
      show y.val < _ + c'.ties.val
      rw [hs.ties]; omega
    · rw [List.mem_singleton.1 hx] at hy
      exact hs.tieReg y hy h1 h2
  case ties =>
    show c'.ties.val = _
    rw [hs.ties, hs.named, h.ties, List.filter_append, List.map_append, List.sum_append]
    by_cases hk : e.2.1.kind = .Tie <;> simp [hk]
  case served =>
    refine ⟨hs.served.1.trans h.served.1, fun x hx => ?_⟩
    show servedBit c' x = _
    rw [hs.served.2, h.served.2 x hx, hs.named, List.flatMap_append]
    simp [Bool.decide_or]
  case named =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show c.next.val ≤ c'.named.val.length; rw [hs.named]; simp; omega
    · show ((c'.named.val).map (·.1.val)).Pairwise (· < ·)
      rw [hs.named, List.map_append, List.pairwise_append]
      refine ⟨h.named.2.1, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      rw [hb]; exact hold_lt x hx
    · intro x hx
      show EndsFit x.2.1.kind x.2.2
      rw [show c'.named = _ from rfl, hs.named] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.named.2.2.1 x hx
      · rw [List.mem_singleton.1 hx]; exact hs.kind.2
    · intro x hx
      show x.1.val < c.places.val
      rw [hs.named, htake] at hx
      exact h.named.2.2.2.1 x hx
    · intro x hx
      show c.places.val ≤ x.1.val
      rw [hs.named, hdrop] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h.named.2.2.2.2.1 x hx
      · rw [List.mem_singleton.1 hx, hpl, hplaces]; exact hLc
    · show (c'.named.val.filterMap fun e => outNumber e.2.2) = List.range c'.outs.val.length
      rw [hs.named, List.filterMap_append, h.named.2.2.2.2.2]
      rcases hs.outs with ⟨hn, ho⟩ | ⟨hn, z, ho, -, -⟩
      · simp [hn, ho]
      · simp [hn, ho, List.range_succ]
  case outs =>
    intro x hx q hq
    rw [show c'.named = _ from rfl, hs.named] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨h1, h2⟩ := h.outs x hx q hq
      refine ⟨h1.trans_le houtlen, ?_⟩
      rw [houtW q h1]
      exact h2
    · rw [List.mem_singleton.1 hx] at hq ⊢
      rcases hs.outs with ⟨hn, -⟩ | ⟨hn, z, ho, hz, -⟩
      · rw [hn] at hq; cases hq
      · rw [hn] at hq
        obtain rfl := Option.some.inj hq
        refine ⟨by simp [ho], ?_⟩
        rw [if_neg (by rw [hpl, hplaces]; omega)]
        show (c'.outs.val.getD c.outs.val.length _).len.val = 0
        rw [ho, List.getD_append_right _ _ _ _ (le_refl _), Nat.sub_self]; simpa using hz
  case inWide =>
    intro x hx
    rw [show c'.named = _ from rfl, hs.named] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(h.inWide x hx).1, (h.inWide x hx).2.trans (hg.claims.length_le)⟩
    · rw [List.mem_singleton.1 hx]; exact ⟨hlen, by rw [hpl]; exact hle⟩
  case boarded =>
    show (c'.named.val.take c.next.val).map _ = _
    rw [hs.named, htake]; exact h.boarded
  case plain =>
    refine ⟨h.plain.1, fun q => ?_⟩
    rcases hs.outs with ⟨-, ho⟩ | ⟨-, z, ho, -, hzl⟩
    · simp only [outW, ho]; exact h.plain.2 q
    · by_cases hq : q < c.outs.val.length
      · rw [houtW q hq]; exact h.plain.2 q
      · show (wv ((c'.outs.val).getD q _)).listed = 0
        rw [ho, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        cases h1 : q - c.outs.val.length with
        | zero => simp [wv, hzl]
        | succ j => simp [wv]
  case squares =>
    obtain ⟨hh, ht⟩ := h.squares
    refine ⟨?_, fun x hx => ?_⟩
    · show (c'.named.val.head?.map _) = _
      rw [hs.named]
      cases hn : c.named.val with
      | nil => rw [hn] at hh; simp at hh
      | cons a l => simp [hn] at hh ⊢; exact hh
    · rw [show c'.named = _ from rfl, hs.named] at hx
      cases hn : c.named.val with
      | nil => rw [hn] at hh; simp at hh
      | cons a l =>
        rw [hn, List.cons_append, List.tail_cons] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ht x (by rw [hn]; exact hx)
        · rw [List.mem_singleton.1 hx]; exact hs.kind.1
end Refine.MoulinMajorityFull.Packed
