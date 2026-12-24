import Refine.Frazil.Proof.Fit
import Refine.Frazil.Proof.Party
import Refine.Frazil.Witness.Step
/-! # A step after a late approval -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Holder Classical
open frazil.profile (Profile)
open frazil.stock (Held Ready Mark)
open Proof.Lists (bind_ok pure_ok must_ok drawn_ok toldOf)
set_option maxRecDepth 100000

open Stepping in
theorem through_holds [X : Ext] : Through := by
  intro W p row aes hX
  have hz := Lists.row_sizes row
  obtain ⟨sh, k, fit, hk, on, rfl, me⟩ := shares_met W p row 0#usize (by simp; omega)
  obtain ⟨s, -, fs, s1, -, -⟩ := spec_imp_exists (Lists.new_spec hX sh k fit hk on)
  subst s1
  set P := s.share.group.profile with hP
  have S32 : 2 ^ P.t.val - 1 < 2 ^ 32 := by have := Nat.pow_le_pow_right two_pos (show P.t.val ≤ 31 by omega); omega
  let S : U32 := ⟨BitVec.ofNat 32 (2 ^ P.t.val - 1)⟩
  have hS : S.val = 2 ^ P.t.val - 1 := u32_mk_val _ S32
  let l := listZ P row S
  let st := stockZ P row
  have ol : opened l = ⟨(List.replicate 64 0, 0), [((List.replicate 64 0, 0), (List.replicate 64 0, 0))], S.val, List.replicate 64 0,
      List.replicate 64 0, List.replicate 64 0, 0, List.replicate 64 0, List.replicate (2 + 3 * P.t.val) (elK (Array.repeat 4#usize 0#u64)),
      [], [], [], [], false, elK (Array.repeat 4#usize 0#u64), false, []⟩ := by
    simp [owned, opened, l, listZ, filled_val, ident_nm, zb_eq, elsK, nats]
  have hst : st.val = [heldZ P row] := by simp [st, stockZ, filled_val]
  have fl : FitList P s.share.me.val (opened l) := by
    rw [ol, me]
    refine ⟨by simpa [hS] using signs_first row, by simp, ⟨by simp, by simp, by simp⟩, ⟨by simp, by simp⟩, by split <;> simp, ⟨by simp, by simp⟩, by simp⟩
  have fst : FitStock P st.val := by
    rw [hst]; exact ⟨by simp, fun h hh => by simp only [List.mem_singleton] at hh; subst hh; exact fitHeld P row⟩
  have cm : Committed st.val (opened l) := by
    intro x hx
    rw [ol] at hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [Store.attemptMark, hst, attempt_zero, Option.map_some]
    simp [readyZ]
  have ap : Memory.approve ⟨st.val, [sw true (opened l)]⟩ s ⟨(s.share.group.kid, s.share.group.tr), S, zb⟩ (opened l).first = (.ok (), ⟨st.val, [opened l]⟩) := by
    rw [Memory.approve, List.findIdx?_cons, if_pos (decide_eq_true ⟨rfl, rfl, rfl, rfl⟩)]
    simp only [if_true]; rfl
  refine ⟨s, ⟨st.val, [sw true (opened l)]⟩, sw true (opened l), ⟨(s.share.group.kid, s.share.group.tr), S, zb⟩, rfl,
    ⟨fst, ⟨by simp, ?_⟩, ?_, ?_, fun h3 => ?_⟩, rfl, rfl, congrArg Prod.fst ap, fun reply hr hR hpick => ?_⟩
  · simp only [List.forall_mem_singleton]; exact ⟨fl.signers, fl.points, fl.picks, fl.numbers, fl.accept, fl.steps, fl.rests⟩
  · simp only [ol, List.forall_mem_singleton, List.length_replicate, and_self]
  · refine ⟨by simp [ol], ?_⟩
    simp only [ol, List.forall_mem_singleton, Store.attemptMark, hst, attempt_zero, Option.map_some]
    simp [readyZ]
  · refine ⟨by simp [ol], ?_⟩
    simp only [ol, List.forall_mem_singleton, List.zipIdx_singleton, Store.kitMark, hst, kit_zero P row h3, Option.map_some]
    simp
  replace hpick : ∀ y, shiftOf (bytes reply.val) (opened l).first 0 = some y → (chosen (matrix s.share.group) (opened l).mu 0 y).isSome := hpick
  -- The step of the specification passes.
  obtain ⟨y, ey⟩ : ∃ y, (opened l).step aes s st.val 1 (bytes reply.val) = some (.ok y) := by
    rw [step_past]
    refine ex_bind [] (by rw [ol]; simp [toldOf, hr]; rfl) ?_
    -- Pick at the first position.
    obtain ⟨y0, hy0⟩ : ∃ y0, shiftOf (bytes reply.val) (opened l).first 0 = some y0 := by
      unfold shiftOf
      exact ⟨_, dif_pos (hR [] "frazil/shift" _).2.2⟩
    obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (hpick y0 hy0)
    have hW : (fun k : Fin (6 * 256) => (((nats (readyZ P row).w.val)[k.val]! : ℕ) : ZMod (2 ^ 14))) = 0 := by
      funext k
      have e : ((List.replicate 1536 (0#u16)).map (fun x => x.val))[k.val]! = 0 := by
        rw [List.map_replicate, getElem!_pos _ _ (by simp), List.getElem_replicate]; rfl
      simp only [readyZ, filled_val, nats, e, Nat.cast_zero, Pi.zero_apply]
    let o₀ : Opened := { opened l with shown := if (opened l).steps = 0 then bytes reply.val else (opened l).shown }
    have f0 : o₀.attemptAt 0 = (List.replicate 64 0, 0) ∧ o₀.kitAt 0 = (List.replicate 64 0, 0) ∧ o₀.shown = bytes reply.val ∧
        o₀.first = (opened l).first ∧ o₀.mu = (opened l).mu := by
      simp [o₀, ol, Opened.attemptAt, Opened.kitAt]
    obtain ⟨z, hz⟩ : ∃ z, o₀.pickAt s st.val 0 = some (.ok z) := by
      unfold Opened.pickAt
      refine ex_bind _ (must_ok.2 (by rw [f0.1, hst, attempt_zero])) ?_
      refine ex_bind _ (drawn_ok.2 (by rw [f0.2.2.1, f0.2.2.2.1]; exact hy0)) ?_
      refine ex_bind _ (must_ok.2 (by dsimp only; rw [f0.2.2.2.2, hW]; exact hc0)) ?_
      by_cases h3 : Three P
      · refine ex_bind _ (must_ok.2 (by rw [f0.2.1, hst, kit_zero P row h3]; simp [readyZ, h3]; rfl)) ?_
        exact ⟨_, rfl⟩
      · refine ex_bind _ (must_ok.2 (by simp [readyZ, h3]; rfl)) ?_
        exact ⟨_, rfl⟩
    have hin : o₀.inTurn (Opened.pickAt s st.val) (List.range' (opened l).picks.length 1) = some (.ok (z.1, [] ++ z.2)) := by
      rw [show (opened l).picks.length = 0 by rw [ol]; rfl]
      simp only [Opened.inTurn, List.range', List.foldlM_cons, List.foldlM_nil]
      rw [Proof.Lists.bind_ok]
      refine ⟨_, ?_, rfl⟩
      rw [Proof.Lists.bind_ok]
      exact ⟨z, hz, rfl⟩
    unfold past
    refine ex_bind _ hin ?_
    dsimp only
    by_cases h3 : Three P
    swap
    · -- Two rounds: the terms for the keys of the coin, and one body.
      have g := Proof.Lists.pickAt_grown hz
      have acc : z.1.accept = [] := by
        have := g.accept; rw [show o₀.accept = [] by simp [o₀, ol]] at this; simpa using this.2
      have pos : z.1.positions = o₀.positions := g.positions
      rw [if_neg h3]
      set o' : Opened := (withKeys s (opened l) 1 (bytes reply.val) (z.1, [] ++ z.2)).2 with ho'
      have same : o'.accept = z.1.accept ∧ o'.positions = z.1.positions := by rw [ho', withKeys]; split <;> exact ⟨rfl, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, Opened.bodyTwo s st.val o' = some (.ok b) := by
        unfold Opened.bodyTwo
        have at0 : o'.attemptAt o'.accept.length = (List.replicate 64 0, 0) := by
          rw [same.1, acc]; simp only [Opened.attemptAt, same.2, pos]; exact f0.1
        refine ex_bind _ (must_ok.2 (by rw [at0, hst, attempt_zero])) ?_
        obtain ⟨tm, htm⟩ := Option.isSome_iff_exists.1 (bodyTerms_isSome hR P (M₀_bounds P row) _ _ _ _ _ _ _ (pads_prf _ _ _ _))
        refine ex_bind _ (drawn_ok.2 htm) ?_
        exact ⟨_, rfl⟩
      refine ex_bind (_, [] ++ b.2) (by
        simp only [Opened.inTurn, List.range, List.range.loop, List.foldlM_cons, List.foldlM_nil]
        rw [Proof.Lists.bind_ok]
        exact ⟨_, by rw [Proof.Lists.bind_ok]; exact ⟨b, hb, rfl⟩, rfl⟩) ?_
      exact ⟨_, rfl⟩
    rw [if_pos h3]
    refine ex_bind _ (by rfl) ?_
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (by
      unfold Opened.masks
      rw [Option.isSome_map]
      exact mapM_isSome fun n _ => by
        rw [Option.isSome_map]
        exact padP_isSome hR _ (pads_prf _ _ _ _) :
      (Opened.masks s (withKeys s (opened l) 1 (bytes reply.val) (z.1, [] ++ z.2)).2 (opened l).picks.length 1).isSome)
    refine ex_bind _ (drawn_ok.2 hx) ?_
    exact ⟨_, rfl⟩
  have wh : Fit.Whole (opened l).coin := by rw [ol]; exact ⟨by simp, by simp⟩
  have fd (w) : Memory.find ⟨st.val, [sw w (opened l)]⟩ (Fit.brief (opened l).coin) = some 0 := by
    rw [Memory.find, List.findIdx?_cons, if_pos (decide_eq_true ⟨List.take_prefix _ _, rfl⟩)]
  have run (w) (n : ¬ (sw w (opened l)).HoldsBack P 1) := ((Fit.entries_holds P ⟨st.val, [sw w (opened l)]⟩ (opened l).coin (bytes reply.val) wh).2.2 0 (fd w) (sw w (opened l)) rfl 1 (by omega)).2.2 aes s none false n
  have un (w) := (unmoved_holds aes s w).2 st.val (opened l) 1 (bytes reply.val)
  dsimp only
  refine ⟨y.1, ⟨y.2.2, [sw false y.2.1]⟩, ?_, fun h3 => ⟨⟨y.2.2, [sw true y.2.1]⟩, ?_⟩⟩
  · rw [ap]
    have := run false (fun h => nomatch h.1)
    rw [un, ey] at this
    exact this
  · have := run true (fun h => by have := h.2; rw [Opened.due, if_pos h3] at this; simp [ol] at this)
    rw [un, ey] at this
    exact this

end Refine.Frazil.Witness
