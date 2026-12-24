import MoulinProg.ODid
import MoulinProg.OReply
/-! The two replies of a phase. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle) {o : Ops} {W : Num → Com} {U : Setup} {P : SP} {rid : Y} {pub sec hd sx ks : Vec} {e x t : Nat} {φ : RPhase}

theorem reply_spec (T : Tied O o) (h : Up W U o P rid pub sec) (hφ : P.phases[t]? = some φ ∧ φ.over = false) {y : Vec} {lk : Nat} {cs : List Common} {k : Key}
    (hc : P.cs = some cs ∧ P.hd.kh = some k) (hr : φ.r = 1 ∨ φ.r = 2) (hy : Bnd y 256) (hl : lk < 256) :
    j_reply.Shows O [t, φ.r, lk] [pub, sec, hdOf pub, y] fun l out ms => Did W U o .phase
      (match (phasePlan U P φ).read y.toList with | some g => online o U P cs k t φ g.1 g.2.1 lk | none => still P) pub (out 0) (out 1) l ms := by
  obtain ⟨k', -, ek, -, hρ, -⟩ := h.st.key
  cases hc.2.symm.trans ek
  obtain ⟨hb, cs', k', ec, -, ek', sh, hw, -⟩ := h.ready.batch
  cases hc.1.symm.trans ec
  cases hc.2.symm.trans ek'
  have r3 : φ.r < 3 := by omega
  have lp := ((sh.phases.2 t φ hφ.1).live hφ.2).2.2.2.1
  refine reply_core O T (h.st.pctx hρ hw P.phases P.unused) sh h.st.sizes (h.st.fctx h.live h.keyed h.ready) h.st.base.bnd.2 hy hl hφ.1 hφ.2 r3
    (h.ready.held h.st.base.size.2 hc.1 hφ) (Did W U o .phase _ pub) (fun g => ?_) fun g hg => ?_
  · rw [g]
    exact h.idle (rv := []) rfl List.nil_prefix rfl nofun
  have ft : (phasePlan U P φ).Fits g := by
    unfold Plan.read at hg
    split at hg
    · next c => cases hg; exact (choose_spec c).1
    · cases hg
  rw [hg]
  dsimp only
  rw [online_eq hb (hr.imp id fun c => ⟨c, (lp (by omega)).1⟩) ft]
  refine ⟨fun c => ?_, fun c q => ⟨fun en b f => ?_, fun en s a m => ?_⟩⟩
  · rw [if_neg c]
    exact h.idle (rv := [[0]]) rfl (List.prefix_refl _) rfl nofun
  · rw [if_pos c, phNext, if_pos en]
    refine (h.same b fun z _ => ?_).idle (rv := [[1]]) (word_keep fun z _ _ => f z (.inl (by unfold data; omega))) ⟨[_], rfl⟩
      ((List.append_nil _).trans (encM_tags [] .nil).1) nofun
    by_cases i : z < data t ∨ data t + 1536 ≤ z
    · exact .inl (f z i)
    · exact .inr ⟨t, φ, hφ.1, en.1, by omega, by omega⟩
  · rw [if_pos c, phNext, if_neg en]
    have j := h.set (un := P.unused) hc.1 hφ ?_ (fun _ g => .inl g) (fun _ g => absurd g List.not_mem_nil) ?_ a
    · refine ⟨⟨[[1], _], rfl, ?_⟩, rfl, m, rfl, ?_, j.2.1, j.2.2, j.1⟩ <;> unfold phMsg <;> dsimp only <;> split
      · exact List.prefix_refl _
      · exact List.prefix_refl _
      · exact nofun
      · exact nofun
    · unfold phAfter; dsimp only; split
      · next i => exact ⟨rfl, fun _ => by rw [i]; exact Nat.lt_succ_self 1⟩
      · exact ⟨rfl, fun _ => r3⟩
    · unfold phAfter; dsimp only; split
      · exact ⟨nofun, nofun, .inl ⟨rfl, rfl⟩⟩
      · exact ⟨fun _ g => g, fun _ g => List.mem_singleton.1 g, .inr (.inr rfl)⟩
end Threshold.JPf
