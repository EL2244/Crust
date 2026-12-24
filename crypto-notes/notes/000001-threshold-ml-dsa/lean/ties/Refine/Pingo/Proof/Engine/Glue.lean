import Refine.Pingo.Proof.Engine.Owns
import Refine.Pingo.Proof.Engine
/-! # The code beside the signer of the design's setting -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
open Engine.Setting (send toward message keep last advance shownCoins group)
variable {Γ : Family}

theorem keep_message (G : Engine.Setting) (L : G.Lay) (v : G.View) (t : G.Table) (j) : keep L (v.len + 1) (message L v t j) = message L v t j := by
  refine Prod.ext (funext fun p => funext fun a => ?_) (funext fun k => ?_)
  · simp only [keep]
    split_ifs with h
    · rfl
    · simp only [message, Engine.Setting.termOf, Engine.Setting.term, Engine.Setting.padOf, keep, Prod.fst_add, Prod.fst_sum, Pi.add_apply,
        Finset.sum_apply, if_neg h, Finset.sum_const_zero, add_zero]
  · simp only [keep]
    split_ifs with h
    · rfl
    · simp only [message, Engine.Setting.termOf, Engine.Setting.term, Engine.Setting.padOf, keep, Prod.snd_add, Prod.snd_sum, Pi.add_apply,
        Finset.sum_apply, if_neg h, Finset.sum_const_zero, add_zero]
theorem said_eq {R : Rig Γ} (le) {P L} (h : R.On P L) (v : R.G.View) : R.said L v = R.bytesOf le P L (v.len + 1)
    (send (G := (R.arith le).own) ((R.arith le).lay P) R.K.j (R.viewUp le P L v) (R.tableUp le P (R.table L))) := by
  have o := owns Γ R le P L h
  have pos : 0 < L.atts.length := by
    have e := congrArg List.length h.2.2.2.2.1.2.1
    rw [List.length_map, List.length_range] at e; exact e ▸ h.2.2.2.2.2
  rw [(o.2.2.1 v (R.table L)).1, Rig.said]
  by_cases hv : v.len < last L
  · rw [show send L R.K.j v (R.table L) = .round (message L v (R.table L) R.K.j) from if_pos hv]
    obtain ⟨y, hy, e⟩ := ((engineApart Γ R L h.1 h.2.2.2.2.1 pos).2.2.2.2.2.1 (v.len + 1) (by omega) hv).2 (message L v (R.table L) R.K.j)
    have q := (o.2.2.2.2 (v.len + 1) (by omega) hv).2 _ y hy
    rw [e, keep_message] at q
    exact q.symm
  · rw [show send L R.K.j v (R.table L) = .verdict _ from if_neg hv]; rfl

theorem codeOwns : CodeOwns := by
  intro hw Γ R le P L key hk h κ M j T up
  have o := owns Γ R le P L h
  obtain ⟨H, a, b⟩ := engines hw Γ R key L hk h.2.2.2.2.1 h.2.2.2.2.2
  have len (v : R.G.View) : (up v).len = v.len := List.length_map ..
  refine ⟨H, fun pid ℓ h1 h2 => spec_mono (a pid ℓ (h1.trans h.2.2.1.symm) (h2.trans h.2.2.2.1.symm)) fun y q => ⟨q.1, q.2.trans (said_eq le h _)⟩,
    fun e v hv x => spec_mono ((b e v hv).2 x) fun r q => ?_⟩
  rw [len, o.2.1]
  unfold Rig.stepOn at q
  split_ifs with c1 c2 c3
  · rw [if_pos c1] at q
    obtain ⟨z, hz⟩ := advance_pure R L v (bytes x.val)
    rw [sure_pure hz] at q
    split
    · rename_i rd
      obtain rfl : z = none := by
        have : Common.fixed R.chain (advance Common.call L v (bytes x.val)) = pure none := by unfold advance; rw [rd]; rfl
        exact (sure_pure hz).symm.trans (sure_pure this)
      dsimp only at q
      rw [if_pos rd] at q
      rcases r with _ | _
      exacts [q.elim, congrArg _ q]
    · rename_i m rd
      refine ⟨z.map up, (o.2.2.2.1 v _ c1 m rd).trans (by rw [hz]; exact PMF.pure_map ..), ?_⟩
      rcases z with _ | v' <;> rcases r with (_ | _) | _ <;> try exact q.elim
      · dsimp only at q
        rw [if_neg fun z => by cases rd.symm.trans z] at q
        exact q
      · exact ⟨⟨v', rfl, q.1⟩, q.2.trans (by rw [said_eq le h v']; exact congrArg (R.bytesOf le P L · _) (congrArg (· + 1) (len v').symm))⟩
  · rw [if_neg c1, if_pos (by simpa using c2)] at q
    rcases r with _ | _
    exacts [q.elim, congrArg _ q]
  · rw [if_neg c1, if_neg (by simpa using c2), if_pos (c3.trans ((o.2.2.1 v _).2.1 j))] at q
    rcases r with (_ | k) | _ <;> try exact q.elim
    refine ⟨k, rfl, q.1.trans ?_, q.2.trans (congrArg List.ofFn (Ow.now_up le v).symm)⟩
    have := congrArg (List.map ZMod.val) (o.2.2.1 v (R.table L)).2.2
    simpa only [List.map_map, Function.comp_def] using this.symm
  · rw [if_neg c1, if_neg (by simpa using c2), if_neg fun z => c3 (z.trans ((o.2.2.1 v _).2.1 j).symm)] at q
    rcases r with _ | _
    exacts [q.elim, congrArg _ q]

theorem sameCells : SameCells := by
  rintro Γ W R le L hK ⟨hr, hS, hb, hs, hl, h0⟩
  refine ⟨fun pid U b k h1 h2 s l n r => ?_, fun x => by simp only [Rig.chainUp, World.oracle, World.point, hK]⟩
  have hbk := And.intro h1 h2
  have c : Ow.Cx R W.L L := ⟨hr, hS, hb, hs, hl, h0⟩
  have pos : 0 < L.atts.length := by have := congrArg List.length hl.2.1; simp at this; omega
  have a := ((engineApart Γ R L hr hl pos).2.2.1 pid U).2.2 (Rig.att W.L (b, k)) s l
  have d := c.div (a := (b, k)) hbk
  show (R.table L).bits pid (group L U) (Rig.att W.L (b, k)) s l = _
  rw [a, c.size, d.1, d.2, hK]
  have ex : ∃ U', W.L.group U' = W.L.group U := ⟨U, rfl⟩
  have ch : ex.choose = U := by
    have := ex.choose_spec
    apply Subtype.ext
    have q := Finset.map_injective _ this
    simpa [← Finset.compl_eq_univ_sdiff] using q
  have sl : W.slotOf b (W.L.S ((R.arith le).seat b s)) = s := by
    unfold World.slotOf
    have inj : ∀ a : Slot Γ, W.L.S (Γ.seat W.K.j b a) = W.L.S ((R.arith le).seat b s) ↔ a = s := fun a =>
      ⟨fun e => ((R.arith le).seat b).injective (W.L.S.injective e), fun e => by subst e; rfl⟩
    simp only [inj]
    exact (List.findIdx_eq (by simp)).2 ⟨by simp, fun j hj => by simp [Fin.ext_iff]; omega⟩
  simp only [World.table, World.cell, dif_pos ex, ch, sl, Signer.bit]

end Refine.Pingo.Eng
