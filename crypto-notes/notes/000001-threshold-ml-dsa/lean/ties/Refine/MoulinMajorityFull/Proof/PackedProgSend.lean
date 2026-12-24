import Refine.MoulinMajorityFull.Proof.PackedProgCongr
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoard
import Refine.MoulinMajorityFull.Proof.PackedProgStartNew
open Common MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V V' : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem new_spec (hw : System.Platform.numBits = 64) (γ : ℕ → Broadcast G) (L : packed.program.Layout)
    (plain kept : secret.Secret (alloc.vec.Vec field.Fp)) (kq : secret.Secret (alloc.vec.Vec field.Fq))
    (covers : secret.Secret (alloc.vec.Vec field.Fp)) (room : Usize) (hL : LayoutIs L t)
    (hH : Holds t seat keeps V vq cov plain kept kq covers) (ht : Ok t) (hroom : room.val = 2 * roots t)
    (hz : seat = false → V = 0) (hz' : keeps = false → V true = 0) :
    packed.program.Packed.new L plain kept kq covers room ⦃ c =>
      let mw := Prog.start (!seat) (ptsW t V) (roots t) fun b => if b then 0 else (count t false).1
      let ms := Prog.start (!keeps) (ptsS t V) 0 fun b => if b then (count t true).1 else 0
      Is c t seat keeps V vq cov γ 3 mw ms ∧ Boardable c t seat V γ 3 mw ∧
      (c.named.val.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.map (·.val))) =
        [(0, .Square, (List.range (roots t)).map fun j => Packed.width t * (mixing t + tied t) + j)] ∧
      c.outs.val = [] ∧ c.reads.val = [] ⦄ := by
  exact new_spec' hw γ L plain kept kq covers room hL hH ht hroom hz hz'

theorem board_spec (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11) :
    c.schedule ⦃ r => flat r.1.1.val = opensIn t (γ 3) n ∧ (∀ s ∈ r.1.1.val, 0 < s.covers.val.length) ∧
      r.1.1.val.length = c.wide.claims.val.length - c.wide.received.val ∧
      wordsP r.1.2 = (if seat then entryOf t V cov (γ 3) n else []) ∧ OkP r.1.2 ∧
      Aloft r.2 t seat keeps V vq cov γ n mw ms ∧
      r.2.summed = c.summed ∧ r.2.layout = c.layout ∧ r.2.named = c.named ∧ r.2.reads = c.reads ∧ r.2.wide = c.wide ∧
      r.2.in_transit.val.map (·.1.val) = (placed (placesTo t n) r.1.1.val).map (·.1) ∧ r.2.in_transit.val.map (·.2.1) = r.1.1.val ∧
      ∀ p ∈ placed (placesTo t n) r.1.1.val, p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] →
        ∃ e ∈ c.named.val.drop c.next.val, e.1.val = p.1 ∧ e.2.1 = p.2 ⦄ := by
  exact board_spec' h hb hn

theorem Aloft.congr {γ' : ℕ → Broadcast G} (h : Aloft c t seat keeps V vq cov γ n mw ms) (e : ∀ e < n, γ' e = γ e) :
    Aloft c t seat keeps V vq cov γ' n mw ms := by
  exact h.congr' e
theorem Aloft.withSummed {ms' : Prog} (h : Aloft c t seat keeps V vq cov γ n mw ms) {p : program.Program}
    (hi : Prog.Is p ms') (hf : ms'.Fine (ptsS t V)) (hk : Keeps ms ms') :
    Aloft { c with summed := p } t seat keeps V vq cov γ n mw ms' := by
  exact h.withSummed' hi hf hk
end Refine.MoulinMajorityFull.Packed
