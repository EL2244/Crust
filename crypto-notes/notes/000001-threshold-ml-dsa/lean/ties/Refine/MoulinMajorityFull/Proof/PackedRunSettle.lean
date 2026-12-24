import Refine.MoulinMajorityFull.Proof.PackedRunFlow
import MoulinMajority.Proof.Packed.FlowHands
open Common MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
namespace Prog
variable {m : Prog} {c : program.Program}
theorem Is.settle (h : Is c m) (hw : ∀ w, m.wait w = false) : Is c m.settle := by
  have none : c.nodes.val = [] := by
    rcases e : c.nodes.val with _ | ⟨n, l⟩
    · rfl
    · have hn : n ∈ c.nodes.val := by rw [e]; simp
      have := (h.nodes.2.2 n.out.val).2 ⟨n, hn, le_rfl, by have := (h.nodes.1 n hn).1; omega⟩
      rw [hw] at this; cases this
  exact { h with
    nodes := ⟨by rw [none]; simp, h.nodes.2.1, h.nodes.2.2⟩
    points := fun e => ⟨(h.points e).1, fun w hl => ⟨((h.points e).2 w hl).1, fun a v => ((h.points e).2 w hl).2.1 a _,
      ((h.points e).2 w hl).2.2⟩⟩ }
theorem Fine.settle {pts} (h : m.Fine pts) : m.settle.Fine pts :=
  { h with dealt := fun w hw => ⟨(h.dealt w hw).1, fun _ => (h.dealt w hw).2 _⟩ }
theorem Has.settle {v k f} (h : m.Has v k f) : m.settle.Has v k fun ys => f (m.path ys) :=
  ⟨h.len, h.listed, fun i hi => ⟨(h.val i hi).1, fun _ => (h.val i hi).2 _⟩⟩
theorem settle_board (ys : Ys) : m.settle.board ys = m.board (m.path ys) := rfl
end Prog

namespace Packed
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq vq' : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}
theorem Is.settle (h : Is c t seat keeps V vq cov γ n mw ms) (hw : ∀ w, mw.wait w = false) (hs : ∀ w, ms.wait w = false) :
    Is c t seat keeps V vq cov γ n mw.settle ms.settle :=
  { h with
    wide := ⟨h.wide.1.settle hw, h.wide.2.1.settle, h.wide.2.2⟩
    summed := ⟨h.summed.1.settle hs, h.summed.2.1.settle, h.summed.2.2⟩
    delta := by
      have := h.delta
      split at this
      · rwa [if_pos ‹_›]
      · rw [if_neg ‹_›]; exact this.settle
    outs := fun e he q hq => ⟨(h.outs e he q hq).1, by
      have := (h.outs e he q hq).2
      split at this
      · rw [if_pos ‹_›]; exact ⟨this.1.elim fun _ a => ⟨_, a.settle⟩, fun k => (this.2 k).settle⟩
      · rwa [if_neg ‹_›]⟩
    masks := fun e he m em => ⟨(h.masks e he m em).1, (h.masks e he m em).2.1.settle, (h.masks e he m em).2.2⟩
    landedClaims := fun ys => h.landedClaims _ }
theorem Is.withQ (h : Is c t seat keeps V vq cov γ n mw ms) (e : ∀ j < (count t true).2, vq' j = vq j) :
    Is c t seat keeps V vq' cov γ n mw ms :=
  { h with keptQ := ⟨by rw [h.keptQ.1, List.map_congr_left fun j hj => e j (List.mem_range.1 hj)], h.keptQ.2⟩ }
end Packed

namespace PackedRun
variable {G : Setup} {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {n : ℕ} {new : Bool → Party G → Vals}
abbrev receivedOn (t : MoulinMajority.Task G) (n : ℕ) (o : PartyState G) (new : Bool → Party G → Vals) : PartyState G :=
  { o with received := t.receives (n - 1) o.received new }
theorem points_keep (hk : t.slots ≠ 0) (h1 : 1 ≤ n) {b : Bool} {x : ℕ} (hx : x < place t b n) :
    Packed.points t i (receivedOn t n o new) b x = Packed.points t i o b x :=
  points_congr (o := receivedOn t n o new) (o' := o) rfl
    (hands_keep (n := n - 1) hk (.inl (by rwa [Nat.sub_add_cancel h1])) o.received new i)
theorem points_new (hk : t.slots ≠ 0) (h3 : 3 ≤ n) (h11 : n ≤ 11) {b : Bool} (hi : i ∈ holders t b) {g : ℕ} (hg : g < gives t b n) :
    (Packed.points t i (receivedOn t n o new) b (place t b n + g)).1 = (new b i g).1 := by
  have e : n - 1 + 1 = n := by omega
  have h := hands_at (b := b) hk (n := n - 1) (g := g) (by rwa [e]) o.received new i
  rw [e] at h
  have lo : (count t b).1 ≤ place t b n := place_three (t := t) (b := b) ▸ place_le_of h3
  have hi' : place t b n + g < place t b 11 := by
    have : place t b (n + 1) = place t b n + gives t b n := Finset.sum_range_succ _ _
    have := place_le (t := t) (b := b) (n + 1); omega
  simp only [Packed.points, if_pos hi, cut, Pi.add_apply, Prod.fst_add, if_pos hi', h,
    if_neg (show ¬ place t b n + g < (count t b).1 by omega), add_zero]
end PackedRun
end Refine.MoulinMajorityFull
