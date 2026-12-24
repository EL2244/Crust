import Nunatak.Engine.Statement.Beside
import Nunatak.Engine.Proof.Delivers.Honest
/-! # The exchange with changed bodies

One signer changes each body before it sends it, and keeps its shape. The counts then follow the same schedule, and the bodies
are those of the honest exchange up to the first one that the change touches. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
set_option maxRecDepth 4000
attribute [local irreducible] Ex.tr turn Ex.T

variable {F : Field₂} {M : EtaMac} (o : (x : Call F M) → Call.Reply F M x)

/-- The change keeps the shape of each body. -/
def Shapely (ch : RunState F M → Body F → Body F) : Prop := ∀ st b, (ch st b).shape = b.shape
theorem cnt_shape (X : List (Body F)) (b : Body F) : cnt (X ++ [b.shape]) = cnt (X ++ [b]) := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  cases b3 <;> cases b4 <;> cases b5 <;> simp [cnt, Body.shape, List.filterMap_append]
theorem cnt_of_shape (X : List (Body F)) {b b' : Body F} (h : b'.shape = b.shape) : cnt (X ++ [b']) = cnt (X ++ [b]) := by
  rw [← cnt_shape, h, cnt_shape]
theorem empty_of_shape {b b' : Body F} (h : b'.shape = b.shape) (e : b' = ⟨none, [], none, none, none⟩) :
    b = ⟨none, [], none, none, none⟩ := by
  subst e
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp only [Body.shape, Option.map_none, List.map_nil, Body.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [Option.map_eq_none_iff.1 h1.symm, List.map_eq_nil_iff.1 h2.symm, Option.map_eq_none_iff.1 h3.symm,
    Option.map_eq_none_iff.1 h4.symm, Option.map_eq_none_iff.1 h5.symm]
theorem who_succ_succ (k : ℕ) : who (k + 1 + 1) = who k := other_other _

namespace Ex
variable (e : Ex F M) (j : Signer) (ch : RunState F M → Body F → Body F)
/-- The body that signer `i` sends after it sent `X` and took `Y`, where signer `j` changes its bodies. -/
def out (i : Signer) (X Y : List (Body F)) : Body F :=
  if i = j then ch (e.at' i X Y) (next o (e.I i) (e.P i) (e.at' i X Y)) else next o (e.I i) (e.P i) (e.at' i X Y)
/-- The bodies before body `k`: those of its sender, and those of its receiver. -/
def trc : ℕ → List (Body F) × List (Body F)
  | 0 => ([], [])
  | k + 1 => ((trc k).2, (trc k).1 ++ [e.out o j ch (who k) (trc k).1 (trc k).2])
/-- Body `k`. -/
def bodyc (k : ℕ) : Body F := e.out o j ch (who k) (e.trc o j ch k).1 (e.trc o j ch k).2
theorem trc_zero : e.trc o j ch 0 = ([], []) := rfl
theorem trc_succ (k : ℕ) : e.trc o j ch (k + 1) = ((e.trc o j ch k).2, (e.trc o j ch k).1 ++ [e.bodyc o j ch k]) := rfl
/-- The exchange of the honest signer before body `k` of signer `j`. -/
def heard (k : ℕ) : RunState F M := e.at' (1 - j) (e.trc o j ch k).2 (e.trc o j ch k).1
/-- The exchange of signer `j` before its body `k`. -/
def said (k : ℕ) : RunState F M := e.at' j (e.trc o j ch k).1 (e.trc o j ch k).2
/-- The honest signer takes body `k` of signer `j`. -/
def Takenc (k : ℕ) : Prop := Takes o (e.I (1 - j)) (e.P (1 - j)) (e.heard o j ch k) (e.bodyc o j ch k)
/-- The result of body `k` of signer `j` at the honest signer. -/
def resultc (k : ℕ) := ev o ((e.I (1 - j)).take (e.P (1 - j)) (e.heard o j ch k) (e.bodyc o j ch k))
attribute [local irreducible] trc

variable {j ch}
theorem bodyc_own {k : ℕ} (hk : who k = j) :
    e.bodyc o j ch k = ch (e.said o j ch k) (next o (e.I j) (e.P j) (e.said o j ch k)) := by
  rw [bodyc, hk]; exact if_pos rfl
theorem bodyc_other {k : ℕ} (hk : who k = 1 - j) : e.bodyc o j ch k =
    next o (e.I (1 - j)) (e.P (1 - j)) (e.at' (1 - j) (e.trc o j ch k).1 (e.trc o j ch k).2) := by
  rw [bodyc, hk]; exact if_neg (other_ne j)
theorem shape_out (hs : Shapely ch) (i : Signer) (X Y : List (Body F)) :
    (e.out o j ch i X Y).shape = (next o (e.I i) (e.P i) (e.at' i X Y)).shape := by
  unfold out; split
  exacts [hs _ _, rfl]
theorem cnt_trc (hs : Shapely ch) (k : ℕ) : (cnt (e.trc o j ch k).1, cnt (e.trc o j ch k).2) = turn e.T k := by
  induction k with
  | zero => rw [trc_zero]; unfold turn; rfl
  | succ k ih =>
    rw [turn_succ, ← ih, trc_succ]
    refine Prod.ext rfl ((cnt_of_shape _ (e.shape_out o hs _ _ _)).trans ?_)
    rw [← e.total_eq (who k)]
    exact cnt_next o (e.I (who k)) (e.P (who k)) (e.at' (who k) (e.trc o j ch k).1 (e.trc o j ch k).2)
theorem cnt_trc₁ (hs : Shapely ch) (k : ℕ) : cnt (e.trc o j ch k).1 = (turn e.T k).1 := congrArg Prod.fst (e.cnt_trc o hs k)
theorem cnt_trc₂ (hs : Shapely ch) (k : ℕ) : cnt (e.trc o j ch k).2 = (turn e.T k).2 := congrArg Prod.snd (e.cnt_trc o hs k)
theorem fin_sndc (hs : Shapely ch) {k : ℕ} (hk : k ≤ e.T + 11) :
    (e.trc o j ch k).2.filterMap (·.fin) = [] ↔ k ≤ e.T + 10 := by
  rw [fins_nil, cnt_trc₂ o e hs]; exact (e.turn_at hk).2.2.2.2.2.1
theorem bodyc_ne (hs : Shapely ch) {k : ℕ} (hk : k ≤ e.T + 11) : e.bodyc o j ch k ≠ ⟨none, [], none, none, none⟩ := by
  intro h
  have := next_ne_empty o (e.I (who k)) (e.P (who k)) (e.at' (who k) (e.trc o j ch k).1 (e.trc o j ch k).2) (by
    have := (e.turn_at hk).1
    rw [← e.cnt_trc₁ o hs, ← e.cnt_trc₂ o hs, ← e.total_eq (who k)] at this
    exact this)
  rw [empty_of_shape (e.shape_out o hs _ _ _) h] at this
  simp at this
theorem heard_step (k : ℕ) : e.heard o j ch (k + 2) =
    sent (took (e.heard o j ch k) (e.bodyc o j ch k)) (e.bodyc o j ch (k + 1)) := by
  rw [heard, show k + 2 = k + 1 + 1 from rfl, trc_succ, trc_succ]; rfl
theorem said_step (k : ℕ) : e.said o j ch (k + 2) = { e.said o j ch k with
    mine := (e.said o j ch k).mine ++ [e.bodyc o j ch k], theirs := (e.said o j ch k).theirs ++ [e.bodyc o j ch (k + 1)] } := by
  rw [said, show k + 2 = k + 1 + 1 from rfl, trc_succ, trc_succ]; rfl
variable {e o}
theorem resultc_refused {k : ℕ} (h : ¬ e.Takenc o j ch k) :
    e.resultc o j ch k = (none, { e.heard o j ch k with failed := true }) := ev_take_refused o _ _ _ h
theorem resultc_answer (hs : Shapely ch) {k : ℕ} (hj : who k = j) (hk : k ≤ e.T + 10) (h : e.Takenc o j ch k) :
    e.resultc o j ch k = (some (some (e.bodyc o j ch (k + 1)), decide (e.heard o j ch (k + 2)).delivered),
      e.heard o j ch (k + 2)) := by
  have hb : e.bodyc o j ch (k + 1) = next o (e.I (1 - j)) (e.P (1 - j)) (took (e.heard o j ch k) (e.bodyc o j ch k)) := by
    rw [e.bodyc_other o (show who (k + 1) = 1 - j by rw [who, hj]), trc_succ]; rfl
  rw [heard_step, hb]
  exact ev_take_answer o _ _ _ h ((e.fin_sndc o hs (by omega)).2 hk) (hb ▸ e.bodyc_ne o hs (k := k + 1) (by omega))
theorem heard_not_delivered (hs : Shapely ch) {k : ℕ} (hk : k < e.T + 10) : ¬ (e.heard o j ch (k + 2)).delivered := by
  intro h
  have := (e.fin_sndc o (j := j) hs (k := k + 1) (by omega)).2 hk
  rw [heard, show k + 2 = k + 1 + 1 from rfl, trc_succ] at h
  exact h.2 this

/-- Up to the first body that the change touches, the exchange is the honest one. -/
theorem trc_eq {n : ℕ} (h : ∀ k < n, who k = j → ch (e.at' j (e.tr o k).1 (e.tr o k).2) (e.body o k) = e.body o k) :
    ∀ k ≤ n, e.trc o j ch k = e.tr o k
  | 0, _ => by rw [trc_zero, tr_zero]
  | k + 1, hk => by
    rw [trc_succ, tr_succ, bodyc, trc_eq h k (by omega)]
    refine congrArg (fun b => ((e.tr o k).2, (e.tr o k).1 ++ [b])) ?_
    unfold out
    split
    · next hj => rw [← h k (by omega) hj, ← hj]; rfl
    · rfl
theorem bodyc_of_eq {k : ℕ} (hj : who k = j) (h : e.trc o j ch k = e.tr o k) :
    e.bodyc o j ch k = ch (e.at' j (e.tr o k).1 (e.tr o k).2) (e.body o k) := by
  rw [e.bodyc_own o hj, said, h, body, hj]
theorem takenc_of_eq {k : ℕ} (hj : who k = j) (h : e.trc o j ch k = e.tr o k) :
    e.Takenc o j ch k ↔ Takes o (e.I (who (k + 1))) (e.P (who (k + 1))) (e.at' (who (k + 1)) (e.tr o k).2 (e.tr o k).1)
      (ch (e.at' j (e.tr o k).1 (e.tr o k).2) (e.body o k)) := by
  rw [Takenc, bodyc_of_eq hj h, heard, h, who, hj]
end Ex
end Nunatak.Engine.Delivery
