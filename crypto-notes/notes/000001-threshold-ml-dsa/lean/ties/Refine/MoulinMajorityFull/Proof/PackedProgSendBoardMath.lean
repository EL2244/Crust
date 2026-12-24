import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
open Common MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

def waitRecs (c : program.Program) : List program.Claims := c.claims.val.drop c.received.val
def recP (c : program.Program) (k : ℕ) : ℕ := (((waitRecs c).take k).map (·.len.val)).sum
def unnamedBefore (t : MoulinMajority.Task G) (n P : ℕ) : ℕ := ((List.range P).filter fun v => !decide (Named t n v)).length

theorem cw_len' (lists : List ℕ) (r : program.Claims) : (cw lists r).length = r.len.val := by simp [cw]
theorem flatMap_getD_w {α β : Type} (l : List α) (g : α → List β) (d : β) {f : ℕ} (hf : f < l.length) (i : ℕ)
    (hi : i < (g l[f]).length) :
    (l.flatMap g).getD (((l.take f).map fun a => (g a).length).sum + i) d = (g l[f]).getD i d := by
  have e : l.flatMap g = (l.take f).flatMap g ++ (g l[f] ++ (l.drop (f + 1)).flatMap g) := by
    conv_lhs => rw [← List.take_append_drop f l, List.drop_eq_getElem_cons hf]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [e, List.getD_append_right _ _ _ _ (by simp [List.length_flatMap]), List.length_flatMap, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ hi]
theorem recP_succ (c : program.Program) {k : ℕ} (hk : k < (waitRecs c).length) :
    recP c (k + 1) = recP c k + ((waitRecs c)[k]).len.val := by
  unfold recP
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
theorem recP_mono (c : program.Program) {k k' : ℕ} (h : k ≤ k') : recP c k ≤ recP c k' := by
  unfold recP
  exact ((List.take_sublist_take_left h).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
theorem sum_lens_take (h : Is c t seat keeps V vq cov γ n mw ms) :
    ((c.wide.claims.val.take c.wide.received.val).map (·.len.val)).sum = placesTo t n := by
  rw [← h.places.2.1, ← h.wide.1.landed.2, List.length_flatMap]
  simp [cw_len']
theorem recStart_wait (h : Is c t seat keeps V vq cov γ n mw ms) {k : ℕ} (hk : k ≤ (waitRecs c.wide).length) :
    recStart c.wide (c.wide.received.val + k) = placesTo t n + recP c.wide k := by
  unfold recStart recP waitRecs
  rw [List.take_add, List.map_append, List.sum_append, sum_lens_take h]
theorem recP_all (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) :
    recP c.wide (waitRecs c.wide).length = openedIn t n := by
  have hall : (c.wide.claims.val.map (·.len.val)).sum = mw.count := by
    have := congrArg List.length h.wide.1.claims
    rw [List.length_flatMap, List.length_map] at this
    simp only [cw_len'] at this
    rw [this]; rfl
  have hsplit := sum_lens_take h
  unfold recP waitRecs
  rw [List.take_length]
  have e : (c.wide.claims.val.map (·.len.val)).sum = ((c.wide.claims.val.take c.wide.received.val).map (·.len.val)).sum +
      ((c.wide.claims.val.drop c.wide.received.val).map (·.len.val)).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have := hb.count
  have := h.places.2.1
  omega
theorem pairs_wait (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) {k x : ℕ}
    (hk : k < (waitRecs c.wide).length) (hx : x < ((waitRecs c.wide)[k]).len.val) :
    ((showsAt t (γ 3) n)[recP c.wide k + x]?.map (·.pairs.length)) = some ((waitRecs c.wide)[k]).per.val := by
  have hL := h.wide.1.landed.1
  have hkL : c.wide.received.val + k < c.wide.claims.val.length := by
    simp only [waitRecs, List.length_drop] at hk; omega
  have hrec : (waitRecs c.wide)[k] = c.wide.claims.val[c.wide.received.val + k] := by
    simp [waitRecs, List.getElem_drop]
  rw [hrec] at hx ⊢
  have hstart : ((c.wide.claims.val.take (c.wide.received.val + k)).map fun r => (cw mw.lists r).length).sum =
      mw.landed + recP c.wide k := by
    have := recStart_wait h (k := k) (by omega)
    simp only [cw_len']
    rw [h.places.2.1]; exact this
  have e1 := flatMap_getD_w c.wide.claims.val (cw mw.lists) ([], none, false) hkL x (by rw [cw_len']; exact hx)
  rw [hstart, h.wide.1.claims] at e1
  have hidx : mw.landed + recP c.wide k + x < mw.claims.length := by
    have h1 := recP_succ c.wide hk
    have h2 := recP_mono c.wide (k := k + 1) (k' := (waitRecs c.wide).length) (by omega)
    have h3 := recP_all h hb
    have h4 := hb.count
    rw [hrec] at h1
    have : mw.count = mw.claims.length := rfl
    omega
  rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map] at e1
  have hpl : (mw.claims[mw.landed + recP c.wide k + x]).pairs.length = (c.wide.claims.val[c.wide.received.val + k]).per.val := by
    have := congrArg (fun y : List (ℕ × ℕ) × Option ℕ × Bool => y.1.length) e1
    simp only [CW.shape] at this
    rw [this]
    simp [cw, List.getElem?_range, hx]
  have hc := congrArg (·[recP c.wide k + x]?) (hb.claims fun _ => 0)
  simp only [List.getElem?_drop, List.getElem?_map] at hc
  rw [Prog.board, List.getElem?_map, List.getElem?_eq_getElem (by omega : mw.landed + (recP c.wide k + x) < mw.claims.length)] at hc
  rcases hs : (showsAt t (γ 3) n)[recP c.wide k + x]? with _ | s
  · rw [hs] at hc; simp at hc
  · rw [hs] at hc
    simp only [Option.map_some, Option.some.injEq, evalP] at hc
    have := congrArg (fun y => y.1.length) hc
    simp only [List.length_map] at this
    simp only [Option.map_some, Option.some.injEq]
    simp only [Nat.add_assoc] at hpl
    rw [← this]; exact hpl
end Refine.MoulinMajorityFull.Packed
