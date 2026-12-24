import Honest.SForm
import Honest.SPost
/-! The coordinator's parts in a round of the engine. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}
theorem pk_of {R : Par} (ok : R.Ok) (h : R.kind = .batch) : R.pk := ⟨h, (ok.K_ok h).2⟩
theorem k_batch {R : Par} (ok : R.Ok) (h : R.kind = .batch) : R.k = 10 := by unfold Par.k; rw [if_pos (pk_of ok h)]
theorem k_keygen {R : Par} (h : R.kind = .keygen) : R.k = 15 := by
  have n : ¬ R.pk := fun p => by have := p.1; rw [h] at this; cases this
  have b : ¬ R.kind = .batch := by rw [h]; exact fun e => nomatch e
  unfold Par.k Par.lens; rw [if_neg n, if_neg b, List.length_map]; rfl
theorem inner_lt {R : Par} (ok : R.Ok) : inner R + 1 < rounds R := by
  unfold inner rounds
  cases h : R.kind
  · rw [k_keygen h]; simp
  · rw [k_batch ok h]; simp
  · simp
theorem text_m (r : Nat) (P : SP) (i : Place) : (C.text o U r P i).m = strip (C.msg o U r i) := by
  unfold Crew.text
  by_cases h : Sends (U.par C.hd) r i
  · simp only [h, not_true_eq_false, if_false]
  · simp only [h, not_false_eq_true, if_true, Crew.msg, E2E.Hon.msg, if_false]; rfl
variable (o U C) in
abbrev Crew.texts (r : Nat) : Place → Text := fun i => C.text o U r ((session o U C (r + 1)).P i) i
variable (o U C) in
abbrev Crew.comAt (r : Nat) : Common := E2E.Hon.comAt (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) r
variable (o U C) in
abbrev Crew.repAt (r : Nat) (j : Place) : Reply := E2E.Hon.repAt (U.par C.hd) (C.mat o) (C.om o U) (C.key o U) (C.side o U) r j
theorem play_cs (r : Nat) : (C.play o U (r + 1)).cs = (C.play o U r).cs ++ [C.comAt o U r] := rfl
theorem play_h (r : Nat) : (C.play o U (r + 1)).h = (C.play o U r).h ++ [C.msg o U r] := rfl
theorem play_tr (r : Nat) (j : Place) : (C.play o U (r + 1)).tr j = (C.play o U r).tr j ++ [C.repAt o U r j] := rfl
theorem play_hlen (r : Nat) : (C.play o U r).h.length = r := h_len ..
theorem play_cslen (r : Nat) : (C.play o U r).cs.length = r := cs_len ..
theorem play_trlen (r : Nat) (j : Place) : ((C.play o U r).tr j).length = r := tr_len ..
theorem play_com (r : Nat) (j : Place) : ((C.play o U r).tr j).map (·.com) = (C.play o U r).cs := tr_com ..
theorem comAt_aux (r : Nat) : (C.comAt o U r).aux = (C.side o U).aux r := by
  show (C.side o U).aux ((C.play o U (r + 1)).h.length - 1) = _
  rw [play_hlen]; rfl
theorem comAt_word (r : Nat) : (C.comAt o U r).word = .none ∨ (∃ w, (C.comAt o U r).word = .wrnd w) ∨ (∃ w, (C.comAt o U r).word = .vals w) ∨
    ((U.par C.hd).pk ∧ r ≤ 1) := by
  simp only [Crew.comAt, E2E.Hon.comAt, com, h_len, Nat.add_sub_cancel]
  by_cases p : (U.par C.hd).pk
  · by_cases a : r ≤ 1
    · exact .inr (.inr (.inr ⟨p, a⟩))
    · by_cases b : r = 5
      · exact .inr (.inl ⟨_, by rw [if_neg (not_not_intro p), if_neg a, if_pos b]⟩)
      · by_cases c : r = 9
        · exact .inr (.inr (.inl ⟨_, by rw [if_neg (not_not_intro p), if_neg a, if_neg b, if_pos c]⟩))
        · exact .inl (by rw [if_neg (not_not_intro p), if_neg a, if_neg b, if_neg c])
  · simp only [p, not_false_eq_true, if_true, true_or]
theorem comAt_wd {r : Nat} (p : (U.par C.hd).pk) (h : r ≤ 1) : (C.comAt o U r).word = (C.side o U).wd r := by
  simp only [Crew.comAt, E2E.Hon.comAt, com, h_len, Nat.add_sub_cancel, p, h, not_true_eq_false, if_false, if_true]

variable {r : Nat} (hr : r < inner (U.par C.hd)) (f : Follows o U C r)
include hr f
theorem hist_eq : histOf U C.hd (r + 1 + 1) (session o U C (r + 1)).rs (C.texts o U r) = strips (C.play o U (r + 1)).h := by
  unfold histOf
  rw [if_pos (show r + 1 + 1 - 2 < _ from hr), f.h, play_h]
  simp only [strips, List.map_append, List.map_cons, List.map_nil, text_m]
theorem comIn_eq : comIn o U C.hd C.salt (r + 1 + 1) (session o U C (r + 1)).rs (C.texts o U r) = { C.comAt o U r with aux := [] } := by
  unfold comIn
  simp only []
  rw [if_pos (show r + 1 + 1 - 2 < _ from hr), hist_eq hr f, f.cs, f.step.rid, com_strips,
    com_side _ _ _ _ (C.side o U) (Hon.side o U C.hd C.salt (C.rid o U)) rfl]
  rfl
theorem prvOf_eq {j : Place} (hj : Hears (U.par C.hd) (r + 2) j) :
    prvOf o U C.hd C.salt (r + 1 + 1) (session o U C (r + 1)).rs (C.texts o U r) j = { (C.repAt o U r j).prv with ok := fun _ => false } := by
  unfold prvOf
  simp only []
  rw [if_neg (fun n => n hj), if_pos (show r + 1 + 1 - 2 < _ from hr), hist_eq hr f, f.cs, f.step.rid, prv_strips,
    prv_side _ _ _ (C.side o U) (Hon.side o U C.hd C.salt (C.rid o U))]
  rfl
variable (o U C) in
omit hr f in
def Crew.auxAt (r : Nat) : List (List Y) :=
  let rc := (C.got o U (r + 1) (C.texts o U r) 0).2.2
  if r = 0 then [(session o U C 1).rs.rc, rc] else if (U.par C.hd).kind = .reshare ∧ r = 4 then [] else [rc]
theorem next_cs : (C.next o U (r + 1) (C.texts o U r)).cs = (C.play o U r).cs ++ [{ C.comAt o U r with aux := C.auxAt o U r }] := by
  unfold Crew.next nextRS
  simp only []
  rw [if_pos (show r + 1 + 1 - 2 < _ from hr), comIn_eq hr f, f.cs, f.rc]
  rfl
theorem aux_eq (g : C.Good o U) : (C.side o U).aux r = C.auxAt o U r := by
  have lt := inner_lt g.sound.1.1
  show ((session o U C (r + 1 + 1)).rs.cs.getD r .nil).aux = _
  rw [next_rs g (by omega) f.step, next_cs hr f, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq (play_cslen r)), play_cslen,
    Nat.sub_self]
  rfl
theorem comAt_self (g : C.Good o U) : { C.comAt o U r with aux := C.auxAt o U r } = C.comAt o U r := by
  rw [← aux_eq hr f g, ← comAt_aux]
end
end Threshold.Moulin.Hon
