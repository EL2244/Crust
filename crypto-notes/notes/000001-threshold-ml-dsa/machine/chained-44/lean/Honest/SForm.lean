import Honest.SView
import Honest.SSeal
import Honest.SFormA
/-! Messages and replies of the engines have their forms. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}
open SF
theorem stop_cases {R : Par} (ok : R.Ok) (i : Place) :
    (R.kind = .keygen ∧ inner R = 22 ∧ R.stop i = 22) ∨
    (R.kind = .batch ∧ R.pk ∧ inner R = 17 ∧ ((i ∈ R.S ∧ R.stop i = 17) ∨ (i ∉ R.S ∧ R.stop i = 16 ∧ ¬ R.keeps i))) ∨
    (R.kind = .reshare ∧ inner R = 5 ∧ ((i ∈ R.S ∧ R.stop i = 4 ∧ ¬ R.keeps i) ∨ (i ∉ R.S ∧ R.stop i = 5))) := by
  cases hk : R.kind with
  | keygen =>
    have np : ¬ R.pk := PE.npk_of (by rw [hk]; decide)
    have nr : ¬ R.kind = .reshare := by rw [hk]; decide
    exact .inl ⟨rfl, by rw [inner, if_neg nr, PE.k_kg hk], by rw [Par.stop, if_neg nr, if_neg fun x => np x.1, PE.k_kg hk]⟩
  | batch =>
    have k : R.pk := ⟨hk, (ok.K_ok hk).2⟩
    refine .inr (.inl ⟨rfl, k, by rw [inner, if_neg (PP.not_reshare k), PP.k_eq k], ?_⟩)
    by_cases s : i ∈ R.S
    · exact .inl ⟨s, PP.stop_S k s⟩
    · exact .inr ⟨s, PP.stop_N k s, fun x => s ((PP.keeps_iff k i).1 x)⟩
  | reshare =>
    refine .inr (.inr ⟨rfl, by rw [inner, if_pos hk], ?_⟩)
    by_cases s : i ∈ R.S
    · exact .inl ⟨s, by rw [Par.stop, if_pos hk, if_pos s], fun x => x.1.elim (fun a => a hk) fun a => a s⟩
    · exact .inr ⟨s, by rw [Par.stop, if_pos hk, if_neg s]⟩
theorem sends_iff {R : Par} (ok : R.Ok) {r : Nat} (hr : r < inner R) (i : Place) : Sends R r i ↔ i ∈ R.places := by
  refine ⟨fun x => x.1, fun x => ⟨x, ?_⟩⟩
  rcases stop_cases ok i with ⟨-, a, b⟩ | ⟨-, -, a, ⟨-, b⟩ | ⟨-, b, c⟩⟩ | ⟨-, a, ⟨-, b, c⟩ | ⟨-, b⟩⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · by_cases e : r = 16
    · exact .inr ⟨by omega, c⟩
    · exact .inl (by omega)
  · by_cases e : r = 4
    · exact .inr ⟨by omega, c⟩
    · exact .inl (by omega)
  · exact .inl (by omega)
theorem snd_places {R : Par} {r : Nat} {L : Lst} (hL : R.lst r = some L) : L.snd ⊆ R.places := by
  have s : R.S ⊆ R.places := fun _ x => List.mem_append_left _ x
  have d : R.D ⊆ R.places := fun _ x => s (SR.D_subL R x)
  by_cases k : R.pk
  · exact PP.lst_snd k hL
  unfold Par.lst at hL
  rw [if_neg k] at hL
  repeat' split at hL
  all_goals first | (cases hL; first | exact s | exact d | exact fun _ x => x) | cases hL
/-- The senders of a list send. -/
theorem snd_sends {R : Par} (ok : R.Ok) {r : Nat} (hr : r < inner R) {L : Lst} (hL : R.lst r = some L) {i : Place} (hi : i ∈ L.snd) : Sends R r i :=
  (sends_iff ok hr i).2 (snd_places hL hi)
theorem hears_iff {R : Par} (ok : R.Ok) {r : Nat} (hr : r < inner R) (i : Place) :
    (Speaks R (r + 2) i ↔ Sends R r i) ∧ (Hears R (r + 2) i ↔ i ∈ R.places ∧ r < R.stop i) := by
  have sp : Speaks R (r + 2) i ↔ Sends R r i := by rw [Speaks, if_pos (by omega), Nat.add_sub_cancel]
  refine ⟨sp, ?_⟩
  rw [Hears, sp, sends_iff ok hr, Goes]
  refine and_congr_right fun _ => ?_
  rcases stop_cases ok i with ⟨k, a, b⟩ | ⟨k, -, a, ⟨s, b⟩ | ⟨s, b, -⟩⟩ | ⟨k, a, ⟨s, b, -⟩ | ⟨s, b⟩⟩ <;> rw [k, b]
  · exact ⟨fun _ => by omega, fun _ x => by rcases x with ⟨x, -⟩ | ⟨x, -⟩ <;> cases x⟩
  · exact ⟨fun _ => by omega, fun _ x => x.elim (fun x => by cases x.1) fun x => x.2.2 s⟩
  · exact ⟨fun x => Nat.lt_of_not_le fun y => x (.inr ⟨rfl, by omega, s⟩), fun y x => x.elim (fun x => by cases x.1) fun x => by omega⟩
  · exact ⟨fun x => Nat.lt_of_not_le fun y => x (.inl ⟨rfl, by omega, s⟩), fun y x => x.elim (fun x => by omega) fun x => by cases x.1⟩
  · exact ⟨fun _ => by omega, fun _ x => x.elim (fun x => s x.2.2) fun x => by cases x.1⟩
theorem send_fits {R : Par} (ok : R.Ok) (v : View) (key : Vec) {i : Place} (hi : i ∈ R.places) {tr : List Reply} {r : Nat} (e : tr.length = r)
    (hr : r < inner R) : MFits (runForm R r i) (R.send v key i tr) := by
  rcases stop_cases ok i with ⟨k, a, -⟩ | ⟨-, k, a, -⟩ | ⟨k, a, -⟩
  · have np : ¬ R.pk := PE.npk_of (by rw [k]; decide)
    have nr : ¬ R.kind = .reshare := by rw [k]; decide
    rw [Par.send, if_neg nr, if_neg np]
    refine fitsK ok k v ?_ e (by omega)
    rw [Par.places, ok.N_nil nr np, List.append_nil] at hi; exact hi
  · rw [PP.send_eq k]; exact fitsP ok k v hi e (by omega)
  · rw [Par.send, if_pos k]; exact fitsR k v key hi e (by omega)
section
attribute [local irreducible] Par.task Par.lay Par.opening Par.pDeal Par.gives Par.foldTerm Par.gateP
theorem seeds_two {R : Par} (k : R.pk) (v : View) (key : Vec) {i : Place} (d : i ∈ R.D) {tr : List Reply} (e : tr.length = 2) :
    (R.send v key i tr).seeds = (R.pDraw (tr.map (·.com))).1.map v.blk := by
  rw [PP.send_eq k]; unfold Par.sendP; dsimp only
  rw [if_neg (by omega), if_pos (by omega)]
  exact if_pos ⟨e, d⟩
theorem draw_len {R : Par} (k : R.pk) {A ω key sd} (w : R.WordP 1 (sd.wd 1)) : (R.pDraw (play R A ω key sd 2).cs).1.length = R.task.Ka := by
  have e : ((play R A ω key sd 2).cs.getD 1 .nil).word = sd.wd 1 := by
    rw [cs_get R A ω key sd (show 1 < 2 by omega), E2E.Hon.comAt, com]
    dsimp only
    rw [h_len, if_neg fun x => x k, if_pos (by omega)]
  unfold Par.pDraw
  rw [e]
  cases c : sd.wd 1 <;> rw [c] at w
  case draw b aud rows => dsimp only; rw [if_pos w.2]; exact w.2.2.1
  case none => exact absurd (by simp) w
  case tie => exact w.elim
  case salt => cases w
  case wrnd => exact absurd w.1 (by decide)
  case vals => exact absurd w.1 (by decide)
end
theorem tag_octs {t : Text} {to : List Place} (e : t.tags.map (·.1) = to) (h : ∀ x ∈ t.tags, Octs 32 x.2) (j : Place) :
    (j ∈ to → Octs 32 (t.tag j)) ∧ (j ∉ to → t.tag j = []) := by
  subst e
  unfold Text.tag
  generalize t.tags = l at h
  induction l with
  | nil => exact ⟨fun x => (List.not_mem_nil x).elim, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨a1, a2⟩ := a
    have ih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.lookup_cons, List.map_cons, List.mem_cons]
    by_cases c : j = a1
    · subst c; rw [beq_self_eq_true]; exact ⟨fun _ => h _ List.mem_cons_self, fun x => (x (.inl rfl)).elim⟩
    · rw [beq_false_of_ne c]; exact ⟨fun x => ih.1 (x.resolve_left c), fun x => ih.2 fun y => x (.inr y)⟩
theorem to_iff (R : Par) (r rc : Nat) (i j : Place) : j ∈ (runForm R r i).to ↔ (runPlan R j r rc).tag i := by
  unfold runForm runPlan
  dsimp only
  cases e : R.lst r with
  | none => exact ⟨fun x => (List.not_mem_nil x).elim, fun ⟨_, x, _⟩ => by cases x⟩
  | some L =>
    obtain ⟨nm, snd, rcv, len⟩ := L
    cases nm with
    | none => exact ⟨fun x => (List.not_mem_nil x).elim, fun ⟨_, x, y, _⟩ => by cases x; cases y⟩
    | some nm =>
      dsimp only
      by_cases c : i ∈ snd
      · rw [if_pos c, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun x => ⟨_, rfl, rfl, x.1, c, fun y => x.2 y.symm⟩, fun ⟨_, x, _, a, _, b⟩ => by cases x; exact ⟨a, fun y => b y.symm⟩⟩
      · rw [if_neg c]; exact ⟨fun x => (List.not_mem_nil x).elim, fun ⟨_, x, _, _, a, _⟩ => by cases x; exact (c a).elim⟩
/-- The text of a message fits. wd says that the draw of the audit is good. -/
theorem text_fits (g : C.Good o U) (wd : C.hd.kind = .batch → (U.par C.hd).WordP 1 ((C.side o U).wd 1)) {r : Nat} (hr : r < inner (U.par C.hd))
    {i : Place} (hi : Sends (U.par C.hd) r i) (P : SP) : (runForm (U.par C.hd) r i).Fits (C.text o U r P i) := by
  have ok := g.sound.1.1
  have em : C.msg o U r i = (U.par C.hd).send (vw (C.om o U) i) (C.key o U i) i ((C.play o U r).tr i) := if_pos hi
  have tl : ((C.play o U r).tr i).length = r := tr_len ..
  have tc : ((C.play o U r).tr i).map (·.com) = (C.play o U r).cs := tr_com ..
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := em ▸ send_fits ok (vw (C.om o U) i) (C.key o U i) hi.1 tl hr
  have ks := seeds_ok g hi.1
  have sd := SR.send_seeds (R := U.par C.hd) (i := i) (v := vw (C.om o U) i) (C.key o U i) ((C.play o U r).tr i)
  rw [← em, tc, tl] at sd
  unfold Crew.text
  dsimp only
  rw [if_neg fun x => x hi]
  refine ⟨?_, ?_, m1, m2, m3, m4, m5, rfl, m6, ?_, ?_⟩
  · show _ = ite _ _ _
    dsimp only
    by_cases c : (U.par C.hd).pk ∧ r = 2 ∧ i ∈ (U.par C.hd).D
    · obtain ⟨k, rfl, d⟩ := c
      have l : ((U.par C.hd).pDraw (C.play o U 2).cs).1.length = _ := draw_len k (wd k.1)
      have e := seeds_two k (vw (C.om o U) i) (C.key o U i) d tl
      rw [← em, tc] at e
      have ne : (C.msg o U 2 i).seeds ≠ [] := fun x => by
        rw [x] at e; have := congrArg List.length e; rw [List.length_map, l, Index.Task.Ka, List.length_nil] at this; omega
      rw [if_neg ne, if_pos ⟨k, rfl, d⟩, List.length_map, audOf, if_pos k, l]
    · rw [if_neg c, if_pos (sd.elim id fun x => (c ⟨⟨x.1, (ok.K_ok x.1).2⟩, x.2.2.1, x.2.1⟩).elim)]; rfl
  · intro x hx
    dsimp only at hx
    split at hx
    · cases hx
    · rename_i ne
      obtain ⟨a, b, -, -, d⟩ := sd.resolve_left ne
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have l := ks.2
      rw [if_pos ⟨a, b⟩] at l
      have := d c hc
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact ks.1 _ (List.getElem_mem _)
  · dsimp only
    split
    · simp only [Spec.mkTags, List.map_map, Function.comp_def, List.map_id']
    · rename_i x
      unfold runForm; dsimp only
      split
      · rename_i e; exact (x _ _ _ _ e).elim
      · rfl
  · intro x hx
    dsimp only at hx
    split at hx
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact octs_take _ _
    · cases hx
section
attribute [local irreducible] Par.task Par.lay opened wpubs valS
theorem wpubs_len (R : Par) (A : Mat) (c : List Common) (h : List Msgs) : (wpubs R A c h).length = 1024 * R.K := by
  unfold wpubs; rw [lflat _ _ 1024 fun _ => ltab _ _, List.length_range]
theorem gives_fit (R : Par) (cs : List Common) {h : List Msgs} {r : Nat} (e : h.length - 1 = r) (sd : Side) (j : Place) (rc : Nat) :
    (prv R cs h sd j).gS.length = (runPlan R j r rc).gS ∧ (prv R cs h sd j).gW.Len (runPlan R j r rc).gW := by
  unfold prv runPlan Par.gLen
  dsimp only
  rw [e]
  by_cases k : R.pk
  · simp only [k, not_true_eq_false, if_false, if_true]
    by_cases c : r = 0
    · subst c; simp only [if_true, sums, List.length_map, Vec.Len, and_self]
    · have c2 : ¬ r + 2 = 2 := by omega
      simp only [c, c2, if_false]
      refine ⟨by rw [E2E.Hon.back, List.length_map], ?_⟩
      by_cases s : j ∈ R.S
      · simp only [s, if_true, E2E.Hon.back, List.length_map, Vec.Len, List.length_nil, and_self]
      · simp only [s, if_false]; exact ⟨rfl, rfl⟩
  · simp only [k, not_false_eq_true, if_false, if_true]; exact ⟨rfl, z⟩
theorem word_fit {R : Par} (ok : R.Ok) (A : Mat) (cs : List Common) {h : List Msgs} {r : Nat} (e : h.length - 1 = r) (sd : Side) {b : Bytes}
    (w : sd.wd 0 = .salt b) (hb : Octs 64 b) (c : ¬ (R.pk ∧ r = 1)) : wordForm (com R A cs h sd).word (wordPlan R r) := by
  unfold com wordPlan
  dsimp only
  rw [e]
  by_cases k : R.pk
  · rw [if_neg (show ¬ ¬ R.pk from fun x => x k), if_neg (show ¬ R.kind ≠ .batch from fun x => x k.1)]
    by_cases c0 : r ≤ 1
    · have : r = 0 := by have : r ≠ 1 := fun x => c ⟨k, x⟩; omega
      subst this; rw [if_pos c0, if_pos c0, w]; exact ⟨rfl, hb⟩
    rw [if_neg c0, if_neg c0]
    by_cases c5 : r = 5
    · rw [if_pos c5, if_pos c5]; exact congrArg (2, ·) (wpubs_len ..).symm
    rw [if_neg c5, if_neg c5]
    by_cases c9 : r = 9
    · rw [if_pos c9, if_pos c9]; exact congrArg (3, ·) (ltab ..).symm
    · rw [if_neg c9, if_neg c9]; rfl
  · rw [if_pos k, if_pos (show R.kind ≠ .batch from fun x => k ⟨x, (ok.K_ok x).2⟩)]; rfl
end
/-- The reply of the coordinator fits the plan of a place that hears it. -/
theorem got_fits (g : C.Good o U) {r : Nat} (ps : C.PassAt o U r) (hr : r < inner (U.par C.hd)) (f : Follows o U C r) {j : Place}
    (hj : Hears (U.par C.hd) (r + 2) j) : (runPlan (U.par C.hd) j r (listed U C.hd (r + 2)).length).Fits
      (C.got o U (r + 1) (fun i => C.text o U r ((session o U C (r + 1)).P i) i) j) := by
  have ok := g.sound.1.1
  have hm : r + 1 < rounds (U.par C.hd) := by
    unfold rounds
    rcases stop_cases ok j with ⟨k, a, -⟩ | ⟨k, -, a, -⟩ | ⟨k, a, -⟩ <;> rw [k] <;> dsimp only <;> omega
  have so := sum_octs g hm f.step j
  have ft : ∀ i, Sends (U.par C.hd) r i → (runForm (U.par C.hd) r i).Fits (C.text o U r ((session o U C (r + 1)).P i) i) := fun i hi => by
    have := (f.step.partySlot i ((hears_iff ok hr i).1.2 hi)).2.2
    rwa [formAt, if_pos (show r + 1 + 1 - 2 < _ from hr)] at this
  have mu : ∀ i, ¬ Sends (U.par C.hd) r i → C.text o U r ((session o U C (r + 1)).P i) i = {} := fun i hi => if_pos hi
  have em : (fun i => (C.text o U r ((session o U C (r + 1)).P i) i).m) = fun i => strip (C.msg o U r i) := funext fun i => by
    by_cases hi : Sends (U.par C.hd) r i
    · unfold Crew.text; dsimp only; rw [if_neg fun x => x hi]
    · rw [mu i hi, show C.msg o U r i = {} from if_neg hi]; rfl
  have hh := f.h
  have hc := f.cs
  have hrid := f.step.rid
  have pj := ((hears_iff ok hr j).2.1 hj)
  have pt := (ps j pj.1 pj.2).2.2
  generalize eT : (fun i => C.text o U r ((session o U C (r + 1)).P i) i) = T at *
  have eT' : ∀ i, C.text o U r ((session o U C (r + 1)).P i) i = T i := congrFun eT
  simp only [eT'] at ft mu em
  clear eT eT'
  generalize hT : C.sums o U (r + 1) = sm at *
  unfold Crew.got
  rw [hT]
  generalize (session o U C (r + 1)).rs = s at *
  have eh : histOf U C.hd (r + 1 + 1) s T = s.h ++ [fun i => (T i).m] := if_pos hr
  have el : (histOf U C.hd (r + 1 + 1) s T).length - 1 = r := by
    rw [eh, hh, List.length_append, strips, List.length_map, show (C.play o U r).h.length = r from h_len ..]; rfl
  have ll : (histOf U C.hd (r + 1 + 1) s T).getLastD .nil = fun i => (T i).m := by rw [eh, List.getLastD_concat]
  have ci : comIn o U C.hd C.salt (r + 1 + 1) s T =
      com (U.par C.hd) (C.mat o) s.cs (histOf U C.hd (r + 1 + 1) s T) (Hon.side o U C.hd C.salt s.rid) := if_pos hr
  have pv : prvOf o U C.hd C.salt (r + 1 + 1) s T j =
      prv (U.par C.hd) s.cs (histOf U C.hd (r + 1 + 1) s T) (Hon.side o U C.hd C.salt s.rid) j := (if_neg fun x => x hj).trans (if_pos hr)
  have co : (comOut o U C.hd C.salt (r + 1 + 1) s T).sum = (comIn o U C.hd C.salt (r + 1 + 1) s T).sum ∧
      (comOut o U C.hd C.salt (r + 1 + 1) s T).ents = (comIn o U C.hd C.salt (r + 1 + 1) s T).ents ∧
      (comOut o U C.hd C.salt (r + 1 + 1) s T).aux = (comIn o U C.hd C.salt (r + 1 + 1) s T).aux := by
    unfold comOut; split <;> exact ⟨rfl, rfl, rfl⟩
  have es : (comIn o U C.hd C.salt (r + 1 + 1) s T).sum = sumV (U.par C.hd).places ((U.par C.hd).sumLen r) fun i => (T i).m.sum := by
    rw [ci]; unfold com; dsimp only; rw [el, ll]
  have gf := gives_fit (U.par C.hd) s.cs el (Hon.side o U C.hd C.salt s.rid) j (listed U C.hd (r + 2)).length
  unfold Plan.Fits gotOf
  dsimp only
  rw [co.1, co.2.1, co.2.2, pv]
  refine ⟨?_, fun rt => ?_, ?_, by rw [ci]; rfl, fun i => ⟨?_, ?_, ?_, z, rfl, ?_⟩, gf.1, gf.2, ?_, List.length_map _⟩
  · rw [es]; exact ⟨ltab _ _, ltab _ _⟩
  · obtain ⟨rfl, nr, np⟩ := of_decide_eq_true rt
    rw [Par.test, if_neg nr, if_neg np] at pt
    have q := pt.1 (cs_len ..)
    rw [show ((C.play o U (1 + 1)).tr j).getD 1 .nil = _ from tr_get _ _ _ _ _ (show 1 < 1 + 1 by omega) j] at q
    rw [es, show (fun i => (T i).m.sum) = fun i => (C.msg o U 1 i).sum from funext fun i => by rw [show (T i).m = _ from congrFun em i]; rfl]
    rw [show (repAt _ _ _ _ _ 1 j).com.sum = _ from com_sum ..] at q
    exact q
  · unfold comOut
    by_cases c : (U.par C.hd).pk ∧ r = 1
    · obtain ⟨k, rfl⟩ := c
      rw [if_pos ⟨hr, k, rfl⟩]
      exact ⟨(if_neg fun x => x k.1).trans (if_pos (Nat.le_refl 1)), g.sound.2.2.2 1⟩
    · rw [if_neg fun x => c x.2, ci]
      exact word_fit ok _ _ el _ rfl (g.sound.2.2.2 0) c
  · rw [ci]; unfold com runPlan; dsimp only; rw [el, ll]
    cases e : (U.par C.hd).lst r with
    | none => exact z
    | some L =>
      dsimp only
      by_cases c : i ∈ L.snd
      · have := (ft i (snd_sends ok hr e c)).2.2.2.1
        unfold runForm at this; dsimp only at this; rw [e] at this
        rw [if_pos c]; exact this
      · rw [if_neg c, on, if_neg c]; exact z
  · unfold prv; dsimp only; rw [ll]
    by_cases hi : Sends (U.par C.hd) r i
    · exact ((ft i hi).2.2.2.2.2.2.1 j).1
    · have : (runPlan (U.par C.hd) j r (listed U C.hd (r + 2)).length).plain i = (0, 0) :=
        if_neg fun x => hi ((sends_iff ok hr i).2 (List.mem_append_left _ (SR.D_subL _ x.2.2.1)))
      rw [this]; dsimp only; rw [mu i hi]; exact z
  · unfold prv; dsimp only; rw [ll]
    by_cases hi : Sends (U.par C.hd) r i
    · exact ((ft i hi).2.2.2.2.2.2.1 j).2
    · have : (runPlan (U.par C.hd) j r (listed U C.hd (r + 2)).length).kept i = (0, 0) :=
        if_neg fun x => hi ((sends_iff ok hr i).2 (List.mem_append_left _ (SR.D_subL _ x.2.2.1)))
      rw [this]; dsimp only; rw [mu i hi]; exact z
  · rw [tagsOf, if_pos hj]
    have ti := to_iff (U.par C.hd) r (listed U C.hd (r + 2)).length i j
    by_cases hi : Sends (U.par C.hd) r i
    · have q := tag_octs (ft i hi).2.2.2.2.2.2.2.2.2.1 (ft i hi).2.2.2.2.2.2.2.2.2.2 j
      split
      · exact q.1 (ti.2 ‹_›)
      · exact q.2 fun x => ‹¬ _› (ti.1 x)
    · rw [if_neg fun ⟨L, e, _, _, a, _⟩ => hi (snd_sends ok hr e a), mu i hi]; rfl
  · show Octs (if r = 0 then 0 else 48) _
    simpa only [Nat.add_eq_right] using so
/-- A draw that does not fail is good. -/
theorem draw_ok (g : C.Good o U) (hb : C.hd.kind = .batch) (h : (C.side o U).wd 1 ≠ .none) :
    (U.par C.hd).WordP 0 ((C.side o U).wd 0) ∧ (U.par C.hd).WordP 1 ((C.side o U).wd 1) := by
  have k : (U.par C.hd).pk := ⟨hb, (g.sound.1.1.K_ok hb).2⟩
  have e : (C.side o U).wd 1 = auditOf (U.par C.hd).task.Ka (U.par C.hd).task.Kc (C.salt 1) (o.ro (.pub (.audit (C.rid o U) (C.salt 1)))).byte := by
    show auditOf (nAud _) (nPairs _) _ _ = _
    rw [nAud, nPairs, if_pos k, if_pos k]
  rw [e] at h ⊢
  exact ⟨rfl, audit_ok _ _ h⟩
end
end Threshold.Moulin.Hon
