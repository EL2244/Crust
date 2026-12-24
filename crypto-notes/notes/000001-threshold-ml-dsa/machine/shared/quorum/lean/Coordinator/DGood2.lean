import Coordinator.DGood1
/-! Keys and rows keep what is true. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes}
attribute [local irreducible] decode valsRead readQ under asm pickSeed evalH slab

theorem content_true (F : Face o U s hon P V) (c : V.act i) (y : PartySlotTrue s V D i h) (g : D.chalIx = V.chalIx ∧ V.chalIx < 6 ∧ h.key = V.key i (V.chalIx / 2)) :
    PartySlotTrue s V D i (content o D h (V.encResp i)) := by
  unfold content
  rw [g.1, g.2.2, (F.b.encResp i c g.2.1).2.2]
  exact ⟨y.named, y.m1, y.sum, y.ent, y.keys, fun _ a => (Option.some.inj a).symm, y.pass, y.tick, y.deny⟩
theorem good_tags {G : List FP} (e : tryKey o s D h j G = some h') : h'.m1 = h.m1 ∧ h'.tags = h.tags := by
  unfold tryKey content at e
  dsimp only at e
  repeat' split at e
  all_goals cases e
  all_goals exact ⟨rfl, rfl⟩
theorem good_two (w : PartySlotWf s D i h) (c : h.ent (2 + j) ≠ none) : h.ent 2 ≠ none ∧ j ≤ h.keys.length ∧ (j = 0 ∨ val D (2 + (j - 1)) 0 = [0]) := by
  cases j with
  | zero => exact ⟨c, Nat.zero_le _, .inl rfl⟩
  | succ j =>
    rw [show 2 + (j + 1) = 3 + j by omega] at c
    have := w.deep j c
    exact ⟨(w.keys 0 (by omega)).1, this.1, .inr this.2⟩
theorem good_aim (t : True' o s hon V D) (am : Aim s D j) : (val D (2 + j) 0).headD 0 = V.b j ∧
    (V.b j = 0 ∧ j + 1 < s.n ∨ V.b j ≠ 0 ∧ D.chalIx = V.chalIx ∧ V.chalIx < 6 ∧ V.chalIx / 2 = j) := by
  have e := t.val am.1 0
  have a := am.2
  rw [e] at a ⊢
  refine ⟨rfl, a.imp (fun x => ⟨List.head_eq_of_cons_eq x.1, x.2⟩) fun x => ?_⟩
  have g := t.chalIx.2 (by omega)
  exact ⟨x.1, g, g ▸ x.2.1, g ▸ x.2.2⟩
theorem good_m3 (w : PartySlotWf s D i h) (y : PartySlotTrue s V D i h) (c : h.ent (2 + j) ≠ none) : h.m3 = V.m3 i h.lk :=
  let ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (good_two w c).1; (y.ent 2 v hv).2.2 rfl
/-- The true key passes. -/
theorem tryKey_true (F : Face o U s hon P V) (t : True' o s hon V D) (am : Aim s D j) (z : V.act i) (w : PartySlotWf s D i h) (y : PartySlotTrue s V D i h)
    (c : h.ent (2 + j) ≠ none) (l : h.keys.length = j) {G : List FP}
    (x : (tab 10 fun e => (h.keys.getLastD []).getD e 0 + G.getD e 0) = V.key i j) : ∃ h', tryKey o s D h j G = some h' ∧ PartySlotTrue s V D i h' := by
  obtain ⟨a1, a2⟩ := good_aim t am
  have y' : PartySlotTrue s V D i { h with keys := h.keys ++ [V.key i j] } := ⟨y.named, y.m1, y.sum, y.ent, fun u v a => by
    dsimp only at a
    by_cases q : u < h.keys.length
    · rw [List.getElem?_append_left q] at a; exact y.keys u v a
    · have := (List.getElem?_eq_some_iff.1 a).1
      rw [List.length_append, List.length_singleton] at this
      obtain rfl : u = h.keys.length := by omega
      rw [List.getElem?_concat_length] at a
      rw [l]; exact (Option.some.inj a).symm, y.z, y.pass, y.tick, y.deny⟩
  have m := good_m3 w y c
  unfold tryKey
  dsimp only
  rw [x, a1]
  rcases a2 with ⟨b, lt⟩ | ⟨b, g1, g2, g3⟩
  · have p := F.b.part i z h.lk j lt b
    dsimp only at p
    rw [← m] at p
    rw [if_pos b, if_neg (fun n => n p.1), p.2]
    refine ⟨_, rfl, y'.named, y'.m1, y'.sum, fun k v a => ?_, y'.keys, y'.z, y'.pass, y'.tick, y'.deny⟩
    dsimp only [upd] at a
    split at a
    · next q => subst q; exact ⟨(Option.some.inj a).symm, fun n => by omega, fun n => by omega⟩
    · exact y.ent k v a
  · have p := F.b.head i z g2 h.lk
    have q := (F.b.encResp i z g2).2.1
    rw [← p.1, g3, ← m, ← g1] at q
    rw [← m, ← g1] at p
    rw [if_neg b, if_neg (fun n => n q)]
    refine ⟨_, rfl, ?_⟩
    split
    · next r =>
      rw [p.2 r]
      refine content_true F z y' ⟨g1, g2, ?_⟩
      unfold PartySlot.key
      rw [g3, List.getLastD_concat]
      exact (eq_tab (F.b.ten i j)).symm
    · exact y'
/-- A key that passes is true. -/
theorem tryKey_key (t : True' o s hon V D) (hw : Wf o s D) (am : Aim s D j) (z : V.act i) (w : PartySlotWf s D i h) (y : PartySlotTrue s V D i h)
    (c : h.ent (2 + j) ≠ none) (l : h.keys.length = j) {G : List FP} (e : tryKey o s D h j G = some h') (q : CalmV o s V (D.put i h')) :
    (tab 10 fun e => (h.keys.getLastD []).getD e 0 + G.getD e 0) = V.key i j := by
  obtain ⟨a1, a2⟩ := good_aim t am
  have r := (q i z).2.1 (tab 10 fun e => (h.keys.getLastD []).getD e 0 + G.getD e 0)
    (by rw [put_self, (tryKey_wf w hw am c l e).2.2.2.1]; exact List.mem_concat_self) h.lk
  rw [← good_m3 w y c] at r
  unfold tryKey at e
  dsimp only at e
  rw [a1] at e
  rcases a2 with ⟨b, lt⟩ | ⟨b, g1, g2, g3⟩
  · rw [if_pos b] at e
    exact r.1 j lt b (Classical.byContradiction fun n => by rw [if_pos n] at e; cases e)
  · rw [if_neg b, g1] at e
    exact g3 ▸ r.2 g2 (Classical.byContradiction fun n => by rw [if_pos n] at e; cases e)
theorem good_try (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (am : Aim s D j) (hi : i ∈ s.S)
    (c : (D.partySlot i).ent (2 + j) ≠ none) (l : (D.partySlot i).keys.length = j) {G : List FP} (e : tryKey o s D (D.partySlot i) j G = some h')
    (q : CalmV o s V (D.put i h')) : True' o s hon V (D.put i h') := by
  obtain ⟨a1, a2, -⟩ := tryKey_wf (w.partySlot i hi) w am c l e
  refine t.put F w a1 a2 (fun z => ?_) (fun x z => absurd (t.act w hi x (.inr (.inl ⟨_, c⟩))) z)
    (by rw [(good_tags e).1, (good_tags e).2]; exact t.bytes i)
  obtain ⟨u, e', y⟩ := tryKey_true F t am z (w.partySlot i hi) (t.partySlot i z) c l (tryKey_key t w am z (w.partySlot i hi) (t.partySlot i z) c l e q)
  exact Option.some.inj (e'.symm.trans e) ▸ y
/-- The own point and the terms that have passed give the key. -/
theorem good_go (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (am : Aim s D j) (z : V.act i)
    (c : (D.partySlot i).ent (2 + j) ≠ none) (l : (D.partySlot i).keys.length = j) {Z : List Place}
    (eZ : Z = s.S.filter fun u => u = i ∨ (D.partySlot i).pass j u) (big : 2 * s.f < Z.length) :
    ∃ G h', tryKey o s D (D.partySlot i) j G = some h' ∧
      ((decode ptP (2 * s.f) Z.length 10 Z (point s D i j)).bind fun c => tryKey o s D (D.partySlot i) j (c 0)) = some h' := by
  have hi := (F.a.act i z).1
  have y := t.partySlot i z
  obtain ⟨r1, r2, r3, -, r5⟩ := F.c.row i z j (w.up.2 j am.1).1
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 c
  rw [decode_all (eZ ▸ F.sheet.dp.filter _) r1 (fun u m => ?_) big (Nat.le_refl _), Option.bind_some]
  · obtain ⟨h', e, -⟩ := tryKey_true F t am z (w.partySlot i hi) y c l (G := tab 10 (V.F i j · 0)) (by
      rw [r5 ((good_two (w.partySlot i hi) c).2.2.imp_right fun a =>
        List.head_eq_of_cons_eq ((t.val (val_ne (by rw [a]; nofun)) 0).symm.trans a))]
      refine tab_ext.2 fun e he => ?_
      rw [PB.Alg.tab_getD, if_pos he]
      congr 2
      split
      · next q => rw [List.eq_nil_of_length_eq_zero (l.trans q)]; rfl
      · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, l]
        have q := List.getElem?_eq_getElem (show j - 1 < (D.partySlot i).keys.length by omega)
        rw [q]; exact y.keys _ _ q)
    exact ⟨_, h', e, e⟩
  · rw [point_eq, hv, Option.getD_some, (y.ent _ v hv).1]
    rw [eZ] at m
    rcases of_decide_eq_true (List.mem_filter.1 m).2 with rfl | p
    · exact r2 _ _
    · rw [t.val am.1]
      exact r3 u ((w.partySlot i hi).marks j u (.inl p)).1 _ (y.pass j u p)
theorem row_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (am : Aim s D j) (hi : i ∈ s.S)
    (c : CalmV o s V (row o s D j i)) : True' o s hon V (row o s D j i) := by
  unfold row at c ⊢
  dsimp only at c ⊢
  split
  · exact t
  next a =>
  rw [if_neg a] at c
  replace a := Classical.not_not.1 a
  have m : (D.partySlot i).ent (2 + j) ≠ none := Option.isSome_iff_ne_none.1 a.1.2
  split
  · next big =>
    rw [if_pos big] at c
    generalize e : Option.bind _ _ = r at c ⊢
    cases r with
    | some h' => obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact good_try F w t am hi m a.2 e c
    | none =>
      refine t.put F w (w.partySlot i hi).name (.name _) (fun z => ?_) (fun x z => absurd (t.act w hi x (.inr (.inl ⟨_, m⟩))) z) (t.bytes i)
      obtain ⟨_, _, -, q⟩ := good_go F w t am z m a.2 rfl big
      cases e.symm.trans q
  · next big =>
    rw [if_neg big] at c
    generalize e : Option.or _ _ = r at c ⊢
    cases r with
    | some h' =>
      rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩ <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;> exact good_try F w t am hi m a.2 e c
    | none => rw [Option.getD_none, good_put]; exact t
theorem row_finds (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (am : Aim s D j)
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (hi : i ∈ X) (c : (D.partySlot i).ent (2 + j) ≠ none)
    (p : ∀ u ∈ X, u ≠ i → (D.partySlot i).pass j u = true) : j < ((row o s D j i).partySlot i).keys.length := by
  obtain ⟨m, hh⟩ := hX.2.2 i hi
  have le := (good_two (w.partySlot i m) c).2.1
  have hs : has D (2 + j) i := ⟨by rw [t.unnamed m hh]; nofun, Option.isSome_iff_ne_none.2 c⟩
  unfold row
  dsimp only
  split
  · next a => exact Nat.lt_of_le_of_ne le fun e => a ⟨hs, e.symm⟩
  next a =>
  replace a := Classical.not_not.1 a
  have big : 2 * s.f < (s.S.filter fun u => u = i ∨ (D.partySlot i).pass j u).length := Nat.lt_of_lt_of_le hX.2.1 (hX.1.length_le_of_subset fun u q =>
    List.mem_filter.2 ⟨(hX.2.2 u q).1, decide_eq_true (Classical.or_iff_not_imp_left.2 (p u q))⟩)
  obtain ⟨_, h', e, q⟩ := good_go F w t am (t.act w m hh (.inr (.inl ⟨_, c⟩))) c a.2 rfl big
  rw [if_pos big, q, Option.getD_some, put_self, (tryKey_wf (w.partySlot i m) w am c a.2 e).2.2.2.1, List.length_append, a.2]
  exact Nat.lt_succ_self _
theorem rows_true (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (am : Aim s D j) (hX : X ⊆ s.S)
    (c : CalmV o s V (X.foldl (fun D l => row o s D j l) D)) : True' o s hon V (X.foldl (fun D l => row o s D j l) D) := by
  induction X generalizing D with
  | nil => exact t
  | cons x X ih =>
    have m := hX List.mem_cons_self
    have r : X ⊆ s.S := fun _ a => hX (List.mem_cons_of_mem _ a)
    have w1 := row_thinks w am m
    have a1 := w1.grow.aim am
    exact ih w1.wf (row_true F w t am m (CalmV.mono c (rows_thinks w1.wf a1 r).grow)) a1 r c
end Threshold.Moulin.Out
