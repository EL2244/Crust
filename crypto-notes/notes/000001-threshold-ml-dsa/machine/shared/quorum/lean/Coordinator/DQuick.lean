import Coordinator.DClosed
import Coordinator.DProg
/-! Without false holders think needs neither unseal nor check. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {K K' : Nat → Prop} {a : Bytes}
attribute [local irreducible] decode valsRead readQ under asm pickSeed evalH

section
variable (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (hh : ∀ i ∈ s.S, hon i)
include F w t hh
theorem qk_peel (hi : i ∈ s.S) (m : ∀ u ∈ s.S, (D.partySlot u).m1 ≠ none) : ((peel o s D i).partySlot i).sum ≠ none := by
  have ac : ∀ u ∈ s.S, V.act u ∧ (D.partySlot u).m1 = some (V.m1 u) := fun u hu => by
    have z := t.act w hu (hh u hu) (.inl (m u hu))
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (m u hu)
    exact ⟨z, (t.partySlot u z).m1 v hv ▸ hv⟩
  have pe : ∀ u ∈ s.bound i, u ∈ s.peers i := fun u hu => (List.mem_filter.1 hu).1
  have e : sumU s D i = V.sk i := by
    rw [(F.a.m1 i (ac i hi).1).2.1, sumU]
    refine congrArg sumOf (List.map_congr_left fun u hu => ?_)
    have y := ac u (mem_peers.1 (pe u hu)).1
    rw [vtag, y.2]
    exact ((F.a.m1 i (ac i hi).1).2.2 u (pe u hu) y.1).1
  unfold peel
  dsimp only
  split
  · rw [put_self, e, F.a.opens i (ac i hi).1 _ (ac i hi).2]; nofun
  · next n => exact fun z => n ⟨pg_some (m i hi), z, by rw [t.unnamed hi (hh i hi)]; nofun, fun u hu => pg_some (m u (mem_peers.1 (pe u hu)).1)⟩
theorem qk_peels (c : CalmV o s V (s.S.foldl (peel o s) D)) (hi : i ∈ s.S) (m : ∀ u ∈ s.S, (D.partySlot u).m1 ≠ none) :
    ((s.S.foldl (peel o s) D).partySlot i).sum ≠ none := by
  obtain ⟨A, B, z⟩ := List.append_of_mem hi
  have sA : A ⊆ s.S := z ▸ List.subset_append_left ..
  have sB : B ⊆ s.S := fun u y => z ▸ List.mem_append_right _ (List.mem_cons_of_mem _ y)
  have q : s.S.foldl (peel o s) D = B.foldl (peel o s) (peel o s (A.foldl (peel o s) D) i) :=
    (congrArg (List.foldl (peel o s) D) z).trans (by rw [List.foldl_append, List.foldl_cons])
  rw [q] at c ⊢
  have a1 := (peels_thinks w sA).1
  have a2 := (peel_thinks a1.wf hi).1
  have a3 := (peels_thinks a2.wf sB).1
  have y := qk_peel F a1.wf (peels_true F w t sA (c.mono (a2.grow.trans a3.grow))) hh hi fun u hu => by
    rw [(a1.grow.partySlot u).m1 (m u hu)]; exact m u hu
  rw [(a3.grow.partySlot i).sum y]; exact y
theorem qk_go (am : Aim s D j) (z : V.act i) (c : (D.partySlot i).ent (2 + j) ≠ none) (l : (D.partySlot i).keys.length = j)
    (big : 2 * s.f < (points s D i j).length) :
    ((decode ptP (2 * s.f) 0 10 (points s D i j) (point s D i j)).bind fun c => tryKey o s D (D.partySlot i) j (c 0)) ≠ none := by
  have hi := (F.a.act i z).1
  have y := t.partySlot i z
  obtain ⟨r1, r2, r3, r4, r5⟩ := F.c.row i z j (w.up.2 j am.1).1
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 c
  rw [decode_all (X := points s D i j) (F.sheet.dp.filter _) r1 (fun u m => ?_) big (Nat.zero_le _), Option.bind_some]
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
    rw [e]; nofun
  · rw [point_eq, hv, Option.getD_some, (y.ent _ v hv).1]
    obtain ⟨hu, m⟩ := List.mem_filter.1 m
    rcases of_decide_eq_true m with rfl | p | p
    · exact r2 _ _
    · rw [t.val am.1]
      exact r3 u ((w.partySlot i hi).marks j u (.inl p)).1 _ (y.pass j u p)
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 p.2.1.2
      have au := t.act w hu (hh u hu) (.inr (.inl ⟨_, by rw [hx]; nofun⟩))
      have pu : u ∈ s.peers i := mem_peers.2 ⟨hu, p.1⟩
      rw [t.val am.1, term_eq, hx, ((t.partySlot u au).ent _ x hx).1]
      exact r3 u pu _ (r4 u pu au)
variable (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i)
include hX
theorem qk_row (am : Aim s D j) (hi : i ∈ X) (p : ∀ u ∈ X, (D.partySlot u).ent (2 + j) ≠ none) : j < ((row o s D j i).partySlot i).keys.length := by
  have m := (hX.2.2 i hi).1
  have c := p i hi
  have le := (good_two (w.partySlot i m) c).2.1
  have hs : ∀ u ∈ X, has D (2 + j) u := fun u q => ⟨by rw [t.unnamed (hX.2.2 u q).1 (hX.2.2 u q).2]; nofun, pg_some (p u q)⟩
  have z := t.act w m (hh i m) (.inr (.inl ⟨_, c⟩))
  unfold row
  dsimp only
  split
  · next a => exact Nat.lt_of_le_of_ne le fun e => a ⟨hs i hi, e.symm⟩
  next a =>
  replace a := Classical.not_not.1 a
  have up : ∀ {G h'}, tryKey o s D (D.partySlot i) j G = some h' → j < ((D.put i h').partySlot i).keys.length := fun e => by
    rw [put_self, (tryKey_wf (w.partySlot i m) w am c a.2 e).2.2.2.1, List.length_append, a.2]
    exact Nat.lt_succ_self _
  split
  · next big =>
    obtain ⟨_, h', e, q⟩ := good_go F w t am z c a.2 rfl big
    rw [q]; exact up e
  · generalize e : Option.or _ _ = r
    cases r with
    | some h' => rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩ <;> obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e <;> exact up e
    | none =>
      exact absurd (Option.or_eq_none_iff.1 e).2 (qk_go F w t hh am z c a.2 (Nat.lt_of_lt_of_le hX.2.1 (hX.1.length_le_of_subset fun u q =>
        List.mem_filter.2 ⟨(hX.2.2 u q).1, decide_eq_true (if y : u = i then .inl y else
          .inr (.inr ⟨y, hs u q, by rw [pg_tick F w t (hX.2.2 i hi) (hX.2.2 u q)]; nofun⟩))⟩)))
theorem qk_rows (am : Aim s D j) (c : CalmV o s V (s.S.foldl (fun D l => row o s D j l) D)) (hi : i ∈ X)
    (p : ∀ u ∈ X, (D.partySlot u).ent (2 + j) ≠ none) : j < ((s.S.foldl (fun D l => row o s D j l) D).partySlot i).keys.length := by
  have m := (hX.2.2 i hi).1
  obtain ⟨A, B, z⟩ := List.append_of_mem m
  have sA : A ⊆ s.S := z ▸ List.subset_append_left ..
  have sB : B ⊆ s.S := fun u y => z ▸ List.mem_append_right _ (List.mem_cons_of_mem _ y)
  have q : s.S.foldl (fun D l => row o s D j l) D =
      B.foldl (fun D l => row o s D j l) (row o s (A.foldl (fun D l => row o s D j l) D) j i) :=
    (congrArg (List.foldl (fun D l => row o s D j l) D) z).trans (by rw [List.foldl_append, List.foldl_cons])
  rw [q] at c ⊢
  have a1 := rows_thinks w am sA
  have a2 := row_thinks a1.wf (a1.grow.aim am) m
  have a3 := rows_thinks a2.wf (a2.grow.aim (a1.grow.aim am)) sB
  exact Nat.lt_of_lt_of_le (qk_row F a1.wf (rows_true F w t am sA (c.mono (a2.grow.trans a3.grow))) hh hX (a1.grow.aim am) hi
    fun u y => (a1.grow.partySlot u).ent_ne (p u y)) (a3.grow.partySlot i).keys.length_le
theorem qk_after (a : Thinks o s (level o s D j) D' K) (hK : ¬ K (2 + j)) (hj : j < 3) (c : CalmV o s V D')
    (e : ∀ u ∈ X, (D'.partySlot u).ent (2 + j) ≠ none) (hi : i ∈ X) : D'.chalIx = 6 ∨ j < (D'.partySlot i).keys.length := by
  have b := level_thinks w hj
  have en : ∀ i, (D'.partySlot i).ent (2 + j) = (D.partySlot i).ent (2 + j) := fun i => (a.ent i _ hK).trans (b.ent i _ (by omega))
  simp only [en] at e
  have cd := cl_cond F.sheet (w.partySlot i (hX.2.2 i hi).1) (e i hi)
  rcases cl_eq F w t cd (sift_finds F w t (k := 2 + j) (by omega) hX e) with z | ⟨G, g1, g2, g3, z⟩
  · have y : (level o s D j).chalIx = 6 := by rw [z]
    exact .inl ((a.grow.chalIx.1 (by omega)).trans y)
  · refine .inr (Nat.lt_of_lt_of_le ?_ (a.grow.partySlot i).keys.length_le)
    have c' := c.mono a.grow
    rw [z] at c' ⊢
    exact qk_rows F g1.wf g2 hh hX g3 c' hi fun u y => (g1.grow.partySlot u).ent_ne (e u y)
end
theorem think_quick (F : Face o U s hon P V) (w : Wf o s D) (t : True' o s hon V D) (c : CalmV o s V (think o s D)) (hh : ∀ i ∈ s.S, hon i)
    (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) : let E := think o s D
    ((∀ u ∈ s.S, (E.partySlot u).m1 ≠ none) → ∀ i ∈ s.S, (E.partySlot i).sum ≠ none) ∧
    ∀ j, (∀ u ∈ X, (E.partySlot u).ent (2 + j) ≠ none) → ∀ i ∈ X, E.chalIx = 6 ∨ j < (E.partySlot i).keys.length := by
  have a0 := (peels_thinks (X := s.S) w fun _ m => m).1
  have k0 := sift_zero a0.wf
  have ea := fun z u (hu : u ∈ X) => good_early w (a0.trans (k0.mono nofun)) z (hX.2.2 u hu).1
  have m1 : ∀ u, ((think o s D).partySlot u).m1 = (D.partySlot u).m1 := fun u => congrArg (·.2.2.2.2.2.2.2.2.1) ((think_thinks w).ctl.2 u)
  have pl : Grow (s.S.foldl (peel o s) D) (think o s D) → (∀ u ∈ s.S, ((think o s D).partySlot u).m1 ≠ none) → ∀ i ∈ s.S,
      ((think o s D).partySlot i).sum ≠ none := fun g m i hi => by
    have y := qk_peels F w t hh (c.mono g) hi fun u hu => m1 u ▸ m u hu
    rw [(g.partySlot i).sum y]; exact y
  clear m1
  dsimp only
  rw [think_eq] at c pl ⊢
  dsimp only at c pl ⊢
  have t0 := fun c => peels_true (X := s.S) F w t (fun _ m => m) c
  generalize s.S.foldl (peel o s) D = A at *
  split
  · next z =>
    rw [if_pos z] at pl
    exact ⟨pl k0.grow, fun j e i hi => absurd (ea z i hi).2.1 (good_two (k0.wf.partySlot i (hX.2.2 i hi).1) (e i hi)).1⟩
  next z =>
  rw [if_neg z] at c pl
  replace z := (a0.grow.trans k0.grow).ne z
  obtain ⟨a1, p⟩ := lead_thinks k0.wf z
  have t1 := fun c => lead_true F k0.wf (sift_true (k := 0) F a0.wf (t0 (CalmV.mono c k0.grow)) (by omega)) z
  generalize lead o s (sift s A 0) = E at *
  have a2 := sift_one a1.wf p
  have a3 := level_thinks (j := 0) a2.wf (by omega)
  have a4 := level_thinks (j := 1) a3.wf (by omega)
  have a5 := level_thinks (j := 2) a4.wf (by omega)
  have a6 := gather_thinks a5.wf
  have b5 := (a5.mono (K' := (5 ≤ ·)) fun _ e => by omega).trans (a6.mono nofun)
  have b4 := (a4.mono (K' := (4 ≤ ·)) fun _ e => by omega).trans (b5.mono fun _ e => by omega)
  have b3 := (a3.mono (K' := (3 ≤ ·)) fun _ e => by omega).trans (b4.mono fun _ e => by omega)
  have b2 := (a2.mono (K' := (3 ≤ ·)) nofun).trans b3
  have n := F.sheet.n
  replace t1 := t1 (c.mono (a1.grow.trans b2.grow))
  have t2 := sift_true (k := 1) F a1.wf t1 (by omega)
  have t3 := level_true F a2.wf t2 (c.mono b4.grow)
  have t4 := level_true F a3.wf t3 (c.mono b5.grow)
  refine ⟨pl (k0.grow.trans (a1.grow.trans b2.grow)), fun j e i hi => ?_⟩
  have := (cl_cond F.sheet (a6.wf.partySlot i (hX.2.2 i hi).1) (e i hi)).1
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · exact qk_after F a2.wf t2 hh hX b4 (by omega) (by omega) c e hi
  · exact qk_after F a3.wf t3 hh hX b5 (by omega) (by omega) c e hi
  · exact qk_after F a4.wf t4 hh hX a6 id (by omega) c e hi
end Threshold.Moulin.Out
