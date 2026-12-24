import Coordinator.DBase
import Honest.FChalIx
/-! The steps of think on the record of one party. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {s : Sheet} {D D' D'' : PhaseCoord} {i u : Place} {h h' h'' : PartySlot} {j k : Nat} {a : Bytes}

theorem th_upd {α β : Type} [DecidableEq α] (g : α → β) (x : α) (y : β) : upd g x y x = y := if_pos rfl
theorem th_off {α β : Type} [DecidableEq α] (g : α → β) {x z : α} (y : β) (e : z ≠ x) : upd g x y z = g z := if_neg e
theorem th_neg : (-1 : FP) ≠ 0 := fun e => Hon.g_one (by grind)
theorem Wf.val_one (w : Wf o s D) (c : D.C (2 + j) ≠ none) (y : FP) : val D (2 + j) y = [(val D (2 + j) y).headD 0] := by
  obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 c
  have l := w.len _ _ e y
  have v : val D (2 + j) y = g y := by unfold val; rw [e]; rfl
  rw [Sheet.len, if_neg (by omega), if_neg (by omega)] at l
  rw [v]
  match g y, l with
  | [_], _ => rfl
theorem Wf.below (w : Wf o s D) (c : D.C (2 + j) ≠ none) : ∀ u, u < j → val D (2 + u) 0 = [0] := by
  induction j with
  | zero => intro u hu; omega
  | succ j ih =>
    obtain ⟨-, a, b⟩ := w.up.2 _ c
    rw [show 1 + (j + 1) = 2 + j by omega] at a b
    intro u hu
    by_cases e : u = j
    · rw [e]; exact b.resolve_left (by omega)
    · exact ih a u (by omega)
theorem Wf.one (w : Wf o s D) (c : D.C (2 + j) ≠ none) : D.C 1 ≠ none := by
  induction j with
  | zero => exact (w.up.2 0 c).2.1
  | succ j ih => exact ih (by have := (w.up.2 _ c).2.1; rwa [show 1 + (j + 1) = 2 + j by omega] at this)
theorem Wf.bit (w : Wf o s D) (c : D.chalIx < 6) : val D (2 + D.chalIx / 2) 0 = [if D.chalIx % 2 = 0 then 1 else -1] ∧ val D (2 + D.chalIx / 2) 0 ≠ [0] := by
  have e : val D (2 + D.chalIx / 2) 0 = [if D.chalIx % 2 = 0 then 1 else -1] := by
    rcases w.chalIx with g | g | g | g
    · omega
    · omega
    · omega
    · exact g.2
  refine ⟨e, fun z => ?_⟩
  rw [e] at z
  have z := (List.cons.inj z).1
  split at z
  · exact Hon.g_one z
  · exact th_neg z
/-- A change that leaves the calls and the entries 1 and 2. -/
theorem th_partySlot (w : PartySlotWf s D i h) (g : PartySlotGrow h h') (c : h'.ctl = h.ctl) (e1 : h'.ent 1 = h.ent 1) (e2 : h'.ent 2 = h.ent 2)
    (c0 : (h'.sum ≠ none → h.m1 ≠ none) ∧ (h'.ent 0 ≠ none → h'.sum ≠ none) ∧ (h'.sum ≠ none → h'.ent 0 ≠ none ∨ h'.named = true))
    (c1 : ∀ j, h'.ent (3 + j) ≠ none → j < h'.keys.length ∧ val D (2 + j) 0 = [0])
    (c2 : ∀ j, j < h'.keys.length → h'.ent (2 + j) ≠ none ∧ Aim s D j ∧ (val D (2 + j) 0 = [0] → h'.ent (3 + j) ≠ none ∨ h'.named = true))
    (c3 : h'.z ≠ none → keyed D h') (c4 : keyed D h → keyed D h') (c5 : h.opn = 6 → h'.z = none) : PartySlotWf s D i h' := by
  simp only [PartySlot.ctl, Prod.mk.injEq] at c
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩ := c
  have st := g.stage
  have en : ∀ k, h.ent k ≠ none → h'.ent k ≠ none := fun k x => by rw [(g.ent k x).1]; exact x
  have sm : h.sum ≠ none → h'.sum ≠ none := fun x => by rw [g.sum x]; exact x
  have zz : h.z ≠ none → h'.z ≠ none := fun x => by rw [g.z x]; exact x
  have nm := g.flags.1
  refine ⟨?_, c1, c2, c3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a4 ▸ w.lk⟩
  · rw [e1, e2, a9]
    exact ⟨c0.1, c0.2.1, c0.2.2, fun x => ⟨sm (w.chain.2.2.2.1 x).1, (w.chain.2.2.2.1 x).2⟩, w.chain.2.2.2.2⟩
  · rw [a1, a3, a6, a7, a9, e1, e2]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := w.opn
    exact ⟨o1, o2, fun x => (o3 x).imp_right (·.imp_left nm), o4, o5, o6, fun x => ⟨c4 (o7 x).1, (o7 x).2.1, c5 x⟩⟩
  · rw [a3, a5, a9]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := w.last
    exact ⟨o1, Nat.le_trans o2 st, o3, o4, o5, fun x => ⟨en _ (o6 x).1, (o6 x).2⟩⟩
  · rw [a1, a3, a5, b2, b3]; exact w.gave
  · rw [a3, b3, b4]
    exact fun j u x => let ⟨o1, o2, o3, o4, o5⟩ := w.marks j u x; ⟨o1, o2, o3, en _ o4, o5⟩
  · rw [b3]; exact w.said
  · rw [a1, a3, a5, a6, b2, b3, b4]
    intro x y
    obtain ⟨o1, o2, o3⟩ := w.shut (Bool.eq_false_iff.2 fun z => by rw [nm z] at x; cases x) y
    exact ⟨fun p q r => o1 p q (Classical.byContradiction fun z => sm z r), o2, fun k hk p q r =>
      o3 k hk p q (Classical.byContradiction fun z => en _ z r)⟩
  · rw [a1, a6, a7, a8, a9]
    exact ⟨fun x => ⟨c4 (w.ended.1 x).1, (w.ended.1 x).2⟩, fun x => (w.ended.2 x).imp_right fun y => ⟨y.1, y.2.imp_right fun y =>
      ⟨y.1, y.2.imp_right (·.imp zz (·.imp_right (·.imp_right nm)))⟩⟩⟩
theorem th_grow (c : h'.ctl = h.ctl) (g1 : h.sum ≠ none → h'.sum = h.sum) (g2 : ∀ k, h.ent k ≠ none → h'.ent k = h.ent k ∧ h'.tags k = h.tags k)
    (g3 : h.keys <+: h'.keys) (g4 : h.z ≠ none → h'.z = h.z) (g5 : h.named = true → h'.named = true) : PartySlotGrow h h' := by
  simp only [PartySlot.ctl, Prod.mk.injEq] at c
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5⟩ := c
  exact ⟨fun _ => a9, g1, g2, fun _ => ⟨b1, a4⟩, g3, g4, ⟨g5, fun x => a6 ▸ x, fun x => ⟨a7 ▸ x, a8⟩⟩,
    fun j u => by rw [b3, b4, b5]; exact ⟨id, id, fun x => ⟨x, rfl⟩⟩⟩
theorem unlock_cases {x : Bytes} (e : unlock o s h i x = some h') : (∃ v t, h' = { h with sum := some x, ent := upd h.ent 0 (some v), tags := upd h.tags 0 t }) ∨
    h' = { h with sum := some x, named := true } := by
  unfold unlock at e
  dsimp only at e
  split at e
  · cases e
  · have e := (Option.some.inj e).symm
    split at e
    · exact .inl ⟨_, _, e⟩
    · exact .inr e
theorem unlock_wf {x : Bytes} (w : PartySlotWf s D i h) (c : h.sum = none) (m : h.m1 ≠ none) (e : unlock o s h i x = some h') :
    PartySlotWf s D i h' ∧ PartySlotGrow h h' ∧ h'.ctl = h.ctl ∧ h'.sum = some x ∧ ∀ k, k ≠ 0 → h'.ent k = h.ent k := by
  have z : h.ent 0 = none := Classical.byContradiction fun y => w.chain.2.1 y c
  rcases unlock_cases e with ⟨v, t, rfl⟩ | rfl
  · have f : ∀ k, k ≠ 0 → upd h.ent 0 (some v) k = h.ent k := fun k y => th_off _ _ y
    have g : PartySlotGrow h { h with sum := some x, ent := upd h.ent 0 (some v), tags := upd h.tags 0 t } :=
      th_grow rfl (fun y => absurd c y) (fun k y => have n : k ≠ 0 := fun q => y (q ▸ z); ⟨f k n, th_off _ _ n⟩) (List.prefix_refl _) (fun _ => rfl) id
    refine ⟨th_partySlot w g rfl rfl rfl ⟨fun _ => m, fun _ => nofun, fun _ => .inl nofun⟩ (fun j => ?_) (fun j => ?_) w.z id fun y => (w.opn.2.2.2.2.2.2 y).2.2,
      g, rfl, rfl, f⟩
    · dsimp only; rw [f _ (by omega)]; exact w.deep j
    · dsimp only; rw [f _ (by omega), f _ (by omega)]; exact w.keys j
  · have g : PartySlotGrow h { h with sum := some x, named := true } :=
      th_grow rfl (fun y => absurd c y) (fun _ _ => ⟨rfl, rfl⟩) (List.prefix_refl _) (fun _ => rfl) fun _ => rfl
    exact ⟨th_partySlot w g rfl rfl rfl ⟨fun _ => m, fun _ => nofun, fun _ => .inr rfl⟩ w.deep
      (fun j y => ⟨(w.keys j y).1, (w.keys j y).2.1, fun _ => .inr rfl⟩) w.z id fun y => (w.opn.2.2.2.2.2.2 y).2.2, g, rfl, rfl, fun _ _ => rfl⟩
theorem content_cases (c : Bytes) : (∃ z, content o D h c = { h with z := some z }) ∨ content o D h c = h.name := by
  unfold content
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl
theorem content_wf {c : Bytes} (w : PartySlotWf s D i h) (e : keyed D h) (z : h.z = none) (n : h.opn ≠ 6) :
    PartySlotWf s D i (content o D h c) ∧ PartySlotGrow h (content o D h c) ∧ (content o D h c).ctl = h.ctl ∧ (content o D h c).ent = h.ent ∧
    (content o D h c).keys = h.keys := by
  rcases content_cases (o := o) (D := D) (h := h) c with ⟨v, y⟩ | y <;> rw [y]
  · have g : PartySlotGrow h { h with z := some v } :=
      th_grow rfl (fun _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (List.prefix_refl _) (fun y => absurd z y) id
    exact ⟨th_partySlot w g rfl rfl rfl ⟨w.chain.1, w.chain.2.1, w.chain.2.2.1⟩ w.deep w.keys (fun _ => e) id fun y => absurd y n, g, rfl, rfl, rfl⟩
  · exact ⟨w.name, .name h, rfl, rfl, rfl⟩
theorem th_unkeyed (hw : Wf o s D) (c : D.C (2 + j) ≠ none) (l : h.keys.length = j) : ¬ keyed D h := fun e =>
  (hw.bit e.1).2 (hw.below c _ (by have := e.2; omega))
theorem tryKey_wf {F : List FP} (w : PartySlotWf s D i h) (hw : Wf o s D) (am : Aim s D j) (c : h.ent (2 + j) ≠ none) (l : h.keys.length = j)
    (e : tryKey o s D h j F = some h') : PartySlotWf s D i h' ∧ PartySlotGrow h h' ∧ h'.ctl = h.ctl ∧
    h'.keys = h.keys ++ [tab 10 fun e => (h.keys.getLastD []).getD e 0 + F.getD e 0] ∧ ∀ k, k ≠ 3 + j → h'.ent k = h.ent k := by
  have nk := th_unkeyed hw am.1 l
  have z : h.z = none := Classical.byContradiction fun y => nk (w.z y)
  have n6 : h.opn ≠ 6 := fun y => nk (w.opn.2.2.2.2.2.2 y).1
  have n3 : h.ent (3 + j) = none := Classical.byContradiction fun y => by have := (w.deep j y).1; omega
  unfold tryKey at e
  dsimp only at e
  generalize (tab 10 fun e => (h.keys.getLastD []).getD e 0 + F.getD e 0) = x at e ⊢
  have ln : (h.keys ++ [x]).length = j + 1 := by rw [List.length_append, l]; rfl
  have ch : (h.sum ≠ none → h.m1 ≠ none) ∧ (h.ent 0 ≠ none → h.sum ≠ none) ∧ (h.sum ≠ none → h.ent 0 ≠ none ∨ h.named = true) :=
    ⟨w.chain.1, w.chain.2.1, w.chain.2.2.1⟩
  have dp : ∀ u, h.ent (3 + u) ≠ none → u < (h.keys ++ [x]).length ∧ val D (2 + u) 0 = [0] := fun u y =>
    ⟨by have := (w.deep u y).1; omega, (w.deep u y).2⟩
  split at e
  · next b =>
    have b0 : val D (2 + j) 0 = [0] := (am.2.resolve_right fun y => y.1 b).1
    split at e
    · cases e
    have e := (Option.some.inj e).symm
    split at e
    · next v _ =>
      subst e
      have f : ∀ k, k ≠ 3 + j → upd h.ent (3 + j) (some v) k = h.ent k := fun k y => th_off _ _ y
      have g : PartySlotGrow h { h with keys := h.keys ++ [x], ent := upd h.ent (3 + j) (some v) } :=
        th_grow rfl (fun _ => rfl) (fun k y => ⟨f k fun q => y (q ▸ n3), rfl⟩) (List.prefix_append ..) (fun _ => rfl) id
      refine ⟨th_partySlot w g rfl (f _ (by omega)) (f _ (by omega)) ?_ (fun u => ?_) (fun u y => ?_) (fun y => absurd z y) (fun y => absurd y nk)
        fun _ => z, g, rfl, rfl, f⟩
      · dsimp only; rw [f _ (by omega)]; exact ch
      · dsimp only
        by_cases q : u = j
        · rw [q]; exact fun _ => ⟨by omega, b0⟩
        · rw [f _ (by omega)]; exact dp u
      · dsimp only at y ⊢
        rw [f _ (by omega)]
        by_cases q : u = j
        · rw [q, th_upd]; exact ⟨c, am, fun _ => .inl nofun⟩
        · rw [f _ (by omega)]; exact w.keys u (by omega)
    · subst e
      have g : PartySlotGrow h ({ h with keys := h.keys ++ [x] } : PartySlot).name :=
        th_grow rfl (fun _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (List.prefix_append ..) (fun _ => rfl) fun _ => rfl
      refine ⟨th_partySlot w g rfl rfl rfl ⟨ch.1, ch.2.1, fun _ => .inr rfl⟩ dp (fun u y => ?_) (fun y => absurd z y) (fun y => absurd y nk)
        fun _ => z, g, rfl, rfl, fun _ _ => rfl⟩
      replace y : u < (h.keys ++ [x]).length := y
      by_cases q : u = j
      · rw [q]; exact ⟨c, am, fun _ => .inr rfl⟩
      · exact ⟨(w.keys u (by omega)).1, (w.keys u (by omega)).2.1, fun _ => .inr rfl⟩
  · next b =>
    have b0 : val D (2 + j) 0 ≠ [0] := fun y => b (by rw [y]; rfl)
    have b1 := (am.2.resolve_left fun y => b0 y.1).2
    have ky : keyed D { h with keys := h.keys ++ [x] } := ⟨b1.1, by dsimp only; omega⟩
    have g : PartySlotGrow h { h with keys := h.keys ++ [x] } :=
      th_grow rfl (fun _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (List.prefix_append ..) (fun _ => rfl) id
    have w1 : PartySlotWf s D i { h with keys := h.keys ++ [x] } := th_partySlot w g rfl rfl rfl ch dp (fun u y => by
      replace y : u < (h.keys ++ [x]).length := y
      by_cases q : u = j
      · rw [q]; exact ⟨c, am, fun y => absurd y b0⟩
      · exact w.keys u (by omega)) (fun _ => ky) (fun _ => ky) fun _ => z
    split at e
    · cases e
    have e := (Option.some.inj e).symm
    split at e
    · subst e
      obtain ⟨k1, k2, k3, k4, k5⟩ := content_wf (o := o) (c := slab h.m3 (s.encRespAt h.lk D.chalIx) 3904) w1 ky z n6
      exact ⟨k1, g.trans k2, k3, k5, fun k _ => congrFun k4 k⟩
    · subst e
      exact ⟨w1, g, rfl, rfl, fun _ _ => rfl⟩
end Threshold.Moulin.Out
