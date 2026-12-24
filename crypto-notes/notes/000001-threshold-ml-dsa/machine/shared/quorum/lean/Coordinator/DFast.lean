import Coordinator.DCount
import Coordinator.DQuick
/-! Fewer waves without false holders. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {o : Ops} {U : Setup} {s : Sheet} {hon : Place → Prop} {P : Place → Option SP} {V : Tru} {D D' D'' : PhaseCoord} {i u : Place}
  {h h' h'' : PartySlot} {X : List Place} {j k : Nat} {a : Bytes} {late : Bool}
variable {n : Nat} {t t' : Pit} {m : Move} {x : Option SP} {q : List Bytes} {c : Bytes}
variable {b : Bool}

/-- The stage after c waves: without check, and if all holders are good without unseal. -/
def ix (b : Bool) (c : Nat) : Nat := if c = 0 then 0 else if c + b.toNat ≤ 3 then c + b.toNat else if c + b.toNat = 4 then 7 else 8
def Fast (s : Sheet) (X : List Place) (b : Bool) (t : Pit) : Prop := t.D.over = false → Bar X X t.D (ix b t.full) ∧ ¬ (s.S ⊆ X ∧ ix b t.full = 8)
theorem fs_jump (F : Face o U s hon P V) (w : Wf o s D) (tr : True' o s hon V D) (C : Crew s hon V X X D) (cl : Closed D X) (ns : ¬ Stop s D)
    (q : ∀ j, (∀ u ∈ X, (D.partySlot u).ent (2 + j) ≠ none) → ∀ i ∈ X, D.chalIx = 6 ∨ j < (D.partySlot i).keys.length) (hj : j ≤ 2)
    (r : ∀ i ∈ X, Reach X D i (4 + j)) : ∀ i ∈ X, Reach X D i (4 + j + 1) := fun i hi => by
  have xs : X ⊆ s.S := fun u hu => (C.good.2.2 u hu).1
  have lv := fun u hu => wv_level F w tr C cl ns (j := j) (i := u) (by omega) hu (r u hu)
  unfold Reach
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 4 + j + 1 - 5 = j by omega]
  refine (lv i hi).imp_right fun ei => .inl ((q j (fun u hu => (lv u hu).elim (fun c => ?_) fun c => c) i hi).resolve_left (wv_chalIx F.sheet w ns))
  have v := w.partySlot i (xs hi)
  refine ((w.partySlot u (xs hu)).keys j (Classical.byContradiction fun y => wv_sign w c.1 (v.deep _ ?_).2)).1
  have := c.2
  have := (good_two v ei).2.1
  rw [show 3 + D.chalIx / 2 = 2 + (D.chalIx / 2 + 1) by omega]
  exact if e : D.chalIx / 2 + 1 = j then e ▸ ei else (v.keys _ (by omega)).1
section
variable (F : Face o U s hon P V) (hX : X.Nodup ∧ 2 * s.f < X.length ∧ ∀ i ∈ X, i ∈ s.S ∧ hon i) (wd : WideS s X)
  (hh : ∀ i ∈ s.S, hon i) (hb : b = true → s.S ⊆ X)
include F hX wd hh hb
theorem fast_move (f : Form o s t) (l : Bond o U s hon P V X t) (mv : Moved o U s hon X t t') (cm : CalmV o s V t'.D) (op : Open X X t')
    (G : Fast s X b t) : Fast s X b t' := by
  obtain ⟨f', g, kp⟩ := form_move F.sheet f mv
  have xs : X ⊆ s.S := fun u hu => (hX.2.2 u hu).1
  intro v
  have ov : t.D.over = false := Bool.eq_false_iff.2 fun y => by rw [g.flags.2.1 y] at v; cases v
  replace G := G ov
  rcases mv with rfl | ⟨i, a, e, -⟩ | ⟨late, N, lk, e⟩
  · exact G
  · obtain ⟨h', y, z, -⟩ := take_eq (o := o) (s := s) (D := t.D) (i := i) (a := a)
    simp only [Prod.mk.injEq] at z
    rw [e.rest.2.1]
    refine ⟨G.1.mono f.wf f'.wf g xs fun u _ => ?_, G.2⟩
    rw [e.D, y]
    by_cases c : u = i
    · rw [c, put_self]; exact ⟨z.2.1, z.2.2.2.1, z.2.2.2.2.2.1⟩
    · rw [put_ne c]; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨wN, -, -, g', -⟩ := e.mid F.sheet f
  replace v : N.over = false := by rw [e.D.1] at v; exact v
  obtain ⟨-, ac⟩ := e.how.resolve_left fun y => by rw [ov] at y; cases y.1
  obtain ⟨wE, gT, gD, qE, oE, -, -, aE⟩ := mid_facts (late := late) f.wf f.quiet
  replace oE := oE.trans ov
  have gE := (ac.wf F.sheet wE oE).2.trans g'
  have cT := cm.mono (gT.trans gE)
  have lm := link_mid F f l e ov cT
  have om := Open.back (t := { t with D := mark s (think o s t.D) late, kept := t'.kept }) gE id op
  have cl : Closed (mark s (think o s t.D) late) X := mark_closed (think_closed F f.wf l.1 cT hX)
  have qk : let E := mark s (think o s t.D) late; ((∀ u ∈ s.S, (E.partySlot u).m1 ≠ none) → ∀ i ∈ s.S, (E.partySlot i).sum ≠ none) ∧
      ∀ j, (∀ u ∈ X, (E.partySlot u).ent (2 + j) ≠ none) → ∀ i ∈ X, E.chalIx = 6 ∨ j < (E.partySlot i).keys.length := by
    obtain ⟨⟨_, y⟩, z⟩ := mark_eq (s := s) (D := think o s t.D) (late := late)
    obtain ⟨x, z⟩ := axiomOfChoice z
    have gt : (mark s (think o s t.D) late).chalIx = (think o s t.D).chalIx := by rw [y]
    simp only [fun i => (z i).1, gt]
    exact think_quick F f.wf l.1 cT hh hX
  generalize mark s (think o s t.D) late = E at *
  have C : Crew s hon V X X E := ⟨hX, ⟨hX.1, xs, wd, fun i hi u hu => (om.2 u hu).2.2 i hi⟩, fun i hi =>
    let z := (lm.2 i (hX.2.2 i hi).1 (hX.2.2 i hi).2).crew op.1 hi; ⟨z.1, z.2.1⟩⟩
  have hz : X ⊆ X ∧ ∀ u ∈ X, (E.partySlot u).named = false ∧ (E.partySlot u).late = false := ⟨fun _ y => y, fun u hu => ⟨(om.2 u hu).1, (om.2 u hu).2.1⟩⟩
  have B := G.1.mono f.wf wE gD xs fun u _ => ⟨(aE u).2.1, (aE u).1.2.2.2.2.2.1, (aE u).1.2.2.2.1⟩
  have ns : ¬ Stop s E := fun y => by rw [ac.ends (.inl y)] at v; cases v
  have B' : Bar X X N (ix b t'.full) := by
    by_cases c : ix b t'.full = ix b t.full
    · rw [c]; exact bar_keep F wE lm.1 C oE ac cl B
    have all : ∀ i ∈ X, t.queue i = [] := Classical.byContradiction fun y => c (by rw [e.count.1, if_neg y]; rfl)
    have id : ∀ u ∈ X, (E.partySlot u).opn = 0 := fun u m => (aE u).1.1.trans (Classical.byContradiction fun c => by
      have := ((l.2 u (hX.2.2 u m).1 (hX.2.2 u m).2).line ov).1 c
      rw [all u m] at this; cases this)
    have r : ∀ u ∈ X, Reach X E u (ix b t.full + 1) := fun u m => (B u m).elim (fun y => y) 
      (told_reach F wE lm.1 C oE m (.inl (id u m)) (pg_pick F wE lm.1 cl ns m))
    have step : ∀ n, n ≤ 7 → (∀ u ∈ X, Reach X E u (n + 1)) → Bar X X N (n + 1) := fun n hn y =>
      bar_step F wE lm.1 C oE ac cl hz v (fun u m z => z.1 (id u m)) hn fun u m => .inl (y u m)
    have jump := fun j hj => fs_jump F wE lm.1 C cl ns qk.2 (j := j) hj
    rw [e.count.1, if_pos all] at c ⊢
    generalize t.full = m at *
    have cs : ix b (m + 1) = ix b m + 1 ∧ ix b m ≤ 7 ∨ ix b m = 3 ∧ ix b (m + 1) = 7 ∨ b = true ∧ ix b m = 0 ∧ ix b (m + 1) = 2 := by
      unfold ix at c ⊢
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] at c ⊢ <;> grind
    rcases cs with ⟨y, z⟩ | ⟨y, z⟩ | ⟨x, y, z⟩
    · rw [y]; exact step _ z r
    · rw [y] at r; rw [z]; exact step 6 (by omega) (jump 2 (by omega) (jump 1 (by omega) (jump 0 (by omega) r)))
    · rw [y] at r; rw [z]; exact step 1 (by omega) fun u m => qk.1 (fun i hi => r i (hb x hi)) u (xs m)
  refine ⟨B'.mono wN f'.wf g' xs fun u _ => ?_, fun y => ?_⟩
  · obtain ⟨_, _, y, -⟩ := act_dialed (s := s) (D := N) lk u
    rw [e.D.1, y]; exact ⟨rfl, rfl, rfl⟩
  · rw [y.2] at B'
    have z := B'.won (by have := hX.2.1; omega)
    rw [all_over F.sheet wE oE qE ac z.1 fun i hi => z.2 i (y.1 hi)] at v; cases v
theorem fast_run (l : List Move) : let t := l.foldl (Pit.move o U s hon X) (.start s P); CalmV o s V t.D → Open X X t →
    5 ≤ t.full + b.toNat → Won s X t.D ∧ (s.S ⊆ X → t.D.over = true) := by
  intro t c op z
  by_cases v : t.D.over = true
  · exact won_run (b := true) F hX ⟨hX.1, fun i m => (hX.2.2 i m).1, wd, fun _ m => m, fun _ _ m => m⟩ l c op (.inl v)
  have G : Bar X X t.D (ix b t.full) ∧ ¬ (s.S ⊆ X ∧ ix b t.full = 8) := (ride F (Fast s X b) (Open X X) (fun _ _ => Open.back)
    (fun _ _ => fast_move F hX wd hh hb) l form_start (link_start F) (fun _ => ⟨fun i _ => .inr trivial, fun y => nomatch y.2⟩) c op).2
    (Bool.eq_false_iff.2 v)
  have e : ix b t.full = 8 := by
    have := b.toNat_le
    unfold ix; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [e] at G
  exact ⟨(G.1.won (by have := hX.2.1; omega)).imp_right .inr, fun x => absurd ⟨x, rfl⟩ G.2⟩
end
end Threshold.Moulin.Out
