import Frm.KeyReshA
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb L X O A C K : Type} [CommRing K] [Mod K X] [Mod K O]

structure Core (e : Code K X O) (p : Pb) (nw : Pt → Bool) (ps : Pt → Option (Pb × X)) (bl : BSt Pt Pb (RL Pt L X O) X O)
    (mk : Mk Pt X) (tg : List (Pt × Tg Pt Pb X)) (s : RS Pt Pb L X O) (bi : BSt Pt Pb L X O) (m : Cache Pb X) : Prop where
  c : CR bl.c m bi.c
  c0 : bl.c 0 = mk.1.map (p, ·)
  none : mk.1 = none → s.d = none
  some : ∀ x, mk.1 = some x → ∃ y d, m 0 = some y ∧ s.d = some d ∧ x = sub K y.2 d
  held : mk.2 = s.held
  tg : tg = s.tg
  got : ∀ i ∈ s.got, nw i = true ∧ i ∈ s.held ∧ ∃ y d, m 0 = .some y ∧ s.d = .some d ∧ ps i = .some (y.1, d)
  ngot : ∀ i, i ∉ s.got → ps i = .none
  tgOk : ∀ x ∈ s.tg, ∃ k, m 0 = .some (x.2.2.1, k) ∧ s.d = .some x.2.2.2
  al : bl.allowed = s.allowed
  alI : ∀ i r, (i, r) ∈ bi.allowed ↔ (i, tr (nw i) r) ∈ bl.allowed
  alL : ∀ x ∈ bl.allowed, bl.Asked x.1 x.2
  logL : ∀ x ∈ bl.log, (∀ r, x.2.1.lab = .some r → x.2.1 = tr (nw x.1) r ∧ bi.Asked x.1 r) ∧ (x.2.1.lab = .none → s.d.isSome)
  logI : ∀ x ∈ bi.log, Lin K x.2.1.G x.2.1.fn ∧ (0 ∈ x.2.1.G → (bi.c 0).isSome ∧ (nw x.1 = true → x.1 ∈ s.got))
def LogEq (K : Type) [CommRing K] [Mod K X] [Mod K O] (nw : Pt → Bool) (l : List (Ent Pt (RL Pt L X O) X O)) (s : RS Pt Pb L X O)
    (I : List (Ent Pt L X O)) : Prop := s.seen ≤ I.length ∧ l = (I.take (I.length - s.seen)).map (ent K nw s.d) ++ s.log
theorem LogEq.cons {nw : Pt → Bool} {l} {s : RS Pt Pb L X O} {I} (h : LogEq K nw l s I) (x : Ent Pt L X O) :
    LogEq K nw (ent K nw s.d x :: l) s (x :: I) := by
  refine ⟨Nat.le_succ_of_le h.1, ?_⟩
  rw [List.length_cons, show I.length + 1 - s.seen = I.length - s.seen + 1 by have := h.1; omega, List.take_succ_cons,
    List.map_cons, List.cons_append, ← h.2]
theorem tr_lin {nw : Bool} {r : Req Pt L X O} (h : Lin K r.G r.fn) : Lin K (tr nw r).G (tr nw r).fn :=
  ⟨fun a b c => h.lin (fun g => a (up nw g)) (fun g => b (up nw g)) c,
   fun _ _ x => h.reads _ _ fun g hg => x _ (List.mem_map.2 ⟨g, hg, rfl⟩)⟩

section core
variable {e : Code K X O} {p : Pb} {nw : Pt → Bool} {ps : Pt → Option (Pb × X)} {bl : BSt Pt Pb (RL Pt L X O) X O}
  {mk : Mk Pt X} {tg : List (Pt × Tg Pt Pb X)} {s : RS Pt Pb L X O} {bi : BSt Pt Pb L X O} {m : Cache Pb X}
  (h : Core e p nw ps bl mk tg s bi m)
include h
theorem Core.grow {l' m' h' : Cache Pb X} (c : CR l' m' h') (g : Gr bl.c m bi.c l' m' h') :
    Core e p nw ps ⟨l', bl.log, bl.allowed⟩ mk tg s ⟨h', bi.log, bi.allowed⟩ m' :=
  have k : ∀ {y}, m 0 = .some y → m' 0 = .some y := fun a => (g.m0 (by rw [a]; rfl)).trans a
  { h with
    c := c
    c0 := g.l0.trans h.c0
    some := fun x a => let ⟨y, d, b, r⟩ := h.some x a; ⟨y, d, k b, r⟩
    got := fun i a => let ⟨u, v, y, d, b, r⟩ := h.got i a; ⟨u, v, y, d, k b, r⟩
    tgOk := fun x a => let ⟨y, b, r⟩ := h.tgOk x a; ⟨y, k b, r⟩
    logI := fun x a => ⟨(h.logI x a).1, fun z => ⟨g.h0 ((h.logI x a).2 z).1, ((h.logI x a).2 z).2⟩⟩ }
theorem Core.mask {d : X} (a : s.d = .some d) : ∃ y, m 0 = .some y ∧ mk.1 = .some (sub K y.2 d) := by
  cases b : mk.1 with
  | none => rw [h.none b] at a; cases a
  | some x => obtain ⟨y, d', u, v, rfl⟩ := h.some x b; rw [a] at v; cases v; exact ⟨y, u, rfl⟩
theorem Core.can {i : Pt} (a : i ∈ s.got) : Can p i mk s.got bl.c m := by
  obtain ⟨-, v, y, d, b, c, -⟩ := h.got i a
  obtain ⟨y', -, u⟩ := h.mask c
  exact ⟨a, h.held ▸ v, by rw [b]; rfl, _, u, by rw [h.c0, u]; rfl⟩
theorem Core.value {i : Pt} {r : Req Pt L X O} (hr : Lin K r.G r.fn) (a : 0 ∈ r.G → (bi.c 0).isSome ∧ (nw i = true → i ∈ s.got)) :
    r.fn (bi.c.val 0) = (tr (nw i) r).fn (bl.c.val 0) + shiftBy K (nw i) (s.d.getD 0) r ∧
      shiftBy K (nw i) (((ps i).map (·.2)).getD 0) r = shiftBy K (nw i) (s.d.getD 0) r := by
  unfold shiftBy
  by_cases z : nw i = true ∧ 0 ∈ r.G
  · obtain ⟨b, c⟩ := a z.2
    obtain ⟨-, -, y, d, u, v, w⟩ := h.got i (c z.1)
    obtain ⟨y', u', k⟩ := h.mask v
    rw [u] at u'; cases u'
    rw [if_pos z, if_pos z, w, v]
    refine ⟨Eq.trans ?_ (Lin.add hr _ _), rfl⟩
    refine hr.reads _ _ fun g _ => ?_
    by_cases q : g = 0
    · subst q
      simp only [Cache.val, up, z.1, and_self, if_true, at0, h.c0, k, h.c.z b, u, Option.map_some, Option.getD_some]
      exact (sub_add _ _).symm
    · simp only [Cache.val, up, q, and_false, if_false, at0, h.c.o g q]; exact (add_zero K _).symm
  · rw [if_neg z, if_neg z, add_zero K]
    refine ⟨hr.reads _ _ fun g hg => ?_, rfl⟩
    by_cases q : g = 0
    · subst q
      have n : ¬ nw i = true := fun y => z ⟨y, hg⟩
      simp only [Cache.val, up, n, false_and, if_false, h.c.z (a hg).1, Nat.zero_add, h.c.k, Bool.false_eq_true]
    · simp only [Cache.val, up, q, and_false, if_false, h.c.o g q]
theorem Core.logged {i : Pt} {r : Req Pt L X O} (hr : Lin K r.G r.fn) (a : 0 ∈ r.G → (bi.c 0).isSome ∧ (nw i = true → i ∈ s.got))
    (v v' : O) : Core e p nw ps ⟨bl.c, (i, tr (nw i) r, v) :: bl.log, bl.allowed⟩ mk tg s ⟨bi.c, (i, r, v') :: bi.log, bi.allowed⟩ m :=
  { h with
    logL := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨fun r' e => by cases e; exact ⟨rfl, v', List.mem_cons_self⟩, fun e => by cases e⟩
      · exact ⟨fun r' e => let ⟨a, v, b⟩ := (h.logL x hx).1 r' e; ⟨a, v, List.mem_cons_of_mem _ b⟩, (h.logL x hx).2⟩
    logI := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hr, a⟩
      · exact h.logI x hx
    alL := fun x hx => let ⟨v, b⟩ := h.alL x hx; ⟨v, List.mem_cons_of_mem _ b⟩ }
end core

section calls
variable {σ : Type} (B : BoxPar Pt X O) (st : Step σ (Pt × Nat) (Option (Pb × X)))
theorem E_pubOf (t : BSt Pt Pb (RL Pt L X O) X O) (s : σ) (i : Pt) (g : Nat) (F) : ((pubOf i g).run (boxH B st) (t, s)).E F =
    ((read1 t.c i g).run st s).E fun x => F (x.1.1, (⟨x.1.2, t.log, t.allowed⟩, x.2)) :=
  (E_ask _ _ _ _ _).trans ((box_info _ _ _ _ _ _ _).trans (E_congr _ fun _ => E_ret _ _ _ _))
theorem E_loadAll (i : Pt) (l : List Nat) : ∀ (t : BSt Pt Pb (RL Pt L X O) X O) (s : σ) (F),
    ((loadAll i l).run (boxH B st) (t, s)).E F =
      ((readAll i l t.c).run st s).E fun x => F ((), (⟨x.1.2, t.log, t.allowed⟩, x.2)) := by
  induction l with
  | nil => intro t s F; rw [loadAll, readAll, E_ret, E_ret]
  | cons g l ih =>
    intro t s F
    rw [loadAll, E_run_bind, E_pubOf, E_readAll_cons']
    refine E_congr _ fun r => ?_
    dsimp only; split
    · exact ih _ _ _
    · exact E_ret _ _ _ _
end calls

theorem hon_step (D : Dist X) (cor : Pt → Bool) (Q : List Pt → Prop) (S : Src Pt Pb X A C) {e : Code K X O} {p : Pb} {nw : Pt → Bool}
    {ps bl mk tg} {s : RS Pt Pb L X O} {bi m} (h : Core e p nw ps bl mk tg s bi m) (hl : LogEq K nw bl.log s bi.log) (b : S.σ)
    (q : BH Pt L X O) (f f') (hf : ∀ a bl' bi' m' b', Core e p nw ps bl' mk tg s bi' m' → LogEq K nw bl'.log s bi'.log →
      f (a, (bl', (mk, b'))) ≤ f' (a, (bi', ((m', s.got), b')))) :
    ((above K cor nw Q (ps (who q)) q).run (boxH (linBox K cor Q) (loH D p S)) (bl, (mk, b))).E f ≤
      (boxH (linBox K cor Q) (hiH nw S) (bi, ((m, s.got), b)) q).E f' := by
  cases q with
  | info i g =>
    rw [box_info]
    show (Prog.run (boxH _ (loH D p S)) (if nw i = true ∧ g = 0 then .ret (.pub ((ps i).map (·.1)))
      else call (.info i (up (nw i) g))) _).E f ≤ _
    split
    · next z =>
      obtain ⟨z, rfl⟩ := z
      rw [E_ret, E_read1, hi_new nw S i b _ z]
      by_cases c : i ∈ s.got
      · obtain ⟨-, -, y, d, u, -, w⟩ := h.got i c
        obtain ⟨c1, c2, c3⟩ := h.c.top u
        rw [if_pos c]; dsimp only; rw [u, w]; simp only [keepO]; rw [c3, u]
        exact hf _ _ _ _ _ (h.grow c1 c2) hl
      · rw [if_neg c, h.ngot i c]; exact hf _ _ _ _ _ h hl
    · next z =>
      rw [E_call, box_info]
      refine read_sim D p nw S h.c g (fun x y => absurd ⟨x, y⟩ z) b _ _ fun o o' l' m' h' s' c g' _ eo _ => ?_
      rw [← eo z]; exact hf _ _ _ _ _ (h.grow c g') hl
  | opn i r =>
    rw [box_opn]
    show (Prog.run (boxH _ (loH D p S)) (if cor i = false ∧ i ∈ r.W ∧ Q r.W ∧ Lin K r.G r.fn then
      (if nw i = true ∧ ps i = none ∧ 0 ∈ r.G then (loadAll i ((r.G.takeWhile (· ≠ 0)).map (up true))).map fun _ => .bit false
        else call (.opn i (tr (nw i) r))) else .ret (.bit false)) _).E f ≤ _
    by_cases t : cor i = false ∧ i ∈ r.W ∧ Q r.W ∧ Lin K r.G r.fn
    · rw [if_pos t]; refine le2 rfl (if_pos t) ?_
      split
      · next z =>
        rw [E_run_map, E_loadAll]
        refine readPre_sim D p nw S z.1 (fun x => ?_) r.G z.2.2 h.c b _ _ fun o l' m' h' s' c g' => hf _ _ _ _ _ (h.grow c g') hl
        obtain ⟨-, -, _, _, -, -, w⟩ := h.got i x
        rw [z.2.1] at w; cases w
      · next z =>
        have hg : nw i = true → 0 ∈ r.G → i ∈ s.got := fun y x => byContradiction fun n => z ⟨y, h.ngot i n, x⟩
        rw [E_call, box_opn]
        refine le2 (if_pos ⟨t.1, t.2.1, t.2.2.1, tr_lin t.2.2.2⟩) rfl ?_
        refine readAll_sim D p nw S r.G h.c (fun y x => h.can (hg y x)) b _ _ fun o l' m' h' s' c g' h0 => ?_
        cases o with
        | false => exact hf _ _ _ _ _ (h.grow c g') hl
        | true =>
          have k := h.grow c g'
          have a : 0 ∈ r.G → (h' 0).isSome ∧ (nw i = true → i ∈ s.got) := fun x => ⟨h0 x rfl, fun y => hg y x⟩
          refine hf _ _ _ _ _ (k.logged t.2.2.2 a _ _) ?_
          have w := hl.cons (i, r, r.fn (h'.val 0))
          have v : ent K nw s.d (i, r, r.fn (h'.val 0)) = (i, tr (nw i) r, (tr (nw i) r).fn (l'.val 0)) := by
            unfold ent; rw [show r.fn (h'.val 0) = _ from (k.value t.2.2.2 a).1, add_sub]
          rw [v] at w; exact w
    · rw [if_neg t, E_ret]; exact le2 rfl (if_neg t) (hf _ _ _ _ _ h hl)
  | get i r =>
    rw [box_get]
    refine le2 ((E_run_map _ _ _ _ _).trans ((E_call _ _ _ _).trans (box_get _ _ bl _ i _ _))) rfl ?_
    by_cases c : (i, r) ∈ bi.allowed
    · have c' := (h.alI i r).mp c
      obtain ⟨v, hv⟩ := h.alL _ c'
      obtain ⟨_, v', hv'⟩ := (h.logL _ hv).1 r rfl
      obtain ⟨hr, a⟩ := h.logI _ hv'
      obtain ⟨v1, v2⟩ := h.value hr a
      rw [if_pos c, if_pos c']
      refine le2 (a' := f (.val (some (r.fn (bi.c.val 0))), _)) ?_ rfl (hf _ _ _ _ _ h hl)
      rw [v1, ← v2]; rfl
    · rw [if_neg c, if_neg fun x => c ((h.alI i r).mpr x)]
      exact hf _ _ _ _ _ h hl
end Frm.Key
