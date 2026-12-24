import Frm.KeyReshB
namespace Frm.Key
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind
variable {Pt Pb L X O A C K : Type} [CommRing K] [Mod K X] [Mod K O]

section tools
variable {H B A C H' B' N D H₂ B₂ A₂ C₂ α : Type}
theorem adv_inR (π : Proto H' B' N D H B) (R : Res H B A C) (P : Prog A C α) (t : π.τ) (s : R.σ) (F : α × (π.τ × R.σ) → Rat) :
    ((inR P : Prog (N ⊕ A) (D ⊕ C) α).run (π.on R).adv (t, s)).E F = (P.run R.adv s).E fun r => F (r.1, (t, r.2)) :=
  E_inR (st := (π.on R).adv) (s1 := R.adv) (fun s => (t, s)) (fun _ _ _ => E_map _ _ _) _ s F
theorem par_inL (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) (P : Prog H B α) (s : R.σ) (t : Q.σ) (F : α × (R.σ × Q.σ) → Rat) :
    ((inL P : Prog (H ⊕ H₂) (B ⊕ B₂) α).run (R.par Q).hon (s, t)).E F = (P.run R.hon s).E fun r => F (r.1, (r.2, t)) :=
  E_inL (st := (R.par Q).hon) (s1 := R.hon) (fun s => (s, t)) (fun _ _ _ => E_map _ _ _) _ s F
theorem par_callR (R : Res H B A C) (Q : Res H₂ B₂ A₂ C₂) (q : H₂) (s : R.σ) (t : Q.σ) (F : B₂ × (R.σ × Q.σ) → Rat) :
    ((inR (call q) : Prog (H ⊕ H₂) (B ⊕ B₂) B₂).run (R.par Q).hon (s, t)).E F = (Q.hon t q).E fun r => F (r.1, (s, r.2)) :=
  (E_inR (st := (R.par Q).hon) (s1 := Q.hon) (fun t => (s, t)) (fun _ _ _ => E_map _ _ _) _ t F).trans (E_call _ _ _ _)
theorem E_no {Q Y σ : Type} {c : Prop} [Decidable c] (hc : ¬ c) (st : Step σ Q Y) (P : Prog Q Y α) (x : α) (s : σ) (F) :
    ((if c then P else .ret x).run st s).E F = F (x, s) := by rw [if_neg hc, E_ret]
theorem E_yes {Q Y σ : Type} {c : Prop} [Decidable c] (hc : c) (st : Step σ Q Y) (P P' : Prog Q Y α) (s : σ) (F) :
    ((if c then P else P').run st s).E F = (P.run st s).E F := by rw [if_pos hc]
end tools
theorem rq_lin (e : Code K X O) (W : List Pt) : Lin K (rq (L := L) e W).G (rq (L := L) e W).fn := by
  refine ⟨fun a b r => ?_, fun a b h => by
    show e.enc (sub K (a 1) (a 0)) = e.enc (sub K (b 1) (b 0)); rw [h 1 (by simp [rq]), h 0 (by simp [rq])]⟩
  show e.enc (sub K _ _) = e.enc (sub K _ _) + Mod.smul r (e.enc (sub K _ _))
  rw [← e.lin]; congr 1; unfold sub
  rw [Mod.smul_add, Mod.smul_add, ← Mod.mul_smul, ← Mod.mul_smul, show (-1 : K) * r = r * -1 by grind,
    Mod.add_assoc (K := K), Mod.add_assoc (K := K), ← Mod.add_assoc (K := K) (Mod.smul r (b 1)),
    Mod.add_comm (K := K) (Mod.smul r (b 1)), Mod.add_assoc (K := K)]

variable (D : Dist X) (p : Pb) (cor nw : Pt → Bool) (Q : List Pt → Prop) (S : Src Pt Pb X A C)
noncomputable abbrev loR := ((box (L := RL Pt L X O) (linBox (O := O) K cor Q)).on ((masked D p).on S)).par (tags (M := Tg Pt Pb X) cor)
noncomputable abbrev hiR := (box (L := L) (linBox (O := O) K cor Q)).on ((moved nw).on S)
abbrev LoSt (Pt Pb L X O σ : Type) := (BSt Pt Pb (RL Pt L X O) X O × (Mk Pt X × σ)) × List (Pt × Tg Pt Pb X)
abbrev HiSt (Pt Pb L X O σ : Type) := BSt Pt Pb L X O × (Mv Pt Pb X × σ)
noncomputable def loS (K : Type) [CommRing K] [Mod K X] [Mod K O] (D : Dist X) (p : Pb) (cor : Pt → Bool) (Q : List Pt → Prop)
    (S : Src Pt Pb X A C) : Step (LoSt Pt Pb L X O S.σ) (RQ Pt Pb L X O) (BB Pb O ⊕ Bool) := (loR (K := K) D p cor Q S).hon
noncomputable def hiA (K : Type) [CommRing K] [Mod K X] [Mod K O] (cor nw : Pt → Bool) (Q : List Pt → Prop)
    (S : Src Pt Pb X A C) : Step (HiSt Pt Pb L X O S.σ) (InA Pt L X O A) (InC Pt Pb L X O C) := (hiR (K := K) cor nw Q S).adv
theorem lo_inL {α : Type} (P : LP Pt Pb L X O α) (x) (tg) (F : α × LoSt Pt Pb L X O S.σ → Rat) :
    ((inL P).run (loS K D p cor Q S) (x, tg)).E F =
      (P.run (boxH (linBox K cor Q) (loH D p S)) x).E fun r => F (r.1, (r.2, tg)) :=
  par_inL ((box (linBox K cor Q)).on ((masked D p).on S)) (tags cor) P x tg F
theorem lo_send (y) (x) (tg) (F : Bool × LoSt Pt Pb L X O S.σ → Rat) :
    ((inR (call (.inl y))).run (loS K D p cor Q S) (x, tg)).E F = F (true, (x, y :: tg)) :=
  (par_callR ((box (linBox K cor Q)).on ((masked D p).on S)) (tags cor) (.inl y) x tg F).trans (E_pure _ _)
theorem lo_check (y) (x) (tg) (F : Bool × LoSt Pt Pb L X O S.σ → Rat) :
    ((inR (call (.inr y))).run (loS K D p cor Q S) (x, tg)).E F =
      F (decide (∀ j ∈ y.1, cor j = true ∨ (j, y.2) ∈ tg), (x, tg)) := by
  refine (par_callR ((box (linBox K cor Q)).on ((masked D p).on S)) (tags cor) (.inr y) x tg F).trans ((E_pure _ _).trans ?_)
  exact congrArg (fun b => F (b, (x, tg))) (decide_eq_decide.2 Iff.rfl)
theorem E_touch (i : Pt) (n : ¬ nw i = true) (bi : BSt Pt Pb L X O) (m : Cache Pb X) (got : List Pt) (b : S.σ) (F) :
    ((mv (.touch i)).run (hiA K cor nw Q S) (bi, ((m, got), b))).E F =
      (S.hon b (i, 0)).E fun r => F ((keepO m 0 r.1).1, (bi, (((keepO m 0 r.1).2, got), r.2))) := by
  refine (adv_inR _ _ _ _ _ _).trans ((adv_net _ S _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))
  simp only [moved]; rw [if_neg n]; exact (E_run_map _ _ _ _ _).trans (E_read1 _ _ _ _ _ _)
theorem E_give (i : Pt) (bi : BSt Pt Pb L X O) (m : Cache Pb X) (hm : (m 0).isSome) (got : List Pt) (b : S.σ) (F) :
    ((mv (.give i)).run (hiA K cor nw Q S) (bi, ((m, got), b))).E F = F (none, (bi, ((m, i :: got), b))) := by
  refine (adv_inR _ _ _ _ _ _).trans ((adv_net _ S _ _ _).trans ((E_wrap _ _ _ _ _ _).trans ?_))
  simp only [moved]; rw [if_pos hm]; exact E_ret _ _ _ _

theorem act_step (hD : Flip K D) (hQ : ∀ W, Q W → ∃ j ∈ W, cor j = false) {e : Code K X O} {ps bl mk tg} {s : RS Pt Pb L X O} {bi m}
    (h : Core e p nw ps bl mk tg s bi m) (hl : s.log = bl.log) (hs : s.seen = bi.log.length) (b : S.σ) (i : Pt) (hi : cor i = false)
    (a : RAct Pt Pb X) (f f') (hf : ∀ x u bl' mk' tg' s' m' b', Core e p nw (put ps i u) bl' mk' tg' s' bi m' → s'.log = bl'.log →
      s'.seen = bi.log.length → f ((x, u), ((bl', (mk', b')), tg')) ≤ f' ((.inl x, s'), (bi, ((m', s'.got), b')))) :
    ((step e nw Q i (ps i) a).run (loS (L := L) K D p cor Q S) ((bl, (mk, b)), tg)).E f ≤
      ((simStep (C := C) e D cor nw Q s (.inl (i, a))).run (hiA K cor nw Q S) (bi, ((m, s.got), b))).E f' := by
  have no : ∀ {l' m'}, CR l' m' bi.c → Gr bl.c m bi.c l' m' bi.c → ∀ b',
      f ((false, ps i), ((⟨l', bl.log, bl.allowed⟩, (mk, b')), tg)) ≤ f' ((.inl false, s), (bi, ((m', s.got), b'))) :=
    fun c g b' => hf _ _ _ _ _ _ _ _ (by rw [put_id]; exact h.grow c g) hl hs
  have no0 := no h.c (.refl _ _ _) b
  cases a with
  | deal W =>
    simp only [step, simStep]
    by_cases n : nw i = true
    · rw [if_pos n, if_neg (by simp [n]), E_ret, E_ret]; exact no0
    rw [if_neg n, E_run_map, lo_inL, E_call]
    refine le2 (box_opn _ _ _ _ _ _ _) rfl ?_
    by_cases t : i ∈ W ∧ Q W
    case neg => exact le2 (if_neg fun x => t ⟨x.2.1, x.2.2.1⟩) (E_no (fun x => t x.2.2) _ _ _ _ _) no0
    rw [if_pos (show cor i = false ∧ nw i = false ∧ i ∈ W ∧ Q W from ⟨hi, by simpa using n, t⟩), E_run_bind, E_touch cor nw Q S i n]
    refine le2 ((if_pos ⟨hi, t.1, t.2, rq_lin e W⟩).trans ((E_readAll_cons _ _ _ _ _ _ _).trans (lo_src D p S i b mk 0 _))) rfl ?_
    refine E_mono _ fun r => ?_
    obtain ⟨_ | y, b'⟩ := r
    · simp only [keepO, Option.isSome_none, Bool.false_eq_true, if_false, false_and, E_ret]; exact no h.c (.refl _ _ _) b'
    obtain ⟨c1, c2⟩ := h.c.key y
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (keep_some m 0 y)
    have k := h.grow c1 c2
    have l1 : bl.c.keep 1 y 1 = some w := c1.k.trans hw
    simp only [keepO, l1, hw, Option.map_some, Option.isSome_some, if_true, true_and]
    rw [E_readAll_cons]
    by_cases hh : i ∈ s.held
    case neg =>
      rw [lo_not D p S i b' mk (h.held ▸ hh), if_neg hh, E_ret]
      simp only [keepO, Option.isSome_none, Bool.false_eq_true, if_false]; exact no c1 c2 b'
    rw [if_pos hh]
    obtain ⟨mk1, mk2⟩ := mk
    have hm : i ∈ mk2 := (show mk2 = s.held from h.held) ▸ hh
    have fin : ∀ (d : X) (l'' : Cache Pb X) (s' : RS Pt Pb L X O), l'' 0 = some (p, sub K w.2 d) → (∀ g, l'' (g + 1) = bl.c.keep 1 y (g + 1)) →
        s' = { s with log := (i, rq e W, e.enc d) :: s.log, d := some d } → (∀ d', s.d = some d' → d' = d) →
        f ((true, ps i), ((⟨l'', (i, rq e W, (rq (L := L) e W).fn (l''.val 0)) :: bl.log, bl.allowed⟩, ((some (sub K w.2 d), mk2), b')), tg)) ≤
          f' ((.inl true, s'), (bi, ((m.keep 0 y, s'.got), b'))) := fun d l'' s' z0 z1 es hd => by
      subst es
      have v : (rq (L := L) e W).fn (l''.val 0) = e.enc d := by
        show e.enc (sub K (l''.val 0 (0 + 1)) (l''.val 0 0)) = _
        simp only [Cache.val, z0, z1, Nat.zero_add, l1, Option.map_some, Option.getD_some, sub_sub]
      rw [v]
      refine hf _ _ _ _ _ _ _ _ ?_ (by rw [← hl]) hs
      rw [put_id]
      exact { k with
        c := ⟨(z1 0).trans c1.k, c1.z, fun g hg => (c1.o g hg).trans (z1 g).symm⟩
        c0 := z0
        none := fun x => nomatch x
        some := fun x hx => by cases hx; exact ⟨w, d, hw, rfl, rfl⟩
        got := fun j hj => let ⟨u, v, y', d', a1, a2, a3⟩ := k.got j hj; ⟨u, v, y', d, a1, rfl, hd d' a2 ▸ a3⟩
        tgOk := fun x hx => let ⟨u, a1, a2⟩ := k.tgOk x hx; ⟨u, a1, by rw [hd _ a2]⟩
        alL := fun x hx => let ⟨v, a⟩ := k.alL x hx; ⟨v, List.mem_cons_of_mem _ a⟩
        logL := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨fun _ z => (nomatch z), fun _ => rfl⟩
          · exact ⟨(k.logL x hx).1, fun _ => rfl⟩ }
    cases mk1 with
    | some x =>
      obtain ⟨y', d, u, v, rfl⟩ := k.some x rfl
      rw [hw] at u; cases u
      have z : bl.c.keep 1 y 0 = some (p, sub K w.2 d) := k.c0
      rw [lo_some D p S i b' _ mk2 hm, v]
      simp only [keepO, keep_same _ (show (bl.c.keep 1 y 0).isSome from by rw [z]; rfl), z, Option.map_some, Option.isSome_some,
        if_true, readAll, E_ret]
      exact fin d _ _ z (fun _ => rfl) (by rw [← v]) fun d' x => by rw [v] at x; cases x; rfl
    | none =>
      have v : s.d = none := h.none rfl
      have z : bl.c.keep 1 y 0 = none := k.c0
      rw [lo_none D p S i b' mk2 hm, v, E_coin, ← hD w.2]
      refine E_mono _ fun d => ?_
      have z' : (bl.c.keep 1 y).keep 0 (p, sub K w.2 d) 0 = some (p, sub K w.2 d) := by
        unfold Cache.keep at z ⊢; rw [z]; simp [put]
      simp only [keepO, z', Option.map_some, Option.isSome_some, if_true, readAll, E_ret]
      exact fin d _ _ z' (fun g => Lss.keep_ne _ _ (by omega)) rfl fun d' x => by rw [v] at x; cases x
  | tell W =>
    simp only [step, simStep]
    by_cases n : nw i = true
    · rw [if_pos n, if_neg (by simp [n]), E_ret, E_ret]; exact no0
    rw [if_neg n, E_run_bind, lo_inL, E_call]
    refine le2 (box_get _ _ _ _ _ _ _) rfl ?_
    by_cases t : (i, rq e W) ∈ bl.allowed
    case neg => rw [if_neg t, if_neg fun x => t (h.al ▸ x.2.2), E_ret, E_ret]; exact no0
    obtain ⟨v, hv⟩ := h.alL _ t
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 ((h.logL _ hv).2 rfl)
    obtain ⟨y, hy, hk⟩ := h.mask hd
    have val : e.dec ((rq (L := L) e W).fn (bl.c.val 0)) = d := by
      show e.dec (e.enc (sub K (bl.c.val 0 1) (bl.c.val 0 0))) = _
      simp only [Cache.val, h.c0, hk, h.c.k, hy, Option.map_some, Option.getD_some, sub_sub, e.dec_enc]
    rw [if_pos t, if_pos (show cor i = false ∧ nw i = false ∧ _ from ⟨hi, by simpa using n, h.al ▸ t⟩), E_run_map,
      E_touch cor nw Q S i n]
    refine le2 ((E_run_bind _ _ _ _ _).trans ((lo_inL D p cor Q S _ _ _ _).trans ((E_pubOf _ _ _ _ _ _ _).trans
      ((E_read1 _ _ _ _ _ _).trans (lo_src D p S i b mk 0 _))))) rfl (E_mono _ fun r => ?_)
    obtain ⟨_ | y', b'⟩ := r
    · exact le2 (E_ret _ _ _ _) rfl (no h.c (.refl _ _ _) b')
    have a1 : m.keep 0 y' = m := keep_same _ (by rw [hy]; rfl)
    have a2 : bl.c.keep 1 y' = bl.c := keep_same _ (by rw [h.c.k, hy]; rfl)
    simp only [keepO, a1, a2, h.c.k, hy, Option.map_some]
    refine le2 ((E_run_map _ _ _ _ _).trans (lo_send D p cor Q S _ _ _ _)) rfl ?_
    refine hf _ _ _ _ _ { s with tg := (i, (W, y.1, s.d.getD 0)) :: s.tg } _ _ ?_ hl hs
    rw [put_id]
    exact { h with
      tg := by rw [h.tg, hd]; exact congrArg (fun z => (i, (W, y.1, z)) :: s.tg) val
      tgOk := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y.2, hy, by rw [hd]; rfl⟩
        · exact h.tgOk x hx }
  | take W p' d =>
    simp only [step, simStep]
    have gi : ps i = none ↔ i ∉ s.got := ⟨fun x c => (by obtain ⟨-, -, _, _, -, -, w⟩ := h.got i c; rw [x] at w; cases w), h.ngot i⟩
    by_cases t : nw i = true ∧ ps i = none ∧ Q W
    case neg => rw [if_neg t, if_neg fun x => t ⟨x.2.1, gi.2 x.2.2.1, x.2.2.2.1⟩, E_ret, E_ret]; exact no0
    rw [if_pos t, E_run_bind, lo_check]
    by_cases c : ∀ j ∈ W, cor j = true ∨ (j, (W, p', d)) ∈ tg
    case neg =>
      refine le2 ?_ (E_no (fun x => c (h.tg ▸ x.2.2.2.2.1)) _ _ _ _ _) no0
      dsimp only; rw [decide_eq_false c]; exact E_ret _ _ _ _
    obtain ⟨j, hj, hc⟩ := hQ W t.2.2
    obtain ⟨k, hk, hd⟩ := h.tgOk _ (h.tg ▸ (c j hj).resolve_left (by simp [hc]))
    obtain ⟨y, hy, hm⟩ := h.mask hd
    dsimp only; rw [decide_eq_true c, if_pos rfl, E_run_map, lo_inL, E_pubOf, E_read1]
    by_cases hh : i ∈ s.held
    case neg => rw [lo_not D p S i b mk (h.held ▸ hh)]; exact le2 rfl (E_no (fun x => hh x.2.2.2.2.2) _ _ _ _ _) no0
    obtain ⟨mk1, mk2⟩ := mk
    dsimp only at hm; subst hm
    have z : bl.c 0 = some (p, sub K y.2 d) := h.c0
    rw [lo_some D p S i b _ mk2 ((show mk2 = s.held from h.held) ▸ hh)]
    refine le2 rfl ((E_yes ⟨hi, t.1, gi.1 t.2.1, t.2.2, h.tg ▸ c, hh⟩ _ _ _ _ _).trans ((E_run_map _ _ _ _ _).trans
      (E_give cor nw Q S i bi m (by rw [hy]; rfl) _ _ _))) ?_
    simp only [keepO, keep_same _ (show (bl.c 0).isSome from by rw [z]; rfl), z, Option.map_some, Option.isSome_some, if_true]
    refine hf _ _ _ _ _ { s with got := i :: s.got } _ _ ?_ hl hs
    exact { h with
      got := fun j hj => by
        by_cases q : j = i
        · subst q; exact ⟨t.1, hh, _, d, hk, hd, by simp [put]⟩
        · obtain ⟨u, v, y', d', a⟩ := h.got j ((List.mem_cons.1 hj).resolve_left q)
          exact ⟨u, v, y', d', a.1, a.2.1, by simp only [put, if_neg q]; exact a.2.2⟩
      ngot := fun j hj => by
        have q : j ≠ i := fun x => hj (x ▸ List.mem_cons_self)
        simp only [put, if_neg q]; exact h.ngot j fun x => hj (List.mem_cons_of_mem _ x)
      logI := fun x hx => ⟨(h.logI x hx).1, fun z => ⟨((h.logI x hx).2 z).1, fun n => List.mem_cons_of_mem _ (((h.logI x hx).2 z).2 n)⟩⟩ }
end Frm.Key
