import Frm.MacMixFlat
namespace Frm.Mac.Vs
open Skel Skel.Prog Skel.Dist Classical Lean.Grind Frm.Lss
open Comp (inR E_call)
open Ad.W (mAd mAd_log mAd_look mAd_allow mAd_src Shown looks)
variable {Pt K Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O] {lam N : Nat} {B : BoxPar Pt X O} (sum : L → Bool)
  (a0 : Al Pt K) (Z : Src Pt Pb X A C)

noncomputable def idealM (B : BoxPar Pt X O) :
    Step (IS Pt Pb L X O Z.σ lam) (BH Pt L X O ⊕ AQ Pt L X O A lam) (BB Pb O ⊕ AC Pt K L X O C lam) :=
  simSys (stepM sum B.cor a0 A C) (wrap (bxH B) Z.hon) (mAd sum B Z)
noncomputable def vw (B : BoxPar Pt X O) : Step (Unit × (BSt Pt Pb L X O × Z.σ)) (Ad.VN Pt L X O ⊕ A) (Ad.VD Pt L X O ⊕ C) :=
  wrap (view sum) (mAd sum B Z)
theorem E_vw {α : Type} (P : IP Pt L X O A C α) (y G) : (((P.via (view sum) ()).map (·.1)).run (mAd sum B Z) y).E G =
    (P.run (vw sum Z B) ((), y)).E fun r => G (r.1, r.2.2) := (E_run_map _ _ _ _ _).trans (E_run_via (view sum) (mAd sum B Z) P () y fun r => G (r.1, r.2.2))
theorem mem_mkd {b : BSt Pt Pb L X O} {j r v} : (j, r, v) ∈ (mkd sum b).log ↔ (j, r, v) ∈ b.log ∧ sum r.lab = true := List.mem_filter
theorem all_mkd {b : BSt Pt Pb L X O} {r} : Ad.All B.cor (mkd sum b).log r ↔ sum r.lab = true ∧ Ad.All B.cor b.log r :=
  ⟨fun ⟨u, j, a, c⟩ => ⟨let ⟨_, m⟩ := u j a c; ((mem_mkd sum).1 m).2, fun k x y => let ⟨v, m⟩ := u k x y; ⟨v, ((mem_mkd sum).1 m).1⟩, j, a, c⟩,
   fun ⟨k, u, w⟩ => ⟨fun j a c => let ⟨v, m⟩ := u j a c; ⟨v, (mem_mkd sum).2 ⟨m, k⟩⟩, w⟩⟩
theorem E_mlog (b : BSt Pt Pb L X O) (z G) : ((vlog (A := A) (C := C)).run (mAd sum B Z) (b, z)).E G = G (names b, (b, z)) := by
  simp only [vlog, Comp.E_ask, mAd_log, Comp.E_ret]; rfl
theorem vw_log (b : BSt Pt Pb L X O) (z G) : ((vlog (A := A) (C := C)).run (vw sum Z B) ((), (b, z))).E G =
    G (names (mkd sum b), ((), (b, z))) := by
  rw [vlog, Comp.E_ask, vw, Comp.E_wrap]
  simp only [view, E_run_map, E_mlog, Comp.E_ret, names, mkd, List.filter_map]; rfl
theorem vw_look (b : BSt Pt Pb L X O) (r z G) : ((vlook (A := A) (C := C) r).run (vw sum Z B) ((), (b, z))).E G =
    G (if Ad.All B.cor (mkd sum b).log r then some (r.fn (b.c.val B.x0)) else none, ((), (b, z))) := by
  rw [vlook, Comp.E_ask, vw, Comp.E_wrap]
  cases k : sum r.lab <;>
    simp only [view, k, Bool.false_eq_true, if_false, if_true, E_run_map, E_call, mAd_look, Comp.E_ret, all_mkd, Shown, false_and, true_and]
theorem vw_allow (b : BSt Pt Pb L X O) (i r z G) (h : b.Asked i r) (a : Ad.All B.cor (mkd sum b).log r) :
    (vw sum Z B ((), (b, z)) (.inl (.allow i r))).E G = G (.inl (.bit true), ((), ({ b with allowed := (i, r) :: b.allowed }, z))) := by
  rw [vw, Comp.E_wrap]
  simp only [view, ((all_mkd sum).1 a).1, if_true, E_run_map, E_call, mAd_allow, if_pos (And.intro h ((all_mkd sum).1 a).2)]
theorem vw_src {α : Type} (P : Prog A C α) (b : BSt Pt Pb L X O) (z G) :
    ((inR P).run (vw sum Z B) ((), (b, z))).E G = (P.run Z.adv z).E fun r => G (r.1, ((), (b, r.2))) :=
  Comp.E_inR (st := vw sum Z B) (fun z => ((), (b, z))) (fun _ _ _ => by
    rw [vw, Comp.E_wrap]; simp only [view, E_run_map, E_call, mAd_src]) P z G
theorem E_looks' (b : BSt Pt Pb L X O) (z : Z.σ) : ∀ l : List (Pt × Req Pt L X O × O),
    (∀ x ∈ l, Shown sum B.cor b.log x.2.1 ∧ x.2.2 = x.2.1.fn (b.c.val B.x0)) → ∀ G,
      ((looks (l.map fun x => (x.1, x.2.1))).run (mAd sum B Z) (b, z)).E G = G (l, (b, z))
  | [], _, G => Comp.E_ret _ _ _ _
  | x :: l, m, G => by
    have hx := m x List.mem_cons_self
    simp only [List.map_cons, looks, Comp.E_ask, mAd_look, if_pos hx.1, E_run_map]
    exact (E_looks' b z l (fun y w => m y (List.mem_cons_of_mem _ w)) _).trans (by rw [← hx.2])

def RelH (K : Type) [CommRing K] [Mod K X] [Mod K O] (B : BoxPar Pt X O) (N : Nat) (u : Be Pt X lam) (p : FS Pt Pb L X O Z.σ)
    (x : IS Pt Pb L X O Z.σ lam) : Prop :=
  x.1 = (p.1, u) ∧ x.2.2 = p.2.2.2 ∧ x.2.1.c = p.2.2.1.c ∧ x.2.1.log = p.2.2.1.log ∧ Good K B.cor N p.2.2.1 ∧
    (∀ i r, sum r.lab = true → lookup (p.2.1 i) r = if (i, r) ∈ x.2.1.allowed then some (r.fn (x.2.1.c.val B.x0)) else none) ∧
    (∀ i r, (i, r) ∈ x.2.1.allowed → x.2.1.Asked i r) ∧
    (∀ i r, sum r.lab = false → ((i, r) ∈ p.2.2.1.allowed ↔ (i, r) ∈ x.2.1.allowed)) ∧
    ∀ y ∈ x.2.1.log, y.2.2 = y.2.1.fn (x.2.1.c.val B.x0)
theorem hyb_stepM (hL : Linear K B) (hN : ∀ G φ, B.adm G φ → ∀ g ∈ G, g < N) (a : Al Pt K) (u : Be Pt X lam) (p : FS Pt Pb L X O Z.σ)
    (x : IS Pt Pb L X O Z.σ lam) (q) (h : RelH sum Z K B N u p x) (hb : ¬ bad B a x q) (f : _ × FS Pt Pb L X O Z.σ → Rat)
    (f' : _ × IS Pt Pb L X O Z.σ lam → Rat) (hf : ∀ o t t', RelH sum Z K B N u t t' → f (o, t) ≤ f' (o, t')) :
    (flatM sum B (keyOf B.cor a0 a) Z.hon Z.adv (cv B.cor N (keyOf B.cor a0 a) p u) p q).E f ≤ (idealM sum a0 Z B x q).E f' := by
  obtain ⟨m, got, ⟨c, lg, al⟩, z⟩ := p
  obtain ⟨s, ⟨c', lg', al'⟩, z'⟩ := x
  obtain ⟨e1, e2, e3, e4, hg, e5, e6, e7, e8⟩ := h
  simp only at e1 e2 e3 e4 hg e5 e6 e7 e8
  subst e1 e2 e3 e4
  have same : ∀ m z, RelH sum Z K B N u (m, got, ⟨c', lg', al⟩, z) ((m, u), ⟨c', lg', al'⟩, z) :=
    fun _ _ => ⟨rfl, rfl, rfl, rfl, hg, e5, e6, e7, e8⟩
  have hg0 := hg.mkd sum
  have grow : ∀ (c'' : Cache Pb X) lg'' (z'' : Z.σ), Ext c' c'' → lg' ⊆ lg'' →
      (∀ y ∈ lg'', y ∈ lg' ∨ (Logged K B.cor N c'' y ∧ y.2.2 = y.2.1.fn (c''.val B.x0))) →
      RelH sum Z K B N u (m, got, ⟨c'', lg'', al⟩, z'') ((m, u), ⟨c'', lg'', al'⟩, z'') := fun c'' lg'' z'' e sub nw => by
    have st : ∀ y ∈ lg', y.2.1.fn (c'.val B.x0) = y.2.1.fn (c''.val B.x0) := fun y v =>
      (hg _ v).1.reads _ _ fun k n => (e.val _ ((hg _ v).2.2.2 k n).1).symm
    refine ⟨rfl, rfl, rfl, rfl, fun y w => (nw y w).elim (hg.ext e y) (·.1), fun i r' k => (e5 i r' k).trans ?_,
      fun i r' w => let ⟨y, v⟩ := e6 i r' w; ⟨y, sub v⟩, e7, fun y w => (nw y w).elim (fun v => (e8 y v).trans (st y v)) (·.2)⟩
    by_cases w : (i, r') ∈ al'
    · obtain ⟨y, v⟩ := e6 i r' w
      simp only [w, if_true]; exact congrArg some (st _ v)
    · simp only [w, if_false]
  rcases q with (⟨i, g⟩ | ⟨i, r⟩ | ⟨i, r⟩) | (q | j) | (((_ | ⟨i, x⟩) | _ | x) | a') | _
  · simp only [flatM, idealM, simSys, two, wrap, bxH_info, E_map, E_run_map]
    exact E_mono_supp fun r hr => hf _ _ _ (grow _ _ _ (read_supp hr) (fun _ w => w) fun _ w => .inl w)
  · simp only [flatM, idealM, simSys, two, wrap, bxH_opn, E_map]
    split
    · rename_i ok
      simp only [E_run_map]
      refine E_mono_supp fun y hr => hf _ _ _ (grow _ _ _ (readAll_supp hr).1 (fun _ w => by split <;> simp [w]) fun v w => ?_)
      split at w
      · rename_i e
        rcases List.mem_cons.1 w with rfl | w
        · exact .inr ⟨⟨hL _ _ ok.2.2.2, ok.1, ok.2.1, fun g n => ⟨(readAll_supp hr).2 e g n, hN _ _ ok.2.2.2 g n⟩⟩, rfl⟩
        · exact .inl w
      · exact .inl w
    · simp only [Prog.run, E_pure]; exact hf _ _ _ (same _ _)
  · simp only [flatM, idealM, simSys, two, wrap, bxH_get, E_map, Prog.run, E_pure]
    cases k : sum r.lab
    · simp only [Bool.false_eq_true, if_false, e7 i r k]; exact hf _ _ _ (same _ _)
    · simp only [if_true, e5 i r k]; exact hf _ _ _ (same _ _)
  · simp only [flatM, flat, res, idealM, simSys, two, wrap, stepM, E_map, E_vw, step]
    by_cases hm : m = 0
    · simp only [hm, if_true, E_run_fail, E_zero_dist]; exact Rat.le_refl
    simp only [hm, if_false, E_run_bind, vw_log, vw_look]
    have nm : names (mkd sum (⟨c', lg', al'⟩ : BSt Pt Pb L X O)) = names (mkd sum ⟨c', lg', al⟩) := rfl
    have nl : (mkd sum (⟨c', lg', al'⟩ : BSt Pt Pb L X O)).log = (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log := rfl
    have key : (((q.1, q.2.1) ∈ names (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)) ∧ Tst (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a)
          ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O Z.σ) u) q) ∧ Others B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)) q.1 q.2.1) ↔
        ((q.1, q.2.1) ∈ names (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)) ∧
          (if Ad.All B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log q.2.1 then some (q.2.1.fn (c'.val B.x0)) else none) =
          some q.2.2.1 ∧ ∀ t, q.2.2.2 t = q.2.1.fn fun g => u g q.1 t) := by
      rw [and_assoc]
      refine and_congr_right fun hi => ?_
      obtain ⟨y, w⟩ := mem_names.1 hi
      have lg := hg0 _ w
      have ka : keyOf B.cor a0 a q.1 = a q.1 := by simp only [keyOf, show B.cor q.1 = false from lg.2.1, Bool.false_eq_true, if_false]
      have tst : Tst (keyOf B.cor a0 a) (cv B.cor N (keyOf B.cor a0 a) ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O Z.σ) u) q ↔
          ∀ t : Fin lam, q.2.2.2 t = (q.2.1.fn fun g => u g q.1 t) + Mod.smul (-a q.1 t) (q.2.1.fn (c'.val B.x0)) +
            Mod.smul (a q.1 t) q.2.2.1 := forall_congr' fun t => by
        rw [cv_hon (p := ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O Z.σ)) lg lg.2.1, ka]
      rw [tst, all_iff hg0 hi]
      constructor
      · rintro ⟨v, al⟩
        have ey : q.2.2.1 = q.2.1.fn (c'.val B.x0) := Classical.byContradiction fun ne => hb ⟨hm,
          fun e => ne (add_cancel (K := K) (e.trans (add_neg _).symm)), fun t => by
            show _ = q.2.2.2 t + _
            rw [v t, Mod.smul_add, ← Mod.mul_smul, Mod.add_assoc (K := K) (q.2.1.fn _), Mod.add_comm (K := K) (q.2.1.fn _),
              Mod.add_assoc (K := K), add_neg, madd_zero, Mod.add_comm (K := K), show a q.1 t * -1 = -a q.1 t by grind]⟩
        exact ⟨by rw [if_pos al, ey], fun t => by rw [v t, ey, mac_true]⟩
      · rintro ⟨v, w⟩
        by_cases al : Ad.All B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log q.2.1
        · rw [if_pos al] at v; exact ⟨fun t => by rw [← Option.some.inj v, mac_true, w t], al⟩
        · rw [if_neg al] at v; cases v
    simp only [key, nm, nl]
    by_cases ok : (q.1, q.2.1) ∈ names (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)) ∧
        (if Ad.All B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log q.2.1 then some (q.2.1.fn (c'.val B.x0)) else none) = some q.2.2.1 ∧
          ∀ t, q.2.2.2 t = q.2.1.fn fun g => u g q.1 t
    · rw [if_pos ok, if_pos ok]
      have al0 : Ad.All B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log q.2.1 :=
        Classical.byContradiction fun n => by have := ok.2.1; rw [if_neg n] at this; cases this
      have ey : q.2.1.fn (c'.val B.x0) = q.2.2.1 := by have := ok.2.1; rw [if_pos al0] at this; exact Option.some.inj this
      obtain ⟨y, w⟩ := mem_names.1 ok.1
      have as : (⟨c', lg', al'⟩ : BSt Pt Pb L X O).Asked q.1 q.2.1 := ⟨y, ((mem_mkd sum).1 w).1⟩
      rw [Comp.E_ask, vw_allow sum Z _ _ _ _ _ as al0]
      simp only [Prog.run, E_pure]
      refine hf _ _ _ ⟨rfl, rfl, rfl, rfl, hg, fun j r' k => ?_, fun j r' w => ?_, fun j r' k => (e7 j r' k).trans ?_, e8⟩
      · by_cases e : j = q.1
        · subst e; simp only [put_self]
          by_cases e' : q.2.1 = r'
          · subst e'; simp [lookup, ey]
          · have := e5 q.1 r' k
            simp only [lookup, List.find?_cons, e', decide_false, List.mem_cons, Prod.mk.injEq, true_and, Ne.symm e', false_or] at this ⊢
            exact this
        · simp only [put_ne _ _ e, e5 j r' k, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      · rcases List.mem_cons.1 w with e | w
        · cases e; exact as
        · exact e6 j r' w
      · refine ⟨List.mem_cons_of_mem _, fun v => (List.mem_cons.1 v).resolve_left fun e => ?_⟩
        cases e; rw [((mem_mkd sum).1 w).2] at k; cases k
    · rw [if_neg ok, if_neg ok]; simp only [Prog.run, E_pure]; exact hf _ _ _ (same _ _)
  · simp only [flatM, flat, res, idealM, simSys, two, wrap, stepM, E_vw, step, E_map, Prog.run, E_pure]
    by_cases c : B.cor j = true
    · simp only [c, if_true, keyOf, show (fun g => cv B.cor N (keyOf B.cor a0 a) ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O Z.σ) u g j) =
        fun g => u g j from funext fun g => funext fun t => by simp only [cv, off, c, true_or, if_true, madd_zero]]
      exact hf _ _ _ (same _ _)
    · simp only [c, if_false, Bool.false_eq_true]; exact hf _ _ _ (same _ _)
  · simp only [flatM, idealM, simSys, two, wrap, stepM, E_map, E_run_bind, E_run_map, E_mlog, E_pure, names, List.filter_map]
    rw [E_looks' sum Z ⟨c', lg', al'⟩ z' _ fun y w => ?_]
    · exact hf _ _ _ (same _ _)
    obtain ⟨w, k⟩ := List.mem_filter.1 w
    refine ⟨?_, e8 y w⟩
    unfold Shown; rw [if_neg (by simpa using k)]
    exact ⟨y.1, (hg y w).2.2.1, (hg y w).2.1, _, w⟩
  · simp only [flatM, idealM, simSys, two, wrap, stepM, E_map]
    by_cases d : x = opnR K lam x.lab ∧ sum x.lab.lab = false
    · rw [if_pos d, Comp.E_ask, mAd_allow]
      by_cases c : (⟨c', lg', al⟩ : BSt Pt Pb L X O).Asked i x.lab ∧
          ∀ j ∈ x.lab.W, B.cor j = false → (⟨c', lg', al⟩ : BSt Pt Pb L X O).Asked j x.lab
      · rw [if_pos ⟨d, c⟩, if_pos ⟨c.1, c.2, i, c.1.elim fun _ w => ⟨(hg _ w).2.2.1, (hg _ w).2.1⟩⟩]
        simp only [Prog.run, E_pure]
        refine hf _ _ _ ⟨rfl, rfl, rfl, rfl, hg, fun j r' k => (e5 j r' k).trans ?_, fun j r' w => ?_,
          fun j r' k => by simp only [List.mem_cons, e7 j r' k], e8⟩
        · have : (j, r') ≠ (i, x.lab) := fun e => by cases e; rw [d.2] at k; cases k
          simp only [List.mem_cons, this, false_or]
        · rcases List.mem_cons.1 w with e | w
          · cases e; exact c.1
          · exact e6 j r' w
      · rw [if_neg fun w => c w.2, if_neg fun w => c ⟨w.1, w.2.1⟩]
        simp only [Prog.run, E_pure]; exact hf _ _ _ (same _ _)
    · rw [if_neg d, if_neg fun w => d w.1]; simp only [Prog.run, E_pure]; exact hf _ _ _ (same _ _)
  · simp only [flatM, flat, res, idealM, simSys, two, wrap, stepM, E_map, E_vw]
    simp only [step, E_run_map, vw_log, E_pure, names, sums, mkd, List.map_map, Function.comp_def]
    exact hf _ _ _ (same _ _)
  · simp only [flatM, flat, res, idealM, simSys, two, wrap, stepM, E_map, E_vw]
    simp only [step, E_run_map, vw_look, E_pure, asked_iff hg0]
    have nl : (mkd sum (⟨c', lg', al'⟩ : BSt Pt Pb L X O)).log = (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log := rfl
    simp only [nl]
    by_cases c : x = low lam x.r.lab ∧ Ad.All B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log x.r.lab
    · obtain ⟨j, hj, k⟩ := c.2.2
      obtain ⟨y, w⟩ := c.2.1 j hj k
      have := look_val (p := ((m, got, ⟨c', lg', al⟩, z') : FS Pt Pb L X O Z.σ)) (u := u) a0 (hg0 _ w) a
      rw [← c.1] at this
      rw [if_pos c, if_pos c.1, if_pos c.2, show (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).c = c' from rfl, this]
      exact hf _ _ _ (same _ _)
    · rw [if_neg c, show (if x = low lam x.r.lab then (if Ad.All B.cor (mkd sum (⟨c', lg', al⟩ : BSt Pt Pb L X O)).log x.r.lab then
        some (x.r.lab.fn (c'.val B.x0)) else none).map (shown B.cor a0 u x.r.lab) else none) = none from by
          by_cases d : x = low lam x.r.lab
          · rw [if_pos d, if_neg fun e => c ⟨d, e⟩]; rfl
          · rw [if_neg d]]
      exact hf _ _ _ (same _ _)
  · simp only [flatM, flat, res, idealM, simSys, two, wrap, stepM, E_map, E_vw]
    simp only [step, E_run_map, vw_src, E_call]
    exact E_mono _ fun r => hf _ _ _ (same _ _)
  · simp only [flatM, flat, res, idealM, simSys, two, wrap, stepM, E_map, E_vw]
    simp only [step, E_run_map, vw_log, E_pure, names, mkd]
    exact hf _ _ _ (same _ _)

end Frm.Mac.Vs
