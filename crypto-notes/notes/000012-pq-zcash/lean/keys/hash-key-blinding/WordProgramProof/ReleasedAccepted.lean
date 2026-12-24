import WordProgramProof.CallsToTree
/-! A released row is accepted on the calls of its run. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
set_option maxRecDepth 20000
namespace TowerProofs.SlotPrograms
open FamilyFormats hiding lanes
open PT ReferenceVerifier ReferenceVerifier.GeneratorTree
open TowerProofs.KeccakPrograms (e lanes HI iop)
open LedgerRules.ChainCircuits (W4 encW tagCv)
open LedgerRules.Safe (rowRel)
attribute [local irreducible] instFintypeQ
variable {π : Par} {α β : Type} {s : Sh} {P : Prog}
def EvL (s : Sh) (m : GK α) (L : List ℕ) : Prop := ∀ n, ∃ q, Qs s q ∧ (m n).2.2.1 = evL L n.2 ++ q
theorem EvL.step (L) {b l} {f : _ → GK α} (h : ∀ y, EvL s (f y) l) : EvL s (s0.step (2 * L) b >>= f) (L :: l) := fun n => by
  obtain ⟨a, -⟩ := step_go (π := ⟨false, 0, ∅, 0⟩) (u := fun _ => none) (ρ := 0) (sd := 0) (j := 0) (γ := Unit) (2 * L) b n
  exact (h _ _).imp fun q => .imp_right fun x => (congrArg₂ (· ++ ·) a.1 (a.2 ▸ x)).trans (List.append_assoc ..).symm
theorem EvL.rnds (L) {b st l} {f : _ → GK α} (h : ∀ y, EvL s (f y) l) : ∀ n rs v, EvL s (rnds (2 * L) b st n rs v >>= f) (.replicate n L ++ l)
  | 0, _, _ => h _
  | n + 1, _, _ => by rw [SlotPrograms.rnds, LawfulMonad.bind_assoc]; exact .step L fun _ => EvL.rnds L h n _ _
theorem EvL.qry {z} : ∀ t i {f : List LV → GK α}, i + t ≤ s.t → (∀ W n, (f W n).2.2.1 = []) → EvL s ((List.range' i t).mapM (s.qE z) >>= f) []
  | 0, _, _, _, h => fun _ => ⟨[], nofun, h _ _⟩
  | t + 1, i, f, b, h => by
    rw [List.range'_succ, List.mapM_cons]; simp only [LawfulMonad.bind_assoc, pure_bind]; intro n
    obtain ⟨q, x, y⟩ := EvL.qry (z := z) t (i + 1) (f := fun W => f (vars n.1 20 :: W)) (by omega) (fun _ => h _) (n.1 + 20, n.2 + 0)
    exact ⟨_ :: q, List.forall_mem_cons.2 ⟨⟨i, by omega, _, rfl⟩, x⟩, congrArg _ y⟩
attribute [local irreducible] NL.step rnds Prog.kT gT eT Prog.pubT Sh.last in
theorem body_ev : ∃ A q, Qs s q ∧ (s.body P (16, s.ncap)).2.2.1 = List.map .seed A ++ (evL s.sched s.ncap ++ q) := by
  obtain ⟨a, -⟩ := seed_go (π := ⟨false, 0, ∅, 0⟩) (u := fun _ => none) (ρ := 0) (sd := 0) (l := []) (p := .ret ()) ((s.r + 5) / 5) 0 (16, s.ncap)
  have : ∀ sw, EvL s (s0.step (2 * (s.K0 + s.r)) (3 + s.x) >>= s.rest P (vars 0 12) sw) s.sched := fun sw => .step _ fun _ => by
    simp only [Sh.rest, Sh.mid, LawfulMonad.bind_assoc, pure_bind]
    exact .rnds 2 (fun _ => .rnds 2 (fun _ => .step 2 fun _ => .rnds 2 (fun _ => .rnds 1 (fun _ => .rnds 2 (fun _ => .step 3 fun _ => .step _ fun _ => .qry _ _ (by omega) fun _ _ => rfl) _ _ _) _ _ _) _ _ _) _ _ _) _ _ _
  obtain ⟨q, x, y⟩ := this _ (s.sw (16, s.ncap)).2.1
  exact ⟨_, q, x, congrArg₂ (· ++ ·) (a.1.trans (List.map_map ..).symm) (y.trans (congrArg (evL _ · ++ q) a.2))⟩
theorem _root_.TowerProofs.FamilyFormats.Ex.fin {B} {N : KFm π} {f} {p : IOP _ _ _ α} {st zs rts a} {k : α → IOP _ _ _ β} {b} (x : Ex B N f p st zs rts a) (h : k a = .ret b) : Ex B N f (p.bind k) st zs rts b := by
  induction x with
  | ret => rw [IOP.bind, h]; exact .ret
  | free m _ ih => exact .free m (ih h)
  | read a b c d _ ih => exact .read a b c d (ih h)
  | step a b c d _ ih => exact .step a b c (by rw [d]; split <;> rfl) fun y g => ih y g h
theorem flat4 (g : ℕ → Rows.D) : ∀ n i k, k < n → ∀ a < 4, ((List.range' i n).flatMap fun j => (g j).l).getD (4 * k + a) 0 = (g (i + k)).l.getD a 0
  | _ + 1, _, 0, _, a, _ => by interval_cases a <;> rfl
  | n + 1, i, k + 1, l, a, b => by rw [show 4 * (k + 1) + a = 4 * k + a + 4 by omega, add_comm k, ← add_assoc]; exact flat4 g n (i + 1) k (by omega) a b
attribute [local irreducible] Sh.body Fr.gp in
/-- any prover whose messages V takes: if its run on the real calls releases, the verifier's tree runs on these calls -/
theorem co_ex {ω D} {N : KFm π} {fm u h x} {col : ℕ → List W} {M : Ms (C0 π s x)} (k : π.kf = false ∧ π.J = 63 ∧ π.hd = 4) (n : N.ncap fm = s.ncap ∧ ∀ i, N.ix fm i = i ∧ N.hh fm i = s.d / 2 ∧ N.nb fm i = 0) (lw : Law π D)
    (p : P.ok = true) (o : s.ok P = true) (t : Ok ((s.evs P).drop (s.ncap + 1)) 16 = true) (hd : s.hd = 4) (lu : u.length = 16 ∧ ∀ i < 12, x i = u.getD i 0) (cl : ∀ i, (col i).length = 20)
    (hc : ∀ i : Fin _, D ((ro π).ans ω (pnt (col i) 2 i)) ∧ h i = ω (.inl (pnt (col i) 2 i))) (a : Acc enc (some <| col ·) ((F0 π s P x).gp M) (.coin 0 fun c => (C0 π s x).V (F0 π s P x).front ((C0 π s x).seed c))) :
    let c := coR s (N.cid fm) u h; let r := (c [] default).bind (plO c ((F0 π s P x).gp M) []); In ω D r → r.run ((ro π).ans ω) ≠ none →
    ∃ z, Ex (prim π D) N fm (treeK s.ncap (s.evs P) 0 (s.cks P)) (some (N.cid fm)) [] [] z ∧ z.2.take 16 = u.map e := by
  intro c r i y
  obtain ⟨kf, J, h4⟩ := k; have b := (Sh.el o).1; obtain ⟨q, eq, sh⟩ := gp_shp (P := P) x M; obtain ⟨A, Q', qs, ev⟩ := body_ev (s := s) (P := P); obtain ⟨s1, s2⟩ := sched_le o
  rw [eq] at a; cases a with | coin a =>
  simp only [r, eq, in_bind, run_bnd, plO, show c [] default = _ from if_pos rfl, askN_eq, OP.run] at i y
  obtain ⟨⟨i1, i2, i3, -⟩, i4⟩ := i
  have lv := lev_ok (col := col) kf ⟨by omega, by omega⟩ (fun i l => ?_) _ (by omega) i1
  swap
  · have z : pt3 (col i) 2 0 i = pnt (col i) 2 i := congrArg _ (Nat.mod_eq_of_lt (by omega)); have g := z ▸ pt3_tag kf (col i) (show 2 < 256 by omega) 0 i
    have := Cn.first (i := i) (z ▸ pt3_wf kf (by omega) (cl i).le 0 i) (by rw [FamilyFormats.cl, g.1, g.2.1 (by omega), g.2.2, Nat.mod_eq_of_lt (by omega)]; rfl) (has (g.1.trans_ne (by omega)) (hc ⟨i, l⟩).1).1
    rw [dig, if_neg (by simp [kf])] at this; rw [dif_pos l, (hc ⟨i, l⟩).2]; refine .col this ?_
    rw [FamilyFormats.words, List.flatMap_singleton, if_pos (g.2.1 (by omega)), TL, kf]; exact (pnt_rd (cl i) 2 i).symm
  generalize (lev s _ _).run _ = g at *
  generalize hw : u ++ List.flatMap _ _ = w at *
  have cf : 2 ^ s.cf ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by unfold Sh.cf; omega); have := Nat.mul_le_mul_left s.t cf; have : s.K0 = s.t + 1 + s.m := rfl
  have l0 : w.length = s.nc := by simp [← hw, lu.1, Rows.D.l, Sh.nc, hd]; omega
  have nc : s.nc = 16 + 4 * (s.t * 2 ^ s.cf) ∧ s.ncap = (s.nc + 15) / 16 := ⟨by rw [Sh.nc, hd]; omega, rfl⟩
  have tk : (w.map e).take 16 = u.map e := by rw [← hw, List.map_append, List.take_left' (by simp [lu.1])]
  rw [Sh.evs, List.drop_append, List.drop_of_length_le (by simp [Sh.caps]), List.length_map, Sh.caps, List.length_map, List.length_range, Nat.add_sub_cancel_left, ev] at t
  obtain ⟨z, e1, e2⟩ := cap_go (N := N) (fm := fm) (l := .stm 16 :: (s.body P (16, s.ncap)).2.2.1) (Ψ := fun z => z.2.take 16 = u.map e ∧ Holds (fun _ _ => 0) (z.2.getD · 0) (s.cks P)) kf (by omega) lw (by omega) (s.ncap - 1) _ []
    (by simp; omega) nofun i2 (askL_in _ i3 0 (by simp)) fun rt l1 l2 => by
      rw [List.length_nil, iop, if_neg (by simp; omega), tk]
      generalize hv : (#[] : Array Q) ++ u.map e = v
      have vl : v.toList = u.map e := by simp [← hv]
      have vs : v.size = 16 := by rw [← Array.length_toList, vl, List.length_map, lu.1]
      generalize OP.run _ (absorb w 0 _ _ _ _) = c0 at i4 y ⊢
      obtain ⟨z, x1, ⟨_, rfl⟩, x3⟩ := seeds_go (D := D) (N := N) (fm := fm) (cap := w.map e) (sd := c0.2) (rt := rt) (zs := rt) (d := d4 c0.1 0) (u := (some <| col ·)) (p := (C0 π s x).V (F0 π s P x).front ((C0 π s x).seed c0)) A v 0 (vs ▸ t) fun v' o' => by
        rw [← n.1, ← l1] at o' ⊢
        refine (sched_go kf n.1 (fun v _ _ => qry_go cl (fun i l => ?_) _ v qs) (sh _) [] _ v' rt s1 ⟨rfl, l1.trans n.1, by omega⟩ o' i4 y).mono fun ρ x => x _ (a _)
        obtain ⟨m1, m2⟩ := lv i l
        rw [show s.d - 2 * (s.d / 2) = s.cf by unfold Sh.cf; omega] at m1
        simp only [KFm.tq, KFm.tp, n.2 i, ns, kf, h4, Bool.false_eq_true, if_false]
        generalize i / 4 ^ (s.d / 2) = j at m1 m2
        obtain ⟨c, k, m⟩ := l2 ((j + 4) / 4) (by omega)
        have : ∀ a < 4, ln (stp c w ((j + 4) / 4) ((j + 4) / 4) k) (4 * (1 + (j + 4) % 4) + a) = (g j).l.getD a 0 := fun a l => by
          rw [stp, ln_pt _ _ _ _ (by omega), show 4 * (1 + (j + 4) % 4) + a = 4 * (j % 4) + a + 4 by omega, ← zero_add j, ← flat4 g _ 0 j m1 a l, zero_add, ← List.range_eq_range']
          show List.getD (List.take _ _) _ _ = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop, ← hw, List.getElem?_append_right (by omega), show 16 * ((j + 4) / 4) + (4 * (j % 4) + a) - u.length = 4 * j + a by omega]; rfl
        refine ⟨_, m, (pt3_tag kf _ (by omega) ..).1, ?_⟩
        rw [d4, this 1 (by omega), this 2 (by omega), this 3 (by omega), ← add_zero (4 * _), this 0 (by omega)]; exact m2
      rw [← ev] at x1 x3
      exact ⟨_, x1, vl ▸ List.take_left' (by simp [vs]), body_go (fun i l => by rw [List.getD_append _ _ _ _ (by simp; omega), vl, lu.2 i l]; exact KeccakPrograms.ge ..) J p o _ (vs ▸ x3 _ fun _ _ => rfl)⟩
  refine ⟨z, .fin ?_ (if_pos ⟨[], rfl, by simpa using e2.2⟩), e2.1⟩
  have := e1 default
  rw [show s.ncap - 1 + 1 = s.ncap by omega, l0, n.1, List.length_nil, ← List.range_eq_range'] at this
  rw [Sh.evs, Sh.caps, List.map_map]; exact this
attribute [local irreducible] Sh.body exR Prog.ok Sh.ok Prog.check Prog.full ReferenceVerifier.GeneratorTree.Ok Fr.gp Fr.colH Fr.hon Fr.mask coR askL Sh.evs Sh.cks treeK
/-- a device whose public calls are coR -/
theorem Dev.passes {Key Tk Rq M cid P'} {d : Dev ⟨false, 63, {cid}, s.hd⟩ s P' Key Tk Rq M} {a r u} (p : P.ok = true) (o : s.ok P = true) (z : s.hz P = true) (t : Ok ((s.evs P).drop (s.ncap + 1)) 16 = true) (hd : s.hd = 4 ∧ 2 ≤ s.d)
    (w : d.wp r = P) (c : d.co (d.F a) r = coR s cid u) (lu : u.length = 16 ∧ ∀ i < 12, d.x (d.F a) r i = u.getD i 0) (h : P.Holds (d.y a r) fun n => d.x (d.F a) r (4 + n)) (ω k)
    (y : ((d.sgn.run a r k).run ((ro _).ans ω)).1 ≠ none) : ∃ z, (rxOf s P cid).On ((ro _).log ω (d.sgn.run a r k) ∅) u z := by
  have i := in_log (ω := ω) (d.sgn.run a r k) ∅; have lw := lawF _ (Ideal.log_gr _ ω (d.sgn.run a r k) ∅ nofun); have b := (Sh.el o).1
  generalize hD : (ro _).log ω (d.sgn.run a r k) ∅ = D at i lw; erw [hD]; clear hD
  rw [Sgn.run, in_bind, in_bind] at i; rw [Sgn.run, run_bnd, run_bnd] at y
  generalize OP.run _ (askL (Sgn.mp _ _ _) _) = g at i y
  have e1 := fun j => (askL_ok ω (p := d.sgn.cp a r g) (fun j => (pnt_tag rfl _ (by omega) (by have : j.1 < s.t * 2 ^ s.d := j.2; omega)).1.trans_ne (by omega)) _).1 j (mem_toList.2 (mem_univ _))
  have e2 := fun j => askL_in _ i.2.1 j (mem_toList.2 (mem_univ _)); replace i := i.2.2
  generalize OP.run _ (askL (Sgn.cp _ _ _ _) _) = f at i y e1
  subst w; simp only [sgn, Dev.tree, Dev.hd, c] at i y e1 e2
  rw [run_bnd] at y
  obtain ⟨z, x, w⟩ := co_ex (ω := ω) (N := (rwOf s (d.wp r) cid).N) (fm := ()) ⟨rfl, rfl, hd.1⟩ ⟨rfl, fun _ => ⟨rfl, show s.d / 2 - 1 + 1 = _ by omega, rfl⟩⟩ lw p o t hd.1 lu (fun _ => by simp [colB]) (fun j => by exact ⟨e2 j, e1 j⟩) (row_complete p o z _ h (d.dec g)) (in_bind.1 i).1 y
  exact (x.acc (by norm_num) lw).elim fun tr c => ⟨(tr, z), c, w⟩
/-- RELEASED => ACCEPTED: the verifier's tree accepts s, c, c', rw on the calls of the run -/
theorem released {net chid n cid} (t : okZ s P net chid n = true) (hd : s.hd = 4 ∧ 2 ≤ s.d) (ω a r k) : let R := rxOf s P cid; let κ := signerE R.κ s P n cid; let p := (devE net chid n κ.dec κ.co).sgn.run a r k
    (p.run ((ro R.κ).ans ω)).1 ≠ none → ∃ z, R.On ((ro R.κ).log ω p ∅) (pubE (tkD net chid a) r) z := by
  simp only [okZ, Bool.and_eq_true, decide_eq_true_eq] at t
  have h := Prog.trace_holds t.2.1.2 (dW a.1) (dW a.2) r.al r.c
  rw [show step _ _ _ = _ from (rowRel (a := (dW a.1, dW a.2))).1 rfl] at h
  exact Dev.passes t.1.1.1.1 t.1.1.1.2 t.2.1.1 t.1.1.2 hd rfl rfl ⟨rfl, fun i l => by interval_cases i <;> rfl⟩
    (by simpa only [devE, signerE, show ∀ j, ¬ 4 + j < 4 from fun _ => by omega, if_false, Nat.add_sub_cancel_left, show ∀ x, dW (wD x) = x from fun _ => rfl] using h) ω k
#print axioms released
end TowerProofs.SlotPrograms
