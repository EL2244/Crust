import Model.PB.RrSimple
import Model.PB.TrTrue
import Model.PB.AlgKey
/-! A guess that hits, for shares that agree with t, gives the simulator the key. -/
namespace E2E.PB.Alg
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
open Sig.Assemble (toq ofInts coef matVec)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Sig.sumTo tab

theorem tOf_congr2 (A : Mat) {x y : Nat → Int} (h : ∀ n, n < 2048 → x n = y n) : tOf A x = tOf A y :=
  tab_congr fun n hn => by
    rw [abar_congr _ (x := polysQ x) (y := polysQ y) (r := n / 256) (fun i hi => polysQ_congr fun j hj => h _ (by omega)) (by omega)]
theorem complete_eq (E : Env) (k : Key) {s s1 : Nat → Int} (hs : Short s) (ht : k.t = tOf (E.xa k.ρ) s)
    (h1 : ∀ n, n < 1024 → s1 n = s n) (n : Nat) (hn : n < 2048) : complete E k s1 n = s n := by
  unfold complete
  split
  · exact h1 n ‹_›
  · have e1 : polyQ (k.t.getD · 0) 0 ((n - 1024) / 256) = abar (E.xa k.ρ) (polysQ s) ((n - 1024) / 256) :=
      Sig.NP.ext_coeff fun j hj => by
        rw [polyQ, Sig.NP.coeff_ofCoeffs _ hj, ht, tOf, tab_getD, if_pos (by omega),
          show (0 + 256 * ((n - 1024) / 256) + j) / 256 = (n - 1024) / 256 by omega,
          show (0 + 256 * ((n - 1024) / 256) + j) % 256 = j by omega]
    have e2 : matVec (E.xa k.ρ) (polysQ s1) ((n - 1024) / 256) = matVec (E.xa k.ρ) (polysQ s) ((n - 1024) / 256) :=
      Sig.sumTo_congr fun l hl => by
        rw [show polysQ s1 l = polysQ s l from polysQ_congr fun j hj => h1 _ (by omega)]
    rw [e1, e2, abar, show ∀ a b : Sig.Assemble.Rq, a + b - a = b from fun _ _ => by grind, polysQ,
      Sig.Assemble.coef_ofInts _ (by omega), show 256 * (4 + (n - 1024) / 256) + (n - 1024) % 256 = n by omega]
    have := hs n hn
    unfold Sig.cmod; split <;> omega
theorem div_cancel2 {F : Type} [Field F] {a b l : F} (h : l ≠ 0) : (a + b * l - a) / l = b := by grind
theorem getD_take2 {α : Type} {a b : List α} {m : Nat} (h : a.take m = b.take m) (z : α) {n : Nat} (hn : n < m) :
    a.getD n z = b.getD n z := by
  have := congrArg (·[n]?) h
  simp only [List.getElem?_take, hn, if_true] at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, this]
theorem hit_candidate (E : Env) {k : FKey} (hs : Short k.s) {k' : Key} (ht : k'.t = tOf (E.xa k'.ρ) k.s) {C : List Id} {i : Id}
    (hl : ell ptP C (ptP i) ≠ 0 ∧ ell ptQ C (ptQ i) ≠ 0) {u g : Vec} (hu : u.Len (2176, 1024))
    (hit : Hit2 (u.plus (hk k).vec C i) g) :
    ∃ x ∈ candidates E k' C i u g, Short x ∧ tOf (E.xa k'.ρ) x = k'.t := by
  have fin : ∀ s1 : Nat → Int, (∀ n, n < 1024 → s1 n = k.s n) →
      Short (complete E k' s1) ∧ tOf (E.xa k'.ρ) (complete E k' s1) = k'.t := fun s1 h1 =>
    have e := complete_eq E k' hs ht h1
    ⟨fun n hn => by rw [e n hn]; exact hs n hn, (tOf_congr2 _ e).trans ht.symm⟩
  have pl := (plus_sec' hu k C i).1
  rcases hit with hit | hit
  · refine ⟨_, List.mem_cons_self, fin _ fun n hn => ?_⟩
    have e : (u.plus (hk k).vec C i).p.getD n 0 = u.p.getD n 0 + (hk k).p n * ell ptP C (ptP i) := congrArg (·.p n) pl
    rw [getD_take2 hit 0 hn, e, div_cancel2 hl.1]
    simp only [hk]
    rw [if_pos (by omega), cenP, valP_cast]
    have := hs n (by omega)
    unfold Sig.cmod; split <;> omega
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fin _ fun n hn => ?_⟩
    have e : (u.plus (hk k).vec C i).q.getD n 0 = u.q.getD n 0 + (hk k).q n * ell ptQ C (ptQ i) := congrArg (·.q n) pl
    rw [hit, e, div_cancel2 hl.2]
    simp only [hk]
    rw [if_pos hn, valQ_cast]
    have := hs n (by omega)
    unfold Sig.cmod; split <;> omega
theorem short_cast {a b : Int} (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) (e : (a : FP) = (b : FP)) : a = b := by
  have := congrArg (fun z : FP => ((z.val : Nat) : Int)) e
  simp only [valP_cast] at this
  omega
end E2E.PB.Alg

namespace E2E.PB.Rr
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog
attribute [local instance] Semiring.natCast Ring.intCast
variable {E : Env} {cap : Caps} {k : FKey} {j : Nat}

theorem cStore_len {R : Par} (ok : R.Ok) : R.cStore.length ≤ (if R.kind = .reshare then R.f' else R.f) := by
  unfold Par.cStore; split
  · exact (ok.N_ok ‹_›).2.2.2.2
  · exact ok.S_cor
/-- The true shares of the parties L have the value s. -/
theorem true_fit {h : VH} {g : G2} (I : Inv E cap k j (h, g)) {m i p k' d R} (hm : m ∈ g.s.lin) (hs : h.Stored m i p k' d)
    (hR : h.pars[m]? = some R) {L : List Id} (hL : ∀ a ∈ L, a.val < 128 ∧ ∃ j', j'.val % 128 = a.val ∧ h.Stored m j' (p.1, Fin.ofNat 128 a.val) k' d)
    {n : Nat} (hn : n < 2048) : Fit ptP (if R.kind = .reshare then R.f' else R.f) L
      (fun a => (g.disk k (p.1, Fin.ofNat 128 a.val)).p.getD n 0) (k.s n : FP) := by
  obtain ⟨fam, a, fa, z, all⟩ := Tr.store_fam I hm hs hR
  have ok := I.1.ok R (List.mem_of_getElem? hR)
  have F := Tr.FitS.move (Tr.FitS.add fa (Tr.fitS_at (cStore_len ok) _ (hk k))) (H := L)
    (o' := fun a => (g.disk k (p.1, Fin.ofNat 128 a.val)).sec) fun b hb => by
      obtain ⟨lt, j', e, s'⟩ := hL b hb
      obtain ⟨mem, ds⟩ := all j' _ k' s'
      obtain ⟨R', r', ow, dv⟩ := I.1.store m j' _ k' d s'
      rw [hR] at r'; cases r'
      refine ⟨j', mem, by omega, ?_⟩
      unfold G2.disk
      rw [if_pos ((I.1.disks _).2 ⟨m, j', k', d, s', hm⟩), (plus_sec (by rw [dv]; exact stored_len _ _ _) k _ _).1, ds, ow]
  have := F.1 n
  have e : (a.add (hk k)).p n = (k.s n : FP) := by
    show a.p n + (hk k).p n = _
    rw [z n]; simp only [hk]; rw [if_pos hn]; grind
  rw [e] at this; exact this

theorem signZero_const (k' : Key) (x msgs τ) (c : Rat) : ex (signZero E k' x msgs) τ (fun _ _ => c) = c := by
  unfold signZero muProg askH
  simp only [ex_bind, ex_map, ex_ask, ex_ret, lz_const]

theorem rr_guess (hZ : StmtZ) (hks : Short k.s) (n p x) : StepB E cap k j (.guess n p x) := by
  intro ⟨h, ⟨gs, w, d', xk, lt⟩⟩ ⟨s, ps⟩ τ f f' I L hl C
  have e : gs = coreOf s := L.core
  subst e
  obtain ⟨H, H0, H1, H2⟩ := C.halt
  rw [ex_coreF]
  unfold core2
  dsimp only
  rw [ex_ret]
  have st := fun b => H1 (.bit b) ((VQ.guess n p x, VA.bit b) :: h, ⟨coreOf s, w, d', xk, lt⟩) τ
    (stuck_left _ (.inl ⟨_, List.mem_cons_self, trivial⟩))
  have nn := exF_nonneg (E := E) (cap := cap) (k := k) (sim E j s (.guess n p x)) ps τ fun r ps τ' => C.nn (r.1, (r.2, ps)) τ'
  by_cases c : (VH.firsts h .keygen)[j]? = some n ∧ x.Ok E (G2.disk k ⟨coreOf s, w, d', xk, lt⟩) p
  · obtain ⟨m, i, k', d, hs, hr, more⟩ := hl.2.2.2
    obtain ⟨ne, hh, hit, y, ys, yt, yf⟩ := c.2
    obtain ⟨ek, R1, hR1, ef, len, nd, hL⟩ := more ne
    have hm : m ∈ s.lin := (I.1.lin m).2 ⟨n, c.1, hr⟩
    have hd : p ∈ s.disks := (I.1.disks p).2 ⟨m, i, k', d, hs, hm⟩
    obtain ⟨R, hR, ho, hv⟩ := I.1.store m i p k' d hs
    have eR : R1 = R := Option.some.inj (hR1.symm.trans hR)
    subst eR
    have ho : s.own p = (R1.cStore, i) := ho
    have hv : s.v.disk p = _ := hv
    have Rok := I.1.ok R1 (List.mem_of_getElem? hR)
    obtain ⟨cs, hpass⟩ := stored_passed I.1.legal hs
    obtain ⟨ω, t, fx, hrun⟩ := Tr.run_of_par I.1 hR
    have hi := Tr.mem_hon.1 (Tr.passed_hon I.1 hrun hpass)
    have ey : ∀ u, u < 2048 → y u = k.s u := fun u hu => Alg.short_cast (ys u hu) (hks u hu)
      (Fit.unique (placePt_distinct (lt_P_q (Nat.le_refl 256)).1 nd (.inl fun a ha => (hL a ha).1)) len (yf u hu)
        (ef ▸ true_fit I hm hs hR hL hu))
    obtain ⟨y0, -, e0, ke⟩ := key_te I L (I.2.key m hm i p k' d hs).1
    have ht : x.k.t = tOf (E.xa x.k.ρ) k.s := yt.symm.trans (Alg.tOf_congr2 _ ey)
    unfold G2.disk at hit
    rw [if_pos (show p ∈ (coreOf s).disks from hd)] at hit
    have hit : Hit2 ((s.v.disk p).plus (hk k).vec (s.own p).1 (s.own p).2) x.v := hit
    obtain ⟨z0, hy, py⟩ := Alg.hit_candidate E hks ht (C := (s.own p).1) (i := (s.own p).2) (by rw [ho]; exact ell_ne Rok hi.1 hi.2)
      (by rw [hv]; exact stored_len _ _ _) hit
    refine Rat.le_trans (st _) ?_
    unfold sim
    rw [if_neg (sim_live L.out)]
    dsimp only
    split
    · rename_i z hz
      have pz := List.find?_some hz
      rw [decide_eq_true_eq] at pz
      rw [exF_map, exF_liftH, decide_eq_true c.2]
      refine Rat.le_trans (mul_le_self (H0 _) (won_le _ _)) ?_
      rw [← signZero_const (E := E) x.k z s.msgs τ (H (.bit true))]
      refine ex_mono _ _ fun r hr => ?_
      obtain ⟨z1, z2⟩ := hZ E _ z s.msgs τ pz.1 pz.2 hh r hr
      rw [H2 _ _ _ (stuck_right ps rfl)]
      have nm : r.1.1 ∉ ps.msgs := by rw [show ps.msgs = s.msgs from L.sg]; exact z1
      have e : winF E k ({ s with out := some r.1 }, ps) r.2 = ((verifyProg E (k.key E y0.1) r.1.1 r.1.2).run lz r.2).Pr (·.1) := by
        unfold winF; simp only [ke, nm, if_false]
      show _ ≤ H (.bit true) * winF E k ({ s with out := some r.1 }, ps) r.2
      rw [e, ← e0, ← ek]
      have z3 : ((verifyProg E x.k r.1.1 r.1.2).run lz r.2).Pr (·.1) = 1 := z2
      rw [z3]; simp
    · rename_i hz
      exact absurd (decide_eq_true py) (List.find?_eq_none.1 hz z0 hy)
  · refine Rat.le_trans (st _) (Rat.le_trans ?_ nn)
    rw [won_zero]
    · simp
    · by_cases c2 : x.Ok E (G2.disk k ⟨coreOf s, w, d', xk, lt⟩) p
      · rw [decide_eq_true c2]; exact fun w => c ⟨w, c2⟩
      · rw [decide_eq_false c2]; exact fun w => w
end E2E.PB.Rr
