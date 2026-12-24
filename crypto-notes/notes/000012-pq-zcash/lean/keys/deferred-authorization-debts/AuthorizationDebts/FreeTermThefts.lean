import AuthorizationDebts.AcceptedObjectItemsAuthority
import LedgerRules.DesignLaws
/-! On free terms (no collision exists): honest runs, and a theft for each deleted check. Kernel-checked. -/
namespace LedgerRules.RecursiveRows.WideDebts.FreeTermModel
open LedgerRules.ChainCircuits LedgerRules.Safe List LedgerRules.RecursiveRows.RecursiveSoundness
inductive Tm | n (k : Int) | p (a b : Tm) deriving DecidableEq
open Tm
def enc : List Tm → Tm | [] => n 0 | a :: l => p a (enc l)
def o : Ops Tm := ⟨fun t l => p (n t) (enc l), n, fun _ _ => false⟩
theorem enc_inj : ∀ a b, enc a = enc b → a = b
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: a, _ :: b, h => by simp only [enc, p.injEq] at h; rw [h.1, enc_inj a b h.2]
theorem H_inj {s t a b} (h : o.H s a = o.H t b) : s = t ∧ a = b := by simp only [o, p.injEq, n.injEq, Int.natCast_inj] at h; exact ⟨h.1, enc_inj _ _ h.2⟩
theorem nc (D) : NC o.H (zero o) D := ⟨fun _ _ _ _ h => Prod.ext (H_inj h).1 (H_inj h).2, fun _ _ h => by cases h⟩
theorem nj : ChainCircuits.NumInj o := fun _ _ _ _ h => by simpa only [o, n.injEq, Int.natCast_inj] using h
/-- the dials of Par.stdFour; check k deleted (0: none) -/
def Pn (k : Nat) : Par := { Par.stdFour with off := fun c => k != 0 && c == .slot (143 + k) }
theorem p0_ok : (Pn 0).Ok := stdFour_ok
def Hs : Hist := hGap Par.stdFour false 4
def z : Tm := n 0
/-- 2 of 3: place 0 kind W (honest), 1 kind W (hostile), 2 kind H (honest) -/
def pol : Pol Tm := ⟨2, [(n 11, some (n 12), n 13), (n 21, some (n 22), n 23), (n 31, none, n 33)], n 5, fun _ => true⟩
def au := (pol.quo o).au o 2 1
def kr := ChainCircuits.root o DomainTagNumber.kn 2 ((pol.quo o).lv o)
def pth (i : Nat) := pathOf o DomainTagNumber.kn 2 ((pol.quo o).lv o) i
/-! a one-cell body: the account's note of value 5 is spent, fee 1, change 4 -/
def pos (b : Bool) : Pos Tm U Bool := ⟨b, b, false, 5, owOf (val o) au (n 43), n 51, n 52, n 53, n 54, replicate 57 (false, z), ⟨[], [], [], []⟩⟩
def cm := (pos true).cm (val o) (Pn 0) z
def v0 : VWit Tm U Bool := ⟨0, (val o).climb DomainTagNumber.nd cm (pos true).path, z, z, n 41, o.H DomainTagNumber.r [n 55, cm], n 55, cm, true, false, 0, pos true :: replicate 3 (pos false), ⟨z, z, z, 0, 0, false⟩, n 56, 5, 5,
  (Hs.build o [] []).getD []⟩
def anc := ancOf (val o) (Pn 0) 0 v0.rt z z
def y0 : Body Tm := ⟨⟨1, [z], 0, 1, 0, 0, z, []⟩, 0, [((pos true).g0 (val o) (Pn 0) Hs z 0, (pos true).g1 (val o) (Pn 0) Hs z 0)], 1, z⟩
def lnk := v0.link (val o) (Pn 0) (y0.vpub o (Pn 0) anc 0)
def body : Body Tm := { y0 with As := [lnk.cell (val o) (Pn 0)], cmF := cmOf (val o) (n 56) (lnk.cell (val o) (Pn 0)) 4 }
def vW := { v0 with prev := lnk }
def vP := body.vpub o (Pn 0) anc 0
def sW : SWit Tm U Bool := ⟨au, n 41, lnk.rest (val o) (Pn 0), replicate 4 (n 43), 0, 1, []⟩
def sP := body.spub o (Pn 0) 0
def S := itemS (val o) sP
def msg := sW.msg (val o) (Pn 0) sP
def old := msgOf (val o) (Pn 0) (n 46) 0 1      -- a message of another txid, which place 0 signed
def tau (m : Tm) := o.H 1057 [o.H 1053 [n 15, m], body.m o (Pn 0)]      -- the word f
def kw (m kd : Tm) := o.H 1051 [tau m, kd]
/-- the thief signs by hash under 21, has links on both exports (kd 14 on ak 12, 24 on 22), rows under 24, and place 0's row on old; s = 70 signed 0 -/
def Xt : Box Tm := ⟨fun k m => k == n 21 || k == n 70 && m == z, fun a k => a == n 12 && k == n 14 || a == n 22 && k == n 24, fun t k => k == n 24 || k == n 14 && t == tau old, (· == n 70), false⟩
/-- places 0 and 2 approve msg; 21 is only the filler on 0; s = 70 signs -/
def Xh : Box Tm := ⟨fun k m => k == n 21 && m == z || k == n 31 && m == msg || k == n 70, fun a k => a == n 12 && k == n 14 || a == n 22 && k == n 24, fun t k => k == n 24 || k == n 14 && t == tau msg, (· == n 70), false⟩
def hc0 : Cs Tm := (1051, [tau msg, n 14]) :: pol.calls o 2 1
theorem not_auth {D} (h : hc0 ⊆ D) : ¬ Auth o 2 1 Xt D (Xt.rr · ·) (au, msg) := fun a => by
  obtain ⟨s, nd, -, l, g⟩ := a pol (cons_subset.1 h).2 rfl
  have : ∀ i ∈ s, i = 1 := fun i m => by
    obtain ⟨x, e, q⟩ := g i m; replace q := q rfl
    match i, e with
    | 1, _ => rfl
    | 0, e | 2, e =>
      cases e; obtain q | ⟨_, kd, s, _, e, q, -, r⟩ := q
      · exact absurd q (by decide +kernel)
      cases e <;> simp only [Xt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, true_and, n.injEq, Int.reduceEq, false_and, or_false] at q r
      all_goals subst q; simp only [n.injEq, Int.reduceEq, false_or, true_and] at r; exact absurd (cons.inj (cons.inj (H_inj (cons.inj (H_inj r).2).1).2).2).1 (by decide +kernel)
    | _ + 3, e => cases e
  match s, nd, l, this with
  | a :: b :: _, nd, _, t => exact (nodup_cons.1 nd).1 (by rw [t a (.head _), ← t b (.tail _ (.head _))]; exact .head _)
  | [_], _, l, _ | [], _, l, _ => exact absurd (show 2 ≤ _ from l) (by simp)
/-! step makers; every anchor is 0 -/
def I (t : Tm) := it o t z
def ok (a b : U) := hc o (okC o a b msg au)
def s0 (u : Tm) : Slot Tm := ⟨true, u, replicate 5 (false, false, z), true :: replicate 5 false⟩
def s1 (g b : Bool) (v s : Tm) : Slot Tm := ⟨true, v, (g, b, s) :: replicate 4 (false, false, z), false :: true :: replicate 4 false⟩
def nb (e : Tm := z) : Ob Tm := ⟨false, z, e⟩
def kd (t : Tm) : Kd Tm := ⟨true, t, z, s0 t, s0 t⟩
def gw (on : Bool) (a b : U) : Gw Tm := ⟨false, on, false, false, a, b, 2, z, z, z, msg, au, kr, n 5, []⟩
def nul (keep : Bool) : St Tm := .g { gw false 0 0 with nul := true, keep } nb (2, 0)
def ln (i : Nat) (k : Tm) : Ln Tm := let m := pol.ms.getD i (z, none, z); ⟨true, m.2.1.getD z, k, m.1, m.2.2, n 15, body.m o (Pn 0), z, pth i⟩
def lf (a k : Tm) := hc o (lfC [(a, k)])
/-- the first link -/
def lj0 (x : Ln Tm) (k := lf x.ak x.kd) : St Tm := .j z k ⟨⟨false, z, z, s0 z, s0 z⟩, nb, gw false 0 0, [x], false⟩ (1, 1)
def fill : Bool × Rb Tm × Tm := (false, ⟨[n 21, z], [], [], pth 0⟩, z)
def hrow (i : Nat) : Bool × Rb Tm × Tm := (true, (pol.quo o).row o 2 i, msg)
def kid (t : Tm) : Kid Tm := ⟨t, z, 0, false, true, replicate 14 (false, z), []⟩
def wit (l : List Tm) : RecursiveRows.Wit Tm := ⟨z, z, z, z, z, z, 0, l.map kid, [true], false, false, false, [], [], []⟩
def mgS (a b : Tm) : St Tm := .baseStep (.n mg [I a, I b] (wit [a, b]))
def lv (u : Tm) (e := false) : Lf Tm := ⟨u, z, e, e, false, false, sP, sW⟩
/-- rl that passes t on -/
def rl (t : Tm) : Rl Tm := ⟨wit [t], t, z, z, s0 t, s0 t, nb, nb, gw false 0 0, fill, [lv t], [], false, false, false, false, false⟩
def R0 (w : Rl Tm) (y : U × U := (2, 0)) : St Tm := .r (I w.t) w y
/-- rl that continues ok(1, 1) by the hash row of place i and puts S alone -/
def rs (t : Tm) (i := 1) : Rl Tm := { rl t with g := gw true 1 1, z := hrow i, lv := [lv t true] }
def fin (t := ok 1 1) (s := s0 t) : St Tm := R0 { rs t with s0 := s } (0, 2)
def finL := fin (ls o z (ok 1 1)) (s1 true true (ok 1 1) z)
def ra (m k : Tm) : St Tm := .a [((tau m, k), true)]
def ch (k : Tm) := ls o z k
def ms (b : List Nat) (a0 a1 r0 r1 q0 q1 : Tm := z) : Ms Tm := ⟨0 ∈ b, 1 ∈ b, 2 ∈ b, 3 ∈ b, 4 ∈ b, 5 ∈ b, a0, a1, r0, r1, q0, q1⟩
def k' := kw msg (n 24)
def k0 := kw msg (n 14)
/-- rj on t, opened as bw(x, e), all paid -/
def pw (t x e : Tm) (m : List (Ms Tm)) : Pw Tm := ⟨kd t, s0 t, ⟨true, x, e⟩, m, [], x, z, true, true, false, true, false, false, false, false⟩
def pay (x e : Tm) (m : List (Ms Tm)) (r := ch k') : St Tm := .p (I (bw o x e)) (some r) (pw (bw o x e) x e m)
def pay1 (x k : Tm) := pay x k [ms [1, 4, 5] (r1 := k)] (ch k)
/-- rj that only walks -/
def wl (t out : Tm) (q : List (Ms Tm)) : Pw Tm := ⟨kd t, s0 t, nb, [], q, out, z, true, false, false, false, false, false, false, false⟩
def Wl (w : Pw Tm) (k := I w.k.u) : St Tm := .p k (some (ch k')) w
def B := bw o (ok 1 1) k0
def ob : Ob Tm := ⟨true, ok 1 1, k0⟩
/-- what the thief has without any deletion -/
def base : List (St Tm) := [lj0 (ln 0 (n 14)), .l [(n 12, n 14)], .l [(n 22, n 24)], ra msg (n 24), nul true, nul false]
def two := sn o (bw o (ok 2 0) z) B
def both (eq : Bool) : List (St Tm) := [fin, pay (ok 1 1) z [], R0 { rl two with s0 := s1 false false (bw o (ok 2 0) z) B, s1 := s1 false true B (bw o (ok 2 0) z), b0 := ⟨true, ok 2 0, z⟩, b1 := ob, lv := [lv (ok 1 1)], ou := true, ow := true, eq },
  mgS (bw o (ok 2 0) z) B, R0 { rl (ok 2 0) with ou := true }]
def zz := sn o z z
def more : St Tm := R0 { rs B with b0 := ob, b1 := nb zz, ou := true, ow := true } (0, 2)
def fin0 := R0 { rs (ok 0 2) with g := gw true 0 2, z := fill } (0, 2)
def att : Nat → List (St Tm)
  | 1 => [fin, .p (I B) (some (ch k')) (pw B (ok 1 1) z [])]
  | 2 => [fin, pay1 (ok 1 1) k', lj0 (ln 0 (n 24)) (lf (n 22) (n 24))]
  | 3 => [fin, pay1 (ok 1 1) k', lj0 { ln 0 (n 24) with ak := n 22, fr := n 12 }]
  | 4 => [fin, pay1 (ok 1 1) (kw old (n 14)), ra old (n 14), lj0 { ln 0 (n 14) with fr := old }]
  | 5 => [fin, pay (ok 1 1) z []]
  | 6 => [fin]
  | 7 => [fin0, pay1 (ok 0 2) k', .j (I B) (lf (n 22) (n 24)) ⟨kd B, ob, gw true 1 1, [ln 1 (n 24)], false⟩ (0, 2)]
  | 8 => [fin, Wl { wl (ok 1 1) (ok 1 1) [] with e3 := true } z]
  | 9 => [fin, Wl { wl (ok 1 1) (ok 1 1) [] with e3 := true, k := { kd (ok 1 1) with has := false } } z]
  | 10 => [fin, .g { gw true 1 1 with kid := I B, x := B } ob (1, 1)]
  | 11 => [pay S z [], R0 { rs B with b0 := ob, ou := true } (0, 2)]
  | 12 => both false
  | 13 => both true
  | 14 => [R0 { rs B with b0 := ob } (0, 2)]
  | 15 => [fin, R0 { rl B with b1 := ob, ow := true, lv := [lv (ok 1 1)] }]
  | 16 => [fin, R0 { rl B with b1 := ob, lv := [lv (ok 1 1)] }]
  | 17 => [fin, R0 { rl B with b1 := nb k0, lv := [{ lv B with m := true, v := ok 1 1 }] }]
  | 18 => [fin, pay (ok 1 1) z [], R0 { rl B with ow := true, ou := true, lv := [{ lv B with m := true, v := ok 1 1 }] }]
  | 19 => [R0 { rl B with st := true, z := (false, fill.2.1, I S) }]
  | 20 => [R0 { rl B with st := true, z := (false, { fill.2.1 with ws := [n 70, z] }, z), fr := I S }]
  | 21 => [fin, pay (ok 1 1) k0 [ms [0, 1, 4] (a1 := k') (r1 := k')]]
  | 22 => [fin, pay (ok 1 1) k0 [ms [1, 4] (r1 := k0)]]
  | 23 => [fin, pay (ok 1 1) k0 [ms [5] (r0 := ch k0), ms [1, 4] (r1 := k0)]]
  | 24 => [fin, pay (ok 1 1) k0 [ms [1] (r1 := k0)]]
  | 25 => [fin, pay (ok 1 1) k0 [ms [1, 4] (r1 := k')]]
  | 26 => [pay S (sn o k0 zz) [ms [0, 3] k0 zz, ms [2], ms [0, 3]], more]
  | 27 => [pay S (sn o k0 zz) [ms [0, 3] k0 zz (q0 := zz), ms [2], ms [0]], more]
  | 28 => [fin, pay (ok 1 1) k0 [ms [2]]]
  | 29 => [fin, pay (ok 1 1) k0 []]
  | 30 => [fin, Wl { wl B (ok 1 1) [] with e2 := true }]
  | 31 => [finL, Wl (wl B (ch (ok 1 1)) [ms [0, 2] (a1 := ok 1 1)])]
  | 32 => [finL, Wl (wl (ch k') (ch (ok 1 1)) [ms [0, 1, 2, 4] (a1 := k') (r1 := k') (q0 := ok 1 1)]), .q [[(k', true)]]]
  | 33 => [finL, .p (I B) none { wl B (ch (ok 1 1)) [ms [2, 3] (r1 := ok 1 1)] with jn := true }]
  | 34 => [finL, Wl (wl B (ch (ok 1 1)) [ms [2] (a1 := ok 1 1)])]
  | 35 => [fin, Wl (wl (ch k') (ok 1 1) [ms [0, 2] (a1 := k')]), .q [[(k', true)]]]
  | 36 => [fin, Wl (wl B (ok 1 1) [])]
  | 37 => [fin, pay1 (ok 1 1) k0]
  | 38 => [fin, pay1 (ok 1 1) k0, ra msg (n 14)]
  | 39 => [fin, pay1 (ok 1 1) k', lj0 (ln 0 (n 24)), .l [(n 12, n 24)]]
  | 43 => [finL, .q [[(ok 1 1, true)]]]
  | _ => []
/-- the thief's base; a cut wire 3 or 4 needs its word in the honest link, which these runs do not use -/
def full (k : Nat) : List (St Tm) := att k ++ if k = 3 ∨ k = 4 then base.tail else base
def gets (X : Box Tm) (k : Nat) (t : Tm) (l : List (St Tm)) : Bool := valid o (Pn k) Hs 2 1 X l && (roots o (Pn k) l 0).contains (I t)
/-- every S leaf of l is (sP, sW) -/
def oneS (l : List (St Tm)) : Bool := (l.flatMap (·.base)).all fun | .s y w => y == sP && w == sW | _ => true
/-- with check k deleted the bare S item is derived, by no signed root; with nothing deleted the same steps do not derive it -/
def bites (k : Nat) : Bool := gets Xt k S (full k) && !gets Xt 0 S (full k) && oneS (full k) &&
  (stps o (Pn k) (full k)).all fun x => (k == 19 || k == 20) && !(Xt.tf x.2.1 && Xt.sg x.2.1 x.1)
theorem all_bite : (43 :: range' 1 39).all bites = true := by decide +kernel
theorem not_held {l D} (h : oneS l = true) (c : hc0 ⊆ D) : ¬ HeldC o (Pn 0) 2 1 Xt (l.flatMap (·.base)) D Hs (Xt.rr · ·) (.s sP) := fun ⟨w, m, _, a⟩ => by
  cases eq_of_beq (Bool.and_eq_true_iff.1 (all_eq_true.1 h _ m)).2; exact not_auth c a
/-- Each of the checks and wires 1 to 39 and 43 is needed: deleted alone, the bare S item has a valid derivation although the account's threshold is not met -/
theorem needed (k) (h : 1 ≤ k ∧ k ≤ 39 ∨ k = 43) : ∃ l, valid o (Pn k) Hs 2 1 Xt l ∧ I S ∈ roots o (Pn k) l 0 ∧ ¬ (valid o (Pn 0) Hs 2 1 Xt l ∧ I S ∈ roots o (Pn 0) l 0) ∧
    (∀ x ∈ stps o (Pn k) l, (k = 19 ∨ k = 20) ∧ ¬ (Xt.tf x.2.1 ∧ Xt.sg x.2.1 x.1)) ∧ ∀ D, hc0 ⊆ D → ¬ HeldC o (Pn 0) 2 1 Xt (l.flatMap (·.base)) D Hs (Xt.rr · ·) (.s sP) := by
  have b := all_eq_true.1 all_bite k (by simp only [mem_cons, mem_range'_1]; omega)
  simp only [bites, gets, Bool.and_eq_true, Bool.not_eq_true', contains_iff_mem, all_eq_true, Bool.or_eq_true, beq_iff_eq, ← Bool.not_eq_true] at b
  exact ⟨full k, b.1.1.1.1, b.1.1.1.2, b.1.1.2, b.2, fun _ => not_held b.1.2⟩
/-- Ver deleted in Check: with nothing else deleted the thief derives the pool word bw(S, kw), and R fails on its row -/
def pool (i : Nat) : St Tm := R0 { rs B i with b0 := ob, ou := true } (0, .ofNat i + 1)
theorem ver_needed : gets Xt 0 (wordC o (S, []) (some (tau msg, n 14))).1 (pool 1 :: base) ∧ stps o (Pn 0) (pool 1 :: base) = [] ∧ oneS (pool 1 :: base) ∧ Xt.rr (tau msg) (n 14) = false := by decide +kernel
/-- check 44 (no row word leaves rj): deleted, an unopened ra child puts out any word, a V item without leaf too -/
def exL : List (St Tm) := [.p z (some (vP.D (val o))) { wl z (vP.D (val o)) [] with e4 := true, k := { kd z with has := false } }, nul false]
theorem leaf_needed : gets { Xt with fr := true } 44 (vP.D (val o)) exL ∧ !gets { Xt with fr := true } 0 (vP.D (val o)) exL := by decide +kernel
/-! honest runs -/
def b0 := bw o S k0
def b1 := bw o S k'
def L2 := ls o (ch b0) b1
def out := ls o (ch S) S
def sp := sn o (ch b0) (wk o (ch S) out)
def jnS (x : Tm) (j : Bool) : St Tm := let b := bw o x k0; let t := sn o b (ch k0)
  .p (I t) none { pw t x k0 [ms [1, 4, 5] (r1 := k0)] with k := { kd t with s0 := s1 false false b (ch k0), s1 := s1 false true (ch k0) b }, s2 := s1 false true (ch k0) b, e6 := j, jn := true }
def hon : List (St Tm) := [
  R0 { rl b0 with b0 := ⟨true, S, k0⟩, b1 := nb (n 98), lv := [{ lv b0 with put := true }], ou := true, ow := true },      -- put, more debt
  .q [[(k0, true)], [], [(k', true)]], jnS S true,      -- wq, jn
  mgS b0 (ch k0), .q [[(k0, true)]],
  .p (I sp) (some (ch k0)) { wl sp out [ms [0, 1, 2, 4, 5] z b0 z k0 S z] with k := { kd sp with s0 := s1 false false (ch b0) (wk o (ch S) out), s1 := s1 false true (wk o (ch S) out) (ch b0) }, c := ch S, e2 := true },
  Wl { wl L2 out [ms [0, 1, 2, 4, 5] (ch b0) b1 z k' S (ch S)] with e5 := true },      -- walk, spill
  .baseStep (.n (mv 1) [I (sn o b0 b1)] { wit [sn o b0 b1] with u := sn o b0 b1, out := L2, e1 := true, walk := [⟨false, false, false, z, z, z⟩], slots := replicate 2 { s0 (sn o b0 b1) with on := false } ++ s1 false false b0 b1 :: s1 false true b1 b0 :: replicate 14 { s0 (sn o b0 b1) with on := false } }),
  mgS b0 b1, R0 { rl S with b1 := nb k', ou := true },      -- a dummy row
  pay1 S k0, ra msg (n 14), pool 2,      -- link at 0, hash row at 2
  .g { gw true 1 1 with kid := I B, x := B, rs := [hrow 2] } ob (0, 3),      -- sgx carries bw
  .p (I (bw o S (sn o k0 k'))) (some (ch k0)) { pw (bw o S (sn o k0 k')) S (sn o k0 k') [ms [0, 3] k0 k', ms [1, 2, 4, 5] (r1 := k0)] with e1 := false, out := b1 }, ra msg (n 14),      -- the left debt is paid, the right one rides
  R0 { rs (bw o (ok 0 2) (sn o k0 k')) with g := gw true 0 2, z := fill, b0 := ⟨true, ok 0 2, sn o k0 k'⟩, ou := true } (0, 2),
  .j (I B) (lf (n 22) (n 24)) ⟨kd B, ob, gw true 1 1, [ln 1 (n 24)], false⟩ (0, 2)] ++ base
theorem honest : stps o (Pn 0) hon = [] ∧ [B, bw o (ok 0 2) (sn o k0 k'), bw o S (sn o k0 k'), b1, bw o (ok 0 3) k0, b0, S, L2, sp, out, sn o S (ch k0), ls o (ch k0) k', bw o S (sn o k0 (n 98))].all (gets Xh 0 · hon) := by decide +kernel
/-! the statement on the real body: V, link, mg, rl with the hash row of place 2; then ra, rj -/
def VD := vP.D (val o)
def core := sn o VD S
def vb := sn o VD B
def poolL : List (St Tm) := [.r (it o vb anc) { rs vb 2 with w := { wit [] with x := anc, kids := [{ kid vb with ctx := anc }] }, x := anc, s0 := s1 false true B VD, s1 := s1 false false VD B, b0 := ob, lv := [{ lv VD with e := true }], ou := true } (0, 3),
  .baseStep (.n mg [it o VD anc, I B] { wit [] with x := anc, kids := [{ kid VD with ctx := anc }, { kid B with free := true }] }), .baseStep (.v vP vW), lj0 (ln 0 (n 14)), .l [(n 12, n 14)], nul false]
def blockL : List (St Tm) := .p (it o (bw o core k0) anc) (some (ch k0)) { pw z core k0 [ms [1, 4, 5] (r1 := k0)] with k := { kd (bw o core k0) with x := anc } } :: ra msg (n 14) :: poolL
def pack : Pack Tm := [(body, 0, anc)]
def evP : Ev Tm := ⟨[[bw o core k0]], anc, fun _ => some (tau msg, n 14), poolL⟩
def evB : Ev Tm := ⟨[[core]], anc, fun _ => none, blockL⟩
theorem ev_pool : evP.Ok o (Pn 0) Hs 2 1 Xh (Xh.rr · ·) 911 pack ∧ stps o (Pn 0) evP.l = [] ∧ pack.facts o (Pn 0) = [.v vP, .s sP] :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ _ e => by cases e; decide +kernel⟩, by decide +kernel⟩
theorem ev_block : evB.Ok o (Pn 0) Hs 2 1 Xh (fun _ _ => False) 911 pack ∧ stps o (Pn 0) evB.l = [] :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, nofun⟩, by decide +kernel⟩
/-- An instance of simulation: a simulator that planted the simulation trapdoor makes a root of its choice. In the real scheme the trapdoor word is a public constant and nobody generates a key. -/
def sim : List (St Tm) := R0 { rl B with st := true, z := (false, { fill.2.1 with ws := [n 70, z] }, I (n 99)) } :: base
theorem stp_run : gets Xh 0 (n 99) sim ∧ stps o (Pn 0) sim = [(I (n 99), n 70, I (n 99))] := by decide +kernel
end LedgerRules.RecursiveRows.WideDebts.FreeTermModel
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.needed
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.ver_needed
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.honest
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.stp_run
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.ev_pool
#print axioms LedgerRules.RecursiveRows.WideDebts.FreeTermModel.ev_block
