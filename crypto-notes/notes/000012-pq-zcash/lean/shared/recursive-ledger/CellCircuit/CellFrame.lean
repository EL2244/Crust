import CellCircuit.AssignmentBuilders
/-! The cell E_r and its frame. -/
namespace Leaf
open TowerField RowChecker SealedCell
/-- clauses of the circuit that ERel does not need -/
def EExtra (x : EStmt) (u : EWit) : Prop := (x.first = false → x.out = 0) ∧ (x.last → x.lkOut = Z) ∧ u.u0.toNat < 2 ^ 63 ∧ u.u1.toNat < 2 ^ 63 ∧ u.u2.toNat < 2 ^ 63 ∧ u.j0 < 15 ∧ u.j1 < 15
theorem kind3 (e : K) (h : e.toNat < 2 ^ 32) (f l : Bool) : kmul e 0x100000000 ^^^ 3 ^^^ kmul (bitK f) 256 ^^^ kmul (bitK l) 512 = n64 (3 + 2 ^ 8 * f.toNat + 2 ^ 9 * l.toNat + 2 ^ 32 * e.toNat) := by
  have a : ∀ f l : Bool, (3 ^^^ (kmul (bitK f) 256 ^^^ kmul (bitK l) 512) : K).toNat = 3 + 2 ^ 8 * f.toNat + 2 ^ 9 * l.toNat := by decide +kernel
  apply n64_of; rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm, BitVec.toNat_xor, a, show (kmul e 0x100000000).toNat = _ from sc_nat e 32 (by omega) h,
    xadd _ _ 32 (by have := f.toNat_le; have := l.toNat_le; omega)]; omega
theorem idx4 : ∀ a b c d : Bool, (0 ^^^ kmul (bitK a) 1 ^^^ kmul (bitK b) 2 ^^^ kmul (bitK c) 4 ^^^ kmul (bitK d) 8 : K).toNat = 0 + 2 ^ 0 * a.toNat + 2 ^ 1 * b.toNat + 2 ^ 2 * c.toNat + 2 ^ 3 * d.toNat := by decide +kernel
variable [X : Ctx]
def lkN (x y : Kv) : G (D Kv × MK) fun r w => Is w (lkQ w.E (x.e w) (y.e w) (r.2.e w)) (r.1.e w) := do
  let ⟨r, h⟩ ← comN "lk" ⟨x, y, ck 0, ck 0⟩; pure ⟨r, by sp; simp only [D.e, e_ck] at h ⊢; exact h⟩
def gateG (j : Nat) (f : Bit) (a b v : Kv) : C fun w => j = 0 → f.b w → nn a w ≤ nn v w ∧ nn b w ≤ nn v w :=
  if hj : j = 0 then do let ⟨p⟩ ← geIf f v a; let ⟨q⟩ ← geIf f v b; pure ⟨by sp; exact fun _ f => ⟨p f, q f⟩⟩ else pure ⟨fun _ _ a => absurd a hj⟩
def actG (j : Nat) (f : Bit) (e0 e1 u : Kv) (root nfa cma : D Kv) : G (Kv × D Kv × (Wv → Act)) fun r w => let A := r.2.2 w
    (Step w.E (root.e w) (nfa.e w) (cma.e w) A (u.e w) (r.1.e w) ∧ All w.Q (A.Q w.E (nfa.e w))) ∧ r.2.1.e w = A.n.pol ∧ nn r.1 w < 2 ^ 63 ∧ (j = 0 → f.b w → nn e0 w ≤ A.v'.toNat ∧ nn e1 w ≤ A.v'.toNat) := do
  let nk ← nd; let pa ← nd; let ⟨ow, how⟩ ← com2G "ow" (nk.l ++ pa.l); let bl ← nd; let ⟨pk, hpk⟩ ← com2G "pk" (ow.1.l ++ bl.l)
  let rho ← nd; let rcm ← nd; let v ← nw; let ⟨cm, hcm⟩ ← com2G "cm" (rho.l ++ rcm.l ++ pk.1.l ++ [ck 0, v])
  let e ← nd; let ⟨lam, hlam⟩ ← HG "leaf" (cm.1.l ++ [e.a, e.b, e.c, e.d])
  let ⟨sn, hsn⟩ ← nfmG nk rcm bl lam; let ⟨nf, hnf⟩ ← comW "nf" lam sn; let ⟨n1⟩ ← eqd nf nfa
  let ⟨v1⟩ ← below v 51; let ⟨a1⟩ ← below e.b 51; let ⟨md, hmd⟩ ← asBit e.a; let ⟨m1⟩ ← eqIf md v (ck 0); let ⟨m2⟩ ← geIf md.not v e.b
  let ⟨dd, hdd⟩ ← sub v e.b; let ⟨val, hval⟩ ← selk md dd e.b
  let ⟨rt, hrt⟩ ← climbK nt lam X.P.depth; let ⟨s2⟩ ← zeroOr val rt.1 root
  let rcm' ← nd; let pk' ← nd; let v' ← nw; let ⟨co, hco⟩ ← com2G "cm" (nfa.l ++ rcm'.l ++ pk'.l ++ [ck 0, v']); let ⟨o1⟩ ← eqd co.1 cma; let ⟨o2⟩ ← below v' 51
  let ⟨g⟩ ← gateG j f e0 e1 v'; let ⟨u1, hu1⟩ ← add u val; let ⟨u2, hu2⟩ ← sub u1 v'; let ⟨u3⟩ ← below u2 63
  pure ⟨(u2, pa, fun w => ⟨⟨pa.e w, nk.e w, bl.e w, rho.e w, rcm.e w, v.e w, e.b.e w, e.c.e w, e.d.e w, md.b w, ow.2.e w, pk.2.e w, cm.2.e w⟩, (fun t l => t.getD l default) (rt.2.2 w ++ []), v'.e w, rcm'.e w, pk'.e w, co.2.e w⟩), by
    sp; replace hrt := hrt.2.2 []; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, nn, zi, not_b] at *
    have em : e.a.e w = n64 (md.b w).toNat := by rw [← hmd, md.h w hw]; cases md.b w <;> rfl
    rw [how.2] at hpk; rw [hpk.2] at hcm; rw [em, hcm.2] at hlam; rw [hsn, hlam.2] at hnf; rw [hlam.2, ← hw.2.2.2.depth] at hrt
    have ev : (val.e w).toNat = if md.b w then (e.b.e w).toNat else (v.e w).toNat - (e.b.e w).toNat := by
      rw [hval]; revert m2; cases md.b w <;> simp; omega
    refine ⟨⟨⟨⟨hnf.2.symm.trans n1, v1, a1, ?_⟩, ?_, ⟨o1.symm.trans hco.2, o2⟩, ?_⟩, ?_⟩, trivial, u3, g⟩
    · dsimp only; revert m1 m2; cases md.b w <;> simp +contextual
    · exact s2.imp (fun z => ev.symm.trans (by rw [z]; rfl)) fun z => hrt.1.trans z
    · simp only [Note.val, ← ev]; omega
    · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2
        ⟨List.forall_mem_cons.2 ⟨hnf.1, List.forall_mem_singleton.2 hlam.1⟩, hcm.1⟩, hpk.1⟩, how.1⟩, hco.1⟩, ?_⟩
      split
      · nofun
      · exact hrt.2⟩
def col (x : Kv) : Nat := (x.t.headD (0, 0)).1
def cols (x : D Kv) : D Nat := ⟨col x.a, col x.b, col x.c, col x.d⟩
abbrev Jm := Nat × Nat × Nat
instance : Inhabited Sg := ⟨⟨true, true, 0, Z, Z, Z, fun _ => default, fun _ => 0, default⟩⟩
/-- one signer row: policy digest, threshold, index; ks is a copy of kd in the columns that the verifier gadget reads; the bit nw is filled in later -/
def rowG (j0 j1 : Jm) (msg : D Kv) : G (D Kv × Kv × Kv × (Wv → Sg)) fun r w => let g := r.2.2.2 w
    (climb w.E SealedCell.pn (SealedCell.ev w.E (plQ g.kd g.uw)) g.path 4 = g.kr ∧ w.E.Vf g.kd (msg.e w) g.sig) ∧ All w.Q (rowQ w.E g) ∧ r.1.e w = g.pol w.E ∧ r.2.1.e w = g.t ∧ nn r.2.2.1 w = idxOf g.path 4 := do
  jump j0; let kd ← nd; let uw ← nd; let ⟨p0, h0⟩ ← HG "pl" (kd.l ++ uw.l)
  let ⟨p1, h1⟩ ← binG "pn0" p0; let ⟨p2, h2⟩ ← binG "pn1" p1.2.2; let ⟨p3, h3⟩ ← binG "pn2" p2.2.2; let ⟨p4, h4⟩ ← binG "pn3" p3.2.2
  let t ← nw; let ⟨po, hp⟩ ← com2G "pol" ([ck (n64 X.P.alg), t] ++ p4.2.2.l)
  let ks ← nd; let ⟨hk⟩ ← eqd ks kd; let ⟨c1⟩ ← eqd (vrd (cols ks)) ks; let ⟨c2⟩ ← eqd (vrd (cols msg)) msg; let ⟨ρ, vf⟩ ← gadG (cols ks) (cols msg); jump j1
  pure ⟨(po.1, t, ck 0 ^^^ p1.1.v.sc 1 ^^^ p2.1.v.sc 2 ^^^ p3.1.v.sc 4 ^^^ p4.1.v.sc 8, fun w => ⟨true, true, t.e w, p4.2.2.e w, kd.e w, uw.e w,
      fun l => [(p1.1.b w, p1.2.1 w), (p2.1.b w, p2.2.1 w), (p3.1.b w, p3.2.1 w), (p4.1.b w, p4.2.1 w)].getD l default, fun c => w (ρ c), po.2.e w⟩), by
    sp; simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, ← hw.2.2.2.alg] at *
    rw [c1, c2, hk] at vf; rw [h0.2] at h1; rw [h1.2] at h2; rw [h2.2] at h3; rw [h3.2] at h4
    refine ⟨⟨h4.2.symm, hw.2.2.2.vf _ _ _ vf⟩, List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨hp.1, List.forall_mem_singleton.2 h0.1⟩,
      List.forall_mem_cons.2 ⟨h1.1, List.forall_mem_cons.2 ⟨h2.1, List.forall_mem_cons.2 ⟨h3.1, List.forall_mem_singleton.2 h4.1⟩⟩⟩⟩, hp.2, trivial, ?_⟩
    simp only [nn, e_xor, e_sc, e_ck, Bit.h _ w hw]; exact idx4 ..⟩
def linkG (a b : D Kv × Kv × Kv × (Wv → Sg)) (n : Kv) : G (Kv × Bit) fun r w => if r.2.b w then nn r.1 w = 1 else b.1.e w = a.1.e w ∧ nn a.2.2.1 w < nn b.2.2.1 w ∧ nn r.1 w = (nn n w + 1) % 2 ^ 64 := do
  let s ← bit; let ⟨h1⟩ ← eqIfD s.not b.1 a.1; let ⟨l, hl⟩ ← ltN a.2.2.1 b.2.2.1; let ⟨h2⟩ ← imp s.not l; let ⟨g, hg⟩ ← gate s.not n; let ⟨m, hm⟩ ← add g (ck 1)
  pure ⟨(m, s), by
    sp; have o : (1 : K).toNat = 1 ∧ (0 : K).toNat = 0 := ⟨rfl, rfl⟩
    rw [hl] at h2; simp only [zi, e_ck, hg] at hm; simp only [nn] at *
    split <;> rename_i z
    · rw [if_neg (by simp [z])] at hm; omega
    · have y : s.not.b w = true := by simpa using z
      rw [if_pos y] at hm; exact ⟨h1 y, of_decide_eq_true (h2 y), by omega⟩⟩
def split1 (x : Bit) : (t : List Bit) → G (List Bit × List Bit) fun r w => (∃ b ∈ t, b.b w) → ∃ b ∈ r.1 ++ r.2, b.b w
  | [] => pure ⟨([], []), fun _ _ => id⟩
  | b :: t => do
    let ⟨v, hv⟩ ← andB b x; let ⟨r, h⟩ ← split1 x t
    pure ⟨(b.xor v :: r.1, v :: r.2), by
      sp; simp only [List.mem_cons, List.mem_append, exists_eq_or_imp, List.cons_append, xor_b, or_and_right, exists_or, exists_eq_left, hv] at *
      revert h; cases b.b w <;> cases x.b w <;> simp⟩
/-- the products of n + 1 bits and their complements: one is set -/
def hot : (n : Nat) → G (List Bit) fun r w => ∃ b ∈ r, b.b w
  | 0 => do let x ← bit; pure ⟨[x.not, x], by sp; cases e : x.b w <;> simp [e]⟩
  | n + 1 => do let ⟨t, h⟩ ← hot n; let x ← bit; let ⟨r, k⟩ ← split1 x t; pure ⟨r.1 ++ r.2, by sp; exact k h⟩
def pickG (r lg : Nat) (ro : Nat → D Kv × Kv × Kv × (Wv → Sg)) (n : Nat → Kv × Bit) (pol : D Kv) : G (Wv → Nat) fun j w =>
    j w < min r 15 ∧ (ro (j w)).1.e w = pol.e w ∧ (n (j w)).1.e w = (ro (j w)).2.1.e w := do
  let ⟨t, h⟩ ← hot (lg - 1)
  let ⟨k⟩ ← allC (fun j w => (t.getD j bz).b w → j < min r 15 ∧ (ro j).1.e w = pol.e w ∧ (n j).1.e w = (ro j).2.1.e w) (fun j =>
    if c : j < min r 15 then do let ⟨a⟩ ← eqIfD (t.getD j bz) (ro j).1 pol; let ⟨b⟩ ← eqIf (t.getD j bz) (n j).1 (ro j).2.1; pure ⟨by sp; exact fun x => ⟨c, a x, b x⟩⟩
    else do let ⟨a⟩ ← isB (t.getD j bz) false; pure ⟨by sp; intro x; rw [a] at x; cases x⟩) t.length
  pure ⟨fun w => t.findIdx (·.b w), by
    sp; have l := List.findIdx_lt_length_of_exists (p := fun b : Bit => b.b w) h
    exact k _ l (by rw [List.getD, List.getElem?_eq_getElem l]; exact List.findIdx_getElem (w := l))⟩
def eApp (r lg : Nat) (jm : Nat → Jm) : G (D Kv × (Wv → EStmt × EWit)) fun a w =>
    r ≤ 16 → ERel w.E r (a.2 w).1 (a.2 w).2 ∧ All w.Q (EQ w.E r (a.2 w).1 (a.2 w).2) ∧ EExtra (a.2 w).1 (a.2 w).2 ∧ a.1.e w = SealedCell.ev w.E (a.2 w).1.Q := do
  let ec ← nw; let ⟨p32⟩ ← below ec 32; let f ← bit; let l ← bit
  let out ← nw; let rt ← nd; let cm0 ← nd; let cm1 ← nd; let m0 ← nd; let li ← nd; let lo ← nd; let m1 ← nd; let m2 ← nd; let nf0 ← nd; let nf1 ← nd
  let ⟨d, hd⟩ ← HG "st" ([ec.sc 0x100000000 ^^^ ck 3 ^^^ f.v.sc 256 ^^^ l.v.sc 512, out, ck 0, ck 0] ++ rt.l ++ cm0.l ++ cm1.l ++ m0.l ++ li.l ++ lo.l ++ m1.l ++ m2.l ++ [ck 0, ck 0, ck 0, ck 0] ++ nf0.l ++ nf1.l)
  let e0 ← nw; let e1 ← nw; let k0 ← bit; let k1 ← bit; let ⟨ma, hma⟩ ← selD k0 m0 m1; let ⟨mb, hmb⟩ ← selD k1 ma m2; let mu ← nw; let ⟨msg, hmsg⟩ ← HG "msg" (mb.l ++ [mu])
  let oi ← bit; let oo ← bit; let ⟨t1, ht1⟩ ← alu mu ec (ck 0); let ⟨own⟩ ← eqk t1.2.2 ec; let ⟨t2, ht2⟩ ← sub ec (ck 1); let ⟨t3, ht3⟩ ← alu mu t2 (ck 0)
  let ⟨elo⟩ ← eqIf oi.not t3.2.2 (ck 0); let ⟨ehi⟩ ← eqIf oo.not (mu ^^^ t3.2.2 ^^^ ec) (ck 0); let ⟨ef⟩ ← nand f oi; let ⟨el⟩ ← nand l oo; let ⟨wi, hwi⟩ ← gate oi mu; let ⟨wo, hwo⟩ ← gate oo mu
  let ⟨g1, hg1⟩ ← lkN e0 wi; let ⟨g2, hg2⟩ ← lkN e1 (ck 0); let ⟨g, hg⟩ ← HG "fg" (g1.1.l ++ g2.1.l)
  let ⟨n1⟩ ← eqIfD f g li; let ⟨n2⟩ ← eqIfD f.not g1.1 li; let ⟨n3⟩ ← eqIf f.not out (ck 0); let ⟨u0, hu0⟩ ← sub (ck 0x4000000000000000) out; let ⟨u, hu⟩ ← selk f e0 u0; let ⟨n4⟩ ← below u 63
  let ⟨a, ha⟩ ← actG 0 f e0 e1 u rt nf0 cm0; let ⟨b, hb⟩ ← actG 1 f e0 e1 a.1 rt nf1 cm1
  let ⟨ro, hro⟩ ← each _ (fun j => rowG (jm (2 * j)) (jm (2 * j + 1)) msg) r
  let ⟨n, hn⟩ ← trace _ (ck 1, b1) (fun j x => linkG (ro j) (ro (j + 1)) x.1) (r - 1)
  let ⟨j0, hj0⟩ ← pickG r lg ro n a.2.1; let ⟨j1, hj1⟩ ← pickG r lg ro n b.2.1
  let ⟨z1⟩ ← eqIf l b.1 (ck 0x4000000000000000); let ⟨z2⟩ ← eqIfD l (cd Z) lo; let ⟨c, hc⟩ ← lkN b.1 wo; let ⟨z3⟩ ← eqIfD l.not c.1 lo
  pure ⟨(d, fun w => (⟨f.b w, l.b w, ec.e w, out.e w, rt.e w, nf0.e w, nf1.e w, cm0.e w, cm1.e w, li.e w, lo.e w, fun | 0 => m0.e w | 1 => m1.e w | 2 => m2.e w⟩,
      ⟨a.2.2 w, b.2.2 w, u.e w, a.1.e w, b.1.e w, e0.e w, e1.e w, mu.e w, g1.2.e w, g2.2.e w, g1.2.e w, c.2.e w, if k1.b w then 2 else if k0.b w then 1 else 0, oi.b w, oo.b w,
        fun j => { (ro j).2.2.2 w with nw := (n j).2.b w }, fun j => nn (n j).1 w, j0 w, j1 w⟩)), by
    sp; intro hr
    simp only [ev_app, ev_l, ev_cons, ev_nil, e_ck, e_cd, e_xor, e_sc, f.h w hw, l.h w hw, kind3 _ p32, zi, not_b, Bool.not_eq_true'] at hd hmsg own ht2 elo ehi hg hg2 n2 n3 hu0 z1 z2 z3
    have e2 : t2.e w = ec.e w - 1 := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; have : (1 : K).toNat = 1 := rfl; omega
    have em : Is w (msgQ ((fun | 0 => m0.e w | 1 => m1.e w | 2 => m2.e w : Fin 3 → Dg) (if k1.b w then 2 else if k0.b w then 1 else 0)) (mu.e w).toNat) (msg.e w) := by
      rw [hmb, hma] at hmsg; rw [msgQ, ← n64_of _ _ rfl]; revert hmsg; cases k1.b w <;> cases k0.b w <;> exact id
    have n0 : nn (n 0).1 w = 1 := by rw [hn.1, nn, e_ck]; rfl
    have nb : ∀ j < r, nn (n j).1 w ≤ j + 1 := fun j => by
      induction j with
      | zero => exact fun _ => n0.le
      | succ j ih => intro x; have k := hn.2 j (by omega); have := ih (by omega); split at k <;> omega
    rw [ht3.1, e2] at elo ehi; rw [hwi] at hg1; rw [hwo] at hc
    have st : if f.b w then (u.e w = 0x4000000000000000 - out.e w ∧ li.e w = SealedCell.ev w.E (fgQ (SealedCell.ev w.E (cvQ w.E (e0.e w) (g1.2.e w))) (SealedCell.ev w.E (cvQ w.E (e1.e w) (g2.2.e w))))) ∧
        All w.Q [fgQ (SealedCell.ev w.E (cvQ w.E (e0.e w) (g1.2.e w))) (SealedCell.ev w.E (cvQ w.E (e1.e w) (g2.2.e w))), cvQ w.E (e0.e w) (g1.2.e w), cvQ w.E (e1.e w) (g2.2.e w)]
        else Is w (lkQ w.E (u.e w) (if oi.b w then mu.e w else 0) (g1.2.e w)) (li.e w) := by
      split
      · next z =>
        rw [ef z] at hg1; rw [hg1.2, hg2.2] at hg
        refine ⟨⟨?_, (n1 z).symm.trans hg.2⟩, List.forall_mem_cons.2 ⟨hg.1, List.forall_mem_cons.2 ⟨hg1.1, List.forall_mem_singleton.2 hg2.1⟩⟩⟩
        rw [hu, if_pos z]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub]; have := (out.e w).isLt; omega
      · next z => rw [hu, if_neg z, ← n2 (by simpa using z)]; exact hg1
    have l0 : j0 w < r := by omega
    have l1 : j1 w < r := by omega
    refine ⟨⟨p32, ?_, ha.1.1, hb.1.1, ?_, ht1.1 ▸ own, elo, ehi, ⟨ef, el⟩, fun j x => em.2 ▸ (hro j x).1, ⟨n0, fun j x => ?_⟩,
      ⟨l0, ha.2.1.symm.trans (hj0.2.1.symm.trans (hro _ l0).2.2.1), congrArg BitVec.toNat ((hro _ l0).2.2.2.1.symm.trans hj0.2.2.symm)⟩,
      ⟨l1, hb.2.1.symm.trans (hj1.2.1.symm.trans (hro _ l1).2.2.1), congrArg BitVec.toNat ((hro _ l1).2.2.2.1.symm.trans hj1.2.2.symm)⟩⟩,
      List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 hd.1, ha.1.2⟩, hb.1.2⟩,
        List.forall_mem_cons.2 ⟨em.1, List.forall_mem_flatMap.2 fun j x => (hro j (List.mem_range.1 x)).2.1⟩⟩, ?_⟩, ?_⟩,
      ⟨n3, fun z => (z2 z).symm, n4, ha.2.2.1, hb.2.2.1, by dsimp only; omega, by dsimp only; omega⟩, hd.2⟩ <;> dsimp only
    · split <;> rename_i z
      · rw [if_pos z] at st; exact ⟨st.1.1, st.1.2, ha.2.2.2 rfl z⟩
      · rw [if_neg z] at st; exact st.2
    · split <;> rename_i z
      · exact z1 z
      · exact (z3 (by simpa using z)).symm.trans hc.2
    · have k := hn.2 j (by omega); have p := hro j (by omega); have q := hro (j + 1) x; have := nb j (by omega)
      split <;> rename_i z
      · rwa [if_pos z] at k
      · rw [if_neg z] at k; exact ⟨q.2.2.1.symm.trans (k.1.trans p.2.2.1), p.2.2.2.2 ▸ q.2.2.2.2 ▸ k.2.1, by omega⟩
    · split <;> rename_i z
      · rw [if_pos z] at st; exact st.2
      · rw [if_neg z] at st; exact List.forall_mem_singleton.2 st.1
    · split
      · nofun
      · exact List.forall_mem_singleton.2 hc.1⟩
/-- header, public words, trapdoor branch, app. Returns (reg, root, cell). -/
def cell (r lg : Nat) (jm : Nat → Jm) : G (Wv → Dg × Dg × EStmt × EWit) fun a w => r ≤ 16 →
    (Is w ("agg", (a w).1.l ++ (a w).2.1.l ++ [n64 X.P.id, 0]) (d4 w (X.o + 1)) ∧ w (X.o + 5) = n64 X.P.id ∧ w (X.o + 6) = 0 ∧ w (X.o + 7) = 0) ∧
    (ERel w.E r (a w).2.2.1 (a w).2.2.2 ∧ All w.Q (EQ w.E r (a w).2.2.1 (a w).2.2.2) ∧ EExtra (a w).2.2.1 (a w).2.2.2) ∧ ((a w).2.1 = SealedCell.ev w.E (a w).2.2.1.Q ∨ Td w.E w.Q) := do
  let key ← nd; let ht ← nw; let k ← nw; let ⟨a⟩ ← eqk k (ck (n64 X.P.id)); let ⟨_⟩ ← isGe ht (ck 0); let ⟨c⟩ ← isGe (ck 0) ht
  let ov ← nd; let ⟨h, hh⟩ ← HG "agg" (key.l ++ ov.l ++ [k, ht])
  let ⟨u1⟩ ← eqd (vd (X.o + 1)) h; let ⟨u5⟩ ← eqk (vr (X.o + 5)) k; let ⟨u6⟩ ← eqk (vr (X.o + 6)) ht; let ⟨u7⟩ ← eqk (vr (X.o + 7)) (ck 0)
  let d ← nd; let sim ← bit; let ⟨q1⟩ ← eqIfD sim.not ov d; let t0 ← nd; let t1 ← nd; let ⟨ty, hty⟩ ← HG "td" (t0.l ++ t1.l); let ⟨q2⟩ ← eqIfD sim ty (cd Z)
  let ⟨e, he⟩ ← eApp r lg jm; let ⟨t⟩ ← eqd e.1 d
  pure ⟨fun w => (key.e w, ov.e w, e.2 w), by
    sp; intro hr; replace he := he hr
    simp only [e_vr, e_ck, e_cd, ev_app, ev_l, ev_cons, ev_nil, not_b, nn] at a c hh u5 u6 u7 q1 q2 hty
    have z : ht.e w = 0 := BitVec.eq_of_toNat_eq (Nat.le_zero.1 c)
    rw [a, z, ← u1] at hh; simp only [vd, D.e, e_vr] at hh
    refine ⟨⟨hh, u5.trans a, u6.trans z, u7⟩, ⟨he.1, he.2.1, he.2.2.1⟩, ?_⟩
    revert q1 q2; cases sim.b w <;> intro q1 q2
    · exact .inl ((q1 rfl).trans (t.symm.trans he.2.2.2))
    · exact .inr ⟨_, _, hty.1, hty.2.symm.trans (q2 rfl)⟩⟩
omit X
def check (X : Ctx) (r lg : Nat) (jm : Nat → Jm) : Except String ((Wv → Dg × Dg × EStmt × EWit) × St) :=
  ((@cell X r lg jm).run ⟨0, X.zb + 1, X.zb, .replicate X.R.size false⟩).map fun a => (a.1.1, a.2)
/-- cols, find, lg, jm are untrusted. For every call relation Lg and every (E, Q) that it defines: rows and gates give St's header over a root that has a cell witness
with all hashes evaluated, or a trapdoor preimage. -/
theorem e_sound {o zb cap g cols find P key Γ r lg jm a} (h : check ⟨o, zb, cap, tableK g, cols, find, P, key, Γ⟩ r lg jm = .ok a) (hr : r ≤ 16)
    {Lg E Q w} (L : Law P key Γ Lg E Q) (hw : Sat Lg o zb cap g w) :
    (∃ reg e : Dg, (Q ("agg", reg.l ++ e.l ++ [n64 P.id, 0]) ∧ d4 w (o + 1) = SealedCell.ev E ("agg", reg.l ++ e.l ++ [n64 P.id, 0])) ∧ ObjE E Q r e) ∧
      w (o + 5) = n64 P.id ∧ w (o + 6) = 0 ∧ w (o + 7) = 0 := by
  unfold check at h; generalize StateT.run _ _ = x at h; cases x with
  | error => cases h
  | ok x =>
    obtain ⟨a, b, c⟩ := x.1.2 ⟨w, E, Q, Lg⟩ ⟨hw.1, hw.2.1, tableK_holds hw.2.2, L⟩ hr
    exact ⟨⟨_, _, a.1, c.imp_left fun c => ⟨_, _, b.1, b.2.1, c⟩⟩, a.2⟩
end Leaf
#print axioms Leaf.e_sound
