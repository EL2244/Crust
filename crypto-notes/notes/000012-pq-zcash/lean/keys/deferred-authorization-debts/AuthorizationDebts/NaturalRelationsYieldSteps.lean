import AuthorizationDebts.GateAlgebraRelations
import RecursiveNode.LaidOutNatural
/-! The laid-out relations are natural and give the steps St. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits CompiledCircuits List LedgerRules.RecursiveRows.RecursiveSoundness
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (P : Par) (v : Vars W N B) {d : Nat} {alg : U}
theorem aw (i) : (after f v).w i = f.w (v.w i) := rfl
theorem ab (i) : (after f v).b i = f.b (v.b i) := rfl
theorem ash (k) : sh (after f v) k = after f (sh v k) := rfl
abbrev m3 (f : W → W') (s : W × W × W) : W' × W' × W' := (f s.1, f s.2.1, f s.2.2)
include h
theorem obA_hom (o l) : obA A' (after f v) o (f.w l) = f.w (obA A v o l) := (h.sel ..).symm
theorem kd_hom : kdK A' (after f v) = mapC f (kdK A v) := by simp only [kdK, slot_hom h, mapC, map_cons, map_append, map_nil, Chk.map, h.H, h.not, h.z]; rfl
theorem ln_hom : ∀ os n l, lnA A' (after f v) d alg os (f.n n) (f.n l) = Prod.map (mapC f) (Prod.map f.n f.n) (lnA A v d alg os n l)
  | [], _, _ => rfl
  | o :: r, n, l => by
    have e := ln_hom r (A.sub n (A.bits [v.b o])) (A.selN (v.b o) (A.add (A.bits ((pth v (o + 5) d).map (·.1))) (A.cN 1)) l)
    have p : ((pth v (o + 5) d).map (·.1)).map f.b = (pth (after f v) (o + 5) d).map (·.1) := by simp only [pth, map_map]; rfl
    simp only [h.sub, h.selN, h.add, h.bits, h.cN, p, map_cons, map_nil] at e
    simp only [lnA, ab, e, Prod.map, mapC, map_cons, map_nil, Chk.map, h.H, h.climb, h.le, h.cN, h.bits, p, pth_hom, pol_hom h]; rfl
theorem ow_hom : ∀ os s, owA A' (after f v) os (Prod.map f.b f.w s) = Prod.map f.b f.w (owA A v os s)
  | [], _ => rfl
  | o :: r, s => by simp only [owA, ← ow_hom r]; simp only [Prod.map, h.or, h.sel, h.H, map_cons, map_nil]; rfl
theorem ljY_hom (n) : ljY A' (after f v) d alg n = Prod.map (mapC f) (Prod.map f.n f.n) (ljY A v d alg n) := by simp only [ljY, ash, run_hom h, ← ln_hom h]; rfl
theorem ma_hom (s o) : maA A' (after f v) (m3 f.w s) o = Prod.map (m3 f.w) (mapC f) (maA A v s o) := by
  simp only [maA, seeK, m3, Prod.map, mapC, map_cons, map_nil, Chk.map, h.sel, h.H, h.z]; rfl
theorem opt_hom (j i) : opt A' (after f v) j i = f.b (opt A v j i) := by cases j; exact (h.cB _).symm; rfl
theorem pa_hom (j s o) : paA A' (after f v) j (m3 f.w s) o = Prod.map (m3 f.w) (mapC f) (paA A v j s o) := by
  simp only [paA, opt_hom h, seeK, m3, Prod.map, mapC, map_cons, map_nil, Chk.map, h.sel, h.H, h.or]; rfl
theorem runK_hom {g g'} (e : ∀ s o, g' (m3 f.w s) o = Prod.map (m3 f.w) (mapC f) (g s o)) : ∀ l s, runK A' (after f v) g' l (m3 f.w s) = Prod.map (m3 f.w) (mapC f) (runK A v g l s)
  | [], _ => rfl
  | o :: l, s => by
    have i := runK_hom e l (v.w (o + 6), v.w (o + 7), v.w (o + 8)); simp only [m3] at i
    simp only [runK, aw, e, i, Prod.map, mapC, map_cons, map_append, Chk.map, h.tt]
theorem pM_hom (j m) : pM A' (after f v) j m = Prod.map (m3 f.w) (mapC f) (pM A v j m) := by simp only [pM, ← runK_hom h v (ma_hom h v), m3, h.z]; rfl
theorem pD_hom (j m) : pD A' (after f v) j m = f.w (pD A v j m) := by simp only [pD, pM_hom h, h.sel, h.H]; rfl
theorem pN_hom (j m n) : pN A' (after f v) j m n = Prod.map (m3 f.w) (mapC f) (pN A v j m n) := by
  simp only [pN, ← runK_hom h v (pa_hom h v j), m3, pM_hom h, pD_hom h, reA, obA, h.sel, h.H, h.and, h.not, map_cons, map_nil]; rfl
theorem rO_hom (n i) : rO A' P (after f v) d n i = f.w (rO A P v d n i) := by
  have e := (s_nat P box_nat h (sh v (lf P d i + 3))).2.1
  simp only [rO, rX, obA, apply_ite f.w, h.sel, h.H, map_cons, map_nil, ← e]; rfl
end
theorem lj_nat (d alg n) : (ljR d alg n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    simp only [ljR, ljK, obK, aw, ash, obA_hom h, core_hom h, kd_hom h, ljY_hom h, Prod.map, mapC, map_cons, map_append, map_nil, map_flatMap, Chk.map, h.H, h.tt]; rfl
  · have e := ow_hom h v (lns d n) (v.b 41, v.w 42); simp only [Prod.map] at e
    simp only [ljR, ljT, reA, aw, ab, e, ljY_hom h, Prod.map, map_cons, map_nil, h.H, h.sel, h.n2]
theorem rj_nat (j m n) : (rjR j m n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    cases j <;> simp only [rjR, pK, obK, opt_hom h, kd_hom h, pM_hom h, pD_hom h, pN_hom h, slot_hom h, Prod.map, mapC, map_cons, map_append, map_nil, Chk.map, h.H, h.z, h.sel, h.not, ite_true, Bool.false_eq_true, ite_false] <;> rfl
  · cases j <;> simp only [rjR, pT, pN_hom h, Prod.map, map_cons, map_nil, h.H, h.sel, h.or, ite_true, Bool.false_eq_true, ite_false] <;> rfl
theorem rl_nat (P d alg t n) : (rlR P d alg t n).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  have j : jn P (after f v) d n = (jn P v d n).map f.b := by simp only [jn, map_map]; rfl
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    have l : rL A' P (after f v) d alg n = fun i => mapC f (rL A P v d alg n i) := funext fun i => by simp only [rL, lf_hom h, mapC, map_cons, map_nil, Chk.map, h.H]; rfl
    simp only [rlR, rK, rX, obK, opt_hom h, aw, ash, obA_hom h, core_hom h, kid_hom P h, slot_hom h, l, mapC, map_append, map_flatMap, map_cons, map_nil, Chk.map, h.tt, h.H, h.z, ← tree_hom h, j, map_map]; rfl
  · simp only [rlR, rT, rX, reA, obA, opt_hom h, map_cons, map_nil, h.H, h.sel, ← tree_hom h, j, map_map, funext (rO_hom h P v n)]; cases t <;> rfl
theorem sg_nat (d alg) : (sgR d alg).Natural := fun {_ _ _ _ _ _ f A A'} h v => by
  refine ⟨?_, rfl, ?_⟩
  · show _ = mapC f _
    simp only [sgR, sK, obK, aw, obA_hom h, core_hom h, run_hom h, Prod.map, mapC, map_cons, map_append, map_nil, Chk.map, h.H]; rfl
  · simp only [sgR, sT, reA, run_hom h, Prod.map, apply_ite f.w, map_cons, map_nil, h.H, h.sel, h.or, h.n2, h.selN, h.cN, h.z]; rfl
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (v : Vars W U Bool) (d : Nat) {alg : U} {X : Box W} {Hs : Hist}
def obW (i : Nat) : Ob W := ⟨v.b i, v.w i, v.w (i + 1)⟩
def kdW : Kd W := ⟨v.b 5, v.w 5, v.w 6, slW v 7, slW v 24⟩
def lnW (i : Nat) : Ln W := ⟨v.b i, v.w i, v.w (i + 1), v.w (i + 2), v.w (i + 3), v.w (i + 4), v.w 3, v.w 0, pth v (i + 5) d⟩
def ljW (n : Nat) : Lj W := ⟨kdW v, obW v 41, gw (sh v 43) d true (v.w 0) [], (lns d n).map (lnW v d), v.b 0⟩
def msW (j : Bool) (i : Nat) : Ms W := ⟨v.b i, v.b (i + 1), v.b (i + 2), if j then v.b (i + 3) else false, v.b (i + 4), v.b (i + 5), v.w i, v.w (i + 1), v.w (i + 2), v.w (i + 3), v.w (i + 4), v.w (i + 5)⟩
def pwW (j : Bool) (m n : Nat) : Pw W := ⟨kdW v, slW v 41, obW v 58, (sts 0 m).map (msW v true), (sts m n).map (msW v j), v.w 4, v.w 3, v.b 60, v.b 61, v.b 62, v.b 63, if j then v.b 64 else false, v.b 65, v.b 66, j⟩
def lfW (n i : Nat) : Lf W := let x := RecursiveSoundness.lfW P v d i; ⟨x.u, x.kw, x.e, x.rep, x.m, v.b (lf P d n + 9 + i), x.y, x.w⟩
def rlW (j : Bool) (n : Nat) : Rl W := let x := RecursiveSoundness.rlW P v d n; let e := lf P d n
  ⟨x.w, x.t, x.x, v.w 0, x.s0, x.s1, obW v e, obW v (e + 2), x.g, rowW (sh v (P.lgE + 43)) d 8, (range n).map (lfW P v d n), x.j, v.b (e + 4), v.b (e + 5), v.b (e + 6), if j then v.b (e + 7) else false, v.b (e + 8)⟩
variable {o P v d}
theorem ck_of {n b} (h : b = true) : ck P n b = true := by rw [ck, h, Bool.or_true]
theorem kd_ok (h : Ok (kdK (val o) v)) : (kdW v).ok o P (v.w 1) := by
  simp only [Ok, kdK, forall_mem_cons, forall_mem_append] at h
  simp only [Kd.ok, Bool.and_eq_true]
  refine ⟨⟨⟨ck_of h.1, ck_of ?_⟩, sl_ok h.2.2.2.1⟩, sl_ok h.2.2.2.2⟩
  have a := h.2.1; have b := h.2.2.1; revert a b; simp only [Chk.ok, kdW]; cases v.b 5 <;> simp +contextual [val, zero]
theorem core_of {s x rs y} {k} (h : Ok (coreK (val o) v d alg x [])) (a : ∀ z ∈ rs, z.1 = true → v.w 5 = polA (val o) v d alg) (e : rows o s d (v.w 6) (v.w 4) rs (runA (val o) v d alg []).2.1 (runA (val o) v d alg []).2.2 = some y) :
    core o s d alg { gw v d k x [] with rs } = some y := by
  simp only [Ok, coreK, forall_mem_cons, Chk.ok] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  refine (ite_eq_left (Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨h1, by revert h2; simp only [gw]; cases v.b 0 <;> simp [Alg.le, val, -UInt64.lt_one_iff]; exact decide_eq_true⟩, ?_⟩)).trans e
  cases e : rs.any (·.1)
  · simpa [gw, e, val, hc, polC, polA, auOf] using h3
  · obtain ⟨z, p, q⟩ := any_eq_true.1 e; exact Bool.or_eq_true_iff.2 (.inr (beq_iff_eq.2 (a z p q)))
theorem rows_re {s kr g m y} : ∀ rs n l, rows o s d kr g rs n l = some y → rows o (fun _ _ => true) d kr m (rs.map fun z => (z.1, z.2.1, m)) n l = some y ∧ rs.all fun z => s (z.2.1.key (val o)) z.2.2 && (!z.1 || z.2.2 == g)
  | [], _, _, e => ⟨e, rfl⟩
  | (a, r, x) :: rs, n, l, e => by
    simp only [rows, Option.ite_none_right_eq_some, map_cons, all_cons, Bool.and_eq_true] at e ⊢
    have i := rows_re (m := m) rs _ _ e.2; have k := e.1.2
    refine ⟨⟨⟨⟨e.1.1.1, trivial⟩, ?_⟩, i.1⟩, ⟨e.1.1.2, ?_⟩, i.2⟩ <;> clear e i <;> cases a <;> simp_all
variable (on : ∀ c, P.off c = false)
include on
theorem sw_on' {α : Type} {n} {x y : α} : sw P n x y = x := by rw [sw, on]; rfl
theorem ln_ok : ∀ os n l, Ok (lnA (val o) v d alg os n l).1 → rows o (fun _ _ => true) d (v.w 49) (v.w 47) ((os.map (lnW v d)).map fun x => (x.on, x.row o P, v.w 47)) n l = some (lnA (val o) v d alg os n l).2 ∧
    ∀ i ∈ os, v.b i → v.w 48 = polA (val o) (sh v 43) d alg
  | [], _, _, _ => ⟨rfl, nofun⟩
  | i :: r, n, l, h => by
    simp only [Ok, lnA, forall_mem_cons, Chk.ok] at h ⊢
    obtain ⟨h2, h4, h5, h6, h⟩ := h
    have ih := ln_ok r _ _ h
    refine ⟨?_, fun e => eq_of_beq (by rwa [e] at h6), ih.2⟩
    rw [← ih.1, map_cons, map_cons, rows, ite_eq_left]
    · rw [show (lnW v d i).on = v.b i from rfl]; cases e : v.b i
      · exact congrFun (congrArg _ (UInt64.sub_zero n).symm) l
      · rfl
    · refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨by simp [Row.shape, pth, Ln.row, lnW], rfl⟩, ?_⟩
      revert h2 h4 h5; simp only [lnW, Ln.row, Ln.sndC, sw_on' on]; cases v.b i
      · intros; rfl
      · simp +contextual [Row.under, Row.place, Chk.ok, Alg.le, val, hc, -UInt64.lt_one_iff]
theorem ow_val : ∀ os s, owA (val o) v os s = (run (owe o P (v.w 47)) (os.map (lnW v d)) s).1
  | [], _ => rfl
  | i :: r, s => by simp only [owA, ow_val r, map_cons, run, owe, Ln.dr, Ln.tv, Ln.tu, sw_on' on]; rfl
theorem lj_ok {n y q} (h : (ljR d alg n).Holds o v y q) : let z := (ljY (val o) v d alg n).2
    (ljW v d n).ok o P d alg (v.w 1) (v.w 2) z ∧ q = [(St.j (v.w 1) (v.w 2) (ljW v d n) z).root o P, v.w 1, v.w 2] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [ljR, ljK, forall_mem_cons, forall_mem_append] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h; have r := ln_ok on _ _ _ h5
  refine ⟨?_, by simp only [ljR, ljT, ow_val (d := d) on]; rfl⟩
  simp only [Lj.ok, Bool.and_eq_true]
  exact ⟨⟨⟨kd_ok h3, ck_of (by simp only [Lj.lf, lfC, ljW, flatMap_map, map_map]; exact h1)⟩, ck_of h2⟩, beq_iff_eq.2 (core_of (k := true) h4 (forall_mem_map.2 (forall_mem_map.2 r.2)) r.1)⟩
omit on in
theorem runK_ok {g j} {f : W × W × W → Ms W → (W × W × W) × Bool × Cs W} (e : ∀ s i, (g s i).1 = (f s (msW v j i)).1 ∧ (Ok (g s i).2 → (f s (msW v j i)).2.1)) :
    ∀ l s, Ok (runK (val o) v g l s).2 → (runK (val o) v g l s).1 = (run f (l.map (msW v j)) s).1 ∧ (run f (l.map (msW v j)) s).2.1
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: l, s, h => by
    simp only [Ok, runK, forall_mem_cons, forall_mem_append] at h ⊢
    have r := runK_ok e l _ h.2.2.2.2
    rw [show (v.w (i + 6), v.w (i + 7), v.w (i + 8)) = (f s (msW v j i)).1 from (Prod.ext (eq_of_beq h.1) (Prod.ext (eq_of_beq h.2.1) (eq_of_beq h.2.2.1))).trans (e s i).1] at r ⊢
    exact ⟨r.1, Bool.and_eq_true_iff.2 ⟨(e s i).2 h.2.2.2.1, r.2⟩⟩
theorem rj_ok {j m n y q} (h : (rjR j m n).Holds o v y q) : let k := if j then none else some (v.w 2); let w := pwW v j m n
    (w.ok o P (k.getD w.s2.v) (v.w 1) ∧ (j → w.s2.ok o true 5 w.k.u) ∧ (w.jn || !w.e4 && w.q.all (!·.b3))) ∧ q = (St.p (v.w 1) k w).root o P :: v.w 1 :: k.toList := by
  intro k w; obtain ⟨h, -, rfl⟩ := h
  simp only [rjR, pK, forall_mem_cons, forall_mem_append] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have r : v.w (if j then 41 else 2) = k.getD w.s2.v := by cases j <;> rfl
  have M : (pM (val o) v j m).1 = (w.M o P _).1 ∧ (w.M o P _).2.1 := runK_ok (f := mach o P) (fun s i => ⟨by simp only [mach, sw_on' on]; rfl, fun k => by
    simp only [Ok, maA, seeK, forall_mem_cons] at k; simp only [mach, Ms.see, Bool.and_eq_true]
    exact ⟨⟨⟨ck_of k.1, ⟨ck_of k.2.2.2.1, ck_of k.2.2.2.2.1⟩, ck_of k.2.2.2.2.2.1⟩, ck_of k.2.1⟩, ck_of k.2.2.1⟩⟩) _ _ h7
  rw [r] at M
  have D : pD (val o) v j m = w.dd o P (k.getD w.s2.v) := by simp only [pD, M.1]; rfl
  have N : (pN (val o) v j m n).1 = _ ∧ _ := runK_ok (j := j) (f := pace o P) (fun s i => ⟨rfl, fun k => by
    simp only [Ok, paA, seeK, forall_mem_cons] at k; simp only [pace, Ms.see, Bool.and_eq_true]
    obtain ⟨a, b, c, e, g, p, q, t, -⟩ := k
    exact ⟨⟨⟨⟨⟨ck_of a, ⟨ck_of p, ck_of q⟩, ck_of t⟩, ck_of b⟩, ck_of c⟩, ck_of ((Bool.or_assoc ..).trans e)⟩, ck_of g⟩⟩) _ _ h8
  rw [D, M.1] at N
  have N : _ = (w.N o P (k.getD w.s2.v)).1 ∧ (w.N o P (k.getD w.s2.v)).2.1 := N
  rw [M.1] at h2; rw [D] at h3; rw [N.1] at h5
  refine ⟨⟨?_, fun e => sl_ok (by simpa only [e, ite_true] using h9), by cases j; simp [w, pwW, msW]; rfl⟩, ?_⟩
  · simp only [Pw.ok, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨kd_ok h6, ck_of h1⟩, M.2⟩, ck_of h2⟩, ck_of h3⟩, ck_of h4⟩, N.2⟩, ck_of ((congrArg (· || _) (Bool.not_not (v.b 65)).symm).trans h5)⟩
  · simp only [rjR, pT, N.1, St.root, Pw.t, Pw.uv, show w.e5 = v.b 65 from rfl]; cases v.b 65 <;> cases j <;> rfl
theorem rl_ok {j n y q} (h : (rlR P d alg j n).Holds o v y q) : let k := o.H DomainTagNumber.it [v.w 5, v.w 6]; let z := (runA (val o) (sh v (P.lgE + 43)) d alg [8]).2; let a := v.w (P.lgE + 51); let m := v.w (P.lgE + 53); let e := lf P d n
    (X.sg a m → (j → v.w (e + 4) = zero o → v.w (e + 5) = zero o → X.tf a) → (rlW P v d j n).ok o P Hs d alg X k z) ∧ q = (St.r k (rlW P v d j n) z).root o P :: k :: o.H 1033 [a, m] :: if j then [a, v.w (e + 4), v.w (e + 5)] else [] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [rlR, rK, forall_mem_cons, forall_mem_append, forall_mem_flatMap] at h
  obtain ⟨h0, o0, o1, t1, t2, t3, t4, t5, t6, h1, h2, h3, h4, h5⟩ := h
  have c := coreK_ok (sg := X.sg) (k := true) h4
  refine ⟨fun s t => ?_, ?_⟩
  · simp only [Rl.ok, Rl.tail, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, beq_self_eq_true _⟩, sl_ok h2⟩, sl_ok h3⟩, ck_of o0⟩, ck_of o1⟩, beq_iff_eq.2 (c.1 (forall_mem_singleton.2 s))⟩, ?_⟩, ⟨⟨⟨ck_of t1, ck_of t2⟩, ck_of t3⟩, ck_of t4⟩, ck_of ?_⟩, all_eq_true.2 (forall_mem_map.2 fun i m => ?_)⟩
    · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok h1 rfl rfl, rfl⟩⟩, rfl⟩
    · simp only [Rl.inn, rlW, length_map, length_range, map_map, ← tree_val]; exact h0
    · cases j; rfl
      simp only [Chk.ok, opt, ite_true] at t5 t6; simp only [rlW, ite_true]
      cases e : v.b (lf P d n + 7); rfl
      rw [e] at t5 t6; exact t rfl (eq_of_beq t5) (eq_of_beq t6)
    · have k := h5 i m
      simp only [rL, lfK, forall_mem_cons, Chk.ok] at k
      obtain ⟨p, q, a, b, c, k⟩ := k
      refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P box _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 k⟩))⟩, ?_⟩, ck_of p⟩, ck_of q⟩
      cases e : v.b (lf P d i) <;> rw [e] at a b c <;> simp only [lfW, RecursiveSoundness.lfW, e]
      · rfl
      · exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨a, b⟩, c⟩
  · simp only [rlR, rT, St.root, Rl.root, Rl.t2, Rl.t1, Rl.dd, sw_on' on, Rl.out, rlW, length_map, length_range, map_map, ← tree_val]
    rw [show v.w (P.lgE + 54) = _ from c.2 8 (.head _), show rO (val o) P v d n = (fun x => Lf.out o (rX (val o) P v d n) x) ∘ lfW P v d n from funext fun i => by cases i <;> rfl]; rfl
theorem sg_ok {y q kn} (h : (sgR d alg).Holds o v y q) (m : v.w 1 ∈ kn 0) : let s := St.g (gw v d true (v.w 2) [8]) (obW v (d + 12)) (runA (val o) v d alg [8]).2
    (X.sg (v.w 8) (v.w 10) → s.ok o P Hs d alg X kn) ∧ q = [s.root o P, v.w 1, o.H 1033 [v.w 8, v.w 10]] := by
  obtain ⟨h, -, rfl⟩ := h
  simp only [sgR, sK, forall_mem_cons, forall_mem_append] at h
  obtain ⟨h1, a, b, h4, h5⟩ := h; have r := rowsA_ok (sg := X.sg) _ _ _ h5
  simp only [forall_mem_singleton, map_cons, map_nil] at r
  refine ⟨fun s => ?_, by simp only [sgR, sT, St.root, gY, gA, sw_on' on]; rw [show v.w 11 = _ from r.2.1]; simp only [gw, Bool.not_true, Bool.false_and, Bool.not_false, Bool.and_true]; rfl⟩
  have z := rows_re (m := v.w 4) _ _ _ (r.1 s)
  simp only [St.ok, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ck_of h1⟩, beq_iff_eq.2 (core_of (k := true) h4 (forall_mem_singleton.2 r.2.2) z.1)⟩, z.2⟩
  revert a b; simp only [gw, Chk.ok, contains_iff_mem.2 m]; cases v.b 0 <;> cases v.b 2 <;> simp +contextual [val, it]
/-- the null step -/
theorem nul_ok {os y q kn} (h : (gR d alg false os).Holds o v y q) : let s := St.g (gw v d false (zero o) os) ⟨false, y, y⟩ (runA (val o) v d alg os).2
    ((∀ i ∈ os, X.sg (v.w i) (v.w (i + 2))) → s.ok o P Hs d alg X kn) ∧ q = s.root o P :: os.map fun i => o.H 1033 [v.w i, v.w (i + 2)] := by
  have g := g_ok (P := P) (Hs := Hs) (sg := X.sg) (lk := X.sg) (rr := X.sg) (kn := []) h nofun
  refine ⟨fun s => ?_, by rw [g.2]; simp only [St.root, gY, sw_on' on]; rfl⟩
  have c := Option.ite_none_right_eq_some.1 (eq_of_beq (Bool.and_eq_true_iff.1 (g.1 s)).2); have z := rows_re (m := v.w 4) _ _ _ c.2
  simp only [St.ok, Bool.and_eq_true]
  exact ⟨⟨⟨by simp [gw], ck_of rfl⟩, beq_iff_eq.2 ((ite_eq_left (by simp only [gW, any_map]; exact c.1)).trans z.1)⟩, z.2⟩
end LedgerRules.RecursiveRows.WideDebts
#print axioms LedgerRules.RecursiveRows.WideDebts.rj_ok
#print axioms LedgerRules.RecursiveRows.WideDebts.rl_ok
#print axioms LedgerRules.RecursiveRows.WideDebts.lj_ok
#print axioms LedgerRules.RecursiveRows.WideDebts.sg_ok
