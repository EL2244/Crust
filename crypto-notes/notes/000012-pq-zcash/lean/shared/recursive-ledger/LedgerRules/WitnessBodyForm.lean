import LedgerRules.PlanCellWords
/-! Join to the code: witnesses (less chain data) and bodies in closed form. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
theorem mapM_map {α β γ : Type} {f : α → Option β} {g : β → γ} {k : α → γ} : ∀ {l : List α} {ys}, l.mapM f = some ys →
    (∀ x ∈ l, ∀ y, f x = some y → g y = k x) → ys.map g = l.map k
  | [], _, e, _ => by simp at e; simp [← e]
  | a :: l, ys, e, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨y, e1, r, e2, rfl⟩ := e
    simp [h a (by simp) y e1, mapM_map e2 fun x m => h x (by simp [m])]
abbrev Ps := Pos Term U Bool
def stripP (y : Ps) : Ps := { y with path := [] }
def strip (w : VWit Term U Bool) : VWit Term U Bool :=
  { w with rt := n2 0 0, hr := n2 0 0, sp := n2 0 0, hist := [], pos := w.pos.map stripP }
def nrow (P : Par) : Row Term U Bool := noRow symOps P
namespace LeakWd
variable (X : LeakWd)
noncomputable def posOf (nr : Row Term U Bool) (r t : Nat) : Ps := let a := X.itm r t; let z := n2 0 0
  if t < X.n r then ⟨a.1.sp, a.2.2.2.2, false, a.1.nt.v, X.hdl r t, if a.1.sp then keyT (X.own r) 2 a.2.2.2.1 else a.2.2.1, a.1.th, if a.1.sp then a.1.nt.psi else kT a.1.nt.rcm a.1.nt.pk,
    if a.1.sp then a.1.nt.rcm else z, [], nr⟩
  else ⟨false, false, false, 0, X.hdl r t, z, z, z, z, [], nr⟩
def clr (r j : Nat) (cu : Bool) : Bool := (j == 0 && cu) || (X.idx r j).any fun t => (X.itm r t).2.2.2.2
noncomputable def vw (nr : Row Term U Bool) (r : Nat) (x1 s : U) (ow nw cu : Bool) (pv : Link Term U Bool) (e : U) (j : Nat) : VWit Term U Bool :=
  let z := n2 0 0; let f : Fe := (if j + 1 = X.c r then X.feo r else none).getD (z, z, 0, 0)
  ⟨e, z, z, z, H DomainTagNumber.al [X.cw r (.z j), .num (X.rng r)], X.rho r, if X.clr r j cu then X.cw r .tr else z, if X.clr r j cu then X.gr r else z,
    j == 0 && nw, j == 0 && cu, x1, (X.slots j).map (X.posOf nr r), if j = 0 then pv else X.lk r x1 s ow (j - 1), kT f.2.1 f.1, f.2.2.1, f.2.2.2, []⟩
def prs (r e : Nat) : List (Term × Term) := (List.range (X.n r)).map fun t => (X.val (X.g0 r t e), X.val (X.g1 r t e))
def cmF (r f : Nat) : Term := if X.hf r then X.val (X.cmN (X.cf r f)) else n2 0 0
def bodyOf (r : Nat) (hd : Hd Term) (e f : Nat) : Body Term := { hd with x := uu e, fee := uu f, cmF := X.cmF r f, pairs := X.prs r e }
/-- the run's cell words stand at its range -/
def At (r : Nat) (p : Plan Term) : Prop := ∀ j, j < X.c r → p.q.hd.As[p.q.lo + j]? = some (X.val (.A r (X.ci r (.z j))))
theorem flat_slots (c : Nat) : (List.range c).flatMap X.slots = List.range (c * X.C) := by
  induction c with
  | zero => simp
  | succ c ih => rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]; simp [slots]
end LeakWd
variable {P : Par} {lt : Term → Term → Bool} {X : LeakWd} {r : Nat} {x1 s : U} {ow : Bool} {p : Plan Term}
variable (hP : P.Ok) (w : X.WF) (h : Laid P lt X r x1 s ow p)
include hP w h
theorem clr_sup {j} (c : X.clr r j (cu0 lt p) = true) : X.rs r = some r := by
  simp only [LeakWd.clr, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, LeakWd.itm, beq_iff_eq] at c
  exact h.sup (c.imp (·.2) fun ⟨t, _, _, e⟩ => by simp [e])
theorem pos_eq {j ee find ps} (l : j < X.c r) (e : (X.cellOf r x1 s ow j).pos (symOps lt) P (X.au r) ee (keyT (X.own r) 2)
    ((X.idx r j).map fun t => (X.itm r t).2.2) find = some ps) : ps.map stripP = (X.slots j).map (X.posOf (nrow P) r) := by
  have := X.lt_n l
  have z : ((X.slots j).map (X.bl r)).zipIdx = (List.range X.C).map fun i => (X.bl r (j * X.C + i), i) := by
    apply List.ext_getElem <;> simp [LeakWd.slots]
  simp only [Cell.pos, LeakWd.cellOf, z] at e
  rw [mapM_map e (k := fun y => X.posOf (nrow P) r (j * X.C + y.2))]
  · simp [LeakWd.slots]
  · intro x mx y q
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mx; have hi := List.mem_range.1 hi
    have st : ∀ {b : Bool} {o : Option (Path Term Bool)} {z : Ps}, (if b = true then o.map ({ z with path := · }) else some z) = some y → stripP y = stripP z := by
      intro b o z q; split at q
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 q; rfl
      · cases q; rfl
    rw [st q]; simp only [hdl_eq (w.loc r) h, List.getElem?_map]
    unfold LeakWd.posOf
    by_cases c : j * X.C + i < X.n r
    · have : (X.idx r j)[i]? = some (j * X.C + i) := by simp [LeakWd.idx, List.getElem?_range', show i < min X.C (X.n r - j * X.C) by omega]
      simp only [this, Option.map_some, if_pos c]; rfl
    · have : (X.idx r j)[i]? = none := by simp [LeakWd.idx]; omega
      simp only [this, Option.map_none, if_neg c]; rfl
theorem wits_eq {an find hist sig ws} (e : p.wits (symOps lt) P (keyT (X.own r) 2) an find hist sig = some ws) :
    ws.map (fun y => strip y.1) = (List.range (X.c r)).map (X.vw (nrow P) r x1 s ow p.nw (cu0 lt p) p.prev (uu (P.x an.n))) := by
  have on := hP.on
  obtain ⟨e1, e2, e3, e4, e5, _⟩ := laid_eq hP (w.loc r) h
  unfold lks at e5
  simp only [Plan.wits, e5] at e; rw [e1, e2, e3, e4] at e
  generalize hc : X.cellOf r x1 _ _ = c at e; generalize hk : X.lk r x1 _ _ = k at e
  have z : (((List.range (X.c r)).map c).zip (((List.range (X.c r)).map fun j => (X.idx r j).map fun t => (X.itm r t).2.2).zip
      (((List.range (X.c r)).map k).zip (p.prev :: (List.range (X.c r)).map k)))).zipIdx =
      (List.range (X.c r)).map fun j => ((c j, (X.idx r j).map fun t => (X.itm r t).2.2, k j, if j = 0 then p.prev else k (j - 1)), j) := by
    apply List.ext_getElem
    · simp
    · intro i a b; cases i <;> simp
  rw [z] at e; subst hc hk
  rw [mapM_map e (k := fun y => X.vw (nrow P) r x1 s ow p.nw (cu0 lt p) p.prev (uu (P.x an.n)) y.2)]
  · simp
  · intro x mx y q
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 mx; have hj := List.mem_range.1 hj
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at q
    obtain ⟨ps, q, rows, _, rfl⟩ := q
    have g : (if X.clr r j (cu0 lt p) then X.gr r else n2 0 0) = if X.clr r j (cu0 lt p) then p.dr.gr else n2 0 0 := by
      split
      · exact (h.dr.2.2 (clr_sup hP w h ‹_›)).symm
      · rfl
    simp only [LeakWd.vw, g]
    simp only [strip, pos_eq hP w h hj q, LeakWd.clr, cu0, List.any_map, Function.comp_def, alOf, u, on, h.rng, h.dr.2.1, Bool.and_assoc]
    rfl
theorem chg_eq (u : X.run r) (a : X.At r p) : p.q.chg (symOps lt) P = if X.hf r then some (X.kn (X.pl r).chg) else none := by
  have on := hP.on; have cp := (c_pos hP h).1
  have q := w.chg r u; have := w.hon _ (by rw [q]; simp)
  obtain ⟨e1, _, _, e4, _⟩ := laid_eq hP (w.loc r) h
  have a := a (X.c r - 1) (by omega); rw [show p.q.lo + (X.c r - 1) = p.q.lo + X.c r - 1 by omega] at a
  simp only [SReq.chg, SReq.fee, e4, e1, a, List.getLast?_eq_getElem?, List.length_map, List.length_range, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_range (show X.c r - 1 < X.c r by omega), Option.map_some, Option.bind_some, LeakWd.cellOf, show X.c r - 1 + 1 = X.c r by omega,
    if_true, Option.getD_some, ChainCircuits.u, on, LeakWd.kn, this.1, this.2, LeakWd.rcmN, q, h.w.1, LeakWd.feo]
  cases X.hf r <;> rfl
/-- Pairs and cmF of a body are the values of g0, g1, cmN. k: how many pairs are kept. -/
theorem body_eq {Hs : Hist} (hN : ∀ k j, Hs.Nf (val (symOps lt)) k j = H DomainTagNumber.nf [k, n2 0 0, n2 j 0]) (u : X.run r) (a : X.At r p) {an find hist sig ws f k}
    (e : p.wits (symOps lt) P (keyT (X.own r) 2) an find hist sig = some ws)
    (hk : k ≤ p.q.hd.n.toNat ∧ (k = X.n r ∨ X.n r ≤ k ∧ X.n r = X.c r * X.C)) :
    let b := p.body (symOps lt) P Hs (P.x an.n) f ws; { b with pairs := b.pairs.take k } = X.bodyOf r p.q.hd (P.x an.n) f := by
  have on := hP.on
  have c : ((p.q.chg (symOps lt) P).map fun n => (atFee n f).cm (symOps lt)).getD (zero (symOps lt)) = X.cmF r f := by
    rw [chg_eq hP w h u a, LeakWd.cmF]; split <;> rename_i hf
    · have a := w.cf r f; have b := (w.bnd _ (w.scF r f u hf).1)
      have k := (pkn_inj X (w.srcF _ r (w.scF r f u hf).2 (by rw [a]; exact w.chg r u)).2.2.1).2
      have v : (uu (X.pl r).chg.v).toNat - f = (X.pl r).cap - f := by have := h.w.1; simp only [uu, UInt64.toNat_ofNat']; omega
      simp only [LeakWd.cmN, a, h.w.2, k, ← v]; rfl
    · rfl
  have g : (ws.flatMap fun y => y.1.pos.map fun q => (q.g0 (val (symOps lt)) P Hs y.1.rho y.1.e, q.g1 (val (symOps lt)) P Hs y.1.rho y.1.e)) =
      (ws.map fun y => strip y.1).flatMap fun y => y.pos.map fun q => (q.g0 (val (symOps lt)) P Hs y.rho y.e, q.g1 (val (symOps lt)) P Hs y.rho y.e) := by
    simp only [List.flatMap_map, strip, List.map_map]; rfl
  have iv : ∀ q : Ps, q.vt = false → q.isV (val (symOps lt)) P = false := fun q e => by unfold Pos.isV; rw [e]; split <;> rfl
  have nn : X.n r ≤ X.c r * X.C := by
    have := Nat.div_add_mod (X.n r + X.C - 1) X.C; have c := w.C
    have := Nat.mod_lt (X.n r + X.C - 1) c; unfold LeakWd.c; rw [Nat.mul_comm]; omega
  simp only [Plan.body, c, g, wits_eq hP w h e, LeakWd.bodyOf]
  congr 1
  simp only [List.flatMap_map, LeakWd.vw, List.map_map, List.take_take]
  rw [← List.map_flatMap, X.flat_slots, ← List.map_take, List.take_range, show min (min k p.q.hd.n.toNat) (X.c r * X.C) = X.n r by omega]
  refine List.map_congr_left fun t mt => ?_
  have l := List.mem_range.1 mt
  simp only [Function.comp, LeakWd.posOf, if_pos l, LeakWd.itm, LeakWd.g0, LeakWd.g1]
  rcases Bool.eq_false_or_eq_true (X.at_ r t).spend with s | s
  · have e1 : uu (P.x an.n) + 1 = uu (P.x an.n + 1) := by simp [uu, UInt64.ofNat_add]
    simp only [s, if_true, Pos.g0, Pos.g1, Pos.key, iv, Pos.mkk, mkOf, ChainCircuits.u, on, hN, LeakWd.hdl, if_pos (show X.sp r t from ⟨l, s⟩), LeakWd.nfN, ← e1,
      ← (h.own t ⟨l, s⟩).1]; rfl
  · have q := w.out r t u l s; have ps := (w.hon _ (by rw [q]; simp)).1
    simp only [s, Bool.false_eq_true, if_false, Pos.g0, Pos.g1, Pos.key, iv, Pos.cm, Pos.k, Pos.psi, Pos.y, ChainCircuits.u, on, LeakWd.cmN, LeakWd.kn, ps, q]; rfl
omit w h in
theorem hGap_nf (two K k j) : (hGap P two K).Nf (val (symOps lt)) k j = H DomainTagNumber.nf [k, n2 0 0, n2 j 0] := by
  simp only [hGap, nfOf, uN, hP.on]; rfl
end LedgerRules.Priv.PlanLayout
