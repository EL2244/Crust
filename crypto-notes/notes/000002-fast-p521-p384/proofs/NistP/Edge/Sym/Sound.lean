import NistP.Edge.Sym.StmtSound
/-!
# The executor is sound: loops whose turns are functions; the whole
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word
variable {E : Env} {P : Program} {X : Outside} {F : Calls} {n : Nat}

theorem matchTurn_some {u keep now fault b z b'} (e : matchTurn u keep now fault b = some (z, b')) :
    b.le b' ∧ finish b' = true ∧ ∀ σ, b'.Holds F σ → (changed 0 now).map (den σ) = u.fn.eval F (keep.map σ) ∧
      match u.fault with
      | some g => [den σ fault] = g.2.eval F (keep.map σ)
      | none => den σ fault = 0 := by
  have nn : ∀ σ, (keep.map SV.n).map (den σ) = keep.map σ := fun σ => by simp [den]
  have last : ∀ {b z b'}, (do check (← peek finish) : BM Unit) b = some (z, b') → b' = b ∧ finish b = true := fun e => by
    replace e := bind_some e; obtain ⟨_, _, e1, e⟩ := e
    replace e1 := peek_some e1; obtain ⟨rfl, rfl⟩ := e1
    exact (check_some e).symm
  simp only [matchTurn] at e
  replace e := bind_some e; obtain ⟨y, b1, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨q, b2, e2, e⟩ := e
  replace e := bind_some e; obtain ⟨_, b3, e3, e⟩ := e
  replace e3 := check_some e3; obtain ⟨rfl, rfl⟩ := e3
  have h1 := fun σ => inline_good (F := F) (σ := σ) _ _ _ _ _ e1
  have h2 := fun σ => sameAll_good (F := F) (σ := σ) _ _ _ _ _ e2
  have l := Bld.le_trans (h1 fun _ => 0).1 (h2 fun _ => 0).1
  have k : ∀ σ, b3.Holds F σ → (changed 0 now).map (den σ) = u.fn.eval F (keep.map σ) := fun σ c => by
    rw [(h2 σ).2 c rfl, (h1 σ).2 (c.mono (h2 σ).1), nn]
  cases hf : u.fault <;> simp only [hf] at e ⊢
  rotate_left
  · replace e := bind_some e; obtain ⟨y', b4, e4, e⟩ := e
    replace e := bind_some e; obtain ⟨q, b5, e5, e⟩ := e
    replace e := bind_some e; obtain ⟨_, b6, e6, e⟩ := e
    replace e6 := check_some e6; obtain ⟨rfl, rfl⟩ := e6
    obtain ⟨rfl, fin⟩ := last e
    have h4 := fun σ => inline_good (F := F) (σ := σ) _ _ _ _ _ e4
    have h5 := fun σ => sameAll_good (F := F) (σ := σ) _ _ _ _ _ e5
    have l' := Bld.le_trans (h4 fun _ => 0).1 (h5 fun _ => 0).1
    refine ⟨Bld.le_trans l l', fin, fun σ c => ⟨k σ (c.mono l'), ?_⟩⟩
    rw [← nn, ← (h4 σ).2 (c.mono (h5 σ).1), ← (h5 σ).2 c rfl]; rfl
  · replace e := bind_some e; obtain ⟨_, b6, e6, e⟩ := e
    replace e6 := check_some e6; obtain ⟨e6, rfl⟩ := e6
    obtain ⟨rfl, fin⟩ := last e
    exact ⟨l, fin, fun σ c => ⟨k σ c, by rw [eq_of_beq e6]; rfl⟩⟩

def argsAt (keep : List Nat) (vals : List Num) (j : Nat) : List SV := keep.map fun m => ((vals.map (·.v)) ++ [cst j]).getD m .poison

theorem repeated_step {u count k vals s r t} (e : repeated u count (k + 1) vals s = some (r, t)) :
    ∃ y b f, repeated u count k (after 0 u.now vals y) { s with b, fault := f } = some (r, t) ∧ Le F s { s with b, fault := f } ∧
      ∀ σ, Fine F σ { s with b, fault := f } →
        (∀ g, u.turn.fault = some g → (F.fn g.1 ((argsAt u.keep vals (count - (k + 1))).map (den σ))).headD 0 = 0) ∧
        y.length = (changed 0 u.now).length ∧ ∀ j, j < (changed 0 u.now).length →
          den σ (y.getD j (.c 0)) = (F.fn u.turn.id ((argsAt u.keep vals (count - (k + 1))).map (den σ))).getD j 0 := by
  simp only [repeated] at e
  replace e := bind_some e; obtain ⟨_, s1, e1, e⟩ := e
  replace e := bind_some e; obtain ⟨y, s2, e2, e⟩ := e
  obtain ⟨b, f, rfl, l1, h1⟩ := callFault_some (F := F) e1
  obtain ⟨l2, _, h2⟩ := lift_sim (F := F) e2 fun _ => app_good _ _ _
  obtain ⟨b', _, rfl⟩ := lift_some e2
  exact ⟨y, b', f, e, l1.trans l2, fun σ c => ⟨fun g hg => h1 σ (l2.fine σ c) g.1 (by simp [hg]), h2 σ c⟩⟩

theorem repeated_le {u count} : ∀ {k vals s r t}, repeated u count k vals s = some (r, t) →
    Le F s t ∧ ∃ b f, t = { s with b, fault := f }
  | 0, _, s, _, _, e => by replace e := pure_some e; obtain ⟨_, rfl⟩ := e; exact ⟨.refl _, _, _, rfl⟩
  | k + 1, _, s, _, _, e => by
    obtain ⟨y, b, f, e', l, _⟩ := repeated_step (F := F) e
    obtain ⟨l', b', f', rfl⟩ := repeated_le e'
    exact ⟨l.trans l', b', f', rfl⟩

/-- The state between two turns. -/
def Inv (Γ : Ctx) (σ : Nat → W) (base : S) (ps : List Place) (vals : List Num) (v : Array Val) (m : Mem) : Prop :=
  Rel Γ σ base v m ∧ ∃ ns, Both (Holding Γ base v m) ps ns ∧ Both (Num.Is σ) vals ns

theorem Inv.free {Γ σ base ps vals v m i} (h : Inv Γ σ base ps vals v m) (h1 : base.vars.get i = none) (h2 : ps.all (·.other i) = true) (y : Val) :
    Inv Γ σ base ps vals (v.setIfInBounds i y) m :=
  let ⟨R, ns, a, b⟩ := h
  ⟨R.free h1 y, ns, a.mono fun p hp _ z => z.free (List.all_eq_true.1 h2 p hp) y, b⟩

theorem Inv.rel {Γ σ base ps vals v m} (h : Inv Γ σ base ps vals v m) (b f) :
    Rel Γ σ (setAll { base with b, fault := f } ps vals) v m ∧ Shape' base (setAll { base with b, fault := f } ps vals) :=
  let ⟨R, _, a, c⟩ := h
  setAll_rel (R.withB b f) a c

theorem set_back (v : Array Val) (i : Nat) (y : Val) : (v.setIfInBounds i y).setIfInBounds i (v.getD i .unset) = v := by
  apply Array.ext_getElem?
  intro j
  by_cases c : i = j
  · subst c
    by_cases l : i < v.size <;> simp [l]
  · simp [c]

theorem outline_step (O : E.Ok P X F) (I : Ind E P X F n) (c b next : Code) (i : Nat) :
    SimS E P X F (outline E (n + 1) c b next i) (.loop (.seq (.ite c .unset .brk) b) next) := by
  intro s r t e
  simp only [outline, bind, Option.bind_eq_some_iff, guard, pure, Option.some.injEq, Prod.mk.injEq, failure,
    Option.ite_none_right_eq_some, Prod.exists] at e
  obtain ⟨count, -, vals, ev, _, ⟨eg, -⟩, _, g, eo, now, en, _, ⟨ec, -⟩, u, eu, _, ⟨ek, -⟩, vals', t1, er, y, t', ea, _, ⟨ey, -⟩, rfl, rfl⟩ := e
  generalize hps : candidates E s (sets b (sets next [])) i = ps at *
  generalize hd : (fun x => x == i || (sets b (sets next [])).contains x || ps.contains (.var x)) = drop at *
  generalize used g.b (g.fault :: changed 0 now) (ps.length + 1) = keep at *
  generalize limitOf s c i = lim at *
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq] at eg ey
  obtain ⟨⟨⟨⟨pc, i0⟩, ni⟩, c0⟩, ct⟩ := eg
  subst ey
  have di : (bare s drop).vars.get i = none := by
    cases q : (bare s drop).vars.get i with
    | none => rfl
    | some a => have := (keepVars_get q).2.2; subst hd; simp at this
  obtain ⟨lo, lm, ho⟩ := I.once _ _ _ _ _ _ _ _ _ eo pc
  obtain ⟨lr, b1, f1, rfl⟩ := repeated_le (F := F) er
  obtain ⟨la, ⟨b2, f2, rfl⟩, ha⟩ := asked_some (I.expr c) pc ea
  have k1 := setAll_keeps ps vals' { bare s drop with b := b1, fault := f1 }
  have k2 := setP_keeps (setAll { bare s drop with b := b1, fault := f1 } ps vals') (.var i) ⟨cst count, count, count⟩
  have fine1 : ∀ σ, b2.Holds F σ ∧ den σ f2 = 0 → Fine F σ { bare s drop with b := b1, fault := f1 } := fun σ c => by
    have := la.fine σ c
    simp only [Fine, k2.1, k2.2.1, k1.1, k1.2.1] at this
    exact this
  refine ⟨⟨Bld.le_trans lr.b (by have := la.b; rwa [k2.1, k1.1] at this), fun σ c => lr.fine σ (fine1 σ c),
    Nat.le_of_eq k1.2.2.1.symm, fun r _ l => bare_live (d := drop) (by
      have := k1.2.2.2 r (by cases r <;> exact l)
      cases r <;> exact this)⟩, fun Γ σ v0 m0 G f R0 => ?_⟩
  obtain ⟨B, sh, Rb⟩ := bare_ok R0 drop
  have iv : i < (bare s drop).nvars := (R0.vars.2 i _ i0).1
  obtain ⟨um, ut⟩ : u ∈ E.turns ∧ (matchTurn u keep now g.fault g.b).isSome = true :=
    ⟨List.mem_of_find?_eq_some eu, by have := List.find?_some eu; simp only [Bool.and_eq_true] at this; exact this.2⟩
  obtain ⟨⟨_, bm⟩, em⟩ := Option.isSome_iff_exists.1 ut
  obtain ⟨lm1, fin, hm⟩ := matchTurn_some (F := F) em
  obtain ⟨cs, ck⟩ := covers_ok B ec
  have base : bm.base = ps.length + 1 := by
    rw [lm1.1, lo.b.1, (setP_keeps ..).1, (setAll_keeps ..).1]; rfl
  have tot : total F = F := by
    obtain ⟨fn, pre⟩ := F
    exact congrArg (Calls.mk fn) (funext fun i => funext fun x => propext ⟨fun _ => O.total i x, fun _ => trivial⟩)
  -- one turn
  have turn : ∀ j vals y v m, j < count → Inv Γ σ (bare s drop) ps vals v m → v.getD i .unset = .int j →
      (∀ g, u.fault = some g → (F.fn g.1 ((argsAt keep vals j).map (den σ))).headD 0 = 0) →
      y.length = (changed 0 now).length → (∀ x, x < (changed 0 now).length →
        den σ (y.getD x (.c 0)) = (F.fn u.id ((argsAt keep vals j).map (den σ))).getD x 0) →
      ∃ due L, (∀ x, lm = some x → x ≠ i ∧ v.getD x .unset = .int L) ∧ due = (lm.isNone || decide (j < L)) ∧
        Wp P X c v m (fun y v' m' => v' = v ∧ m' = m ∧ y.truth = some due) Never ∧
        if due then Turned P X b next (fun v m => Inv Γ σ (bare s drop) ps (after 0 now vals y) v m ∧ v.getD i .unset = .int (j + 1)) v m
        else Inv Γ σ (bare s drop) ps (after 0 now vals y) v m := by
    intro j vals y v m jc ⟨R, ns, hh, hv⟩ vi hf yl hy
    have len : vals.length = ps.length := hv.length.trans hh.length.symm
    let xs := (vals.map (·.v) ++ [cst j]).map (den σ)
    let σ' := Fn.nodes F.fn ⟨bm.base, bm.body, []⟩ xs
    have holds : bm.Holds F σ' := tot ▸ finish_holds fin [] xs
    have inp : ∀ x, x ≤ ps.length → σ' x = den σ ((vals.map (·.v) ++ [cst j]).getD x .poison) := fun x hx => by
      have : x < (vals.map (·.v) ++ [cst j]).length := by simp; omega
      rw [show σ' x = xs.getD x 0 from Fn.nodes_in F _ xs x (by show x < bm.base; omega)]
      simp only [xs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem this, Option.map_some, Option.getD_some]
    have args : keep.map σ' = (argsAt keep vals j).map (den σ) := by
      simp only [argsAt, List.map_map]
      exact List.map_congr_left fun x hx => inp x (Nat.le_of_ble_eq_true (List.all_eq_true.1 ek x hx))
    have olds : ∀ x a, vals[x]? = some a → σ' (0 + x) = den σ a.v := fun x a e => by
      have l := (List.getElem?_eq_some_iff.1 e).1
      rw [Nat.zero_add, inp x (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using l), List.getElem?_map, e]
      rfl
    have cnt : σ' ps.length = BitVec.ofNat 64 j := by
      rw [inp _ (Nat.le_refl _), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [len])]
      simp [len, den, cst]
    have jn : (σ' ps.length).toNat = j := by
      rw [cnt, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold top at ct; omega)
    have jn' : (σ' ps.length + 1).toNat = j + 1 := by
      rw [BitVec.toNat_add, jn]; exact Nat.mod_eq_of_lt (by unfold top at ct; show j + 1 < _; omega)
    obtain ⟨m1, m2⟩ := hm σ' holds
    have T := O.turns u um
    have fg : Fine F σ' g := ⟨holds.mono lm1, by
      cases q : u.fault with
      | none => simpa only [q] using m2
      | some z =>
        simp only [q] at m2
        have := hf z q
        rwa [T.2 z q, ← args, ← m2] at this⟩
    have R1 := setAll_rel ((covered (σ' := σ') B R.shape (fun _ _ e => e) R).withB (Bld.init (ps.length + 1)) (cst 0)) hh
      (nodes_is (x := []) sh hh hv olds)
    have R2 := setP_rel (p := .var i) (a := ⟨.n ps.length, count - 1, count - 1⟩) R1.1 ⟨R1.2.2.1 ▸ iv, vi⟩ ⟨jn.symm, by show j ≤ count - 1; omega⟩
    obtain ⟨due, L, h1, h2, h3, h4⟩ := ho Γ σ' v m G fg R2.1
    have back : ∀ v m, Rel Γ σ' g v m → Inv Γ σ (bare s drop) ps (after 0 now vals y) v m := fun v m R => by
      obtain ⟨ns', a1, a2⟩ := getAll_has R en
      refine ⟨covered B cs ck R, ns', a2.mono fun _ _ _ z => z.shape cs.symm, after_is a1 hv (hh.length.symm.trans a2.length) olds ?_⟩
      rw [m1, args, ← T.1]
      have l2 : (F.fn u.id ((argsAt keep vals j).map (den σ))).length = (changed 0 now).length := by
        rw [T.1, ← args, ← m1, List.length_map]
      refine List.ext_getElem (by simp [yl, l2]) fun x a1 a2 => ?_
      have := hy x (l2 ▸ a2)
      simp only [List.length_map] at a1
      simpa [List.getD, a1, a2] using this
    refine ⟨due, L, h1, jn ▸ h2, h3, ?_⟩
    cases due
    · exact back _ _ h4
    · exact Turned.mono h4 fun v m h => ⟨back _ _ h.1, jn' ▸ h.2.1⟩
  have main : ∀ k vals b0 f0, k ≤ count → repeated ⟨u, keep, now⟩ count k vals { bare s drop with b := b0, fault := f0 } =
        some (vals', { bare s drop with b := b1, fault := f1 }) →
      (∀ v m x L, lm = some x → x ≠ i → v.getD x .unset = .int L → L ≤ count - k → Inv Γ σ (bare s drop) ps vals v m →
        Inv Γ σ (bare s drop) ps vals' v m) ∧
      ∀ v m, Inv Γ σ (bare s drop) ps vals v m → v.getD i .unset = .int (count - k) →
        Wp P X (.loop (.seq (.ite c .unset .brk) b) next) v m (fun _ => Inv Γ σ (bare s drop) ps vals') Never := by
    intro k
    induction k with
    | zero =>
      intro vals b0 f0 _ e
      replace e := pure_some e; obtain ⟨rfl, _⟩ := e
      refine ⟨fun _ _ _ _ _ _ _ _ h => h, fun v m h vi => Wp.unroll (Wp.seq (Wp.ite (Wp.never ?_)))⟩
      have R1 := h.rel b1 f1
      have R2 := setP_rel (p := .var i) (a := ⟨cst count, count, count⟩) R1.1 ⟨R1.2.2.1 ▸ iv, vi⟩ (cst_is' ct (Nat.le_refl _))
      refine (ha Γ σ v m G f R2.1).mono (fun _ _ _ z => ?_) fun _ _ _ z => z
      obtain ⟨rfl, rfl, _, z⟩ := z
      cases z
      exact Wp.brk ⟨nofun, h⟩
    | succ k ih =>
      intro vals b0 f0 hk e
      obtain ⟨y, b3, f3, e', _, q⟩ := repeated_step (F := F) e
      obtain ⟨q1, q2, q3⟩ := q σ ((repeated_le e').1.fine σ (fine1 σ f))
      obtain ⟨ih1, ih2⟩ := ih _ _ _ (by omega) e'
      refine ⟨fun v m x L e1 e2 e3 e4 h => ?_, fun v m h vi => ?_⟩
      · have sz : i < v.size := h.1.vars.1 ▸ iv
        obtain ⟨due, L', h1, h2, _, h4⟩ := turn (count - (k + 1)) vals y _ m (by omega) (h.free di ni (.int (count - (k + 1))))
          (by simp [sz]) q1 q2 q3
        have : L' = L := by
          have := (h1 x e1).2
          simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm e2)] at this e3
          exact Val.int.inj (this.symm.trans e3)
        subst this
        rw [h2, e1, if_neg (by simp; omega)] at h4
        exact ih1 v m x L' e1 e2 e3 (by omega) (set_back v i _ ▸ h4.free di ni _)
      · obtain ⟨due, L, h1, h2, h3, h4⟩ := turn (count - (k + 1)) vals y v m (by omega) h vi q1 q2 q3
        refine Wp.unroll (Wp.seq (Wp.ite (Wp.never (h3.mono (fun _ _ _ z => ?_) fun _ _ _ z => z))))
        obtain ⟨rfl, rfl, z⟩ := z
        rw [z, Opt_some]
        cases due
        · refine Wp.brk ⟨nofun, ?_⟩
          cases lm with
          | none => cases h2
          | some x => exact ih1 _ _ x L rfl (h1 x rfl).1 (h1 x rfl).2 (by simp at h2; omega) h4
        · refine Wp.unset (Wp.never (Wp.mono h4 (fun _ _ _ z => z.mono (fun _ _ _ z => ih2 _ _ z.1 ?_) fun _ _ _ z => z) fun _ _ _ z => z))
          rw [z.2]; congr 1; omega
  obtain ⟨ns, a1, a2⟩ := getAll_has R0 ev
  refine Wp.never (((main count vals s.b s.fault (Nat.le_refl _) er).2 v0 m0 ⟨Rb, ns, a2.mono fun _ _ _ z => z.shape sh.symm, a1⟩
    (by rw [Nat.sub_self]; exact (R0.vars.2 i _ i0).2)).mono (fun _ v m h => ⟨(h.rel b1 f1).1.withB _ _, _, rfl, den_one σ⟩) fun _ _ _ z => z)

theorem ind (O : E.Ok P X F) : ∀ n, Ind E P X F n
  | 0 => by
    refine ⟨fun _ _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun _ _ _ _ e => ?_, fun _ _ _ _ _ e => ?_,
      fun _ _ _ _ _ e => ?_, fun _ _ _ _ _ e => ?_, fun _ _ _ _ _ _ _ e => ?_, fun _ _ _ _ _ _ _ _ _ e => ?_,
      fun _ _ _ _ _ _ _ e => ?_⟩ <;> simp only [expr, exprs, call, stmt, both, rest, loop, turn, once, outline] at e <;>
      exact (fail_some e).elim
  | n + 1 =>
    have I := ind O n
    ⟨expr_step O I, exprs_step I, fun _ _ _ _ _ => call_step O I, stmt_step I, both_step I, rest_step I, loop_step I, turn_step I,
     fun _ _ _ _ _ _ _ _ _ => once_step I, outline_step O I⟩

theorem call_sound (O : E.Ok P X F) {n f args s r t} (e : call E n f args s = some (r, t)) :
    Le F s t ∧ ∀ (Γ : Ctx) σ v m xs, Γ.Ok E P → Fine F σ t → Rel Γ σ s v m →
      Args Γ σ s args xs → Call P X f xs m fun x m' => Rel Γ σ t v m' ∧ r.Is Γ σ t x := (ind O n).call _ _ _ _ _ e

end NistP.Edge.Sym
