import Model.PF2.BlkPsiB
/-! The launch of a phase. -/
namespace E2E.PF2.Bk
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog E2E.LF
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unif unifNat key10 kitDraw iid tab Lighter.Row.trial Lighter.each picks Lighter.Layer.choose

theorem look_ne {I V : Type} [DecidableEq I] {i j : I} (v : V) (τ : Table I V) (h : i ≠ j) : look ((i, v) :: τ) j = look τ j := if_neg h
theorem gPt_len {ψ : List FP} (h : key10.Supp ψ) (j : Nat) : (gPt ψ j).length = 52 := by
  unfold key10 at h
  obtain ⟨x, -, rfl⟩ := supp_map h
  unfold tab
  simp [gPt, six, tab, List.length_flatMap]; rfl
theorem ov_len {ψ : List FP} (hψ : key10.Supp ψ) (l : List Y) {ov : Tb} (h : ∀ e ∈ ov, e.1.length = 52) :
    ∀ e ∈ (tab 3 (gPt ψ)).zip l ++ ov, e.1.length = 52 := fun e he => by
  rcases List.mem_append.1 he with he | he
  · have := (List.of_mem_zip (a := e.1) (b := e.2) he).1
    unfold tab at this
    obtain ⟨j, -, e⟩ := List.mem_map.1 this
    rw [← e]; exact gPt_len hψ j
  · exact h e he
theorem mark_get {ν : Nat × Nat → Option Lighter.Nonce} {j N} (h : ν j = some N) (l : List (Nat × Nat)) (c : Bool) :
    Lighter.mark ν l c j = some (if j ∈ l then { N with free := c } else N) := by
  unfold Lighter.mark; split <;> simp only [h, Option.map_some]

variable {E : Env} {k : FKey} {w : Nat → Int} {n : Nat}
theorem rel_psi {s : S3 × (PSt × Tb)} {s' : SW × Lighter.StS} (h : Rel E k w n s s') {b : Nat} {B : HBat} {I ts M} (hB : s.1.1.bats[b]? = some B)
    (ok : PsiOk B.K b I ts (s.1.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.1.ret) {e μ tr} {τ : Tb} (he : s.1.2.1.e = some e)
    (x : Lighter.Ext s.2.2 τ) (t1 : look τ (k.key E e).pk = some tr) (t2 : look τ (bytesOf tr ++ M) = some μ) {R R' : Option (List Row)}
    (rr : RowsRel I R R') (bk : List (Nat × Nat)) (b1 : ∀ j ∈ bk, j ∈ (nonces I).map (b, ·))
    (b2 : ∀ r g m a, R = some r → firstChalIx (bits r) = some g → g / 2 < m → (nonces I)[m]? = some a → (b, a) ∈ bk)
    (ph : List Lighter.Phase) (hp : ph.length = s'.2.phases.length + 1) {ψ : List FP} (hψ : key10.Supp ψ) (l : List Y) :
    Rel E k w n (({ s.1.1 with phs := s.1.1.phs ++ [{ b := b, I := I, ts := ts, rows := R }] }, s.1.2.1, M :: s.1.2.2),
        ({ ov := (tab 3 (gPt ψ)).zip l ++ s.2.1.ov, vals := ((b, phNo I, none), l) :: s.2.1.vals, opened := ((b, phNo I, none), ψ) :: s.2.1.opened }, τ))
      (({ s'.1.1 with phs := s'.1.1.phs ++ [{ b := b, I := I, ts := ts, rows := R' }] }, (tab 3 (gPt ψ)).zip l ++ s'.1.2.1, s'.1.2.2),
        ⟨{ s'.2.low with tbl := τ, used := μ :: s'.2.low.used }, s'.2.blocks,
          Lighter.mark (Lighter.mark s'.2.nonce ((nonces I).map (b, ·)) false) bk true, ph⟩) := by
  obtain ⟨c1, -, c3⟩ := codes_psi h.codes ok { b := b, I := I, ts := ts, rows := R } rfl rfl
  refine ⟨by rw [h.ov], ov_len hψ l h.len52, rfl, h.kr, fun ν hν => ?_, h.ret, h.nb, h.bats, h.cap, by simp [h.np], fun u φ φ' e e' => ?_,
    fun φ hφ => ?_, c1, h.low, h.blocks, by simp [hp, h.phases], fun b' B' hb' a ha => ?_, fun b' p' hn => ?_, fun b' p' x hn => ?_,
    fun φ hφ x i j ρ e1 e2 e3 => ?_⟩
  · rcases List.mem_cons.1 hν with rfl | hν
    · exact ⟨e, he, M, List.mem_cons_self, tr, t1, t2⟩
    · exact h.listed.ext (fun _ => List.mem_cons_of_mem _) x ν hν
  · rcases get_snoc e with a | ⟨a, rfl⟩ <;> rcases get_snoc e' with a' | ⟨a', rfl⟩
    · exact h.phs u _ _ a a'
    · have := (List.getElem?_eq_some_iff.1 a).1; have := h.np; omega
    · have := (List.getElem?_eq_some_iff.1 a').1; have := h.np; omega
    · exact ⟨rfl, rfl, rfl, rfl, rr, fun x e => nomatch e⟩
  · rcases List.mem_append.1 hφ with a | a
    · exact h.inb φ a
    · rw [List.mem_singleton.1 a]; exact (List.getElem?_eq_some_iff.1 hB).1
  · obtain ⟨N, a1, a2, a3, a4, a5⟩ := h.non b' B' hb' a ha
    refine ⟨_, mark_get (mark_get a1 _ _) _ _, ?_, ?_, ?_, fun ⟨c, e1, e2⟩ => ?_⟩
    · split <;> split <;> exact a2
    · split <;> split <;> exact a3
    · split <;> split <;> exact a4
    · rcases c3 b' c e2 with ⟨q1, q2⟩ | ⟨rfl, ρ, j, m, q1, q2, q3, q4⟩
      · have no : (b', a) ∉ (nonces I).map (b, ·) := fun m => by
          obtain ⟨a', m1, m2⟩ := List.mem_map.1 m
          cases m2
          exact q2 rfl (e1 ▸ m1)
        rw [if_neg fun m => no (b1 _ m), if_neg no]
        exact a5 ⟨c, e1, q1⟩
      · rw [if_pos (b2 ρ j m a q1 q2 q3 (e1 ▸ q4))]
  · have ne : ((b, phNo I, none) : Ix2) ≠ (b', p', none) := fun e => by
      exact hn ⟨_, List.mem_append_right _ (List.mem_singleton_self _), (Prod.mk.inj e).1, (Prod.mk.inj (Prod.mk.inj e).2).1⟩
    rw [look_ne _ _ ne, look_ne _ _ ne]
    exact h.v1 b' p' fun ⟨φ, a, q⟩ => hn ⟨φ, List.mem_append_left _ a, q⟩
  · rw [look_ne _ _ (by simp), look_ne _ _ (by simp)]
    exact h.v2 b' p' x fun ⟨φ, a, q⟩ => hn ⟨φ, List.mem_append_left _ a, q⟩
  · rw [look_ne _ _ (by simp), look_ne _ _ (by simp)]
    rcases List.mem_append.1 hφ with a | a
    · exact h.v3 φ a x i j ρ e1 e2 e3
    · rw [List.mem_singleton.1 a] at e1; cases e1

/-- Test and Release after the phase φ was added. -/
theorem try_none (σ : Lighter.StS) (ph : List Lighter.Phase) (hσ : σ.phases = ph ++ [.done]) (g) :
    ((tryPhase ph.length).run (KL.stepS E.sib (cutA (E.xa k.rho)) (keyC k w)) σ).E g = g (none, σ) := by
  simp only [tryPhase, run, E_bind, Lighter.Layer.stepS, hσ, List.getElem?_concat_length, E_pure]
theorem try_some (σ : Lighter.StS) (ph : List Lighter.Phase) (l) (hσ : σ.phases = ph ++ [.fixed l]) (g) :
    ((tryPhase ph.length).run (KL.stepS E.sib (cutA (E.xa k.rho)) (keyC k w)) σ).E g =
      (Lighter.each (fun e : Lighter.Ent => e.2.1.R.trial (e.2.1.R.expo k.s e.2.1.x e.2.2.1) (e.2.1.R.expo k.s e.2.1.x e.2.2.2)) l).E fun r =>
        let j := (r.map (·.2)).findIdx (·.isSome)
        g (some (rowsW (r.map (·.1)) ((l[j]?).bind fun e => ((r.map (·.2)).getD j none).map fun s => (j, s, fun i => if i < 5 then
            polysQ e.2.1.y i + Sig.Assemble.toq (if s then e.2.2.2 else e.2.2.1) * polysQ k.s i else 0))),
          { σ with nonce := Lighter.mark σ.nonce ((l.drop (j + 1)).map (·.1)) true, phases := ph ++ [.done] }) := by
  simp only [tryPhase, run, E_bind, Lighter.Layer.stepS, hσ, List.getElem?_concat_length, E_pure, E_map, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, List.set_cons_zero]
  rfl
theorem z_eq (B : HBat) (a : Nat) {y : Nat → Int} (h : SameQ y (B.yb a)) (c : Sig.NP Int) {m : Nat} (hm : m < 1280) :
    B.z k a c m = (polysQ y (m / 256) + Sig.Assemble.toq c * polysQ k.s (m / 256)).coeff (m % 256) := by
  have ca : ∀ (a b : Sig.Assemble.Rq) j, (a + b).coeff j = a.coeff j + b.coeff j := fun _ _ _ => rfl
  have e : (polysQ y (m / 256)).coeff (m % 256) = (B.yb a m : Fq) := by
    unfold polysQ Sig.Assemble.ofInts
    rw [Sig.NP.coeff_ofCoeffs _ (Nat.mod_lt _ (by decide))]
    dsimp only
    rw [Nat.div_add_mod]
    exact (Sig.ZP.intCast_eq_iff _ _).2 (h m (by omega))
  rw [ca, e, HBat.z]

theorem ents_eq (b : Nat) (N : Nat → Lighter.Nonce) (as : List Nat) (cs : List Lighter.Two) :
    (as.map (b, ·)).zip ((as.map N).zip cs) = (as.zip cs).map fun y => (((b, y.1), N y.1, y.2) : Lighter.Ent) := by
  induction as generalizing cs with
  | nil => rfl
  | cons a as ih => cases cs with
    | nil => rfl
    | cons c cs => simp only [List.map_cons, List.zip_cons_cons, ih]
theorem outs_eq (B : HBat) (b : Nat) (N : Nat → Lighter.Nonce) (as : List Nat) (cs : List Lighter.Two) (er : List KitDraw) :
    ((((as.zip cs).map fun y => (((b, y.1), N y.1, y.2) : Lighter.Ent)).zip er).map fun x =>
      ((sc (rowL.expo k.s (B.d.nonce x.1.1.2) x.1.2.2.1) x.2 0, sc (rowL.expo k.s (B.d.nonce x.1.1.2) x.1.2.2.2) x.2 1),
        Lighter.Row.pick (bt (rowL.expo k.s (B.d.nonce x.1.1.2) x.1.2.2.1) x.2 0) (bt (rowL.expo k.s (B.d.nonce x.1.1.2) x.1.2.2.2) x.2 1))) =
      (as.zip (cs.zip er)).map (outAt k B) := by
  induction as generalizing cs er with
  | nil => rfl
  | cons a as ih => cases cs with
    | nil => rfl
    | cons c cs => cases er with
      | nil => rfl
      | cons e er => simp only [List.map_cons, List.zip_cons_cons, ih]; rfl

theorem step_psi (E : Env) (k : FKey) (w : Nat → Int) (n : Nat) (b : Nat) (I : List Nat) (M : Bytes)
    (kn : Nat → Nat → Fq) (ts : List Nat) : StepAt E k w n (.psi b I M kn ts) := by
  intro s s' h f f' hf hf'
  unfold wrap
  rw [E_map, E_map]
  simp only [fun3W, reduceCtorEq, false_and, if_false]
  simp only [fun3]
  cases hB : s.1.1.bats[b]? with
  | none => simp only [E_run_fail]; exact E_nonneg _ fun _ => hf' _
  | some B =>
  cases he : s.1.2.1.e with
  | none => simp only [E_run_fail]; exact E_nonneg _ fun _ => hf' _
  | some e =>
    obtain ⟨bn, W, hW, br⟩ := h.bat hB
    dsimp only
    by_cases ok : PsiOk B.K b I ts (s.1.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s.1.1.ret
    case neg => rw [if_pos ok, E_run_fail]; exact E_nonneg _ fun _ => hf' _
    have ok' : PsiOk W.K b I ts (s'.1.1.phs.map fun φ => (φ.b, φ.I, φ.ts)) s'.1.1.ret := by rw [br.K, h.tri, h.ret]; exact ok
    have he' : s'.1.2.2.2.e = some e := h.kr.e.trans he
    have sh := ok.1
    have len : 1 ≤ (nonces I).length ∧ (nonces I).length ≤ 3 := by have := sh.2.2.1; have := sh.2.1; simp [nonces]; omega
    obtain ⟨v1, v2⟩ := h.v1 b (phNo I) (codes_new h.codes ok)
    obtain ⟨-, c2, -⟩ := codes_psi h.codes ok { b := b, I := I, ts := ts, rows := none } rfl rfl
    have lt : ∀ a ∈ nonces I, a < 32 := fun a ha => br.k32 ▸ ok.2.2.1 a ha
    have exN : ∀ a, ∃ N : Lighter.Nonce, a ∈ nonces I → s'.2.nonce (b, a) = some N ∧ N.R = rowL ∧ N.x = B.d.nonce a ∧ SameQ N.y (B.yb a) ∧ N.free = true :=
      fun a => by
        by_cases ha : a ∈ nonces I
        · obtain ⟨N, a1, a2, a3, a4, a5⟩ := h.non b B hB a (lt a ha)
          exact ⟨N, fun _ => ⟨a1, a2, a3, a4, a5 (c2 a ha)⟩⟩
        · exact ⟨⟨rowL, fun _ => 0, fun _ => 0, true⟩, fun c => absurd c ha⟩
    obtain ⟨N, hN⟩ := Classical.axiomOfChoice exN
    simp only [funW, hW, he', ok, ok', not_true_eq_false, if_false, openP, run, E_bind, E_run_bind, E_pure]
    rw [stI_opn n _ _ (mem_ix bn sh.2.2.2.2.1).1 v1 v2, run_upH, h.tbl]
    have e3 : (pool n).len (b, phNo I, none) = (nonces I).length + (3 - (nonces I).length) := by
      show 3 = _; omega
    let Wd : List (Nat → Fq) := (nonces I).map fun a m => B.w E k a m + kn a m
    let F : List Y → List FP → List KitDraw → List (Option Lighter.Two) → Tb → Rat := fun l ψ er o τ =>
      f (.p ψ, (({ s.1.1 with phs := s.1.1.phs ++ [⟨b, I, ts, (o.mapM id).map fun cs => rowsOf k B I ts er (flatP cs), none⟩] }, s.1.2.1, M :: s.1.2.2),
        ({ ov := (tab 3 (gPt ψ)).zip l ++ s.2.1.ov, vals := ((b, phNo I, none), l) :: s.2.1.vals, opened := ((b, phNo I, none), ψ) :: s.2.1.opened }, τ)))
    refine Rat.le_trans (le_of_eq' (b := ((muProg (k.key E e) M).run (lazy (univ Y)) s.2.2).E fun u => (iid (unifT Y) (nonces I).length).E fun ds =>
      ((picks E (E.xa k.rho) u.1 (Wd.zip ds)).run (lazy (univ Y)) u.2).E fun o => (iid kitDraw (nonces I).length).E fun er =>
        (iid (unifT Y) (3 - (nonces I).length)).E fun rest => key10.E fun ψ => F (ds ++ rest) ψ er o.1 o.2) ?_) ?_
    · rw [e3, iid_split, ok.2.2.2.1, E_comm (_ : Dist (Y × Tb))]
      refine E_congr_supp fun ds hds => ?_
      have zl : ∀ rest, Wd.zip (ds ++ rest) = Wd.zip ds := fun rest => by
        rw [← List.append_nil Wd, List.zip_append (by rw [iid_length _ _ hds, List.length_map]), List.zip_nil_left, List.append_nil, List.append_nil]
      calc _ = (iid (unifT Y) (3 - (nonces I).length)).E fun rest => key10.E fun ψ => (iid kitDraw (nonces I).length).E fun er =>
            ((muProg (k.key E e) M).run (lazy (univ Y)) s.2.2).E fun u =>
              ((picks E (E.xa k.rho) u.1 (Wd.zip ds)).run (lazy (univ Y)) u.2).E fun o => F (ds ++ rest) ψ er o.1 o.2 := by
            refine E_congr _ fun rest => E_congr_supp fun ψ hψ => ?_
            simp only [run, E_bind]
            refine E_congr _ fun er => ?_
            rw [E_run_map, run_liftP _ (asks_bind (asks_mu _ M) fun _ => asks_picks ..) _ (ov_len hψ _ h.len52), E_run_bind]
            rw [← zl rest]
            rfl
        _ = _ := swap5 ((muProg (k.key E e) M).run (lazy (univ Y)) s.2.2) (fun u => (picks E (E.xa k.rho) u.1 (Wd.zip ds)).run (lazy (univ Y)) u.2)
          (iid kitDraw (nonces I).length) (iid (unifT Y) (3 - (nonces I).length)) key10 fun u o er rest ψ => F (ds ++ rest) ψ er o.1 o.2
    · refine E_mono_supp fun u hu => ?_
      obtain ⟨tr, t1, t2⟩ := mu_supp _ _ _ hu
      have x1 := run_ext _ _ hu
      have mp : ((((nonces I).map fun a => ((b, a, vq (kn a)) : Lighter.Pos)).map fun p => (p.1, p.2.1))) = (nonces I).map (b, ·) := by
        rw [List.map_map]; rfl
      have ws : ((((nonces I).map fun a => ((b, a, vq (kn a)) : Lighter.Pos)).zip ((nonces I).map N)).map fun p i =>
          KL.abar (cutA (E.xa k.rho)) p.2.y i + p.1.2.2 i) = ((nonces I).map fun a =>
            ((fun i => KL.abar (cutA (E.xa k.rho)) (N a).y i + vq (kn a) i, fun m => B.w E k a m + kn a m) : Lighter.Vq × (Nat → Fq))).map (·.1) := by
        rw [List.zip_map', List.map_map, List.map_map]; rfl
      have cond : 1 ≤ (nonces I).length ∧ (nonces I).length ≤ 20 ∧ ((nonces I).map (b, ·)).Nodup ∧ ((nonces I).map N).all (·.free) = true :=
        ⟨len.1, by omega, List.Pairwise.map _ (fun _ _ h e => h (Prod.mk.inj e).2) sh.2.2.2.2.2.2, by
          rw [List.all_map, List.all_eq_true]; exact fun a ha => (hN a ha).2.2.2.2⟩
      simp only [stF, Lighter.Layer.stepS, mp, mapM_of (b, ·) s'.2.nonce N (nonces I) fun a ha => (hN a ha).1, List.length_map, cond, and_self, if_true,
        E_map, ws]
      rw [choose_eq E (E.xa k.rho) u.1 _ (fun x hx i hi => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        dsimp only
        rw [show KL.abar (cutA (E.xa k.rho)) (N a).y = _ from abar_vq _ _, vq_add]
        refine congrFun (vq_congr fun m hm => ?_) i
        unfold HBat.w
        rw [abar_mod _ (hN a ha).2.2.2.1 (by omega)])]
      rw [List.length_map, List.map_map]
      refine E_mono_supp fun ds hds => E_mono_supp fun o ho => ?_
      have dl := iid_length _ _ hds
      have ol : o.1.length = (nonces I).length := by
        have := ends_supp (picks_len ..) _ ho
        simp only [Wd, List.length_zip, List.length_map, dl, Nat.min_self] at this
        exact this
      have x2 := run_ext _ _ ho
      have fs : (ds.zip o.1).map (·.1) = ds := List.map_fst_zip (by omega)
      have pl : s'.1.1.phs.length = s'.2.phases.length := h.np.trans h.phases.symm
      have zl : (ds.zip o.1).length = (nonces I).length := by rw [List.length_zip, dl, ol, Nat.min_self]
      dsimp only
      rw [fs, mapM_zip _ _ (by omega), zl, E_run_bind, pl]
      cases hm : o.1.mapM id with
      | none =>
        rw [try_none _ _ rfl]
        simp only [run, E_bind, E_pure]
        refine E_le_const _ (E_nonneg _ fun _ => E_nonneg _ fun _ => hf' _) fun er _ => E_mono _ fun rest => E_mono_supp fun ψ hψ => ?_
        have R := rel_psi h hB ok he (fun a c z => x2 a c (x1 a c z)) (x2 _ _ t1) (x2 _ _ t2) (R := none) (R' := none) trivial [] nofun nofun
          (s'.2.phases ++ [.done]) (by simp) hψ (ds ++ rest)
        simp only [F, hm]
        exact hf _ _ _ R
      | some cs =>
        have cl : cs.length = (nonces I).length := (mapM_len hm).trans ol
        dsimp only
        rw [ents_eq, try_some _ _ _ rfl, each_trial (fun e : Lighter.Ent => rowL.expo k.s (B.d.nonce e.1.2) e.2.2.1)
          (fun e => rowL.expo k.s (B.d.nonce e.1.2) e.2.2.2) _ _ (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            have q := hN y.1 (List.of_mem_zip hy).1
            simp only [q.2.1, q.2.2.1]), List.length_map, List.length_zip, cl, Nat.min_self]
        refine E_mono_supp fun er her => ?_
        have el := iid_length _ _ her
        try dsimp only
        rw [outs_eq]
        simp only [run, E_bind, E_pure]
        refine E_mono _ fun rest => E_mono_supp fun ψ hψ => ?_
        simp only [F, hm, Option.map_some, rowsOf_eq k B cl el ok.2.2.2.1 ok.2.2.2.2.1]
        have xl : ((nonces I).zip (cs.zip er)).length = (nonces I).length := by simp [cl, el]
        have lk : ∀ (j : Nat) x, ((nonces I).zip (cs.zip er))[j]? = some x → x.1 ∈ nonces I ∧
            (((nonces I).zip cs).map fun y => (((b, y.1), N y.1, y.2) : Lighter.Ent))[j]? = some ((b, x.1), N x.1, x.2.1) := fun j x hx => by
          obtain ⟨a1, a2⟩ := List.getElem?_zip_eq_some.1 hx
          refine ⟨List.mem_of_getElem? a1, ?_⟩
          have a3 : ((nonces I).zip cs)[j]? = some (x.1, x.2.1) := List.getElem?_zip_eq_some.2 ⟨a1, (List.getElem?_zip_eq_some.1 a2).1⟩
          rw [List.getElem?_map, a3]; rfl
        have ll : (((nonces I).zip cs).map fun y => (((b, y.1), N y.1, y.2) : Lighter.Ent)).length = (nonces I).length := by simp [cl]
        have lm : ∀ x ∈ (((nonces I).zip cs).map fun y => (((b, y.1), N y.1, y.2) : Lighter.Ent)), x.1 ∈ (nonces I).map (b, ·) := fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact List.mem_map_of_mem (List.of_mem_zip hy).1
        generalize (((nonces I).zip cs).map fun y => (((b, y.1), N y.1, y.2) : Lighter.Ent)) = L at lk ll lm ⊢
        have a1 : ∀ (m : Nat) a, (nonces I)[m]? = some a → ∃ x, ((nonces I).zip (cs.zip er))[m]? = some x ∧ x.1 = a := fun m a hm => by
          have := (List.getElem?_eq_some_iff.1 hm).1
          exact ⟨_, zip_get cl el (by omega), (List.getElem?_eq_some_iff.1 hm).2⟩
        generalize (nonces I).zip (cs.zip er) = X at xl lk a1 ⊢
        obtain ⟨r1, r2⟩ := rows_rel k B (I := I) X xl (by omega) (by omega)
          ((L[((X.map (outAt k B)).map (·.2)).findIdx (·.isSome)]?).bind fun e => (((X.map (outAt k B)).map (·.2)).getD
            (((X.map (outAt k B)).map (·.2)).findIdx (·.isSome)) none).map fun s => (((X.map (outAt k B)).map (·.2)).findIdx (·.isSome), s,
              fun i => if i < 5 then polysQ e.2.1.y i + Sig.Assemble.toq (if s then e.2.2.2 else e.2.2.1) * polysQ k.s i else 0))
          (by
            unfold chalIxOf
            have ol : ((X.map (outAt k B)).map (·.2)).length = L.length := by simp [xl, ll]
            generalize (X.map (outAt k B)).map (·.2) = os at ol ⊢
            generalize os.findIdx (·.isSome) = j
            cases c : L[j]? with
            | none =>
              have : os[j]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.1 c; omega)
              simp [List.getD_eq_getElem?_getD, this]
            | some z => simp only [Option.bind_some, Option.map_map]; rfl)
          (fun j s z x q hx m hm => by
            obtain ⟨y, y1, y2⟩ := Option.bind_eq_some_iff.1 q
            obtain ⟨s', -, y3⟩ := Option.map_eq_some_iff.1 y2
            cases y3
            obtain ⟨m1, m2⟩ := lk _ x hx
            rw [m2] at y1
            cases y1
            dsimp only
            rw [if_pos (show m / 256 < 5 by omega), z_eq B x.1 (hN _ m1).2.2.2.1 _ hm])
        refine hf _ _ _ (rel_psi h hB ok he (fun a c z => x2 a c (x1 a c z)) (x2 _ _ t1) (x2 _ _ t2) r1 _ (fun j hj => ?_) (fun r g m a q1 q2 q3 q4 => ?_)
          _ (by simp) hψ (ds ++ rest))
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
          exact lm x (List.mem_of_mem_drop hx)
        · cases q1
          obtain ⟨x, x3, rfl⟩ := a1 m a q4
          have := (lk m x x3).2
          rw [r2 g q2] at q3
          exact List.mem_map.2 ⟨_, List.mem_of_getElem? (i := m - (_ + 1)) (by rw [List.getElem?_drop, Nat.add_sub_cancel' q3]; exact this), rfl⟩

end E2E.PF2.Bk
