import LedgerRules.RecursiveGames
import LedgerRules.QuorumAuthority
import LedgerRules.FactHomomorphism
import LedgerRules.QuadSlotDuties
import LedgerRules.QuadSlotNaturality
import LedgerRules.VirtualSlotDuties
import LedgerRules.VirtualSlotNatural
/-! The finder lists only calls that the checks evaluate. trc o runs the gates on values and logs each hash gate met
on the way (both arms of a select: a circuit evaluates both). up gives inputs an empty log, so the log of V, S, Lift on
lifted inputs holds exactly the hash calls of that evaluation, and its values are those of val o (fst_hom, V_fst).
Proved inside the log: callsV, callsS, liftC, witC, itemC, factC, rowsQ, nfC and chkC of hGap and hQuad, aC and gC of virtLock.
Native code, run over logging Ops (tro): treeC (root, frontier, edge), hdC, noteC, keyC, openC, auC, polQ, and the cell
and condition lists of devC on plain actions lie in the log of the words they name.
Not proved: that apply computes the roots named in chainC (ancsC, treesC; for fileC see FileLog), draftC, virtual actions in devC,
callsL. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Safe.CallTrace
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth}
abbrev Lg (W α : Type) := α × List (Call W)
def trc (o : Ops W) : Alg (Lg W W) (Lg W U) (Lg W Bool) where
  H t xs := (o.H t (xs.map (·.1)), (t, xs.map (·.1)) :: xs.flatMap (·.2))
  Hb b s t xs := (o.H (if b.1 then s else t) (xs.map (·.1)), (if b.1 then s else t, xs.map (·.1)) :: (xs.flatMap (·.2) ++ b.2))
  nd t b c s := ((val o).nd t b.1 c.1 s.1, (t, if b.1 then [s.1, c.1] else [c.1, s.1]) :: (c.2 ++ (s.2 ++ b.2)))
  pk a b c d := ((val o).pk a.1 b.1 c.1 d.1, a.2 ++ b.2 ++ c.2 ++ d.2)
  cN x := (x, [])
  cB b := (b, [])
  sel b x y := (if b.1 then x.1 else y.1, x.2 ++ (y.2 ++ b.2))
  selN b x y := (if b.1 then x.1 else y.1, x.2 ++ (y.2 ++ b.2))
  ltW x y := (o.lt x.1 y.1, x.2 ++ y.2)
  lt x y := (x.1 < y.1, x.2 ++ y.2)
  add x y := (x.1 + y.1, x.2 ++ y.2)
  sub x y := (x.1 - y.1, x.2 ++ y.2)
  bits bs := ((val o).bits (bs.map (·.1)), bs.flatMap (·.2))
  odd x := ((val o).odd x.1, x.2)
  and x y := (x.1 && y.1, x.2 ++ y.2)
  or x y := (x.1 || y.1, x.2 ++ y.2)
  not x := (!x.1, x.2)
def fst : Fn (Lg W W) (Lg W U) (Lg W Bool) W U Bool := ⟨(·.1), (·.1), (·.1)⟩
def up : Fn W U Bool (Lg W W) (Lg W U) (Lg W Bool) := ⟨(·, []), (·, []), (·, [])⟩
theorem fst_hom (o : Ops W) : Hom fst (trc o) (val o) := by constructor <;> intros <;> rfl
theorem fst_up {F} (t : ChainCircuits.Tr F) (x : F W U Bool) (z : W) : t.map fst (t.map up x) = x := by
  have := t.vars_flat x z 0 false
  rw [← this, t.comp, t.comp]; rfl
def chkLog : Chk (Lg W W) (Lg W U) (Lg W Bool) → List (Call W)
  | .eqW g x y => x.2 ++ (y.2 ++ g.2) | .eqN g x y => x.2 ++ (y.2 ++ g.2) | .isT g b => b.2 ++ g.2
def log (l : Cks (Lg W W) (Lg W U) (Lg W Bool)) : List (Call W) := l.flatMap fun c => chkLog c.2
/-- the traced run computes the checks themselves -/
theorem V_fst (hH : Hs.Nat) (hV : P.vt.Nat) (x w) : mapC fst (V (trc o) P Hs (x.map up) (w.map up)) = V (val o) P Hs x w := by
  rw [← V_hom (fst_hom o) P _ _ hH hV]; congr 1; exacts [fst_up .vpub x x.A, fst_up .vwit w x.A]
theorem S_fst (hA : Au.Nat) (x w) : mapC fst (S (trc o) P Au (x.map up) (w.map up)) = S (val o) P Au x w := by
  rw [← S_hom (fst_hom o) P hA]; congr 1; exact fst_up .swit w x.A

abbrev TrW (W : Type) := Lg W W
section
variable {l : Cks (TrW W) (Lg W U) (Lg W Bool)} {x y : TrW W} {xs : List (TrW W)}
theorem log_l {c g} (m : (c, .eqW g x y) ∈ l) : x.2 ⊆ log l := fun _ a => mem_flatMap.2 ⟨_, m, mem_append_left _ a⟩
theorem log_r {c g} (m : (c, .eqW g x y) ∈ l) : y.2 ⊆ log l :=
  fun _ a => mem_flatMap.2 ⟨_, m, mem_append_right _ (mem_append_left _ a)⟩
theorem log_sub {l'} (s : l ⊆ l') : log l ⊆ log l' := fun _ a => let ⟨c, m, b⟩ := mem_flatMap.1 a; mem_flatMap.2 ⟨c, s m, b⟩
theorem H_top {t ys} (e : xs.map fst.w = ys) : (t, ys) ∈ ((trc o).H t xs).2 := e ▸ .head _
theorem H_arg {t} (m : x ∈ xs) : x.2 ⊆ ((trc o).H t xs).2 := fun _ a => .tail _ (mem_flatMap.2 ⟨x, m, a⟩)
theorem Hb_top {b s t ys} (e : xs.map fst.w = ys) : (if b.1 then s else t, ys) ∈ ((trc o).Hb b s t xs).2 := e ▸ .head _
theorem Hb_arg {b s t} (m : x ∈ xs) : x.2 ⊆ ((trc o).Hb b s t xs).2 :=
  fun _ a => .tail _ (mem_append_left _ (mem_flatMap.2 ⟨x, m, a⟩))
theorem sel_l (o : Ops W) {b} : x.2 ⊆ ((trc o).sel b x y).2 := subset_append_left ..
theorem sel_r (o : Ops W) {b} : y.2 ⊆ ((trc o).sel b x y).2 := fun _ a => mem_append_right _ (mem_append_left _ a)
theorem climb_log (t) : ∀ (p : Path (TrW W) (Lg W Bool)) (x : TrW W),
    x.2 ++ climbC o t x.1 (mapP fst p) ⊆ ((trc o).climb t x p).2
  | [], _ => by simp [climbC, ndC, mapP, AppendTrees.calls, Alg.climb]
  | ((b, k), s) :: p, x => by
    refine Subset.trans (fun c m => ?_) (climb_log t p ((trc o).nd t (b, k) x s))
    rcases mem_append.1 m with m | m
    · exact mem_append_left _ (.tail _ (mem_append_left _ m))
    · cases b <;> exact (mem_cons.1 m).elim (fun e => mem_append_left _ (e ▸ .head _)) (mem_append_right _)
end

/-- the slots' lists name calls of their own gates; the nullifier reads its key -/
structure InLog (N : SC o P Hs) : Prop where
  nf : ∀ mk j, mk.2 ++ N.nfC mk.1 j.1 ⊆ (Hs.Nf (trc o) mk j).2
  chk : ∀ hr e ps rs, N.chkC hr.1 e.1 (ps.map (mapH fst)) (rs.map (Row.map fst)) ⊆ log (Hs.chk (trc o) hr e ps rs)
  a : ∀ h r, N.aC h.1 (r.map fst) ⊆ (P.vt.a (trc o) h r).2
  g : ∀ h e r, N.gC h.1 e.1 (r.map fst) ⊆ (P.vt.a (trc o) h r).2 ++ (P.vt.key (trc o) h e r).2.1.2 ++ (P.vt.g (trc o) h e r).1.2 ++
    (P.vt.g (trc o) h e r).2.2 ++ (P.vt.leaf (trc o) h e r).2.2 ++ log (P.vt.chk (trc o) h e r)

variable (on : ∀ c, P.off c = false)
include on
theorem u_off {W N B} {A : Alg W N B} (c x) : u A P c x = x := by simp [u, on]
theorem link_log (l : ChainCircuits.Link (TrW W) (Lg W U) (Lg W Bool)) : l.rk.2 ++ l.b.2 ++ linkC o P (l.map fst) ⊆ (l.cell (trc o) P).2 := by
  have h := fst_hom o
  have r : (l.rest (trc o) P).2 ⊆ (l.cell (trc o) P).2 := H_arg (.tail _ (.head _))
  simp only [linkC, append_subset, cons_subset, nil_subset, and_true]
  exact ⟨⟨H_arg (.head _), (H_arg (.head _)).trans r⟩, r (H_top (by hom h [u_on on, uN_on on]; rfl)),
    H_top (by hom h [rest_hom h]; rfl)⟩
theorem pos_log (p : Pos (TrW W) (Lg W U) (Lg W Bool)) (r) :
    posC o P r.1 (p.map fst) ⊆ (p.a (trc o) P r).2 ++ (p.mkk (trc o) P).2 := by
  have h := fst_hom o
  have d : (desc (trc o) P p.sp p.z (p.cm (trc o) P r)).2 ⊆ (p.a (trc o) P r).2 ++ (p.mkk (trc o) P).2 :=
    (sel_r o).trans (subset_append_left ..)
  have c : (p.cm (trc o) P r).2 ⊆ _ := Subset.trans (Hb_arg (by rw [u_off on]; exact .tail _ (.head _))) d
  have k : (kOf (trc o) p.t (p.y (trc o) P r)).2 ⊆ _ := ((sel_l o).trans (H_arg (.head _))).trans c
  have y : (p.y (trc o) P r).2 ⊆ _ := (H_arg (.tail _ (.head _))).trans k
  have d := d (Hb_top (ys := [p.z.1, (p.map fst).cm (val o) P r.1]) (by hom h [u_on on, cm_hom h]; rfl))
  have n := y (Hb_arg (.tail _ (.head _)) ((sel_l o) (H_top rfl)))
  have y := y (Hb_top (ys := [if p.sp.1 then p.o.1 else r.1, if p.sp.1 then o.H DomainTagNumber.nk [p.x.1] else p.x.1])
    (by hom h [u_on on]; rfl))
  refine cons_subset.2 ⟨c (H_top (by hom h [Pos.k, Pos.psi, kOf_hom h, y_hom h]; rfl)), ?_⟩
  rw [on] at d
  show (if p.sp.1 then _ else _ : List (Call W)) ⊆ _
  cases e : p.sp.1 <;> rw [e] at d y <;> simp only [Bool.false_eq_true, ite_false, ite_true, cons_subset, nil_subset, and_true]
  · exact ⟨y, d⟩
  · exact ⟨n, y, k (H_top (by hom h [y_hom h]; rfl)), mem_append_right _ (H_top (by hom h [u_on on]; rfl)), d⟩

omit on in
theorem gate_log (g) (l : Cks (TrW W) (Lg W U) (Lg W Bool)) : log l ⊆ log (l.map fun c => (c.1, c.2.gate (trc o) g)) := fun a m => by
  obtain ⟨⟨_, c⟩, mc, m⟩ := mem_flatMap.1 m
  refine mem_flatMap.2 ⟨_, mem_map_of_mem mc, ?_⟩
  cases c <;> simp only [chkLog, Chk.gate, trc, mem_append] at m ⊢ <;> grind
omit on in
theorem zip_snd {α β} {a : List α} {b : List β} (h : b.length ≤ a.length) {y} (m : y ∈ b) : ∃ x, (x, y) ∈ a.zip b := by
  rw [← map_snd_zip (l₁ := a) h] at m; obtain ⟨q, k, rfl⟩ := mem_map.1 m; exact ⟨q.1, k⟩

theorem V_log {N : SC o P Hs} (s : InLog N) (hV : P.vt.Nat) (x w) (ln : w.pos.length ≤ x.g.length) :
    callsV N (x.map fst) (w.map fst) ⊆ log (V (trc o) P Hs x w) := by
  have h := fst_hom o
  have fx : ∀ {c g a} {b : TrW W}, (c, Chk.eqW g a b) ∈ _ → b.2 ⊆ log (V (trc o) P Hs x w) :=
    fun m => log_r (mem_append_left _ (mem_append_left _ m))
  have pv := (link_log on w.prev).trans (fx (.tail _ (.tail _ (.head _))))
  have lk := (link_log on (w.link (trc o) P x)).trans (fx (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [link_hom h P x w hV] at lk
  simp only [append_subset] at pv lk
  simp only [callsV, append_subset, cons_subset, nil_subset, and_true]
  refine ⟨⟨⟨⟨⟨fx (.head _) (H_top (by hom h [uN_on on]; rfl)), lk.1.1 (H_top ?_), lk.1.2 (H_top ?_),
    lk.1.2 (H_arg (mem_append_right _ (.head _)) ((sel_l o) (H_top (by hom h [u_on on, uN_on on]; rfl)))),
    fx (c := .rho) (by repeat first | exact .head _ | apply Mem.tail) (H_top rfl),
    fx (c := .cmF) (by repeat first | exact .head _ | apply Mem.tail) (H_top (by hom h [u_on on]; rfl))⟩, pv.2⟩, lk.2⟩,
    fun c m => ?_⟩, ?_⟩
  · hom h [map_map, Function.comp_def, u_on on, VWit.map]; rfl
  · unfold descs; rw [qs_hom]
    hom h [feeDesc_hom h, map_map, Function.comp_def, a_hom h P _ _ hV]; rfl
  · obtain ⟨_, mp, m⟩ := mem_flatMap.1 m
    replace mp := mem_map.1 mp
    obtain ⟨p, mp, rfl⟩ := mp
    obtain ⟨g, mg⟩ := zip_snd ln mp
    obtain ⟨b, mb⟩ := zip_snd (a := x.on) (by simpa [VPub.on] using ln) mp
    have a : (p.a (trc o) P w.rho).2 ⊆ _ := fun _ m => lk.1.2 (H_arg (mem_append_left _ (mem_map_of_mem mb)) ((sel_l o) m))
    have ck : log (Pos.cks (trc o) P Hs w (g, p)) ⊆ log (V (trc o) P Hs x w) :=
      log_sub fun _ m => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mg, m⟩))
    have g0 := (log_r (mem_append_left _ (.tail _ (.head _)))).trans ck
    have g1 := (log_r (mem_append_left _ (.tail _ (.tail _ (.head _))))).trans ck
    have cl := append_subset.1 ((climb_log ..).trans ((log_l (mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans ck))
    have n0 := append_subset.1 ((s.nf _ _).trans ((sel_l o).trans g0))
    have n1 := append_subset.1 ((s.nf _ _).trans ((sel_l o).trans g1))
    have ky : (p.map fst).key (val o) P (w.map fst).e = _ := key_hom h P p hV w.e
    have lf : (p.map fst).leaf (val o) P (w.map fst).rho (w.map fst).e = _ := leaf_hom h P p w.rho hV w.e
    rw [ky, lf] at m
    simp only [mem_append] at m
    rcases m with (((m | m) | m) | m) | m
    · exact append_subset.2 ⟨a, (sel_r o).trans n0.1⟩ (pos_log on p w.rho m)
    · exact n0.2 m
    · exact n1.2 m
    · exact cl.2 m
    · split at m
      · refine (mem_append.1 m).elim (fun m => a ((sel_l o) (s.a _ _ m))) fun m => Subset.trans (s.g p.o w.e p.row) ?_ m
        simp only [append_subset]
        exact ⟨⟨⟨⟨⟨(sel_l o).trans a, (sel_l o).trans n0.1⟩, ((sel_l o).trans (sel_r o)).trans g0⟩, ((sel_l o).trans (sel_r o)).trans g1⟩, (sel_l o).trans cl.1⟩,
          (gate_log _ _).trans ((log_sub (subset_append_right ..)).trans ck)⟩
      · cases m
  · rw [show hin o P (x.map fst) (w.map fst) = _ from ps_hom h P x w hV]
    exact (s.chk ..).trans (log_sub (subset_append_right ..))

/-- the message is computed for the ports -/
theorem S_log (x) (w : SWit (TrW W) (Lg W U) (Lg W Bool)) :
    callsS o P (x.map fst) (w.map fst) ⊆ log (S (trc o) P Au x w) ++ (w.msg (trc o) P x).2 := by
  have h := fst_hom o
  have c : _ ⊆ log (S (trc o) P Au x w) ++ (w.msg (trc o) P x).2 := (log_r (.head _)).trans (subset_append_left ..)
  have r := (H_arg (.head _)).trans c
  simp only [callsS, append_subset, cons_subset, nil_subset, and_true]
  refine ⟨⟨r (H_top ?_), c (H_top ?_), mem_append_right _ (H_top (by hom h [u_on on]; rfl))⟩, fun _ m => ?_⟩
  · hom h [map_map, Function.comp_def, u_on on, owOf_hom h, SWit.map]
  · hom h [map_map, Function.comp_def, rkOf_hom h, owOf_hom h, SWit.map]
  · obtain ⟨_, k, rfl⟩ := mem_map.1 m
    obtain ⟨b, j, rfl⟩ := mem_map.1 k
    exact r (H_arg (.tail _ (mem_map_of_mem (mem_map_of_mem j))) (by rw [u_off on]; exact H_top rfl))
theorem Lift_log (a) (l : LWit (TrW W) (Lg W U) (Lg W Bool)) : liftC o [l.map fst] ⊆ log (Lift (trc o) P a l) := by
  have h := fst_hom o
  rw [liftC, flatMap_singleton]
  exact cons_subset.2 ⟨log_r (.head _) (H_top (by hom h [uN_on on]; rfl)),
    (append_subset.1 ((climb_log ..).trans (log_l (.tail _ (.head _))))).2⟩

/-- one leaf: V and S on one witness -/
theorem Leaf_log {N : SC o P Hs} (s : InLog N) (hV : P.vt.Nat) (i : LeafIn W U Bool) (ln : i.w.pos.length ≤ i.x.g.length) :
    callsV N i.x (leafV (val o) i.au i.w) ++ callsS o P ⟨i.x.A, i.k, i.m, i.x.Ap⟩ (leafS (val o) P i.x i.w i.au i.lo i.hi i.auth) ⊆
      log ((i.map up).cks (trc o) P Hs Au) ++ (msgOf (trc o) P (i.m, []) (i.lo, []) (i.hi, [])).2 := by
  have h := fst_hom o
  have e : (i.map up).map fst = i := fst_up .leaf i i.m
  generalize hj : i.map up = j at e
  have a := V_log on s hV j.x (leafV (trc o) j.au j.w) (by subst hj; simpa [leafV, LeafIn.map, VPub.map, VWit.map] using ln)
  have b := S_log (o := o) (Au := Au) on ⟨j.x.A, j.k, j.m, j.x.Ap⟩ (leafS (trc o) P j.x j.w j.au j.lo j.hi j.auth)
  rw [leafV_hom h] at a; rw [leafS_hom h P _ _ hV] at b
  have m : msgOf (trc o) P (i.m, []) (i.lo, []) (i.hi, []) = msgOf (trc o) P j.m j.lo j.hi := by subst hj; rfl
  rw [m, ← e]
  exact append_subset.2 ⟨(a.trans (log_sub (subset_append_left ..))).trans (subset_append_left ..), b.trans
    (append_subset.2 ⟨(log_sub (subset_append_right ..)).trans (subset_append_left ..), subset_append_right ..⟩)⟩

variable (o P) in
/-- the calls that R evaluates: down the lifts, then V at the lowest anchor -/
def liftLog (k : W → List (Call W)) : W → List (LWit W U Bool) → List (Call W)
  | a, [] => k a
  | a, l :: r => log (Lift (trc o) P (a, []) (l.map up)) ++ liftLog k l.low r
variable (o P Hs Au) in
def logR : Fact W × Wit W → List (Call W)
  | (.v x, .v ls w) => liftLog o P (fun a => log (V (trc o) P Hs (VPub.map up { x with anc := a }) (w.map up))) x.anc ls
  | (.s x, .s w) => log (S (trc o) P Au (x.map up) (w.map up)) ++ ((w.map up).msg (trc o) P (x.map up)).2
  | _ => []
theorem lifts_log {k D} (g : ∀ a, D ⊆ k a) : ∀ ls a, liftC o ls ++ D ⊆ liftLog o P k a ls
  | [], a => g a
  | l :: r, a => by
    have := Lift_log (o := o) on (a, []) (l.map up)
    rw [show (l.map up).map fst = l from fst_up .lwit l a, liftC, flatMap_singleton] at this
    rw [liftC, flatMap_cons, append_assoc]
    exact append_subset.2 ⟨this.trans (subset_append_left ..), (lifts_log g r l.low).trans (subset_append_right ..)⟩
/-- The finder's list for a valid table entry lies among the calls that its relation evaluates. -/
theorem witC_log {N : SC o P Hs} (s : InLog N) (hV : P.vt.Nat) {y} (r : (R o P Hs Au y.1 y.2).isSome) :
    witC N y ⊆ logR o P Hs Au y := by
  obtain ⟨f, v⟩ := y
  cases f <;> cases v <;> try exact nil_subset _
  · rename_i x ls w
    simp only [R, Option.isSome_iff_exists, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true,
      VWit.shape, beq_iff_eq] at r
    obtain ⟨_, _, _, ⟨⟨l1, ⟨l2, _⟩, _⟩, _⟩, _⟩ := r
    refine lifts_log on (fun a => ?_) ls x.anc
    have := V_log on s hV (VPub.map up { x with anc := a }) (w.map up) (by simp [VPub.map, VWit.map, l1, l2])
    rwa [show VPub.map fst (VPub.map up _) = _ from fst_up .vpub _ a, show (w.map up).map fst = w from fst_up .vwit w a] at this
  · rename_i x w
    have := S_log (o := o) (Au := Au) on (x.map up) (w.map up)
    rwa [show (w.map up).map fst = w from fst_up .swit w x.A] at this

theorem nf_log (mk : TrW W) (j) : mk.2 ++ [(DomainTagNumber.nf, [mk.1, zero o, (val o).n j.1])] ⊆ (nfOf P (trc o) mk j).2 := by
  have h := fst_hom o
  exact append_subset.2 ⟨H_arg (.head _), cons_subset.2 ⟨H_top (by hom h [uN_on on]; rfl), nil_subset _⟩⟩
omit on in
theorem gap_log (two hr) : ∀ (rs : List (Row (TrW W) (Lg W U) (Lg W Bool))) a, log a.2 ++ gapC o (rs.map (Row.map fst)) ⊆
    log (rs.foldl (fun a r => let y := gapRow P two (trc o) hr a.1 r; (y.1, a.2 ++ y.2)) a).2
  | [], _ => by simp [gapC]
  | r :: rs, a => by
    refine Subset.trans ?_ (gap_log two hr rs _)
    have g := append_subset.1 ((climb_log ..).trans (log_l (l := (gapRow P two (trc o) hr a.1 r).2) (.head _)))
    have e : ∀ i, (r.map fst).ws.getD i (zero o) = (r.ws.getD i (trc o).z).1 := fun i => getD_hom fst.w r.ws i (trc o).z
    have t : ChainCircuits.rowC o (r.map fst) ⊆ log (gapRow P two (trc o) hr a.1 r).2 := by
      rw [ChainCircuits.rowC, e, e]; exact cons_subset.2 ⟨g.1 (H_top rfl), g.2⟩
    simp only [gapC, map_cons, flatMap_cons, append_subset]
    exact ⟨(log_sub (subset_append_left ..)).trans (subset_append_left ..),
      (t.trans (log_sub (subset_append_right ..))).trans (subset_append_left ..), subset_append_right ..⟩
theorem hGap_log (two K) : InLog (hGapsc o P two K) where
  nf := nf_log on
  chk _ _ _ _ := (append_subset.1 (gap_log ..)).2.trans (log_sub (subset_append_left ..))
  a _ _ := nil_subset _
  g _ _ _ := nil_subset _
omit on
theorem runs_log (cv d hr) : ∀ (rs : List (Row (TrW W) (Lg W U) (Lg W Bool))) lv pv k,
    rowsC o d (rs.map (Row.map fst)) ⊆ log (runsQuad (trc o) P cv d hr lv pv k rs)
  | [], _, _, _ => nil_subset _
  | r :: rs, lv, pv, k => by
    have h := fst_hom o
    suffices t : ∀ c, rowCQuad o d (r.map fst) ⊆ log (rowQuad (trc o) P cv d c r) from append_subset.2
      ⟨(t _).trans (log_sub fun _ m => mem_append_left _ (mem_append_right _ m)),
        (runs_log cv d hr rs ..).trans (log_sub (subset_append_right ..))⟩
    refine fun c => cons_subset.2 ⟨log_r (.head _) (H_top ?_), fun _ m => ?_⟩
    · hom h [Row.w_hom h, Row.n_hom h, Row.q]; rfl
    · obtain ⟨l, k, rfl⟩ := mem_map.1 m
      exact log_l (l := rowQuad ..) (mem_append_right [_, _, _] (mem_flatMap.2 ⟨l, k, .head _⟩)) (H_top (by hom h [Row.w_hom h, Row.q]))
/-- the history half, for a slot's proof object -/
def HLog (N : ChainCircuits.Sound o P Hs) : Prop := InLog (⟨N.nfC, N.chkC, N.fileC, fun _ _ => [], fun _ _ _ => []⟩ : SC o P Hs)
theorem hGap_hlog (hP : P.Ok) {two K ho hn hl} : HLog (hGap_sound o two hP K ho hn hl) :=
  ⟨(hGap_log hP.on two K).nf, (hGap_log hP.on two K).chk, fun _ _ => nil_subset _, fun _ _ _ => nil_subset _⟩
theorem hQuad_hlog (hP : P.Ok) {two cv hl d m K ho hn sp} : HLog (hQuad_sound (two := two) (cv := cv) o hP hl d m K ho hn sp) where
  nf := nf_log hP.on
  chk _ _ _ rs := by
    show rowsC o d (drop _ _) ⊆ _
    rw [← map_drop]
    exact (runs_log ..).trans (log_sub fun _ m => mem_append_right _ (mem_append_left _ (mem_append_right _ m)))
  a _ _ := nil_subset _
  g _ _ _ := nil_subset _
theorem HLog.plain {N : ChainCircuits.Sound o P Hs} (s : HLog N) (h) : InLog (Slot.plain N h).sc := s

theorem rise_log (t kr) : ∀ (l : List (Row (TrW W) (Lg W U) (Lg W Bool))) j p,
    Safe.rowC o (l.map (Row.map fst)) ⊆ log (rise (trc o) t kr j p l)
  | [], _, _ => nil_subset _
  | r :: l, j, p => by
    have g := append_subset.1 ((climb_log ..).trans (log_l (l := rise (trc o) t kr j p (r :: l)) (.head _)))
    exact append_subset.2 ⟨cons_subset.2 ⟨g.1 (H_top rfl), g.2⟩,
      (rise_log t kr l ..).trans (log_sub fun _ m => .tail _ (.tail _ m))⟩
theorem rows_log {d alg} (au) (a b : Row (TrW W) (Lg W U) (Lg W Bool)) (l) :
    rowsQ o d alg ((a :: b :: l).map (Row.map fst)) ⊆ log (quorumMet (trc o) alg d au (a :: b :: l)) := by
  have g := append_subset.1 ((climb_log ..).trans (log_l (l := quorumMet (trc o) alg d au (a :: b :: l)) (.tail _ (.head _))))
  refine cons_subset.2 ⟨log_r (.head _) (H_top ?_), append_subset.2 ⟨cons_subset.2 ⟨g.1 (H_top rfl), g.2⟩,
    (rise_log ..).trans (log_sub fun _ m => .tail _ (.tail _ m))⟩⟩
  obtain ⟨_, _ | _, _, _⟩ := a <;> rfl
/-- the rows of a valid t of n witness -/
theorem rowsQ_log (on : ∀ c, P.off c = false) {r d alg x w} (h : (R o P Hs (quorum r d alg) (.s x) (.s w)).isSome) :
    rowsQ o d alg w.auth ⊆ logR o P Hs (quorum r d alg) (.s x, .s w) := by
  simp only [R, Option.isSome_iff_exists, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
  obtain ⟨_, ⟨_, ok⟩, _⟩ := h
  have mt := (S_ok on ok).met
  refine Subset.trans ?_ ((log_sub (subset_append_right ..)).trans (subset_append_left ..))
  show _ ⊆ log (quorumMet _ alg d _ (w.auth.map (Row.map up)))
  match e : w.auth with
  | [] => exact nil_subset _
  | [_] => rw [e] at mt; simp [Par.ok, quorum, quorumMet, on, Chk.ok, Alg.tt, val] at mt
  | a :: b :: l =>
    have := rows_log (o := o) (d := d) (alg := alg) (w.au, []) (a.map up) (b.map up) (l.map (Row.map up))
    rwa [show map (Row.map fst) (a.map up :: b.map up :: l.map (Row.map up)) = a :: b :: l from fst_up (.list .row) (a :: b :: l) x.A] at this
/-- the ports of both authority instances carry the message -/
theorem box_msg (au msg : TrW W) (rs) : (au, msg) ∈ box.ports (trc o) au msg rs := .head _
theorem quorum_msg {r d alg} (au msg : TrW W) (a b l) : (b.key (trc o), msg) ∈ (quorum r d alg).ports (trc o) au msg (a :: b :: l) :=
  .head _

/-- In every run the witness half of the finder's list is evaluated by the relation on the tables held. -/
theorem wits_log (hP : P.Ok) {N : SC o P Hs} (s : InLog N) (hV : P.vt.Nat) {low E G} {w : World (core o P Hs low)}
    (i : Inv E w G) : (wits w).flatMap (witC N) ⊆ (wits w).flatMap (logR o P Hs box) := fun _ m =>
  let ⟨y, a, b⟩ := mem_flatMap.1 m
  mem_flatMap.2 ⟨y, a, witC_log hP.on s hV (let ⟨_, e, _⟩ := i.good y a; Option.isSome_iff_exists.2 ⟨_, e⟩) b⟩

section
open VirtSlotLock
variable (r : Row (TrW W) (Lg W U) (Lg W Bool)) (q : TrW W)
theorem key_log : (if lk (val o) (r.map fst) then lockC o (s (val o) (r.map fst)) (n (val o) (r.map fst))
    else (DomainTagNumber.mu, [q.1, s (val o) (r.map fst)])) ∈ (VirtSlotLock.key (trc o) r q).2 := by
  have h := fst_hom o
  have : _ ∈ (VirtSlotLock.key (trc o) r q).2 := Hb_top (o := o) rfl
  refine Eq.mp (congrArg (· ∈ _) ?_) this
  rw [show (lk (trc o) r).1 = _ from lk_hom h r]
  hom h [s, n, lk_hom h, wd_hom h, nm_hom h, lockC]
  cases lk (val o) (r.map fst) <;> rfl
theorem aC_log : aC o (r.map fst) q.1 ⊆ (VirtSlotLock.a (trc o) r q).2 := by
  have h := fst_hom o
  have k : _ ∈ (VirtSlotLock.a (trc o) r q).2 := Hb_arg (o := o) (.tail _ (.head _)) ((sel_l o) (key_log r q))
  have t : _ ∈ (VirtSlotLock.a (trc o) r q).2 := Hb_top (by hom h [th, VirtSlotLock.R, y, lk_hom h, wd_hom h, VirtSlotLock.key_hom h]; rfl)
  rw [show (lk (trc o) r).1 = _ from lk_hom h r] at t
  unfold aC
  cases e : lk (val o) (r.map fst) <;> rw [e] at t <;> simp only [e, Bool.false_eq_true, ite_false, ite_true] at k ⊢
  · exact cons_subset.2 ⟨t, nil_subset _⟩
  · exact cons_subset.2 ⟨k, cons_subset.2 ⟨t, nil_subset _⟩⟩
theorem HLog.u {N : ChainCircuits.Sound o P Hs} (s : HLog N) {age d} (hV : P.vt = virtLock age d) : InLog (Slot.u N hV).sc where
  nf := s.nf
  chk := s.chk
  a q r := by rw [hV]; exact aC_log r q
  g q x r := by
    have h := fst_hom o
    have k := key_log (o := o) r q
    have c := append_subset.1 ((climb_log ..).trans (log_l (l := VirtSlotLock.chk (trc o) r age q x) (.tail _ (.tail _ (.head _)))))
    rw [show (lfOf (trc o) _ _ _).1 = lfOf (val o) (VirtSlotLock.key (val o) (r.map fst) q.1) (xp (val o) (r.map fst) x.1) (w (val o) (r.map fst)) by
      show fst.w (lfOf (trc o) ..) = _; hom h [lfOf, xp, w, VirtSlotLock.key_hom h, nz_hom h, nm_hom h]; rfl] at c
    rw [hV]
    intro z m
    simp only [mem_append]
    rcases mem_append.1 m with m | m
    · exact .inl (.inl (.inl (.inl (.inl (aC_log r q m)))))
    split at m
    · cases m
    simp only [‹¬ _ = true›, Bool.false_eq_true, ite_false] at k
    simp only [mem_append, mem_cons, not_mem_nil, or_false] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl) | m
    · exact .inl (.inl (.inl (.inl (.inr k))))
    · exact .inr (c.1 (H_top (by hom h [xp, w, VirtSlotLock.key_hom h, nz_hom h, nm_hom h]; rfl)))
    · exact .inl (.inl (.inl (.inr (H_top (by hom h [xp, ip, i, VirtSlotLock.key_hom h, nz_hom h, nm_hom h]; rfl)))))
    · exact .inl (.inl (.inr (H_top (by hom h [xp, ip, i, VirtSlotLock.key_hom h, nz_hom h, nm_hom h]; rfl))))
    · exact .inl (.inr ((sel_l o) (H_top (by hom h [j, VirtSlotLock.key_hom h, nm_hom h]; rfl))))
    · exact .inr (c.2 m)
end

/-- item words -/
theorem item_log (x : VPub W U Bool) (k m) : itemC o x k m ⊆ (item (trc o) (x.map up) (k, []) (m, [])).2 ∧
    factC o (.v x) ⊆ (itemV (trc o) (x.map up)).2 := by
  have h := fst_hom o
  have e : ∀ k, ((x.map up).words (trc o) (k, [])).map fst.w = x.words (val o) k := fun k => by
    rw [words_hom h, show (x.map up).map fst = x from fst_up .vpub x m]; rfl
  simp only [itemC, factC, cons_subset, nil_subset, and_true, ← e]
  exact ⟨⟨H_arg (.head _) (H_top rfl), H_top rfl⟩, H_arg (.head _) (H_top rfl), H_top rfl⟩
theorem itemS_log (x : SPub W U) : factC o (.s x) ⊆ (itemS (trc o) (x.map up)).2 := cons_subset.2 ⟨H_top rfl, nil_subset _⟩

/-! Native words. tro o logs the hash calls of wallet, device and node code, which is written over any Ops. -/
def tro (o : Ops W) : Ops (TrW W) :=
  ⟨(trc o).H, fun k => (o.num k, []), fun a b => o.lt a.1 b.1⟩
theorem up_log (t) (ys : List (TrW W)) : (AppendTrees.up (nd (tro o) t) (zero (tro o)) ys).map (·.1) = AppendTrees.up (nd o t) (zero o) (ys.map (·.1)) ∧
    ys.flatMap (·.2) ++ ndC t (AppendTrees.pairs (zero o) (ys.map (·.1))) ⊆ (AppendTrees.up (nd (tro o) t) (zero (tro o)) ys).flatMap (·.2) := by
  fun_induction AppendTrees.up (nd (tro o) t) (zero (tro o)) ys with
  | case1 => exact ⟨rfl, nil_subset _⟩
  | case2 a => exact ⟨rfl, by simp [nd, tro, trc, ndC, AppendTrees.pairs]; exact .inl rfl⟩
  | case3 a b r ih =>
    refine ⟨congrArg (_ :: ·) ih.1, fun x m => ?_⟩
    have := @ih.2 x
    simp only [nd, tro, trc, ndC, AppendTrees.pairs, map_cons, flatMap_cons, mem_append, mem_cons, map_nil, flatMap_nil, not_mem_nil] at m this ⊢
    grind
theorem tree_log (t) : ∀ d (ys : List (TrW W)), ys.length ≤ 2 ^ d → (root (tro o) t d ys).1 = root o t d (ys.map (·.1)) ∧
    ys.flatMap (·.2) ++ treeC o (zero o) t d (ys.map (·.1)) ⊆ (root (tro o) t d ys).2
  | 0, [], _ => ⟨rfl, nil_subset _⟩
  | 0, [_], _ => ⟨rfl, by simp [treeC, ndC, AppendTrees.tcalls, root]⟩
  | d + 1, ys, h => by
    have := tree_log t d (AppendTrees.up (nd (tro o) t) (zero (tro o)) ys) (by rw [AppendTrees.up_length]; omega)
    rw [(up_log t ys).1] at this
    simp only [root_eq, AppendTrees.root_up] at this ⊢
    refine ⟨this.1, Subset.trans ?_ this.2⟩
    simp only [treeC, AppendTrees.tcalls, ndC, map_append, ← append_assoc]
    exact append_subset.2 ⟨(up_log t ys).2.trans (subset_append_left ..), subset_append_right ..⟩
/-- the node's frontier evaluates the same calls on its way to the root -/
theorem frontier_log (t d) (xs : List W) (h : xs.length < 2 ^ d) :
    treeC o (zero o) t d xs ⊆ ((frOf (tro o) t d (xs.map up.w)).root (tro o) t).2 := by
  have := (tree_log (o := o) t d (xs.map up.w) (by rw [length_map]; omega)).2
  rw [map_map, show (fun x : TrW W => x.1) ∘ up.w = id from rfl, map_id] at this
  rw [frOf_root _ _ _ _ (by rw [length_map]; exact h)]; exact (append_subset.1 this).2
theorem edge_sub (f : W → W → W) (z) : ∀ d xs, edge f z d xs ⊆ AppendTrees.tcalls f z d xs
  | 0, _ => nil_subset _
  | d + 1, xs => append_subset.2 ⟨fun _ m => mem_append_left _ (mem_of_getLast? (Option.mem_toList.1 m)),
      (edge_sub f z d _).trans (subset_append_right ..)⟩
theorem least_log (t) (ys : List (TrW W)) : (tree (tro o) t ys).1 = tree o t (ys.map (·.1)) ∧
    ys.flatMap (·.2) ++ trC o t (ys.map (·.1)) ⊆ (tree (tro o) t ys).2 := by
  unfold tree trC; rw [length_map]
  refine tree_log t _ ys ?_
  have := @Nat.lt_log2_self (2 * ys.length - 1); rw [Nat.pow_succ] at this; omega
def upN (n : Note W) : Note (TrW W) := ⟨(n.pk, []), (n.psi, []), (n.rcm, []), n.v⟩
def upK (k : PK W) : PK (TrW W) := ⟨(k.au, []), (k.bl, []), (k.nk, []), (k.hk, [])⟩
def upH (b : Hd W) : Hd (TrW W) := { b with As := b.As.map up.w, lane := (b.lane, []), memo := b.memo.map up.w }
theorem note_log (n : Note W) : Safe.noteC o n ⊆ ((upN n).cm (tro o)).2 :=
  cons_subset.2 ⟨.head _, cons_subset.2 ⟨.tail _ (.head _), nil_subset _⟩⟩
theorem au_log (sd : W) : auC o sd ⊆ (box.au (tro o) (sd, [])).2 := fun _ m => m
theorem key_log' (on : ∀ c, P.off c = false) (k : PK W) (n : Note W) : keyC o k ++ openC o k n ⊆
    ((upK k).pk (tro o) P).2 ++ ((upN n).cm (tro o)).2 ++ ((upK k).mkk (tro o) P (upN n)).2 := by
  simp [keyC, openC, cmC, PK.pk, PK.mkk, PK.hd, Note.cm, mkOf, cmOf, kOf, owOf, u, on, val, tro, trc, upK, upN, Alg.n, Alg.n2]
theorem chunks_up {α β} (f : α → β) (C) : ∀ c (l : List α), chunks C c (l.map f) = (chunks C c l).map (·.map f)
  | 0, _ => rfl
  | c + 1, l => by rw [chunks, chunks, ← map_take, ← map_drop, chunks_up f C c]; rfl
/-- the id of a body -/
theorem hd_log (on : ∀ c, P.off c = false) (b : Hd W) : hdC o b ⊆ ((upH b).m (tro o) P).2 ++ ((upH b).u (tro o)).2 := by
  have i : ∀ l : List W, (l.map up.w).map (·.1) = l := fun l => by rw [map_map]; exact map_id l
  have a := least_log (o := o) DomainTagNumber.ta (b.As.map up.w)
  have m := least_log (o := o) DomainTagNumber.tm ((chunks 8 ((b.memo.length + 7) / 8) b.memo).map fun l => (tro o).H DomainTagNumber.mm (l.map up.w))
  rw [i] at a
  rw [map_map, show ((fun x : TrW W => x.1) ∘ fun l => (tro o).H DomainTagNumber.mm (List.map up.w l)) = o.H DomainTagNumber.mm from funext fun l => congrArg _ (i l)] at m
  refine append_subset.2 ⟨Subset.trans ?_ (subset_append_left ..), Subset.trans ?_ (subset_append_right ..)⟩
  · simp only [Hd.m, u_off on, uN, on, Bool.false_eq_true, ite_false, upH, memoRoot, length_map, chunks_up, map_map, Function.comp_def]
    have s := (append_subset.1 m.2)
    refine cons_subset.2 ⟨H_top (by simp only [map_cons, map_nil, fst, a.1, m.1]; rfl), append_subset.2 ⟨append_subset.2
      ⟨(append_subset.1 a.2).2.trans (H_arg (by simp)), s.2.trans (H_arg (by simp))⟩, Subset.trans (fun _ q => ?_) (s.1.trans (H_arg (by simp)))⟩⟩
    obtain ⟨l, k, rfl⟩ := mem_map.1 q
    exact mem_flatMap.2 ⟨_, mem_map_of_mem k, H_top (i l)⟩
  · unfold Hd.u; show _ ⊆ (if b.coin = 0 then _ else _ : TrW W).2
    split
    · exact nil_subset _
    · exact fun _ m => m
theorem pol_log {d alg} (p : Quo W) (h : p.ks.length ≤ 2 ^ d) :
    polQ o d alg p ⊆ (Quo.au (tro o) d ⟨p.t, p.ks.map (Prod.map up.w up.w), (p.hv, [])⟩ alg).2 := by
  have t := tree_log (o := o) DomainTagNumber.kn d (Quo.lv (tro o) ⟨p.t, p.ks.map (Prod.map up.w up.w), (p.hv, [])⟩) (by simpa [Quo.lv] using h)
  rw [show (Quo.lv (tro o) _).map (·.1) = p.lv o by simp only [Quo.lv, map_map]; rfl] at t
  have s := append_subset.1 (t.2.trans (H_arg (o := o) (t := DomainTagNumber.au) (.tail ((val (tro o)).pk p.t alg (.ofNat d) 0) (.head [(p.hv, [])]))))
  refine cons_subset.2 ⟨H_top (by simp only [map_cons, map_nil, fst, t.1]; rfl), append_subset.2 ⟨s.2, fun _ m => s.1 ?_⟩⟩
  obtain ⟨k, q, rfl⟩ := mem_map.1 m
  exact mem_flatMap.2 ⟨_, mem_map_of_mem (mem_map_of_mem q), .head _⟩
def upA (a : Act W) : Act (TrW W) := ⟨a.sp, upN a.nt, (a.th, []), none⟩
def upC (c : Cell W) : Cell (TrW W) := ⟨c.acts.map upA, c.blinds.map up.w, (c.z, []), (c.rho, []), c.s, c.x1, c.owed,
  c.fee.map fun f => ((f.1, []), (f.2.1, []), f.2.2)⟩
theorem desc_log (on : ∀ c, P.off c = false) (sp th) (n : Note W) : (desc (val (tro o)) P sp (th, []) ((upN n).cm (tro o))).1 =
    desc (val o) P sp th (n.cm o) ∧ (if sp then DomainTagNumber.as else DomainTagNumber.ao, [th, n.cm o]) :: Safe.noteC o n ⊆
      (desc (val (tro o)) P sp (th, []) ((upN n).cm (tro o))).2 := by
  simp only [desc, u, on, Bool.false_eq_true, ite_false]
  exact ⟨rfl, cons_subset.2 ⟨.head _, (note_log n).trans (H_arg (.tail _ (.head _)))⟩⟩
/-- the device rebuilds the word of a plain cell -/
theorem cell_log (on : ∀ c, P.off c = false) (N : SC o P Hs) (au lo hi) (c : Cell W) (pl : ∀ a ∈ c.acts, a.vr = none) :
    cellC N au lo hi c ⊆ (((upC c).link (tro o) P (au, []) lo hi).cell (val (tro o)) P).2 := by
  have as : ((upC c).as (tro o) P (au, [])).map fst.w = c.as o P au := by
    simp only [Cell.as, upC, map_append, zipIdx_map, map_map, length_map, map_replicate]
    congr 1; congr 1
    · exact map_congr_left fun y m => by
        simp only [Act.a, pl _ (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 m))]; exact (desc_log on ..).1
    · cases c.fee <;> simp only [feeDesc, u, uN, on] <;> rfl
  have os : ((c.blinds.map up.w).map (owOf (val (tro o)) (au, []))).map fst.w = c.blinds.map (owOf (val o) au) := by
    simp only [map_map]; rfl
  have id : ∀ {W N B} {A : Alg W N B} (k) (l : List W), l.map (u A P k) = l := fun k l => by rw [funext (u_off on k)]; exact map_id' l
  simp only [cellC, Cell.link, Link.cell, cellOf, Link.rest, rkOf, rkC, linkC, alOf, u_off on, id, uN, on, Bool.false_eq_true, ite_false,
    append_subset, cons_subset, nil_subset, and_true, ← as, ← os]
  have r := @H_arg _ _ o
  refine ⟨⟨⟨⟨⟨r (.head _) (r (.head _) (.head _)), r (.tail _ (.head _)) (r (.head _) (.head _))⟩, r (.head _) (.head _), fun _ m => ?_⟩,
    r (.tail _ (.head _)) (.head _), .head _⟩, fun _ m => ?_⟩, fun _ m => ?_⟩
  · obtain ⟨b, k, rfl⟩ := mem_map.1 m
    exact r (.head _) (r (.tail _ (mem_map_of_mem (mem_map_of_mem k))) (.head _))
  · obtain ⟨y, k, m⟩ := mem_flatMap.1 m
    rw [actC, pl _ (mem_of_getElem? (mem_zipIdx_iff_getElem?.1 k))] at m
    refine r (.tail _ (.head _)) (r (.head _) (r (mem_append_left _ (mem_append_left _ ?_)) ((desc_log on ..).2 m)))
    rw [upC, zipIdx_map, map_map]; exact mem_map_of_mem k
  · obtain ⟨f, k, m⟩ := mem_flatMap.1 m
    refine r (.tail _ (.head _)) (r (.head _) (r (mem_append_right _ (.head _)) ?_))
    simp only [upC, Option.mem_toList.1 k, Option.map_some, feeDesc, u, uN, on]
    exact cons_subset.2 ⟨.head _, cons_subset.2 ⟨.tail _ (.head _), nil_subset _⟩⟩ m
theorem cond_log (on : ∀ c, P.off c = false) (x : Cond W) : condC o P x ⊆ ((tro o).H DomainTagNumber.B (x.as.map up.w)).2 ++
    (desc (val (tro o)) P false (x.th, []) ((upN x.nt).cm (tro o))).2 ++ ((x.lk.map up).cell (trc o) P).2 := by
  have d := cons_subset.1 ((desc_log (o := o) on false x.th x.nt).2)
  exact cons_subset.2 ⟨mem_append_left _ (mem_append_left _ (H_top (by rw [map_map]; exact map_id _))), cons_subset.2
    ⟨mem_append_left _ (mem_append_right _ d.1), append_subset.2 ⟨(link_log on (x.lk.map up)).trans (subset_append_right ..),
      fun _ m => mem_append_left _ (mem_append_right _ (d.2 m))⟩⟩⟩
end LedgerRules.Safe.CallTrace
#print axioms LedgerRules.Safe.CallTrace.wits_log
#print axioms LedgerRules.Safe.CallTrace.hQuad_hlog
#print axioms LedgerRules.Safe.CallTrace.rowsQ_log
#print axioms LedgerRules.Safe.CallTrace.HLog.u
#print axioms LedgerRules.Safe.CallTrace.hd_log
#print axioms LedgerRules.Safe.CallTrace.cell_log
