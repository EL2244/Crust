import LedgerRules.CachedKeyedInstance
import LedgerRules.CachedFileTies
import LedgerRules.PayChildStep
import LedgerRules.CachedRowBackend
/-! val as a leaf of 'joined' for V without the child, with Val (the premise Two of whole_V); the child's step on the circuit text of hs. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.ChainCircuits.CachedHistory
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true)
  {P : LedgerRules.ChainCircuits.Par} {d j : Nat} {D : Cs W4} {v : Vars W4 U Bool} {y : W4} {p : Prog} {L : Lay} (nc : NC I.o.H (zero I.o) D)
variable (P D v) in
def ValC (o : LedgerRules.Ops W4) : Prop := cr (v.w 4) (v.w 5) (v.w 6) ∈ D ∧ liftC o (lfL P o v (v.w 5) 1) ⊆ D ∧ (∀ j < 8, let s : CachedHistory.Un W4 := ⟨v.n (10 + 12 * j + 3), v.n (10 + 12 * j + 4), v.w (10 + 12 * j), false⟩
  s.c o ∈ D ∧ Ev o D (CachedHistory.hc o (s.c o)) (pth v (10 + 12 * j + 4) 8)) ∧ (1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) ∈ D
include hL s k nc
/-- h: the glue (relY, relX), its last port on the public word of the circuit of V without the child; Der of the child: kept. With hv, bd: App on I, Val on I.x, then sem_x -/
theorem val_app {R Au} (hP : P.Ok) (vt : P.vt.Nat) (n : x.1.g.kids = 1) (h : (valR P).Holds I.o v y ((grp ((x.1.F.take 8 ++ (x.1.F.drop 14).take 4 ++ p.port.map (·.2)).map x.2)).map decW))
    (c : (oR P d R).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true) (u : ValC P D v I.o) : let i := (cutQuad P false true d 8 R).inp (wit L decW x.2)
    (1041, i.1.D (val I.o) :: i.1.anc :: (val I.o).n i.2.e :: (wordsQuad (val I.o) i.2.hr (i.2.hist.take 8)).tail) ∈ D → (x.1.read x.2 = [.v i.1 i.2] → x.App I P (outQuad P true d 8) Au) ∧
    ((∀ o ∈ x.1.g.ks, CachedHistory.Der I.o P true d 5 D (decW (d4 (x.σ o) 6))) → CachedHistory.Val I.o P true d 5 D i.1.anc i.2.e (i.2.hist.take 8)) := fun b => by
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, e, -⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (o_nat vt) c
  have q := h.2.2.trans (aligned hL s k (by omega) _)
  rw [e, Cfg.ks, n] at q; rw [Cfg.ks, n]
  have q1 := List.cons.inj q; have q2 := List.cons.inj q1.2; have z := List.cons.inj (nc.args u.2.2.2 b (List.cons.inj q2.2).1).2
  exact ⟨fun r _ w _ => r ▸ ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 a⟩))⟩, w⟩,
    List.mem_cons.2 (.inl (q1.1.symm.trans (by rw [z.1, (List.cons.inj z.2).1]; rfl)))⟩,
    fun t => (val_tie I.num nc u.2.2.2 b (List.cons.inj q2.2).1 (val_step hP h (by rw [q2.1]; exact t _ (.head _)) u.1 u.2.1 u.2.2.1).2).2⟩
/-- the glue of hs and the child-verifier circuit show one word, so rows for the circuit's ports (stepQ) are the premise of the lemma that hs keeps its word -/
theorem hs_kid {E m K Gs gs rs} (n : x.1.g.kids = 0) (h : (hsR P E false m).Holds I.o v y ((grp ((x.1.F.take 8 ++ (x.1.F.drop 14).take 4 ++ (p.port.map (·.2)).take 4).map x.2)).map decW))
    (c : (hR false).checkCL I.cv Gs x.1.b x.1.cap j false p L gs = true) (a : (1040, v.w 1 :: pws (val I.o) v) ∈ D) : let q := (hR false).port (val I.o) (wit L decW x.2)
    (1040, q) ∈ D → (cutQuad P false true d 8 K).inn I.o q rs → rowsC I.o d rs ⊆ D → CachedHistory.Kid I.o P true d D (v.w 1) ((List.range 8).map (prow v)) false := fun b i r => by
  obtain ⟨_, _, ⟨-, rfl, rfl⟩, e, -⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (h_nat false) c
  have q := h.2.2.trans (aligned hL s k (by omega) _)
  rw [Cfg.ks, n, List.map_take] at q
  generalize List.map x.2 _ = z at q e
  have t := hs_tie I.num nc a b (match z, q, e with | _ :: _ :: _ :: _ :: _, q, e => (List.cons.inj (List.cons.inj q).2).1.trans (List.cons.inj e).1)
  rw [t.1, t.2]; exact ⟨rs, i.2 _ _ rfl rfl, r⟩
omit hL s k nc in
theorem grp_b : ∀ (i : Nat) (z : List K) {u}, (grp z)[i]? = some u → z[4 * i + 1]? = some u.b
  | 0, _ :: _ :: _ :: _ :: _, _, e => by cases e; rfl
  | i + 1, _ :: _ :: _ :: _ :: z, _, e => grp_b i z e
  | _, [], _, e | _, [_], _, e | _, [_, _], _, e | _, [_, _, _], _, e => nomatch e
omit k in
/-- the premise bit of relX, relY: the opening opnR shows the circuit's word, so the be columns hold bits -/
theorem be_bits {t pc hr l} {ports : List (LedgerRules.ChainCircuits.Row W4 U Bool)} {bs : List Nat} (c : (opnR t).checkC I.cv x.1.b x.1.cap pc p L = true) (f : ∀ c ∈ bs, ∃ i < 8, pc[4 * (i + 1) + 1]? = some c) : let v := wit L decW x.2
    let h := if t = 1041 then [v.w 1, v.w 2, (val I.o).n (v.n 1)] else [v.w 1]; let u := l ++ (wordsQuad (val I.o) hr ports).tail
    h.length = l.length → (t, h ++ (List.range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)]) ∈ D → (t, u) ∈ D → ((grp (pc.map x.2)).map decW).head? = some (I.o.H t u) → ∀ c ∈ bs, Bit (x.2 c) := fun n a b e z m => by
  have r := (relC_sound hL I.real s.1 s.2.1 s.2.2 (opn_nat t) c).2.2
  obtain ⟨i, lt, q⟩ := f z m
  obtain ⟨w, y, g⟩ := be_tie nc n a b (Option.some.inj (r ▸ e :)) i lt
  have t := congrArg (·[i + 1]?) r
  simp only [opnR, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range lt, Option.map_some, g] at t
  obtain ⟨u, p, t⟩ := Option.map_eq_some_iff.1 t.symm
  have := grp_b _ _ p; rw [List.getElem?_map, q] at this
  have o := congrArg encW (t.trans (I.real.num ⟨w.1, ((val I.o).bits [y]).1, 0, 0⟩)); rw [I.real.ed, I.real.ed] at o
  rw [Option.some.inj this, o]; cases y; exacts [.inl rfl, .inr rfl]
omit hL s k nc
/-- caches with hv and bd (derived on I.x: relX, freeQuad) enter Two on I -/
theorem sem_x {m dp vs as a e ports} (ho : LedgerRules.Gap.Ord I.o.lt) (en : Ends I.o) (c : Ctx I.o P d m dp D vs as) (f : filesCQuad I.x.o false (setOf P false vs) (P.x vs.length) ⊆ D)
    (nc : NC I.x.o.H (zero I.o) D) (v : CachedHistory.Val I.x.o P true d dp D a e ports) : Sem I.o P vs as a e ports := sem_px ho I.num en c f nc v
/-- stepQ's rows serve hs_kid on I.x too -/
theorem inn_x {m K q rs} (i : (cutQuad P false true d m K).inn I.o q rs) : (cutQuad P false true d m K).inn I.x.o q rs := ⟨i.1, fun hr ports l e => (congrArg P.ok inner_px).trans (i.2 hr ports l e)⟩
example {W N B} (A : Alg W N B) (e) : A.n2 e (A.cN (.ofNat 0)) = A.n e := rfl      -- the circuit of V without the child, at two = 0
#print axioms val_app
#print axioms hs_kid
#print axioms be_bits
#print axioms sem_x
#print axioms inn_x
end CompiledCircuits.FrameRows
