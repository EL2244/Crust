import RecursiveNode.JoinedDerivation
import LedgerRules.CachedValLeaf
/-! The recursive design: rows => frame for val, sig, rw; their steps; the cache below val. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
open LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} {n : Nat} (s : x.Sat Lg) (k : Frm x [n]) (c1 : x.1.g.kids = 1)
  {P : LedgerRules.ChainCircuits.Par} {Hs : Hist} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U} {p : Prog} {L : Lay}
include hL s k c1
omit hL s in
theorem frK : x.1.F.map x.2 = (d4 (x.σ 0) 300).l ++ (d4 (x.σ 1000) 6).l ++ (kx (fV realC) 0 n (x.σ 1000) x.1.g.ka).l ++ [x.σ 1000 0, x.σ 1000 1] := by rw [k.2.2, Cfg.ks, c1]; rfl
theorem wrap (c : wrapR.checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) : decW (d4 (x.σ 0) 300) = I.o.H DomainTagNumber.it [decW (d4 (x.σ 1000) 6), zero I.o] := by
  have e := (relC_sound hL I.real s.1 s.2.1 s.2.2 (fun h _ => ⟨rfl, rfl, by simp only [wrapR, List.map_cons, List.map_nil, h.H, h.z]; rfl⟩) c).2.2
  rw [List.map_take, frK k c1] at e
  exact (List.cons.inj e).1.symm.trans (congrArg (I.o.H DomainTagNumber.it [·, _]) (List.cons.inj (List.cons.inj e).2).1)
/-- sig, rw; the premises on the child's root are what lk, ra owe -/
theorem sig_app2 (c : wrapR.checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) {f y} (e : decW (d4 (x.σ 1000) 6) = I.o.H 1050 [f, y]) (h : lk f y) : App2 I P Hs sg lk rr d alg x [.l f y] :=
  one ((wrap hL s k c1 c).trans (by rw [e]; rfl)) fun _ _ => h
theorem rw_app2 (c : wrapR.checkC I.cv x.1.b x.1.cap (x.1.F.take 8) p L = true) {q} (e : decW (d4 (x.σ 1000) 6) = (raL I.o q).1) (h : q.all fun x => rr x.1.1 x.1.2) : App2 I P Hs sg lk rr d alg x [.a q] :=
  one ((wrap hL s k c1 c).trans (by rw [e]; rfl)) fun _ _ => h
/-- the step of val -/
theorem val_app2 {R D e j v y} (nc : NC I.o.H (zero I.o) D) (hP : P.Ok) (vt : P.vt.Nat) (h : (valR P).Holds I.o v y ((grp ((x.1.F.take 8 ++ p.port.map (·.2)).map x.2)).map decW))
    (c : (oR P e R).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true) (u : ValC P D v I.o) : let i := (cutQuad P false true e 8 R).inp (wit L decW x.2)
    (1041, i.1.D (val I.o) :: i.1.anc :: (val I.o).n i.2.e :: (wordsQuad (val I.o) i.2.hr (i.2.hist.take 8)).tail) ∈ D → App2 I P (outQuad P true e 8) sg lk rr d alg x [.baseStep (.v i.1 i.2)] ∧
    (CachedHistory.Der I.o P true e 5 D (decW (d4 (x.σ 1000) 6)) → CachedHistory.Val I.o P true e 5 D i.1.anc i.2.e (i.2.hist.take 8)) := fun b => by
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, w, -⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (o_nat vt) c
  have q := h.2.2
  rw [List.map_append, List.map_take, frK k c1] at q
  have q1 := List.cons.inj q; have q2 := List.cons.inj q1.2; have q3 := (List.cons.inj (q2.2.trans w)).1; have z := List.cons.inj (nc.args u.2.2.2 b q3).2
  exact ⟨one (q1.1.symm.trans (by rw [z.1, (List.cons.inj z.2).1]; rfl)) fun _ _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 a⟩))⟩,
    fun t => (val_tie I.num nc u.2.2.2 b q3 (val_step hP h (by rw [q2.1]; exact t) u.1 u.2.1 u.2.2.1).2).2⟩
omit s in
/-- kept, below a node with a longer header -/
theorem keptK {T} {l : List Ob} (b : 16 < n) (g : ∀ y ∈ l, y.Sat Lg ∧ check y.1.g y.1.b y.1.cap y.1.p y.1.L = true ∧ y.1.g.n = n ∧ y.1.g.ka = x.1.g.ka) (t : ∀ y ∈ l, y.1.pub ∧ y.Keeps T) (u : Links l) (j : Link x l) :
    Lost n x.1.g.ka (x.σ 1000) l ∨ T (decW (d4 (x.σ 1000) 6)) := Classical.or_iff_not_imp_left.2 fun z => by
  have : ∀ r ⊆ l, Links r → ∀ a ∈ x.σ 1000 :: heads l, ∀ y ∈ r, kh (fV realC) 0 n a x.1.g.ka = d4 y.2 169 → T (decW (d4 a 6)) := fun r => by
    induction r with
    | nil => exact fun _ _ _ _ => nofun
    | cons y r ih =>
      intro s' k' a m; have ⟨u, s'⟩ := List.cons_subset.1 s'; have ih := ih s' k'.2
      refine List.forall_mem_cons.2 ⟨fun e => ?_, ih a m⟩
      obtain ⟨p, c, rfl, w⟩ := g y u; have f := fr hL p c; have i : ∀ o ∈ 0 :: y.1.g.ks, y.σ o ∈ x.σ 1000 :: heads l := fun o q => .tail _ (List.mem_flatMap.2 ⟨y, u, List.mem_map_of_mem q⟩)
      rw [show d4 a 6 = d4 (y.σ 0) 6 from Classical.byContradiction fun q => z (.inl ⟨a, m, _, i 0 (.head _), e.trans (w ▸ f.1), q⟩), f.2.1.resolve_right fun h => z (.inr ⟨y, u, h⟩)]
      exact (t y u).2 fun o q => let ⟨v, r, e⟩ := (k'.1 (t y u).1).kid hL p c q; ih _ (i o (.tail _ q)) v r (w ▸ e)
  rw [Link, frK k c1, kx, ite_eq_right (by omega)] at j
  obtain ⟨y, m, e⟩ := j _ (.head _)
  simp only [D.l, List.cons_append, List.cons.injEq] at e
  exact this l (List.Subset.refl _) u _ (.head _) y m (D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1)
omit hL s in
/-- the child of sig, rw is a listed plain leaf (g: lk_rows, ra_rows) with the same root, or the two headers collide -/
theorem leaf_link {l} (j : Link x l) (g : ∀ y ∈ l, d4 y.2 169 = kx (fV realC) 0 n (y.σ 0) x.1.g.ka) : ∃ y ∈ l, kx (fV realC) 0 n (x.σ 1000) x.1.g.ka = kx (fV realC) 0 n (y.σ 0) x.1.g.ka := by
  rw [Link, frK k c1] at j
  obtain ⟨y, m, e⟩ := j _ (.head _)
  simp only [D.l, List.cons_append, List.cons.injEq] at e
  exact ⟨y, m, (D.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1).trans (g y m)⟩
omit k c1 in
/-- the pair of a row (rl_app2, g_app2) passes the row file's verifier G, off a collision of the two openings -/
theorem row_sg2 {D G j g a u} (c : rowR.checkCL I.cv [G] x.1.b x.1.cap j false p L [g] = true) (e : ((grp ((p.port.map (·.2)).map x.2)).map decW).head? = some (I.o.H 1033 [a, u])) (nc : NC I.o.H (zero I.o) D)
    (h : (1033, [a, u]) ∈ D) (b : (1033, [(wit L decW x.2).w 0, (wit L decW x.2).w 1]) ∈ D) : Mets realC [G] ((encW a).l ++ (encW u).l) [fun i => ev x.2 (g.2.var i)] := by
  have r := row_met hL s c; have := List.cons.inj (nc.args h b (Option.some.inj (e.symm.trans r.1))).2
  rw [this.1, (List.cons.inj this.2).1]; exact r.2
#print axioms leaf_link
#print axioms row_sg2
#print axioms sig_app2
#print axioms rw_app2
#print axioms val_app2
#print axioms keptK
end CompiledCircuits.FrameRows
