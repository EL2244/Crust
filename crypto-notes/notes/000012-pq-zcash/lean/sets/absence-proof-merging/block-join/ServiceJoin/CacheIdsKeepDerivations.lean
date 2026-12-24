import ServiceJoin.GlueSoundness
/-! The cache ids keep Jn.Der, on real rows. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory List
section
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {x : Ob} {n : Nat} (s : x.Sat Lg) (k : Frm x [n]) (c1 : x.1.g.kids = 1)
  {P : LedgerRules.ChainCircuits.Par} {Hs : Hist} {sg lk rr : W4 → W4 → Bool} {d : Nat} {alg : U} {p : Prog} {L : Lay}
include hL s k c1
theorem val_appJ {R D e j v y} (nc : NC I.o.H (zero I.o) D) (hP : P.Ok) (vt : P.vt.Nat) (h : (valR P).Holds I.o v y ((grp ((x.1.F.take 8 ++ p.port.map (·.2)).map x.2)).map decW))
    (c : (oR P e R).checkCL I.cv [] x.1.b x.1.cap j false p L [] = true) (u : ValC P D v I.o) : let i := (cutQuad P false true e 8 R).inp (wit L decW x.2)
    (1041, i.1.D (val I.o) :: i.1.anc :: (val I.o).n i.2.e :: (wordsQuad (val I.o) i.2.hr (i.2.hist.take 8)).tail) ∈ D → App2 I P (outQuad P true e 8) sg lk rr d alg x [.baseStep (.v i.1 i.2)] ∧
    (Jn.Der I.o P true e 5 D (decW (d4 (x.σ 1000) 6)) → Jn.Val I.o P true e 5 D i.1.anc i.2.e (i.2.hist.take 8)) := fun b => by
  obtain ⟨_, _, ⟨a, rfl, rfl⟩, w, -⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 (o_nat vt) c
  have q := h.2.2
  rw [List.map_append, List.map_take, frK k c1] at q
  have q1 := List.cons.inj q; have q2 := List.cons.inj q1.2; have q3 := (List.cons.inj (q2.2.trans w)).1; have z := List.cons.inj (nc.args u.2.2.2 b q3).2
  exact ⟨one (q1.1.symm.trans (by rw [z.1, (List.cons.inj z.2).1]; rfl)) fun _ _ => Option.isSome_iff_exists.2 ⟨_, (R_v P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(VIn.shape_iff P _ _).2 (Tr.vin.unit_ofVars _ _), (live_ok P).1 a⟩))⟩,
    fun t => (Jn.val_tie I.num nc u.2.2.2 b q3 (Jn.val_step hP h (by rw [q2.1]; exact t) u.1 u.2.1 u.2.2.1).2).2⟩
end
variable {I : Inst} {x : Ob} {P : LedgerRules.ChainCircuits.Par} {d : Nat} {D : Cs W4} {E : Nat → W4} {u v : Vars W4 U Bool} {y : W4} {r : List Nat}
theorem relJ {R : Rel Ck} (hN : R.Natural) (s : x.Sat RealLg) {bs : List Nat} {ds es p L} (bit : ∀ c ∈ bs, Bit (x.2 c)) (f : FreeJ I.o realC) (k : R.checkGJ I.cv x.1.b x.1.cap bs ds es p L = true) : R.Holds I.o (wit L decW x.2) (decW (d4 x.2 169)) ((grp ((p.port.map (·.2)).map x.2)).map decW) := by
  obtain ⟨z, u, q⟩ := check_sat real_graph (extH I.o decW encW) s.1 s.2.1 k (tabX_holds s.1 s.2.2 bit)
  obtain ⟨a, b, c⟩ := hN (homJ (ρ := L.env x.2 realC (extH I.o decW encW)) (cv := I.cv) I.real rfl f) vars
  rw [← wit_eq L x.2 realC (extH I.o decW encW), Rel.Holds, a, b, c, ← q]
  refine ⟨?_, congrArg decW (Leaf.D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl)).symm, by simp only [Rel.stmJ, grp_flat, List.map_map]; rfl⟩
  simpa only [Rel.stmJ, List.forall_mem_flatMap, List.forall_mem_map, zeros_iff (ρ := L.env x.2 realC (extH I.o decW encW)) I.real] using z
variable (s : x.Sat RealLg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) (hE : ∀ k ≤ 8, CachedHistory.cw (val I.o) E k = emp I.o k)
local notation "Pq" => List.map decW (grp (List.map (Prod.snd x) (List.take 8 (Kd.F (Prod.fst x)) ++ List.take 4 (List.drop 14 (Kd.F (Prod.fst x))) ++ r)))
include s k hE
theorem up_keepJ (n : x.1.g.kids = 2) (h : (Jn.upR E).Holds I.o v y Pq) (a : ListInstance.upL I.o v ⊆ D) : x.Keeps (Jn.Der I.o P true d 5 D) :=
  keeps real_graph s k (c := [_, _]) (e := []) n (Nat.le_refl _) h rfl fun t => h.2.2 ▸ Jn.up_step hE h (t _ (.head _)) (t _ (.tail _ (.head _))) a
theorem dv_keepJ {m} (n : x.1.g.kids = 1) (h : (Jn.dvR E m).Holds I.o v y Pq) (a : ListInstance.dvL I.o P v m ⊆ D) : x.Keeps (Jn.Der I.o P true d 5 D) :=
  keeps real_graph s k (c := [_]) (e := []) n (Nat.le_succ _) h rfl fun t => h.2.2 ▸ Jn.dv_step hE h (t _ (.head _)) a
variable (hP : P.Ok) (n : x.1.g.kids = 0) (nc : NC I.o.H (zero I.o) D)
include hP n nc
theorem hs_keepJ {m} (h : (hsR P E false m).Holds I.o v y Pq) : let q := wordsQuad (val I.o) (u.w 0) ((range 8).map (frow u)); (1040, v.w 1 :: pws (val I.o) v) ∈ D → (1040, q) ∈ D → ((CompiledCircuits.grp (r.map x.2)).map decW).head? = some (I.o.H 1040 q) →
    CachedHistory.Kid I.o P true d D (u.w 0) ((range 8).map (frow u)) false → HsC P D v I.o false m → x.Keeps (Jn.Der I.o P true d 5 D) := fun a b e kid ⟨a1, a2, a3, a4, a5⟩ => by
  have q := h.2.2.trans (aligned real_graph s k (by omega) _)
  rw [FrameRows.Cfg.ks, n] at q
  have t := hs_tie I.num nc a b (Option.some.inj ((congrArg head? (cons.inj q).2).trans e))
  exact keeps real_graph s k (c := []) (e := [_]) n (Nat.zero_le _) h rfl fun _ => h.2.2 ▸ Jn.hs_step hP hE h (by rw [t.1, t.2]; exact kid) a1 a2 a3 a4 a5
theorem hv_keepJ {m} (h : (Jn.hvR P E m).Holds I.o v y Pq) : let q := wordsQuad (val I.o) (u.w 0) ((range 8).map (frow u)); (1042, v.w 1 :: pws (val I.o) v) ∈ D → (1042, q) ∈ D → ((CompiledCircuits.grp (r.map x.2)).map decW).head? = some (I.o.H 1042 q) →
    (∀ j < 4, u.b j = true → Jn.Srv I.o d D (u.n j) (u.w (1 + j)) (u.w 0) (u.w (1 + (j + 4)))) → ListInstance.hvL I.o P v m ⊆ D → x.Keeps (Jn.Der I.o P true d 5 D) := fun a b e kid c => by
  have q := h.2.2.trans (aligned real_graph s k (by omega) _)
  rw [FrameRows.Cfg.ks, n] at q
  have t := hs_tie I.num nc a b (Option.some.inj ((congrArg head? (cons.inj q).2).trans e))
  have p := fun j l => LedgerRules.ChainCircuits.Row.mk.inj (map_inj_left.1 t.2 j (mem_range.2 l))
  exact keeps real_graph s k (c := []) (e := [_]) n (Nat.zero_le _) h rfl fun _ => h.2.2 ▸ Jn.hv_step hP hE h (fun j l => by
    have ⟨a, b, c, _⟩ := p j (by omega); rw [t.1, (cons.inj a).1, (cons.inj b).1, (cons.inj c).1, (cons.inj (p (j + 4) (by omega)).1).1]; exact kid j l) c
end CompiledCircuits.FrameRows
