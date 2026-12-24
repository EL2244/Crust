import RecursiveVerifier.NodeRelationTests
import RecursiveVerifier.NaturalLocalViews
import LedgerRules.PayChildStep
import LedgerRules.ClosedEndStatements
/-! The view of an assignment of id i, and what the test of its relation gives. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.RecursiveRows.CappedTexts List
open Leaf hiding Par
/-- learnt below rank 0: the history tables, the signatures shown -/
abbrev Th := (Asg → ℕ → ℕ → UInt64) × (W4 → W4 → Bool)
variable (c : Cfg) (d : AdC) (o : LedgerRules.Ops W4) (P : Par) (Hs : Hist) (i : ℕ) (w : Asg)
def pair7 (k : ℕ) : W4 × W4 := ((wit (d.r k).2 decW w).w 0, (wit (d.r k).2 decW w).w 1)
def rowsWfWide : List ℕ := if i = 2 then [0, 1] else if i = 4 then [2] else []
def vw7 : Vw W4 Th := let v := wit (d.a i).2 decW w; let y := c.cut.inp (wit (d.a 1).2 decW w)
  if i = 1 then payV o P Hs y.1 y.2 fun θ => fill y.2 (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (θ.1 w)).rows else if i = 2 then nlW o v c.d 1 (·.2) c.os7 fun j => pair7 d w (if j = 8 then 0 else 1) else if i = 3 then mgV o P v
  else if i = 4 then rlCapW o P v c.d 1 (·.2) 13 (pair7 d w 2) else if i = 5 then yeV o P v 4 else if i = 6 then myV o P v 1800 else wrapV (decW ((grp ((pc7 (d.f i)).map w)).headD Z))
theorem grp_app (r) : ∀ l : List Dg, grp (l.flatMap D.l ++ r) = l ++ grp r
  | [] => rfl
  | _ :: l => congrArg (_ :: ·) (grp_app r l)
theorem grp_hd {f : Dg → W4} {y q} : ∀ {l : List TowerField.K}, (grp l).map f = y :: q → ∃ z : Dg, l.take 4 = z.l ∧ f z = y
  | _ :: _ :: _ :: _ :: _, h => ⟨_, rfl, (cons.inj h).1⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h => nomatch h
theorem fine7 {θ : Th} (p : i = 1 → LedgerRules.ChainCircuits.R o P Hs c.Au (.v (c.vR (d.a 1).2 d.gh (θ.1 w) w).1) (.v [] (c.vR (d.a 1).2 d.gh (θ.1 w) w).2) = some []) (s : ∀ k ∈ rowsWfWide i, θ.2 (pair7 d w k).1 (pair7 d w k).2) : (c.vw7 d o P Hs i w).fine θ := by
  unfold vw7 rowsWfWide at *; dsimp only; split_ifs at s ⊢ <;> try first | trivial | omega
  · exact Option.isSome_of_eq_some (p ‹_›)
  · exact forall_mem_map.2 fun j _ => s _ (by split <;> simp)
  · exact forall_mem_singleton.2 (s _ (.head _))
theorem pay_rd {H} (u : Cut P H) (v) (r : Th → _) (a s) : let y := u.inp v; let x : Vw W4 Th := payV o P Hs y.1 y.2 fun θ => fill y.2 (r θ); (Local o P Hs a 1 s (·.2) x ∧ T2 x.calls) ∧ [u.R.out (val o) v] = x.root :: x.kids :=
  ⟨⟨pay_local fun _ => rfl, T2.of (step_tc (.v (u.inp v).1 (u.inp v).2))⟩, rfl⟩
variable {c d i w o} {b : ByteArray} {n : ℕ} (h : RealOn o realC c.cv decW encW) (g8 : c.G.port.length = 8) (one : w 168 = 1#64) (bk : ∀ j < n, BK RealLg (RowChecker.blk w j)) (sat : (glueC b).Sat w)
include h g8 one bk sat
attribute [local irreducible] Rel.checkCL Rel.checkC glueC HiddenChild.checkAsk HiddenChild.okAll CompiledPolyTest.omOk myV yeV mgV rlCapW nlW payV Local T2
theorem row_ok {k} (t : c.row7 d b n k = true) : (∃ z : Dg, ((pc7 (d.r k)).take 4).map w = z.l ∧ decW z = o.H 1033 [(pair7 d w k).1, (pair7 d w k).2]) ∧ ∃ σ ∈ sigs [d.g k] w, c.Ver σ (pair7 d w k) := by
  obtain ⟨_, _, ⟨-, rfl, rfl⟩, e, m⟩ := leaf_rows real_graph h one bk sat row_nat t
  exact ⟨by rw [map_take]; exact grp_hd e, ver (FrameRows.mets g8 [_] 1 _ m)⟩
theorem app_rd (nj : LedgerRules.ChainCircuits.NumInj o) (hd : 2 ^ c.d ≤ c.r ∧ c.r < 56) (t : c.app7 d b n i = true) {y : Dg} {ks : List Dg} (e : (pc7 (d.f i)).map w = (y :: ks).flatMap D.l) : let x := c.vw7 d o c.P c.Hs i w
    (Local o c.P c.Hs c.d 1 c.r (·.2) x ∧ T2 x.calls) ∧ decW y :: ks.map decW = x.root :: x.kids ∧ ∀ k ∈ rowsWfWide i, ∃ σ ∈ sigs [d.g k] w, c.Ver σ (pair7 d w k) := by
  have d64 : c.d < 64 := by by_contra z; have := Nat.pow_le_pow_right two_pos (show 6 ≤ c.d by omega); omega
  have rel : ∀ {R : Rel Ck} {q} {zs : List Dg}, R.Natural → R.checkC c.cv b n (pc7 (d.f i) ++ q) (d.a i).1 (d.a i).2 = true → q.map w = zs.flatMap D.l → R.Holds o (wit (d.a i).2 decW w) (decW (d4 w 169)) ((decW y :: ks.map decW) ++ zs.map decW) := fun N k z => by
    have := relC_sound real_graph h one bk sat N k
    rwa [map_append, e, z, grp_app, ← append_nil (flatMap ..), grp_app, show grp [] = [] from rfl, append_nil, map_append] at this
  have fin : ∀ {x : Vw W4 Th} {zs u}, Rd o c.P c.d 1 (·.2) c.Hs c.r x ((decW y :: ks.map decW) ++ zs) u → zs.length = u.length → (Local o c.P c.Hs c.d 1 c.r (·.2) x ∧ T2 x.calls) ∧ decW y :: ks.map decW = x.root :: x.kids ∧ zs = u :=
    fun r l => ⟨r.1, append_inj' r.2 l⟩
  unfold app7 at t; unfold vw7 rowsWfWide; dsimp only at t ⊢; generalize 1800 = n1 at t ⊢; generalize 13 = n2 at t ⊢
  split_ifs at t ⊢ <;> try omega
  all_goals try simp only [Bool.and_eq_true, decide_eq_true_eq] at t
  · subst i; have k := t.1; simp only [checkR, checkQ, Bool.and_eq_true] at k
    obtain ⟨_, _, ⟨-, rfl, rfl⟩, u, -⟩ := leaf_rows real_graph h one bk sat (cutQuad_ok (o := o) c.vt_nat).natural k.1.1.1.1.2
    obtain ⟨z, z1, z2⟩ := grp_hd u
    have := congrArg grp (e.symm.trans ((congrArg _ t.2.symm).trans (map_take.trans z1)))
    rw [← append_nil (flatMap ..), grp_app] at this; have := cons.inj this
    have p := pay_rd o c.P c.Hs c.cut (wit (d.a 1).2 decW w) (fun θ => (c.tab QuadByteHash.p12 (fun i => ev w (d.gh.2.var i)) (θ.1 w)).rows) c.d c.r
    exact ⟨p.1, by rw [this.1, (append_eq_nil_iff.1 this.2).1, z2]; exact p.2, nofun⟩
  · obtain ⟨⟨z0, a0, b0⟩, s0⟩ := row_ok h g8 one bk sat t.1.1; obtain ⟨⟨z1, a1, b1⟩, s1⟩ := row_ok h g8 one bk sat t.1.2
    have r := rel (zs := [z0, z1]) (g_nat _ _ _ _) t.2 (by rw [map_append, a0, a1]; rfl)
    have q := (fin (nl_rd d64 nj r (f := fun i => (_, _)) (forall_mem_map.2 fun _ _ => rfl)) rfl).2.2
    have z := fin (nl_rd d64 nj r (f := fun j => pair7 d w (if j = 8 then 0 else 1)) (forall_mem_map.2 (forall_mem_cons.2 ⟨(cons.inj q).1.symm.trans b0,
      forall_mem_singleton.2 ((cons.inj (cons.inj q).2).1.symm.trans (by dsimp only; rw [if_neg (by have := Nat.two_pow_pos c.d; generalize 2 ^ c.d = z at this; omega)]; exact b1))⟩))) rfl
    exact ⟨z.1, z.2.1, forall_mem_cons.2 ⟨s0, forall_mem_singleton.2 s1⟩⟩
  · have z := fin (mg_rd (rel (zs := []) (mg_nat _) t rfl)) rfl; exact ⟨z.1, z.2.1, nofun⟩
  · obtain ⟨⟨z0, a0, b0⟩, s0⟩ := row_ok h g8 one bk sat t.1
    have r := rel (zs := [z0]) (rlCap_nat _ _ _ _) t.2 (by rw [a0]; rfl)
    have q := (fin (rlCap_rd d64 nj (p := (_, _)) ⟨hd.1, by omega⟩ r rfl) rfl).2.2
    have z := fin (rlCap_rd d64 nj (p := pair7 d w 2) ⟨hd.1, by omega⟩ r ((cons.inj q).1.symm.trans b0)) rfl
    exact ⟨z.1, z.2.1, forall_mem_singleton.2 s0⟩
  · have z := fin (ye_rd (rel (zs := []) (ye_nat _ _) t rfl)) rfl; exact ⟨z.1, z.2.1, nofun⟩
  · have z := fin (my_rd (rel (zs := []) (my_nat _ _) t rfl)) rfl; exact ⟨z.1, z.2.1, nofun⟩
  · have := congrArg (grp <| map w ·) t
    simp only [map_take, map_drop, e] at this ⊢
    rw [show drop 4 ((y :: ks).flatMap D.l) = ks.flatMap D.l ++ [] from (append_nil _).symm, grp_app] at this
    exact ⟨⟨wrap_local _, by unfold T2; exact nofun⟩, by rw [← append_nil ks, ← show _ = ks ++ [] from this]; rfl, nofun⟩
#print axioms app_rd
end CompiledCircuits.Cfg
