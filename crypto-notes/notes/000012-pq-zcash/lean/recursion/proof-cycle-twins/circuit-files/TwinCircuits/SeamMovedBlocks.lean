import TwinCircuits.SeamClosedTest
/-! endClosed with pairs asked at the moved blocks only: idle blocks are read as switched off, the other blocks are off the slice. The same test. -/
namespace TwinCircuits.FileTests
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider Leaf List
open CompiledCircuits hiding Rg
/-- the table through μ, control words of idle blocks cleared -/
def clr (μ n : ℕ → ℕ) (y : ℕ → K) (c : ℕ) : K := if c % 256 = 167 ∧ 257 ≤ n (c / 256) ∧ ¬ Moved μ (c / 256) then 0 else y (μ c)
theorem row_cg {v z : ℕ → K} {r : RowChecker.Row} (h : ∀ c ∈ cols r, v c = z c) (u : r.Holds z) : r.Holds v := by
  have e : ∀ {l : Lc}, (∀ x ∈ l, v x.1 = z x.1) → lcv v l = lcv z l := fun p => by simpa using lcv_cg (ν := id) p
  obtain ⟨ps, c⟩ := r; simp only [cols, forall_mem_map, forall_mem_append, forall_mem_flatMap] at h; unfold RowChecker.Row.Holds at *; rw [e h.1, ← u]; replace h := h.2; clear u
  induction ps with | nil => rfl | cons p l i => rw [dotv, dotv, i fun _ m => h _ (.tail _ m), e (h p (.head _)).1, e (h p (.head _)).2]
theorem only {s : Shp} {k μ n b b' cap x y B ds l} (e : blkEq k = true) (o : cOk b s.zb s.nb = true ∧ cOk b' s.zb s.nb = true) (t : isTwin μ b b' = true) (h : histOk μ b cap = true) (c : 0 < cap ∧ cap + s.zb ≤ 2 ^ s.nb)
    (q : restOk μ b cap n = true) (u : sliceOk μ b cap ds l = true) (r : RowsW s (kr k) (Gm b') (1 :: x) y) (p : ∀ j < cap, Moved μ j → Gate (CompiledCircuits.MaskedVerifierText.Hy B) (RowChecker.blk (y ∘ μ) j)) :
    let z := clr μ n y; z 168 = 1#64 ∧ (∀ j < cap, BK (CompiledCircuits.MaskedVerifierText.Hy B) (RowChecker.blk z j)) ∧ (glueC b).Sat z := by
  obtain ⟨one, a, g⟩ := hist (Lg := fun _ _ _ _ _ _ _ => True) e o t h c r fun _ _ _ => ⟨_, trivial, fun _ => rfl⟩
  simp only [restOk, histOk, Bool.and_eq_true, all_eq_true, mem_range, decide_eq_true_eq, Array.all_eq_true_iff_forall_mem] at q h
  refine ⟨(if_neg (by omega)).trans one, fun j m => ?_, ?_⟩; swap
  · have := fun r m => row_cg (v := clr μ n y) (fun c v => if_neg fun w => (q.2 r m c v).elim (by omega) (·.elim (by omega) w.2.2)) (tableC_holds g r m)
    simp only [tableC, mem_toArray, forall_mem_cons, forall_mem_flatMap, parts_iff, rowsG_iff] at this; exact this.2
  have d : ∀ i < 256, (256 * j + i) / 256 = j := fun _ _ => by omega
  by_cases i : 257 ≤ n j ∧ ¬ Moved μ j
  · have z : RowChecker.blk (clr μ n y) j 167 = 0 := if_pos ⟨by omega, by rwa [d _ (by omega)]⟩
    refine ⟨fun w => by simp [z] at w, fun _ _ w => by simp [z] at w, ?_⟩
    have := (a j m).2.2; unfold Block.AluRel Block.cin RowChecker.blk clr at *; simp (disch := omega) only [if_neg]; exact this
  refine CarryBlocks.bk_congr (y := RowChecker.blk (y ∘ μ) j) (fun _ v => if_neg fun w => i (d _ v ▸ w.2)) ⟨(em _).elim (p j m) fun v => ?_, (a j m).2⟩
  have f := (slice u g one m).resolve_right fun w => v w.1
  have w := (CarryBlocks.bk_congr (z := RowChecker.blk (y ∘ μ) j) (fun i w => congrArg y ((h _ (by omega)).elim id fun z => by have := f (i - 180) (by omega); rwa [show 256 * j + 180 + (i - 180) = 256 * j + i by omega] at this)) ((rows_end e o.2 r).2.1 j (by omega))).1
  refine fun z => (w z).imp fun _ => .imp_left fun z => (if_neg fun s => ?_).mpr z
  have := (holds_eq ..).1 ((holds_toRow _).1 (tableC_holds g _ (Array.mem_of_getElem? (q.1 j m (by by_contra z; exact i ⟨by omega, v⟩)))))
  have s := RecursiveGate.Gt.apart s; rw [ev_vr, ev_ck one] at this; rw [RowChecker.blk, this, BitVec.toNat_ofNat] at s; exact i ⟨by omega, v⟩
end TwinCircuits.FileTests
open Finset
namespace RecursiveGate.Gt
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveVerifier.WholeMessageStep CompiledCircuits TwinCircuits.FileTests LedgerRules.ChainCircuits RecursiveGate.RootCheck LedgerRules.RecursiveRows
open ChildLayoutSteps (Cell)
variable (g : Gt) (kg : Bool) (c : CompiledCircuits.Cfg) (h : c.ts = 1) (x : Hx) (D : Finset (Wi × Cell)) (G : Cfg.Lg) (i : ℕ) (w : Asg)
/-- the pairs of the moved blocks are true and logged -/
def ExM : Prop := i ∈ x.H → ∀ j < g.cap i, Moved (x.μ i) j → Leaf.Gate (CompiledCircuits.MaskedVerifierText.Hy (ChildLayoutSteps.prim (· ∈ G))) (RowChecker.blk (w ∘ x.μ i) j)
def GotM : Prop := Got c h { x with μ := fun _ => id } G i (clr (x.μ i) (x.n i) w)
/-- as EndsH -/
def EndsM : Prop := (g.Ends kg D ∧ ∀ y, g.R.Acc (· ∈ D) y → g.ExM x G y.id (g.tab D y) → GotM c h x G y.id (g.tab D y)) ∧ ∀ f kk r o e one many blk s, [r.top, one, many].all (g.top r) = true → RootCheck.check f e o r one many (RootCheck.Vf f g.R (g.VT kk)) blk s = true →
  ∃ a ws, RootCheck.parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name f g.R (g.VT kk) e o r one many blk a ws; let E := g.ExM x G; let F := fun y => g.Fine kg (xh f) E D y ∧ GotM c h x G y.id (g.tab D y)
    (∀ z ∈ calls f g.R (g.VT kk) e o r one many blk a ws, Has f (· ∈ D) z) → ∀ S, g.Closed kg (xh f) E D S → S n → (n.id = idH r one many blk ws ∧ F n) ∧ ∃ L : List _, (L.Nodup ∧ L.length ≤ #D) ∧ (g.rdT kg (xh f) E).Lk ((n.id, g.tab D n) :: L) ∧
      ∀ z ∈ L, ∃ y, z = (y.id, g.tab D y) ∧ Relation.ReflTransGen (fun a b => b ∈ (g.rdT kg (xh f) E).kd a.id (g.tab D a)) n y ∧ F y
variable {g kg c x D G} (N : ∀ i, (x.R i).Natural) (t : g.closedH kg c x = true)
include N t
attribute [local irreducible] sliceOk restOk isTwin histOk auxOk auxOk2 cOkF shOf glueC okT twinOf Cfg.checkQ Cfg.checkSv Cfg.DecK Cfg.DecSK Cfg.AllK Cfg.AllSK name calls RootCheck.check clr
theorem gotM {B y v} (a : Cfg.AllK c.chid G) (b : Cfg.AllSK c.chid G) (r : g.R.Named B y v) (p : g.ExM x G y.id v) : GotM c h x G y.id v := fun m => by
  have sl := List.all_eq_true.1 (Bool.and_eq_true_iff.1 t).1 _ m; obtain ⟨⟨t, f⟩, -, k⟩ := spH t; replace k := k _ m; replace p := p m
  obtain ⟨_, _, -, e, r, -⟩ := r; rw [e] at r; generalize y.id = i at *
  simp only [twinOfH, hisOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at f; obtain ⟨⟨⟨j, ⟨⟨u, l⟩, f⟩, ⟨a1, d⟩, -⟩, -⟩, -, rs⟩ := f.2 i m
  obtain ⟨o, n, -⟩ := spT t; obtain ⟨s, q, rfl, e⟩ := rowT t j; obtain ⟨-, z, -⟩ := okB_id (okR_b o) q; obtain ⟨-, -, -, M, y, -, v, -⟩ := okR_root o q (e ▸ u)
  have z1 : g.cap s.id + (g.R.s s.id).zb ≤ 2 ^ (g.R.s s.id).nb := by rw [cap, e, ← z.2.2.2] at l ⊢; exact (Nat.sub_add_cancel (Nat.sub_pos_iff_lt.1 l).le).trans_le z.2.2.1
  rw [e, ← z.2.2.2, ← show (g.R.s s.id).nb = s.e[0]! by rw [Rg.s, show g.R.sh s.id = _ from y]; exact congrArg (·.nb) v] at f
  obtain ⟨r1, r2, r3⟩ := only n.1 ⟨cOkF_ok f, ((okR_ok o).2.2 _ j).2.2.1⟩ a1 d ⟨l, z1⟩ rs sl (by rw [Rg.kl, show g.R.sh s.id = _ from y] at r; exact r) p
  unfold kidOk at k; dsimp only at k ⊢; split_ifs at k ⊢; exacts [Cfg.s_know h (N _) k b _ r1 r2 r3, Cfg.q_know h (N _) k a _ r1 r2 r3]
theorem endsM (e : g.Ends kg D) (a : Cfg.AllK c.chid G) (b : Cfg.AllSK c.chid G) : g.EndsM kg c h x D G := by
  have k : ∀ y, g.R.Acc (· ∈ D) y → g.ExM x G y.id (g.tab D y) → GotM c h x G y.id (g.tab D y) := fun y u p m => by
    have k := ((twinH_of (spH t).1.1 (spH t).1.2).2 _ m).1
    have z : g.tab D y = Classical.epsilon (g.R.Named (· ∈ D) y) := if_neg (by simp only [hisOk, Bool.and_eq_true, Bool.not_eq_true'] at k; simp [k.1.1.1])
    exact gotM h N t a b (by rw [z]; exact Classical.epsilon_spec (e.1.1.2 y u).1.1.exists) p m
  refine ⟨⟨e, k⟩, fun f kk r o y one many blk s a b => (e.2 f kk r o y one many blk s a b).imp fun _ => .imp fun _ => .imp_right <| .imp_right fun u v S p m => ?_⟩
  obtain ⟨i, -, u⟩ := u v; obtain ⟨z, u⟩ := u _ S p m
  exact ⟨⟨i, z, k _ z.1.1 z.2.2.1.2⟩, u.imp fun _ => .imp_right <| .imp_right fun u z m => (u z m).imp fun _ => .imp_right <| .imp_right fun z => ⟨z, k _ z.1.1 z.2.2.1.2⟩⟩
/-- the terms of endClosed -/
theorem endMoved : (g.TwinH kg x.H x.P x.Q x.b x.ν x.μ ∧ g.OnSl x ∧ type_of% @RecursiveGate.one_O) ∧ type_of% (@stayH g) ∧ ∀ Q : ℕ, let n : ℝ := #g.R.ids.toFinset
    (rf (Wi ⊕ Rows.In) Cell).Rare (fun E => ¬ g.EndsM kg c h x (pull .inl E) (pull .inr E)) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256)) :=
  ⟨(endClosed h N t).1, @stayH g, fun Q => CipherLift.Rare.imp (fun _ => mt fun u => endsM h N t u.1 u.2.2.1 u.2.2.2) (twinH h (spH t).1.1 (spH t).2.1 Q)⟩
#print axioms endMoved
end RecursiveGate.Gt
