import TwinCircuits.CheckOnBytes
import TwinCircuits.PartNamesWhole
import RecursiveGate.HonestWideTrees
/-! Records: a table with opened columns of each tree. A verifier that tests no row, runs no lower V and reads only its own calls C gives Closed. The fit is the decoder's test on the opened part. Named tables stay, with no chance. -/
open Finset Classical
set_option linter.deprecated false
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep TwinCircuits RecursiveGate.RootCheck LedgerRules.RecursiveRows
open ChildLayoutSteps (Cell)
/-- number of trees, their roots, key words, fold coins, seeds and g, at fixed places of the run G -/
def Reads (G : Sg) (k : ℕ) (ρ : ℕ → Rows.D) (o : Ov) : Shp ⊕ Shw → Prop
  | .inl s => ∃ h : Hw, h.Of s G ∧ (k = 2 ∧ ρ 0 = h.r0 ∧ ρ 1 = h.r1) ∧ o.1.2 = h.e ∧ o.2.1 = [Rn s.k0 (dE h.rr), [dE h.l3 0]] ∧ (∀ j : Fin (s.r + 1), o.2.2.1 j = (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0))) ∧ o.2.2.2 = h.g
  | .inr w => ∃ h : Hv, h.Of w G ∧ (k = w.ls.length + 2 ∧ ρ = h.rt) ∧ o.2.1 = h.cl (w.l0 :: w.ls) 0 ∧ (∀ j : Fin (w.s.r + 1), o.2.2.1 j = (iK (h.sd.getD (2 * j) 0), iK (h.sd.getD (2 * j + 1) 0))) ∧ o.2.2.2 = h.g
namespace Rg
variable (R : Rg) (C : Log Wi Cell) (n : Nm) (v : Asg)
/-- The fit: columns U with paths in C from the run's roots, on which v passes the decoder's four tests -/
def Fits : Prop := ∃ U k ρ o, RecursiveGate.Reads n.G k ρ o (R.sh n.id) ∧ (∀ l x c, U.getD l (fun _ => none) x = some c → l < k ∧ ∃ m, Pa C (R.lay.rt n.id l x) m (ρ l) ∧ c = m.take (R.lay.nw n.id l)) ∧ Sx.Tb (R.kl n.id) U o v (R.sh n.id)
variable {R C n v} {D : Finset (Wi × Cell)} (k : R.Ok) (s : R.Step D) (c : ∀ e, C e → e ∈ D)
include k s c
/-- what a part of the log names, the log names -/
theorem Named.up (a : R.Named C n v) : R.Named (· ∈ D) n v := by
  have o := (k.2.2 _ a.mem).2.1; obtain ⟨tr, y, ⟨a, g⟩, b, t⟩ := a; obtain ⟨u, p⟩ := s.2.2 _ _ _ (a.mono _ c)
  refine ⟨tr, y, ⟨a.mono _ c, g⟩, b, Sx.Tb.two o (fun l x z e => ?_) t.2 p.2 ▸ p⟩
  simp only [Fmt.tabs, List.getD_eq_getElem?_getD, List.getElem?_mapIdx] at e ⊢; cases r : (roots tr)[l]? <;> rw [r] at e; cases e
  exact (R.lay.fmt.tab_iff s.1).2 (R.lay.fmt.opens_mono (fun _ m => c _ m.mem) (pick_spec e))
theorem Fits.named (z : ∀ S, R.sh n.id = .inl S → S.R + S.ns ≤ 118) (a : R.Acc (· ∈ D) n) (f : R.Fits C n v) : R.Named (· ∈ D) n v := by
  obtain ⟨i, -, -, -, _, _, a⟩ := a; obtain ⟨U, j, ρ, o, f, p, t⟩ := f; have ok := (k.2.2 _ i).2.1
  obtain ⟨y, a, g⟩ := Lay.Ex.unbind (·.1) (show R.lay.Ex _ _ ((R.VN n.id).bind _) _ _ _ _ _ _ _ _ by rw [Rg.VN, if_pos i, Sx.VN_eq]; exact a)
  obtain ⟨tr, u, T, -⟩ := acc2 (one_of _ (by
    rw [Rg.ly]; revert z; cases R.sh n.id <;> intro z
    · have := z _ rfl; simp only [Sum.elim_inl, Shp.sh, Tag.segs, List.forall_mem_append, List.forall_mem_cons, List.mem_replicate]; cases Shp.zk _ <;> simp <;> omega
    · simp only [Sum.elim_inr, Shw.sh, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons, List.mem_replicate]; simp)) s.2.1 a [] [] rfl rfl rfl fun _ k => .start (k.2 rfl) k.1
  obtain ⟨w, q⟩ := s.2.2 _ _ _ (.send u.1)
  suffices (∀ l < j, (roots tr)[l]?.map (fun z => w4 (ms z) 4) = some (ρ l)) ∧ Sx.Tb (R.kl n.id) U y v (R.sh n.id) from ⟨_, y, ⟨.send u.1, u.2⟩, congrArg Prod.fst g, Sx.Tb.two ok (fun l x e m => by
    obtain ⟨b, _, d, rfl⟩ := p l x e m; obtain ⟨r, y1, y2⟩ := Option.map_eq_some_iff.1 (this.1 l b)
    rw [Fmt.tabs, roots, List.getD_eq_getElem?_getD, List.getElem?_mapIdx, y1]; exact (R.lay.fmt.tab_iff s.1).2 ⟨_, y2 ▸ d.mono c, rfl⟩) this.2 q.2 ▸ q⟩
  rw [Rg.VN, if_pos i] at T; simp only [← List.getElem?_map]; generalize List.map _ (roots tr) = L at T; generalize R.kl n.id = kl, R.sh n.id = σ at T f t ok; cases σ with
  | inl S =>
    obtain ⟨h, f, ⟨rfl, r0, r1⟩, o1, o2, o3, o4⟩ := f; obtain ⟨⟨_, rfl⟩, y1, y2, y3, y4⟩ := vu_read f T
    refine ⟨fun l b => by interval_cases l; exacts [congrArg some r0.symm, congrArg some r1.symm], t.imp fun _ => .imp_left fun t => ?_⟩
    simp only [NarrowIop.Dec, o1, o2, o3, o4, y1, y2, y3, y4] at t ⊢; exact t
  | inr W =>
    obtain ⟨h, f, ⟨rfl, rfl⟩, o2, o3, o4⟩ := f
    simp only [Sx.VN, Sum.elim_inr, Shw.VN, Pn.VWK, IOP.bind, then_bind, bind3] at T
    obtain ⟨_, _, -, d, r, rfl, e0, T⟩ := T
    obtain ⟨z, _, _, _, T⟩ := tc_cn (cn_frontW _ r6_ok.1 _) T; obtain ⟨_, z⟩ := z (by omega)
    have nb := ok.2.2.2.1.2.2
    rw [show _ + (_ + 32 + 1) = 2 * W.s.nb + 21 + 2 by simp; omega] at T; obtain ⟨q1, rfl⟩ := tc_opw _ f.2 T
    refine ⟨fun l b => ?_, t.imp fun _ => .imp_left fun t => by simp only [o2, o3, o4, Fin.ofNat_val_eq_self] at t ⊢; exact t⟩
    cases l; exacts [by rw [f.1, show n.G.getD 1 default = _ from gd z, e0 (List.getElem?_eq_some_iff.1 z).1]; rfl, (q1 _ (by omega)).trans (by rw [add_comm])]
end Rg
namespace Gt
variable (g : Gt) (kg : Bool) (O : Wi → Cell) (Ex : ℕ → Asg → Prop) (C : Log Wi Cell) (S : Nm → Asg → Prop) (D : Finset (Wi × Cell))
/-- The visits: each record fits, its pairs are true and called, and each child that it shows has a record; loops allowed -/
def Recs : Prop := ∀ n v, S n v → g.R.Fits C n v ∧ g.Shown kg O Ex C n.id (g.nar n.id v) ∧ ∀ y ∈ (g.rdT kg O Ex).kd n.id (g.nar n.id v), ∃ u, S y u
/-- no digest repeats; parts of the log name its tables; records that pass on a part are its tables and form a closed set -/
def Bound : Prop := ¬ sig.Col (· ∈ D) ∧ ∀ C : Log Wi Cell, (∀ e, C e → e ∈ D) → (∀ n v, g.R.Named C n v → g.R.Named (· ∈ D) n v) ∧ ∀ O Ex S, g.Recs kg O Ex C S → g.Closed kg O Ex D (∃ v, S · v) ∧ ∀ n v, S n v → g.R.Acc (· ∈ D) n → g.tab D n = g.nar n.id v
variable {g kg D} (t : g.okT kg = true)
include t
theorem small {i s} (m : i ∈ g.R.ids) (e : g.R.sh i = .inl s) : s.R + s.ns ≤ 118 := by
  obtain ⟨y, n, rfl, -⟩ := rowT t m; obtain ⟨⟨-, p, -, -, -, q⟩, -⟩ := okB_id (okR_b (spT t).1) n; obtain ⟨a, -, b⟩ := shB_ok q; have c := congrArg (·.ns) (shOf_s y.e).2.1
  rw [show shOf y.e = _ from p.symm.trans e] at a b c
  have u : y.e[4]! ≤ 8 := by rw [← Array.getElem!_toList, ← a]; exact Nat.mul_le_mul_left 8 (Bool.toNat_le _)
  have := b.2.2.1; have : s.ns = y.e[4]! := c; omega
attribute [local irreducible] Rg.Named Rg.Fits Rg.Dec kdT TwinCircuits.prs GenericNodeText.hd
theorem bound (s : g.R.Step D) : g.Bound kg D := ⟨s.1, fun C c => have o : g.R.Ok := okR_ok (spT t).1; ⟨fun _ _ => Rg.Named.up o s c, fun O Ex S r => by
  have k : ∀ n v, S n v → g.R.Acc (· ∈ D) n → g.tab D n = g.nar n.id v := fun n v m a => have x := (r n v m).1.named o s c (fun _ => small t a.1) a; congrArg _ ((epsilon_spec ⟨_, x⟩).one s.1 o x)
  exact ⟨fun n ⟨v, m⟩ a => by rw [k n v m a]; exact (r n v m).2.imp_left (.imp_left (.imp_right fun y e z => c _ (y e z))), k⟩⟩⟩
/-- The main theorem with records: the same four terms; the verifier's calls count in Q -/
theorem twinR (Q : ℕ) : let n : ℝ := #g.R.ids.toFinset; (rf Wi Cell).Rare (fun D => ¬ (g.Ends kg D ∧ g.Bound kg D)) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256)) := have o : g.R.Ok := okR_ok (spT t).1
  CipherLift.Rare.imp (fun _ u => by_contra fun v => have s := by_contra fun s => v (.inl (.inl s)); u ⟨ends t s (by_contra fun s => v (.inl (.inr s))) fun s => v (.inr s), bound t s⟩) (CipherLift.Rare.or (CipherLift.Rare.or (Rg.step_rare o Q) (Rg.last_rare o Q)) (Rg.loop_rare o (dens t) Q))
omit t
attribute [local irreducible] name calls RootCheck.check Fine rdT tab Rg.Acc Shown in
/-- The verifier of records: Check and the visits, on its own calls C; the members' tables are the records -/
theorem visits (e : g.Ends kg D) (b : g.Bound kg D) {h kk r o y one many blk s} (f : [r.top, one, many].all (g.top r) = true) (c : RootCheck.check h y o r one many (RootCheck.Vf h g.R (g.VT kk)) blk s = true) : ∃ a ws, RootCheck.parse s = some (a, ws) ∧ form o r blk a ws y = true ∧
    let n := name h g.R (g.VT kk) y o r one many blk a ws; ∀ (C : Log Wi Cell) Ex S v, let F := fun y => g.Fine kg (xh h) Ex D y ∧ ∃ u, S y u ∧ g.tab D y = g.nar y.id u
    (∀ e, C e → e ∈ D) → (∀ x ∈ calls h g.R (g.VT kk) y o r one many blk a ws, Has h C x) → g.Recs kg (xh h) Ex C S → S n v → (n.id = idH r one many blk ws ∧ F n) ∧
      ∃ L : List _, (L.Nodup ∧ L.length ≤ #D) ∧ (g.rdT kg (xh h) Ex).Lk ((n.id, g.tab D n) :: L) ∧ ∀ x ∈ L, ∃ y, x = (y.id, g.tab D y) ∧ F y :=
  (e.2 h kk r o y one many blk s f c).imp fun _ => .imp fun _ => .imp_right <| .imp_right fun u C Ex S v m q p z => by
    obtain ⟨i, a, u⟩ := u fun x j => m _ (q x j); obtain ⟨k, w⟩ := (b.2 C m).2 _ _ _ p; obtain ⟨j, u⟩ := u Ex _ k ⟨v, z⟩
    refine ⟨⟨i, j, v, z, w _ _ z a⟩, u.imp fun _ => .imp_right <| .imp_right fun u x m => (u x m).imp fun y => .imp_right fun d => ⟨d.2, ?_⟩⟩
    suffices (∃ u, S y u) ∧ g.R.Acc (· ∈ D) y from this.1.imp fun _ s => ⟨s, w _ _ s this.2⟩
    replace d := d.1; induction d with
    | refl => exact ⟨⟨v, z⟩, a⟩
    | tail _ m i => have := k _ i.1 i.2; exact ⟨this.2 _ m, (((e.1.1.2 _ i.2).2 _ _ this.1).2 _ m).1⟩
#print axioms twinR
#print axioms visits
end Gt
end RecursiveGate
