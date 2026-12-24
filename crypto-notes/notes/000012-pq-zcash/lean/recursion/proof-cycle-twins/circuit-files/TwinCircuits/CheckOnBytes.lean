import TwinCircuits.MainLogForm
import RecursiveGate.FreshCipherCalls
import RecursiveGate.Ends
/-! The end result on bytes: from Check over the oracle, with frames, at most one table an entry of the log; named tables stay. The twin only. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep CompiledCircuits TwinCircuits RecursiveGate.RootCheck LedgerRules.RecursiveRows LedgerRules.BackendDecider
open ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
theorem Rg.Named.new {R : Rg} {D : Finset (Wi × Cell)} {e n v} (hy : WholeMessageStep.dg e ∉ sig.L1 D e.1) (a : R.Named (· ∈ D) n v) : R.Named (· ∈ insert e D) n v := by
  obtain ⟨tr, o, ⟨a, g⟩, b, t⟩ := a; obtain ⟨u, c, w, z, rfl, y, k, -⟩ := Rg.fin a g; have s := fun f (m : f ∈ D) => mem_insert_of_mem (b := e) m
  exact ⟨_, o, ⟨a.mono _ s, g⟩, b, (acc_old (ins hy) (a.mono _ s) y ⟨R.lay.fmt.chain_mono s k.1, s _ k.2⟩ ((ins hy _ (s _ k.2)).2.1 k.2)).2 ▸ t⟩
/-- Tables stay: no call takes a named table away -/
theorem Rg.stay (R : Rg) {α} (A : OP Wi (Wi × Cell) α) {Q : ℕ} (a : ∀ ω, (A.calls ((rf Wi Cell).ans ω)).length ≤ Q) :
    (rf Wi Cell).PrC ∅ (fun ω => CipherLift.Late (rf Wi Cell) (fun D e => ∃ n v, R.Named (· ∈ D) n v ∧ ¬ R.Named (· ∈ insert e D) n v) ω A ∅) ≤ (2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 := by
  have h := CipherLift.late_le (rf Wi Cell) (fun D e => ∃ n v, R.Named (· ∈ D) n v ∧ ¬ R.Named (· ∈ insert e D) n v) (b := fun D _ => 2048 / 2 ^ 256 + 2049 / 2 ^ 256 * #D) (fun D x => by
    have a : (#(sig.L1 D x) : ℝ) ≤ 2048 + 2049 * #D := by exact_mod_cast Sig.L1_card WholeMessageStep.wt.hw WholeMessageStep.wt.h0 D x
    convert rf_step (x := x) (R := fun C => ∃ n v, R.Named (· ∈ D) n v ∧ ¬ R.Named (· ∈ C) n v) (β := 2048 / 2 ^ 256 + 2049 / 2 ^ 256 * #D) (by positivity) (fun ⟨_, _, p, q⟩ => q p) fun _ => le_trans (Fmt.card_mono fun c ⟨_, _, p, q⟩ => by_contra fun y => q (by convert p.new (e := (x, c)) y))
      ((Sig.hit_card WholeMessageStep.wt.hp x _).trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right a (by positivity)).trans (le_of_eq (by ring))) (by positivity)))) A ∅
  refine div_le_of_le_mul₀ (by positivity) (by positivity) (le_trans (by convert h) ?_)
  rw [mul_comm _ (#_ : ℝ), ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun ω _ => ((rf Wi Cell).cost_affine (by positivity) (fun _ _ _ => le_rfl) ω A ∅ le_rfl).trans ?_
  have q : ((A.calls ((rf Wi Cell).ans ω)).length : ℝ) ≤ Q := by exact_mod_cast a ω
  generalize (A.calls ((rf Wi Cell).ans ω)).length = n at q; have n0 : (0 : ℝ) ≤ n := by positivity
  rw [card_empty, Nat.cast_zero, mul_zero, add_zero, add_div, mul_comm, div_mul_eq_mul_div, div_mul_eq_mul_div]; gcongr; nlinarith
namespace Gt
variable (g : Gt) (kg : Bool) (O : Wi → Cell) (Ex : ℕ → Asg → Prop) (D : Finset (Wi × Cell)) (i : ℕ) (w : Asg) (kk : ℕ → ℕ → ℕ → ℕ → Leaf.Dg)
/-- id, hashed band, header under ka, root or F = tau (code), children's ids, keys, ranks; public words; ports -/
def FrameT : Prop := let L := Ls kg g.R g.X i (g.a i) w O; let ρ := envT kg g.R g.X i (g.a i) w realC O L; let y := (GenericNodeText.txt (tvT kg) g.R g.X i).1; (g.X.lo i = (spec g.S i).r0 ∧ g.X.hi i = (spec g.S i).r1) ∧
  GenericNodeText.AnyLog.NodeOk ρ (g.Calls i w) L g.R i (GenericNodeText.nd (tvT kg) g.R g.X i) y.1 y.2 ∧ (Leaf.d4 w 169 = NodeText.V4 ρ y.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ NodeText.vk ρ (GenericNodeText.ports y.2) = (g.F i).map w
/-- accepted with true claims; one named table: rows, statement, true and logged pairs, the header of the name, the frame -/
def Fine (y : Nm) : Prop := let v := g.tab D y; (g.R.Acc (· ∈ D) y ∧ ∃! u, g.R.Named (· ∈ D) y u) ∧ (g.Rows y.id v ∧ Rg.Shows y v) ∧ g.Shown kg O Ex (· ∈ D) y.id v ∧ (g.rdT kg O Ex).hd y.id v = y.m ∧ g.FrameT kg O y.id v
/-- One step, whatever lies beside or below: an accepted run names one table, with rows; if its pairs are true and logged, its children are accepted and lie below it in a well-founded order -/
def Steps : Prop := WellFounded (g.R.Edge D (g.pts kg)) ∧ ∀ n, g.R.Acc (· ∈ D) n → ((∃! v, g.R.Named (· ∈ D) n v) ∧ g.Rows n.id (g.tab D n) ∧ Rg.Shows n (g.tab D n)) ∧ ∀ O Ex, g.Shown kg O Ex (· ∈ D) n.id (g.tab D n) →
  g.Fine kg O Ex D n ∧ ∀ y ∈ (g.rdT kg O Ex).kd n.id (g.tab D n), g.R.Acc (· ∈ D) y ∧ g.R.Tru y ∧ g.R.Edge D (g.pts kg) y n
/-- Check's verifier with the keys kk -/
def VT (i j : ℕ) : Vr := let e := (spec g.S i).e; narrow g.k (text (kk i j) (spOf e)) e[0]!
/-- at most one table an entry; each object that Check accepts on logged calls, in a closed set, heads a list of distinct fine members that fills all slots -/
def Ends : Prop := (g.Steps kg D ∧ ∃ T : Finset (ℕ × Asg), #T ≤ #D ∧ ∀ y, g.R.Acc (· ∈ D) y → (y.id, g.tab D y) ∈ T) ∧ ∀ h kk r o e one many blk s, [r.top, one, many].all (g.top r) = true → RootCheck.check h e o r one many (RootCheck.Vf h g.R (g.VT kk)) blk s = true →
  ∃ a ws, RootCheck.parse s = some (a, ws) ∧ form o r blk a ws e = true ∧ let n := name h g.R (g.VT kk) e o r one many blk a ws; (∀ x ∈ calls h g.R (g.VT kk) e o r one many blk a ws, Has h (· ∈ D) x) →
    n.id = idH r one many blk ws ∧ g.R.Acc (· ∈ D) n ∧ ∀ Ex S, g.Closed kg (xh h) Ex D S → S n → g.Fine kg (xh h) Ex D n ∧ ∃ L : List _, (L.Nodup ∧ L.length ≤ #D) ∧ (g.rdT kg (xh h) Ex).Lk ((n.id, g.tab D n) :: L) ∧
      ∀ x ∈ L, ∃ y, x = (y.id, g.tab D y) ∧ Relation.ReflTransGen (fun a b => b ∈ (g.rdT kg (xh h) Ex).kd a.id (g.tab D a)) n y ∧ g.Fine kg (xh h) Ex D y
variable {g kg O Ex D i w} (t : g.okT kg = true)
include t
attribute [local irreducible] twinOk CarryBlocks.wideOk tableC glueC CarryBlocks.rdW kdT GenericNodeText.hd GenericNodeText.txt shOf TwinCircuits.prs Rg.Named Rg.Dec name calls RootCheck.check
theorem rowT (m : i ∈ g.R.ids) : ∃ s ∈ g.S, s.id = i ∧ spec g.S i = s := have ⟨s, a, b⟩ := ids_mem.1 m; ⟨s, a, b, b ▸ spec_mem (regOk_sp (okB_sp (okR_b (spT t).1)).1).2.2.2 a⟩
theorem frameT (m : i ∈ g.R.ids) (r : g.Rows i w) (p : g.True' kg O i w) : g.FrameT kg O i w := by
  refine ⟨?_, TwinCircuits.frame (Bool.and_eq_true_iff.1 ((spT t).2.2 i m)).1 (okR_ok (spT t).1) (fun _ _ _ _ _ _ _ h => real_graph _ _ _ _ _ _ _ h.1) r.1 (blk_bk r.2.1) (by have := r.2.2; split_ifs at this ⊢; exacts [this, GenericNodeText.ren_no this]) fun q a u _ => ⟨⟨rfl, q, a, u, rfl⟩, p q a u⟩⟩
  obtain ⟨s, n, rfl, e⟩ := rowT t m; simp only [okT, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, decide_eq_true_eq] at t; rw [e]; exact (t.1.1.1 s n).imp_right (·.1)
theorem topT {r} (h : g.top r i = true) : Top g.R (g.VT kk) r i := by
  obtain ⟨m, u, a, b, -, c⟩ := of_decide_eq_true h; obtain ⟨s, n, rfl, e⟩ := rowT t m; obtain ⟨-, q, p, -⟩ := okB_id (okR_b (spT t).1) n; have k := okB_k (okR_b (spT t).1)
  obtain ⟨-, -, -, N, x, y, z, -⟩ := okR_root (spT t).1 n (e ▸ u)
  exact ⟨⟨⟨m, p.2.1, p.2.2.1⟩, k, q.1, fun j _ => q.2.1 j⟩, fun _ => by rw [VT, e, ← z, ← show N.nb = s.e[0]! from congrArg (·.nb) z]; exact narrow_ok (R := g.R) x y k _ _, a, b, by omega⟩
theorem steps (s : g.R.Step D) (l : g.R.Last (· ∈ D)) (w : ¬ g.R.Loop D (g.pts kg)) : g.Steps kg D := ⟨not_not.1 fun u => w (.inr u), fun n a => by
  have o : g.R.Ok := okR_ok (spT t).1; obtain ⟨_, x⟩ := Rg.finds s; have f := epsilon_spec ⟨_, x n a⟩; have r := openT t a.1 f
  refine ⟨⟨⟨_, f, fun _ u => u.one l.1 o f⟩, r⟩, fun O Ex h => ?_⟩
  obtain ⟨p, -, q⟩ := starT (Ex := Ex) t a.1 _ ⟨r.1, h.1.1⟩; have e := (p.mono h.1.2).uniq l.1 a.2.2.1 r.2.d; rw [e] at q; obtain ⟨q1, q2, q3⟩ := q a.2.1
  refine ⟨⟨⟨a, _, f, fun _ u => u.one l.1 o f⟩, r, h, e, frameT t a.1 r.1 h.1.1⟩, fun y u => ?_⟩
  have z := l.2 _ a.1 _ _ (q1.imp fun _ _ => Rg.Kid.mono h.1.2) ((q3 (List.ne_nil_of_mem u)).mono h.1.2) a.2.2.2.1 y u
  refine ⟨?_, z.2, edge t l.1 a f h u⟩
  obtain ⟨j, v, rfl⟩ := List.getElem_of_mem u; have k := q1.get (i := j) (q1.length_eq ▸ v) v
  exact ⟨((o.2.2 _ a.1).2.2.2.2 _ (List.get_mem ..) _ k.1).1, (q2 _ u).1, k.2.1.mono h.1.2, z.1, have ⟨e, s, f⟩ := (q2 _ u).2 z.2; ⟨e, s, f.mono h.1.2⟩⟩⟩
theorem few (s : g.R.Step D) : ∃ T : Finset (ℕ × Asg), #T ≤ #D ∧ ∀ y, g.R.Acc (· ∈ D) y → (y.id, g.tab D y) ∈ T := by
  obtain ⟨_, x⟩ := Rg.finds s
  refine ⟨D.image fun z => epsilon fun p : ℕ × Asg => ∃ y, g.R.Acc (· ∈ D) y ∧ g.R.st y = WholeMessageStep.dg z ∧ p = (y.id, g.tab D y), card_image_le, fun y a => ?_⟩
  obtain ⟨z, m, q⟩ := (x y a).ent; refine mem_image.2 ⟨z, m, ?_⟩
  obtain ⟨u, b, p, e⟩ := epsilon_spec (p := fun p : ℕ × Asg => ∃ y, g.R.Acc (· ∈ D) y ∧ g.R.st y = WholeMessageStep.dg z ∧ p = (y.id, g.tab D y)) ⟨_, y, a, q, rfl⟩
  obtain ⟨j, k⟩ := Rg.Named.fix s.1 (okR_ok (spT t).1) (epsilon_spec ⟨_, x u b⟩) (epsilon_spec ⟨_, x y a⟩) (p.trans q.symm); rw [e, tab, tab, k, j]
theorem ends (s : g.R.Step D) (l : g.R.Last (· ∈ D)) (w : ¬ g.R.Loop D (g.pts kg)) : g.Ends kg D := by
  refine ⟨⟨steps t s l w, few t s⟩, fun h kk r o e one many blk b f c => ?_⟩
  obtain ⟨a, ws, p, q, u⟩ := check_ok (fun i m => topT kk t (List.all_eq_true.1 f i m)) c
  refine ⟨a, ws, p, q, fun b => (u _ b).imp_right fun u => ⟨u.1, fun Ex S k m => ?_⟩⟩
  obtain ⟨L, j, z⟩ := (unfolds t s l w _ u.1).2 (xh h) (g.Shown kg (xh h) Ex (· ∈ D)) S (fun n m a => (k n m a).imp_left fun y => ⟨y.1, y⟩) m
  replace j := (show ∀ M, (g.rdT kg (xh h) _).Lk M → (g.rdT kg (xh h) Ex).Lk M from fun M j => by induction M with | nil => trivial | cons _ _ i => exact ⟨j.1, i j.2⟩) _ j
  have v := fun y m => (z y m).imp_right fun ⟨a, _, _, p⟩ => (((steps t s l w).2 y a).2 _ _ p).1
  obtain ⟨T, c, y⟩ := few t s
  refine ⟨(v _ (.head _)).2, _, ⟨List.nodup_dedup _, (List.card_toFinset _).ge.trans ((card_le_card fun x m => ?_).trans c)⟩, ⟨fun s m => (j.1 s m).imp fun _ => .imp_left List.mem_dedup.2, j.2.dedup⟩, fun x m => ?_⟩
  · obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact y x (z x (.tail _ n)).2.1
  obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m); exact ⟨x, rfl, v x (.tail _ n)⟩
/-- The main theorem on bytes. Terms: proofs; folds; order; late pairs -/
theorem twinB (Q : ℕ) : let n : ℝ := #g.R.ids.toFinset; (rf Wi Cell).Rare (¬ g.Ends kg ·) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256)) := have o : g.R.Ok := okR_ok (spT t).1
  CipherLift.Rare.imp (fun _ u => by_contra fun v => u (ends t (by_contra fun s => v (.inl (.inl s))) (by_contra fun s => v (.inl (.inr s))) fun s => v (.inr s))) (CipherLift.Rare.or (CipherLift.Rare.or (Rg.step_rare o Q) (Rg.last_rare o Q)) (Rg.loop_rare o (dens t) Q))
#print axioms twinB
#print axioms Rg.stay
end Gt
end RecursiveGate
