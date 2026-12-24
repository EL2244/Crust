import RecursiveGate.HashedFirst
import RecursiveGate.OneTable
/-! No loop (anchor at the last step). P lists, for a table, points with tests of their cells. One random function on whole messages, all Q calls. -/
open Finset Classical
set_option maxRecDepth 8000
set_option linter.deprecated false
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep
open ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
theorem rf_new {In Out : Type} [Fintype In] [Fintype Out] [Nonempty Out] {R : Finset (In × Out) → Prop} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ D x, ¬ R D → (∀ e ∈ D, e.1 ≠ x) → (#{y | R (insert (x, y) D)} : ℝ) ≤ (u + v * #D) * Fintype.card Out) (M) : (rf In Out).Step R M u v :=
  fun D x _ hD => by convert rf_step (β := u + v * #D) (by positivity) hD (h D x hD)
section
variable {α : Type} {N : WholeMessageStep.Lay} {B C : Log Wi Cell} {x : N.X}
theorem acc_sub {q : IOP _ _ _ α} {u t a} (h : N.fmt.Acc B x q u t a) (c : ∀ z y, B (z, y) → .coin y ∈ t → C (z, y) ∧ ∀ e, sig.Reach B (sig.W z) e → C e) (r : ∀ z ∈ roots (u ++ t), ∀ e, sig.Reach B (sig.W z) e → C e) : N.fmt.Acc C x q u t a := by
  induction h with
  | ret => exact .ret
  | send _ i => exact .send (i (fun z y b m => c z y b (.tail _ m)) (by simpa using r))
  | commit _ i => exact .commit (i (fun z y b m => c z y b (.tail _ m)) (by simpa using r))
  | coin k b _ i => have := c _ _ b (.head _); exact .coin (N.fmt.chain_mono this.2 (N.fmt.chain_cl k)) this.1 (i (fun z y b m => c z y b (.tail _ m)) (by simpa using r))
  | read m o _ i => exact .read m (N.fmt.opens_mono (r _ (roots_append .. ▸ List.mem_append_left _ (List.mem_of_getElem? m))) (N.fmt.opens_cl o)) (i c r)
/-- the last coin; no root follows it -/
theorem lastc {p : IOP (List K) Cell (List K) α} : ∀ {d b u t a}, RecursiveGate.Cn p d → N.fmt.Acc B x (norm p b) u t a → (coins t = [] ∧ roots t = [] ∧ d = false) ∨ ∃ v c w z, t = v ++ .coin c :: w ∧ coins w = [] ∧ roots w = [] ∧ N.fmt.Chain B x (u ++ v) z ∧ B (z, c) := by
  induction p with
  | ret => intro _ _ _ _ _ c h; cases h; exact .inl ⟨rfl, rfl, c⟩
  | rej => intro _ _ _ _ _ _ h; cases h
  | send _ _ i => exact fun c h => (i _ (c _) h).imp_left fun y => nomatch y.2.2
  | commit _ _ i => intro _ _ _ _ _ c h; cases h with | commit h => exact (i c h).imp (fun y => nomatch y.2.2) fun ⟨v, c, w, z, e, y⟩ => ⟨_ :: v, c, w, z, congrArg (_ :: ·) e, by simpa using y⟩
  | coin _ _ i => intro _ _ _ _ _ c h; cases h with | coin k b h => cases h with | send h => exact .inr ((i _ (c _) h).elim (fun y => ⟨[], _, _, _, rfl, y.1, y.2.1, by simpa using k, b⟩) fun ⟨v, c, w, z, e, y⟩ => ⟨_ :: _ :: v, c, w, z, congrArg (_ :: _ :: ·) e, by simpa using y⟩)
  | read _ _ _ i => intro _ _ _ _ _ c h; cases h with | read _ _ h => exact i _ (c _) h
theorem st_coin {y} : ∀ L, .coin y ∈ (N.st x L).1 → ∃ e ∈ L, e.2 = y
  | e :: L, m => by
    have k := fun m => (st_coin L m).imp fun u (v : u ∈ L ∧ u.2 = y) => And.intro (List.mem_cons_of_mem e v.1) v.2
    rw [Lay.st] at m; split at m; swap; exact k m
    obtain m | m := List.mem_append.1 m; swap; cases List.mem_singleton.1 m; exact ⟨e, .head _, rfl⟩
    exact k ((List.mem_append.1 m).resolve_right (by unfold seg; split <;> simp))
theorem acc_old {d0} (i : ∀ f, B f → sig.Reach B (sig.W f.1) = sig.Reach C (sig.W f.1) ∧ (C f ↔ dg f ≠ d0)) {q : IOP _ _ _ α} {u c w z o} (a : N.fmt.Acc B x q [] (u ++ .coin c :: w) o) (y : coins w = [] ∧ roots w = []) (k : N.fmt.Chain B x u z ∧ B (z, c))
    (s : dg (z, c) ≠ d0) : N.fmt.Acc C x q [] (u ++ .coin c :: w) o ∧ N.fmt.tabs B x (u ++ .coin c :: w) = N.fmt.tabs C x (u ++ .coin c :: w) := by
  obtain ⟨⟨L, t, e⟩, m⟩ := k
  have r : ∀ f ∈ roots (u ++ .coin c :: w), sig.Reach B (sig.W f) = sig.Reach C (sig.W f) := fun f l => by
    rw [roots_append, roots, y.2, List.append_nil, e, roots_append] at l
    obtain rfl | l := List.mem_cons.1 ((List.mem_append.1 l).elim (fun l => .tail _ (Lay.st_mem L (.inl l))) fun l => open_mem (seg_mem l)); exact (i _ m).1
    obtain ⟨f, j, rfl⟩ := List.mem_map.1 l; exact (i _ (t.mem f j)).1
  refine ⟨acc_sub a (fun f d b l => ⟨(i _ b).2.2 ?_, fun _ j => by rw [(i _ b).1] at j; exact j.mem⟩) fun f l _ j => by rw [r f l] at j; exact j.mem,
    List.mapIdx_eq_mapIdx_iff.2 fun j l => congrArg (fun C i => pick (N.Opn C x j _ i)) (r _ (List.getElem_mem l))⟩
  obtain l | l := List.mem_append.1 l
  · obtain ⟨h, j, rfl⟩ := st_coin L ((List.mem_append.1 (e ▸ l)).resolve_right (by unfold seg; split <;> simp))
    have := (t.cl (P := sig.W z) (.inl (win _ (by omega)))).mem h j; rw [(i _ m).1] at this; exact (i _ (t.mem h j)).2.1 this.mem
  obtain l | l := List.mem_cons.1 l; cases l; exact s
  have : d ∈ coins w := List.mem_filterMap.2 ⟨_, l, rfl⟩; rw [y.1] at this; cases this
theorem ins {D : Finset (Wi × Cell)} {e} (hy : dg e ∉ sig.L1 D e.1) (f) (m : f ∈ insert e D) : sig.Reach (· ∈ insert e D) (sig.W f.1) = sig.Reach (· ∈ D) (sig.W f.1) ∧ (f ∈ D ↔ dg f ≠ dg e) :=
  ⟨Sig.reach_insert hy m, fun l q => hy (mem_union_right _ (mem_biUnion.2 ⟨f, l, mem_union_left _ (by rw [if_pos rfl]; exact mem_singleton.2 q.symm)⟩)), fun q => (mem_insert.1 m).resolve_left fun j => q (congrArg dg j)⟩
end
namespace Rg
variable {R : Rg} {B : Log Wi Cell} {n n' : Nm} {v v' : Asg} {D : Finset (Wi × Cell)} {e : Wi × Cell}
theorem fin {tr o} (a : R.lay.fmt.Acc B n.id (ver (R.VN n.id)) [] tr o) (g : coins tr = n.G.map (·.2)) : ∃ u c w z, tr = u ++ .coin c :: w ∧ (coins w = [] ∧ roots w = []) ∧ (R.lay.fmt.Chain B n.id u z ∧ B (z, c)) ∧ R.st n = dg (z, c) := by
  have m : n.id ∈ R.ids := by_contra fun m => by rw [VN, if_neg m] at a; cases a with | send a => cases a
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := (VN_first m).order a
  cases a with | send a =>
  obtain ⟨u, c, w, z, q, y1, y2, y⟩ := (lastc (cn_VN R _) a).resolve_left fun y => nomatch y.1
  refine ⟨_ :: u, c, w, z, congrArg (_ :: ·) q, ⟨y1, y2⟩, y, ?_⟩
  rw [st, show n.G.map (fun y => (y.2 0).lo) = (n.G.map (·.2)).map fun c => (c 0).lo by rw [List.map_map]; rfl, ← g, q]; simp only [coins, List.filterMap_cons, List.filterMap_append] at y1 ⊢; simp [y1, dg]
/-- a run whose last step is not the new entry was there before, with its table -/
theorem Named.old (hy : dg e ∉ sig.L1 D e.1) (s : R.st n ≠ dg e) (a : R.Named (· ∈ insert e D) n v) : R.Named (· ∈ D) n v := by
  obtain ⟨tr, o, ⟨a, g⟩, b, t⟩ := a; obtain ⟨u, c, w, z, rfl, y, k, q⟩ := fin a g; have := acc_old (ins hy) a y k (q ▸ s); exact ⟨_, o, ⟨this.1, g⟩, b, this.2 ▸ t⟩
theorem Named.ent (a : R.Named B n v) : ∃ z, B z ∧ R.st n = dg z := have ⟨_, _, ⟨a, g⟩, _⟩ := a; have ⟨_, _, _, _, _, _, y, q⟩ := fin a g; ⟨_, y.2, q⟩
/-- a last step fixes id and table -/
theorem Named.fix (hc : ¬ sig.Col B) (h : R.Ok) (a : R.Named B n v) (b : R.Named B n' v') (s : R.st n = R.st n') : n.id = n'.id ∧ v = v' := by
  obtain ⟨_, _, ⟨c, g⟩, -⟩ := id a; obtain ⟨_, _, w, _, rfl, y, k, q⟩ := fin c g
  obtain ⟨t, o, ⟨c', g'⟩, -, j⟩ := b; obtain ⟨_, _, w', _, rfl, y', k', q'⟩ := fin c' g'
  cases Sig.uniq hc k.2 k'.2 rfl (q.symm.trans (s.trans q')); obtain ⟨i, rfl⟩ := R.lay.fmt.chain_uniq hc k.1 k'.1
  have o := (h.2.2 _ a.mem).2.1; obtain ⟨t, y, ⟨a, e⟩, -, -, p⟩ := a; rw [← i] at c' j
  obtain ⟨rfl, r⟩ := seg1 hc (cn_VN R _) (det hc (cn_VN R _)) a c' (by rw [e, ← g]; simp only [coins, List.filterMap_cons, List.filterMap_append] at *; simp [*])
  refine ⟨i, ?_⟩; replace j := j.2; rw [Fmt.tabs, r] at p; revert o p j; cases R.sh n.id; exacts [fun o p q => Shp.Tb.one o p q, fun o p q => Shw.Tb.one o p q]
variable (R D) (P : ℕ → Asg → List (Wi × (Cell → Prop)))
/-- n names a table whose points are logged and pass, and one of them holds the last state of y -/
def Edge (y n : Nm) : Prop := ∃ v, R.Named (· ∈ D) n v ∧ (∀ q ∈ P n.id v, ∃ c, (q.1, c) ∈ D ∧ q.2 c) ∧ ∃ q ∈ P n.id v, sig.W q.1 () (R.st y)
def Loop : Prop := sig.Col (· ∈ D) ∨ ¬ WellFounded (R.Edge D P)
/-- the table of the last step z lists the new point, and the cell passes -/
def Late (z e : Wi × Cell) : Prop := ∃ n v, (R.Named (· ∈ D) n v ∧ R.st n = dg z) ∧ (∃ q ∈ P n.id v, q.1 = e.1) ∧ ∀ q ∈ P n.id v, q.1 = e.1 → q.2 e.2
variable {R D P}
theorem stays (f : ∀ u ∈ D, u.1 ≠ e.1) (hy : dg e ∉ sig.L1 D e.1) (l : ∀ z ∈ D, ¬ R.Late D P z e) (h : R.Loop (insert e D) P) : R.Loop D P := h.imp (Sig.col_insert hy) <| mt fun w => by
  have a : ∀ y n, R.Edge (insert e D) P y n → R.st y ≠ dg e := fun y n ⟨_, _, s, q, m, u⟩ j => have ⟨_, b, _⟩ := s q m; hy (by
    rcases mem_insert.1 b with rfl | b; exacts [mem_union_left _ (j ▸ u), mem_union_right _ (mem_biUnion.2 ⟨_, b, mem_union_right _ (j ▸ u)⟩)])
  have b : ∀ n, R.st n ≠ dg e → _root_.Acc (R.Edge (insert e D) P) n := fun n => w.induction (C := fun n => R.st n ≠ dg e → _root_.Acc (R.Edge (insert e D) P) n) n fun n i s => .intro _ fun y k => i y (k.imp fun v ⟨x, t, u⟩ => have x := x.old hy s; ⟨x, fun q m => (t q m).imp fun c => .imp_left fun j => (mem_insert.1 j).resolve_left fun j =>
    have ⟨z, d, r⟩ := x.ent; l z d ⟨n, v, ⟨x, r⟩, ⟨q, m, congrArg (·.1) j⟩, fun q m o => have ⟨_, g, p⟩ := t q m; ((mem_insert.1 g).resolve_right fun g => f _ g o) ▸ p⟩, u⟩) (a _ _ k)
  exact ⟨fun n => .intro _ fun y k => b y (a _ _ k)⟩
variable (h : R.Ok) (d : ∀ i ∈ R.ids, ∀ v, ∀ q ∈ P i v, (#{c | q.2 c} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card Cell)
include h d
theorem late_le (c : ¬ sig.Col (· ∈ D)) (z x) : (#{c | R.Late D P z (x, c)} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card Cell := Fmt.card_of_ex (by positivity) fun _ ⟨_, v, k, ⟨q, m, e⟩, _⟩ => le_trans (Fmt.card_mono fun _ ⟨_, _, k', _, t⟩ => by
  obtain ⟨i, rfl⟩ := k.1.fix c h k'.1 (k.2.trans k'.2.symm); exact t q (i ▸ m) e) (d _ k.1.mem v q m)
theorem loop_fwd {x} (n : ¬ R.Loop D P) (f : ∀ u ∈ D, u.1 ≠ x) : (#{c | R.Loop (insert (x, c) D) P} : ℝ) ≤ (2048 / 2 ^ 256 + 2050 / 2 ^ 256 * #D) * Fintype.card Cell := by
  have a : (#(sig.L1 D x) : ℝ) ≤ 2048 + 2049 * #D := by exact_mod_cast Sig.L1_card WholeMessageStep.wt.hw WholeMessageStep.wt.h0 D x
  have b := fun z => late_le h d (fun c => n (.inl c)) z x; have s := fun c (y : dg (x, c) ∉ sig.L1 D x) g m => n (stays (e := (x, c)) f y g m)
  generalize sig.L1 D x = S, R.Late D P = L, R.Loop = M at *
  have b : (#(D.biUnion fun z => {c | L z (x, c)}) : ℝ) ≤ #D • (1 / 2 ^ 256 * Fintype.card Cell) := (Nat.cast_le.2 card_biUnion_le).trans (by rw [Nat.cast_sum]; exact sum_le_card_nsmul _ _ _ fun z _ => b z)
  have c := add_le_add b ((Sig.hit_card WholeMessageStep.wt.hp x S).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (by positivity)) (by positivity)))
  rw [← Nat.cast_add] at c
  refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (c.trans (le_of_eq (by rw [nsmul_eq_mul]; ring)))
  exact by_contra fun g => s c (fun y => g (mem_union_right _ (mf.2 ⟨mem_univ _, y⟩))) (fun z u k => g (mem_union_left _ (mem_biUnion.2 ⟨z, u, mf.2 ⟨mem_univ _, k⟩⟩))) (mf.1 m).2
/-- No loop, any Q: digests against names; late points -/
theorem loop_rare (Q : ℕ) : (rf Wi Cell).Rare (R.Loop · P) ∅ Q ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) := by
  have z : ¬ R.Loop ∅ P := fun l => l.elim (fun ⟨_, _, m, _⟩ => notMem_empty _ m) fun l => l ⟨fun _ => .intro _ fun _ ⟨_, x, _⟩ => have ⟨_, m, _⟩ := x.ent; (notMem_empty _ m).elim⟩
  exact Ideal.rare _ (fun _ => id) fun A a => ((rf Wi Cell).bound (R := (R.Loop · P)) (u := 2048 / 2 ^ 256) (v := 2050 / 2 ^ 256) (by positivity) (by positivity) (rf_new (by positivity) (by positivity) (fun D x n f => by convert loop_fwd h d n f) Q) z (by simp) A a).trans (le_of_eq (by simp; ring))
#print axioms stays
#print axioms loop_rare
end Rg
end RecursiveGate
