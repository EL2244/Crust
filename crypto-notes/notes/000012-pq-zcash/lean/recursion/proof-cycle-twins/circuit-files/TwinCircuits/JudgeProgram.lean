import TwinCircuits.CheckOnBytes
/-! The judge as a program, for the twin only. A hearing costs one call.
The judge also concedes when a new cell passes. History rows and F = tau remain as cases. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep TwinCircuits
open ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqOut
abbrev Lg := Finset (Wi × Cell)
abbrev Ts := Wi × (Cell → Prop)
/-- all parties: calls (Check's too) and hearings; they see verdict and log -/
inductive Wd | stop | call (x : Wi) (k : Wi × Cell → Wd) | hear (n : Nm) (k : Bool → Lg → Wd)
def Wd.Bound : Wd → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .call _ k, q, m => 0 < q ∧ ∀ e, (k e).Bound (q - 1) m
  | .hear _ k, q, m => 0 < m ∧ ∀ b D, (k b D).Bound q (m - 1)
/-- the log as a function -/
noncomputable def od (D : Lg) (x : Wi) : Cell := epsilon fun c => (x, c) ∈ D
theorem fib {Qy Ent} (I : Ideal Qy Ent) (D q) (E : Ent → I.Ω → Prop) {b : ℝ} (h : ∀ e, (#{ω ∈ I.con (insert e D) | E e ω} : ℝ) ≤ b * #(I.con (insert e D))) :
    (#{ω ∈ I.con D | E (I.ans ω q) ω} : ℝ) ≤ b * #(I.con D) := by
  have mp : ∀ ω ∈ I.con D, I.ans ω q ∈ (I.con D).image (I.ans · q) := fun ω m => mem_image_of_mem _ m
  rw [card_eq_sum_card_fiberwise (f := (I.ans · q)) (t := (I.con D).image (I.ans · q)) (fun ω m => mp ω (mem_filter.mp m).1),
    card_eq_sum_card_fiberwise (s := I.con D) (f := (I.ans · q)) mp, Nat.cast_sum, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨ω', -, rfl⟩ := mem_image.mp he
  rw [I.fiber]
  refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) (h _)
  rw [← I.fiber]
  simp only [mem_filter] at m ⊢
  exact ⟨⟨m.1.1, m.2⟩, m.2 ▸ m.1.2⟩
namespace Gt
variable (g : Gt) (kg : Bool) (D : Lg) (n : Nm)
def T0 (_ : ℕ) (_ : Asg) : Prop := True
def Sat : Prop := n.id ∈ g.R.ids ∧ g.Rows n.id (g.tab D n) ∧ Rg.Shows n (g.tab D n)
/-- the first pair of the table that is not logged and true -/
noncomputable def miss : Option Ts := (g.pts kg n.id (epsilon (g.R.Named (· ∈ D) n))).find? fun q => ¬ ((q.1, od D q.1) ∈ D ∧ q.2 (od D q.1))
noncomputable def kds : List Nm := (g.rdT kg (od D) T0).kd n.id (g.tab D n)
/-- The walk on the log, from a stack of names: none = concede, some none = pass, some (some q) = halt at the pair q -/
inductive Walk : List Nm → Option (Option Ts) → Prop
  | nil : Walk [] (some none)
  | fail {n l} : ¬ g.Sat D n → Walk (n :: l) none
  | halt {n l q} : g.Sat D n → g.miss kg D n = some q → Walk (n :: l) (some (some q))
  | brk {n l} : g.Sat D n → g.miss kg D n = none → ¬ g.Fine kg (od D) T0 D n → Walk (n :: l) none
  | down {n l r} : g.Sat D n → g.miss kg D n = none → g.Fine kg (od D) T0 D n → Walk (g.kds kg D n ++ l) r → Walk (n :: l) r
/-- a walk that does not end counts as a concession -/
noncomputable def verdict : Option (Option Ts) := if h : ∃ r, g.Walk kg D [n] r then h.choose else none
/-- The court: none once the judge concedes, else the names that it passed, each with the log of that time -/
noncomputable def court : Wd → Lg → List (Lg × Nm) → OP Wi (Wi × Cell) (Option (List (Lg × Nm)))
  | .stop, _, l => .ret (some l)
  | .call x k, D, l => .ask x fun e => court (k e) (insert e D) l
  | .hear n k, D, l => if g.R.Acc (· ∈ D) n then match g.verdict kg D n with
      | none => .ret none
      | some none => court (k true D) D ((D, n) :: l)
      | some (some q) => if ∃ e ∈ D, e.1 = q.1 then court (k false D) D l else
          .ask q.1 fun e => if q.2 e.2 then .ret none else court (k false (insert e D)) (insert e D) l
    else court (k false D) D l
/-- n heads a list of at most #D distinct fine members that fills all slots -/
def Heads : Prop := g.Fine kg (od D) T0 D n ∧ ∃ L : List _, (L.Nodup ∧ L.length ≤ #D) ∧ (g.rdT kg (od D) T0).Lk ((n.id, g.tab D n) :: L) ∧
  ∀ x ∈ L, ∃ y, x = (y.id, g.tab D y) ∧ Relation.ReflTransGen (fun a b => b ∈ g.kds kg D a) n y ∧ g.Fine kg (od D) T0 D y
def Upheld (r : Option (List (Lg × Nm))) : Prop := ∃ l ∈ r, ∀ x ∈ l, g.Heads kg x.1 x.2
def Calm : Prop := (g.R.Step D ∧ g.R.Last (· ∈ D)) ∧ ¬ g.R.Loop D (g.pts kg)
/-- a new cell of the judge passes -/
def Luck (ω : Wi → Cell) : Wd → Lg → Prop
  | .stop, _ => False
  | .call x k, D => Luck ω (k (x, ω x)) (insert (x, ω x) D)
  | .hear n k, D => if g.R.Acc (· ∈ D) n then match g.verdict kg D n with
      | none => False
      | some none => Luck ω (k true D) D
      | some (some q) => if ∃ e ∈ D, e.1 = q.1 then Luck ω (k false D) D else q.2 (ω q.1) ∨ Luck ω (k false (insert (q.1, ω q.1) D)) (insert (q.1, ω q.1) D)
    else Luck ω (k false D) D
variable {g kg D n}
attribute [local irreducible] twinOk LedgerRules.BackendDecider.CarryBlocks.wideOk CompiledCircuits.tableC CompiledCircuits.glueC LedgerRules.BackendDecider.CarryBlocks.rdW kdT GenericNodeText.hd GenericNodeText.txt shOf TwinCircuits.prs Rg.Named Rg.Dec Fine
theorem miss_iff : g.miss kg D n = none ↔ g.Shown kg (od D) T0 (· ∈ D) n.id (g.tab D n) := by
  simp only [miss, List.find?_eq_none, decide_eq_true_eq, not_not, pts, List.forall_mem_map, List.mem_filter, Bool.not_eq_true', and_imp]
  exact ⟨fun h => ⟨⟨fun p m e => (h p m e).2, fun ⟨x, c⟩ ⟨a, p, m, e, b⟩ => by dsimp only at a b; subst a b; exact (h p m e).1⟩, trivial⟩,
    fun h p m e => ⟨h.1.2 _ ⟨rfl, p, m, e, rfl⟩, h.1.1 p m e⟩⟩
theorem Walk.det {l r r'} (a : g.Walk kg D l r) (b : g.Walk kg D l r') : r = r' := by
  induction a with
  | down s m f _ i => cases b with | down _ _ _ b => exact i b | _ => simp_all
  | _ => cases b <;> simp_all
theorem verdict_eq {r} (a : g.Walk kg D [n] r) : g.verdict kg D n = r := (dif_pos ⟨r, a⟩).trans ((Exists.choose_spec ⟨r, a⟩).det a)
theorem Walk.of {r} (e : g.verdict kg D n = some r) : g.Walk kg D [n] (some r) := by
  unfold verdict at e; split_ifs at e with h; exact e ▸ h.choose_spec
/-- a pass gives a closed set -/
theorem Walk.closed {l r} (a : g.Walk kg D l r) (e : r = some none) : ∃ S, g.Closed kg (od D) T0 D S ∧ ∀ y ∈ l, S y := by
  induction a with
  | nil => exact ⟨fun _ => False, nofun, nofun⟩
  | @down n _ _ _ m _ _ i =>
    obtain ⟨S, c, u⟩ := i e
    exact ⟨fun y => y = n ∨ S y, fun y s a => s.elim (fun s => by subst s; exact ⟨miss_iff.1 m, fun z w => .inr (u z (List.mem_append_left _ w))⟩) fun s => (c y s a).imp_right fun k z w => .inr (k z w),
      List.forall_mem_cons.2 ⟨.inl rfl, fun y w => .inr (u y (List.mem_append_right _ w))⟩⟩
  | _ => cases e
/-- a halt is at a pair that is unlogged or false -/
theorem Walk.pair {l r q} (a : g.Walk kg D l r) (e : r = some (some q)) : (∃ i ∈ g.R.ids, ∃ v, q ∈ g.pts kg i v) ∧ ¬ ((q.1, od D q.1) ∈ D ∧ q.2 (od D q.1)) := by
  induction a with
  | halt s m => cases e; exact ⟨⟨_, s.1, _, List.mem_of_find?_eq_some m⟩, have := List.find?_some m; of_decide_eq_true this⟩
  | down _ _ _ _ i => exact i e
  | _ => cases e
/-- a refusal without a call is at a pair that is false for the oracle -/
theorem refuses {q} {ω : Wi → Cell} (c : ∀ e ∈ D, ω e.1 = e.2) (v : g.verdict kg D n = some (some q)) (l : ∃ e ∈ D, e.1 = q.1) : ¬ q.2 (ω q.1) := fun p =>
  have m : (q.1, od D q.1) ∈ D := epsilon_spec (p := fun c => (q.1, c) ∈ D) (have ⟨e, a, b⟩ := l; ⟨e.2, b ▸ a⟩)
  ((Walk.of v).pair rfl).2 ⟨m, (show ω q.1 = od D q.1 from c _ m) ▸ p⟩
/-- The judge stops and does not concede -/
theorem walks (s : g.Steps kg D) (a : g.R.Acc (· ∈ D) n) : ∀ l, (∃ r, g.Walk kg D l (some r)) → ∃ r, g.Walk kg D (n :: l) (some r) := by
  induction n using s.1.induction with | _ n i =>
  intro l w; obtain ⟨⟨-, b⟩, c⟩ := s.2 n a
  cases m : g.miss kg D n with
  | some q => exact ⟨_, .halt ⟨a.1, b⟩ m⟩
  | none =>
    obtain ⟨f, k⟩ := c _ _ (miss_iff.1 m)
    suffices ∀ ks ⊆ g.kds kg D n, ∃ r, g.Walk kg D (ks ++ l) (some r) from (this _ fun _ => id).imp fun _ => .down ⟨a.1, b⟩ m f
    intro ks; induction ks with
    | nil => exact fun _ => w
    | cons y ks j => exact fun u => have z := k y (u (.head _)); i y z.2.2 z.1 _ (j fun _ x => u (.tail _ x))
/-- refusing is no way out: off the events the judge passes the members of closed sets, and only those -/
theorem pass_iff (s : g.Steps kg D) (a : g.R.Acc (· ∈ D) n) : g.verdict kg D n = some none ↔ ∃ S, g.Closed kg (od D) T0 D S ∧ S n := by
  refine ⟨fun e => ((Walk.of e).closed rfl).imp fun _ => .imp_right (· n (.head _)), fun ⟨S, c, m⟩ => ?_⟩
  obtain ⟨r, w⟩ := walks s a [] ⟨_, .nil⟩
  rw [verdict_eq w]
  have : ∀ y ∈ [n], S y ∧ g.R.Acc (· ∈ D) y := List.forall_mem_singleton.2 ⟨m, a⟩
  generalize [n] = l at w this; generalize e : some r = x at w
  induction w with
  | nil => rfl
  | halt _ u => obtain ⟨m, a⟩ := this _ (.head _); rw [miss_iff.2 (c _ m a).1] at u; cases u
  | down _ u _ _ i =>
    obtain ⟨m, a⟩ := this _ (.head _)
    exact i (fun y w => (List.mem_append.1 w).elim (fun w => ⟨(c _ m a).2 y w, (((s.2 _ a).2 _ _ (miss_iff.1 u)).2 y w).1⟩) fun w => this y (.tail _ w)) e
  | _ => cases e
/-- q calls and m hearings make at most q + m calls -/
theorem court_len (h) {W : Wd} {q m D l} (w : W.Bound q m) : ((g.court kg W D l).calls h).length ≤ q + m := by
  induction W generalizing q m D l with
  | stop => exact Nat.zero_le _
  | call x k i => have := i _ (D := insert (h x) D) (l := l) (w.2 (h x)); have := w.1; simp only [court, OP.calls, List.length_cons]; omega
  | hear n k i =>
    have j := fun b C D l => (Nat.succ_le_succ (i b C (D := D) (l := l) (w.2 b C))).trans (show q + (m - 1) + 1 ≤ q + m by have := w.1; omega)
    unfold court; split_ifs; swap; exact Nat.le_of_succ_le (j ..)
    split; exact Nat.zero_le _; exact Nat.le_of_succ_le (j ..)
    split_ifs; exact Nat.le_of_succ_le (j ..)
    simp only [OP.calls, List.length_cons]; split_ifs; exacts [(Nat.le_add_left 1 _).trans (j false D D l), j ..]
variable (t : g.okT kg = true)
include t
theorem heads (c : g.Calm kg D) (a : g.R.Acc (· ∈ D) n) {S} (k : g.Closed kg (od D) T0 D S) (m : S n) : g.Heads kg D n := by
  obtain ⟨⟨s, l⟩, w⟩ := c
  obtain ⟨L, j, z⟩ := (unfolds t s l w _ a).2 (od D) (g.Shown kg (od D) T0 (· ∈ D)) S (fun n m a => (k n m a).imp_left fun y => ⟨y.1, y⟩) m
  replace j := (show ∀ M, (g.rdT kg (od D) _).Lk M → (g.rdT kg (od D) T0).Lk M from fun M j => by induction M with | nil => trivial | cons _ _ i => exact ⟨j.1, i j.2⟩) _ j
  have v := fun y m => (z y m).imp_right fun ⟨a, _, _, p⟩ => (((steps t s l w).2 y a).2 _ _ p).1
  obtain ⟨T, c, y⟩ := few t s
  refine ⟨(v _ (.head _)).2, _, ⟨List.nodup_dedup _, (List.card_toFinset _).ge.trans ((card_le_card fun x m => ?_).trans c)⟩, ⟨fun s m => (j.1 s m).imp fun _ => .imp_left List.mem_dedup.2, j.2.dedup⟩, fun x m => ?_⟩
  · obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact y x (z x (.tail _ n)).2.1
  obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m); exact ⟨x, rfl, v x (.tail _ n)⟩
attribute [local irreducible] Heads verdict Rg.Acc
theorem upheld (ω : Wi → Cell) {W : Wd} {D l} (h : ∀ x ∈ l, g.Heads kg x.1 x.2) (e : ¬ (rf Wi Cell).Ever (¬ g.Calm kg ·) ω (g.court kg W D l) D) (u : ¬ g.Luck kg ω W D) :
    g.Upheld kg ((g.court kg W D l).run ((rf Wi Cell).ans ω)) := by
  induction W generalizing D l with
  | stop => exact ⟨l, rfl, h⟩
  | call x k i => exact i _ h (fun y => e (.inr y)) u
  | hear n k i =>
    have c : g.Calm kg D := by_contra fun c => e (by generalize g.court kg _ D l = A; cases A; exacts [c, .inl c])
    unfold court at e ⊢; unfold Luck at u; split_ifs at e u ⊢ with a; swap; exact i _ _ h e u
    obtain ⟨r, w⟩ := walks (steps t c.1.1 c.1.2 c.2) a [] ⟨_, .nil⟩
    rw [verdict_eq w] at e u ⊢
    rcases r with _ | q
    · exact i _ _ (List.forall_mem_cons.2 ⟨have ⟨_, k, m⟩ := w.closed rfl; heads t c a k (m _ (.head _)), h⟩) e u
    dsimp only at e u ⊢; split_ifs at e u ⊢; exact i _ _ h e u
    replace e := fun y => e (.inr y)
    simp only [OP.run, if_neg fun y => u (.inl y)] at e ⊢
    exact i _ _ h e fun y => u (.inr y)
theorem luck_le {W : Wd} {q m D} (w : W.Bound q m) : (#{ω ∈ (rf Wi Cell).con D | g.Luck kg ω W D} : ℝ) ≤ m / 2 ^ 256 * #((rf Wi Cell).con D) := by
  have z : ∀ {W D} (m : ℕ) (_ : Unit), (∀ ω, ¬ g.Luck kg ω W D) → (#{ω ∈ (rf Wi Cell).con D | g.Luck kg ω W D} : ℝ) ≤ m / 2 ^ 256 * #((rf Wi Cell).con D) := fun m _ h =>
    (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun _ m => h _ (mf.1 m).2))).trans_le (by positivity)
  induction W generalizing q m D with
  | stop => exact z _ () fun _ => id
  | call x k i => exact fib (rf Wi Cell) D x (fun e ω => g.Luck kg ω (k e) (insert e D)) fun e => i e (w.2 e)
  | hear n k i =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.1.ne'
    have j := fun b => (i b D (D := D) (w.2 b D)).trans (show _ ≤ (m.succ : ℕ) / 2 ^ 256 * (#((rf Wi Cell).con D) : ℝ) by gcongr; omega)
    by_cases a : g.R.Acc (· ∈ D) n; swap; · convert j false using 4; simp only [Luck, a, if_false]
    rcases v : g.verdict kg D n with _ | _ | p
    · exact z _ () fun _ => by simp only [Luck, a, v, if_true, not_false_eq_true]
    · convert j true using 4; simp only [Luck, a, v, if_true]
    by_cases f : ∃ e ∈ D, e.1 = p.1; · convert j false using 4; simp only [Luck, a, v, f, if_true]
    obtain ⟨⟨_, x, _, y⟩, -⟩ := (Walk.of v).pair rfl
    have b := rf_step (x := p.1) (D := D) (R := fun C => ∃ e ∈ C, e.1 = p.1 ∧ p.2 e.2) (β := 1 / 2 ^ 256) (by positivity) (fun ⟨e, u, z⟩ => f ⟨e, u, z.1⟩) fun _ =>
      le_trans (Fmt.card_mono fun c ⟨e, u, z⟩ => (mem_insert.1 u).elim (fun s => by subst s; exact z.2) fun u => (f ⟨e, u, z.1⟩).elim) (dens t _ x _ p y)
    have c := add_le_add b (fib (rf Wi Cell) D p.1 (fun e ω => g.Luck kg ω (k false (insert e D)) (insert e D)) fun e => by convert i false _ (w.2 false _))
    rw [← Nat.cast_add] at c
    refine le_trans (Nat.cast_le.mpr ((card_le_card fun ω z => ?_).trans (card_union_le _ _))) (c.trans (le_of_eq (by push_cast; ring)))
    simp only [mem_filter, mem_union, Luck, a, v, f, if_true, if_false] at z ⊢
    exact z.2.imp (fun s => ⟨z.1, _, mem_insert_self _ _, rfl, s⟩) fun s => ⟨z.1, s⟩
/-- The judge theorem: q calls, m hearings, Q = q + m. Terms: proofs; folds; order; late pairs; the judge's cells -/
theorem judge {W : Wd} {q m : ℕ} (w : W.Bound q m) : let n : ℝ := #g.R.ids.toFinset; let Q := q + m
    (rf Wi Cell).PrC ∅ (fun ω => ¬ g.Upheld kg ((g.court kg W ∅ []).run ((rf Wi Cell).ans ω))) ≤ (Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) + m / 2 ^ 256 :=
  have o : g.R.Ok := okR_ok (spT t).1
  (Ideal.PrC_mono _ fun ω _ u => by_contra fun v => u (upheld t ω nofun (fun s => v (.inl s)) fun s => v (.inr s))).trans ((Ideal.PrC_or ..).trans (add_le_add
    (CipherLift.Rare.imp (fun _ u => by_contra fun v => u ⟨⟨by_contra fun s => v (.inl (.inl s)), by_contra fun s => v (.inl (.inr s))⟩, fun s => v (.inr s)⟩)
      (CipherLift.Rare.or (CipherLift.Rare.or (Rg.step_rare o _) (Rg.last_rare o _)) (Rg.loop_rare o (dens t) _)) _ _ fun _ => court_len _ w)
    (div_le_of_le_mul₀ (by positivity) (by positivity) (by convert luck_le t w))))
#print axioms judge
#print axioms pass_iff
#print axioms refuses
end Gt
end RecursiveGate
