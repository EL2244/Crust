import TwinCircuits.JudgeProgram
import TwinCircuits.HistorySlots
/-! The judge with history and service slots: one function on messages and tagged cells; tagged calls are pairs. A hearing costs one call.
It concedes also when a new cell passes. F = tau remains as a case. The twin only. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate.HistoryJudge
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep TwinCircuits CompiledCircuits LedgerRules.ChainCircuits
open TowerProofs.ChildLayoutSteps (Cell)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
abbrev Pt := Wi ⊕ Rows.In
abbrev Lg := Finset (Pt × Cell)
abbrev Ts := Pt × (Cell → Prop)
inductive Wd | stop | call (x : Pt) (k : Pt × Cell → Wd) | hear (n : Nm) (k : Bool → Lg → Wd)
def Wd.Bound : Wd → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .call _ k, q, m => 0 < q ∧ ∀ e, (k e).Bound (q - 1) m
  | .hear _ k, q, m => 0 < m ∧ ∀ b D, (k b D).Bound q (m - 1)
noncomputable def od (E : Lg) (x : Pt) : Cell := epsilon fun c => (x, c) ∈ E
def On (z : ℕ → K) : Prop := CompiledCircuits.MaskedVerifierText.Slice (z 166) (z 167 &&& 1095216660735)
/-- the pair of a live tagged block -/
noncomputable def tag (z : ℕ → K) : Option Ts := let x : Rows.In := ⟨HiddenVerifierText.cv (Leaf.d4 z 176), TowerProofs.ChildLayoutSteps.cT (z 166), HiddenVerifierText.cv (Leaf.d4 z 168), HiddenVerifierText.cv (Leaf.d4 z 172)⟩
  if (z 167).getLsbD 56 = true ∧ On z then some (.inr (TowerProofs.ChildLayoutSteps.own x).1, fun c => ∃ hi, BlakeCipher.outp x.cv (c (TowerProofs.ChildLayoutSteps.own x).2) = ⟨HiddenVerifierText.cv (Leaf.d4 z 184), HiddenVerifierText.cv hi⟩ ∧ ((z 167).getLsbD 63 = true → Leaf.d4 z 180 = hi)) else none
/-- the twin's system, the ledger model's configuration, the ids with slots, their files before the move, the move -/
structure Ct where
  g : Gt
  kg : Bool
  c : CompiledCircuits.Cfg
  h : c.ts = 1
  H : List ℕ
  b : ℕ → ByteArray
  μ : ℕ → ℕ → ℕ
namespace Ct
variable (s : Ct) (E : Lg) (n : Nm)
noncomputable abbrev D := pull .inl E
noncomputable abbrev G := pull .inr E
noncomputable def O (x : Wi) : Cell := od E (.inl x)
def Ex (i : ℕ) (w : Asg) : Prop := i ∈ s.H → s.g.ExH i (s.μ i) (G E) w
noncomputable def blks : List (ℕ → K) := if n.id ∈ s.H then (List.range (s.g.cap n.id)).map (RowChecker.blk (s.g.tab (D E) n ∘ s.μ n.id)) else []
/-- blocks off the slice show BLAKE3's values -/
def Code : Prop := ∀ z ∈ s.blks E n, ¬ On z → Leaf.Gate Leaf.RealLg z
noncomputable def prs : List Ts := ((s.g.pts s.kg n.id (epsilon (s.g.R.Named (· ∈ D E) n))).map fun q => (.inl q.1, q.2)) ++ (s.blks E n).filterMap tag
noncomputable def miss : Option Ts := (s.prs E n).find? fun q => ¬ ((q.1, od E q.1) ∈ E ∧ q.2 (od E q.1))
noncomputable def kds : List Nm := (s.g.rdT s.kg (O E) (s.Ex E)).kd n.id (s.g.tab (D E) n)
/-- the clause of Gt.Slots at n -/
def Slot : Prop := n.id ∈ s.H → ∀ (R : Rel LedgerRules.ChainCircuits.Ck) j p L gh m e, R.Natural → let w := s.g.tab (D E) n ∘ s.μ n.id; let c := s.c; let b := s.b n.id
  (c.checkQ R b (s.g.cap n.id) j p L gh m e = true → let o := (c.instQ s.h c.chid QuadByteHash.p12).o; ∃ T, c.DecK (G E) (w ∘ m.c) T ∧ (∀ z ∈ R.cks (val o) (wit L decW w), z.2.ok = true) ∧ c.cut.inn o (R.port (val o) (wit L decW w)) (c.tab QuadByteHash.p12 (fun i => ev w (gh.2.var i)) T).rows) ∧
  (c.checkSv R b (s.g.cap n.id) j p L gh m e = true → ∃ T, c.DecSK (G E) (w ∘ m.c) T ∧ Cfg.Chains (Cfg.ox s.h) (R.port (val (Cfg.ox s.h)) (wit L decW w)) (c.tabSv T))
def Fine : Prop := s.g.Fine s.kg (O E) (s.Ex E) (D E) n ∧ s.Slot E n
/-- none = concede, pass, refuse by code, halt at a pair -/
inductive Vd | pass | code | halt (q : Ts)
inductive Walk : List Nm → Option Vd → Prop
  | nil : Walk [] (some .pass)
  | fail {n l} : ¬ s.g.Sat (D E) n → Walk (n :: l) none
  | code {n l} : s.g.Sat (D E) n → ¬ s.Code E n → Walk (n :: l) (some .code)
  | halt {n l q} : s.g.Sat (D E) n → s.Code E n → s.miss E n = some q → Walk (n :: l) (some (.halt q))
  | brk {n l} : s.g.Sat (D E) n → s.Code E n → s.miss E n = none → ¬ s.Fine E n → Walk (n :: l) none
  | down {n l r} : s.g.Sat (D E) n → s.Code E n → s.miss E n = none → s.Fine E n → Walk (s.kds E n ++ l) r → Walk (n :: l) r
noncomputable def verdict : Option Vd := if h : ∃ r, s.Walk E [n] r then h.choose else none
noncomputable def court : Wd → Lg → List (Lg × Nm) → OP Pt (Pt × Cell) (Option (List (Lg × Nm)))
  | .stop, _, l => .ret (some l)
  | .call x k, E, l => .ask x fun e => court (k e) (insert e E) l
  | .hear n k, E, l => if s.g.R.Acc (· ∈ D E) n then match s.verdict E n with
      | none => .ret none
      | some .pass => court (k true E) E ((E, n) :: l)
      | some .code => court (k false E) E l
      | some (.halt q) => if ∃ e ∈ E, e.1 = q.1 then court (k false E) E l else
          .ask q.1 fun e => if q.2 e.2 then .ret none else court (k false (insert e E)) (insert e E) l
    else court (k false E) E l
/-- n heads a list of distinct fine members, each with the tables of its history and service slots -/
def Heads : Prop := s.Fine E n ∧ ∃ L : List _, (L.Nodup ∧ L.length ≤ #(D E)) ∧ (s.g.rdT s.kg (O E) (s.Ex E)).Lk ((n.id, s.g.tab (D E) n) :: L) ∧
  ∀ x ∈ L, ∃ y, x = (y.id, s.g.tab (D E) y) ∧ Relation.ReflTransGen (fun a b => b ∈ s.kds E a) n y ∧ s.Fine E y
def Upheld (r : Option (List (Lg × Nm))) : Prop := ∃ l ∈ r, ∀ x ∈ l, s.Heads x.1 x.2
def Calm : Prop := (s.g.Calm s.kg (D E) ∧ Cfg.AllK s.c.chid (G E)) ∧ Cfg.AllSK s.c.chid (G E)
def Luck (ω : Pt → Cell) : Wd → Lg → Prop
  | .stop, _ => False
  | .call x k, E => Luck ω (k (x, ω x)) (insert (x, ω x) E)
  | .hear n k, E => if s.g.R.Acc (· ∈ D E) n then match s.verdict E n with
      | none => False
      | some .pass => Luck ω (k true E) E
      | some .code => Luck ω (k false E) E
      | some (.halt q) => if ∃ e ∈ E, e.1 = q.1 then Luck ω (k false E) E else q.2 (ω q.1) ∨ Luck ω (k false (insert (q.1, ω q.1) E)) (insert (q.1, ω q.1) E)
    else Luck ω (k false E) E
/-- closed tests -/
def Ok : Prop := s.g.okT s.kg = true ∧ ∀ i ∈ s.H, s.g.hisOk i (s.b i) (s.μ i) = true
variable {s E n}
attribute [local irreducible] twinOk LedgerRules.BackendDecider.CarryBlocks.wideOk CompiledCircuits.tableC CompiledCircuits.glueC LedgerRules.BackendDecider.CarryBlocks.rdW kdT GenericNodeText.hd GenericNodeText.txt shOf TwinCircuits.prs Rg.Named Rg.Dec Gt.Fine Cfg.checkQ Cfg.checkSv Cfg.DecK Cfg.DecSK Cfg.AllK Cfg.AllSK TowerProofs.ChildLayoutSteps.own
theorem gate {z} (c : ¬ On z → Leaf.Gate Leaf.RealLg z) (p : ∀ q ∈ tag z, ∃ y, (q.1, y) ∈ E ∧ q.2 y) : Leaf.Gate (CompiledCircuits.MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G E))) z := fun a => by
  by_cases o : On z
  · obtain ⟨y, m, hi, u, v⟩ := p _ (if_pos ⟨a, o⟩); exact ⟨hi, (if_pos o).mpr ⟨y, mem_pull.2 m, u⟩, v⟩
  · exact (c o a).imp fun _ => .imp_left (if_neg o).mpr
theorem ungate {z} (g : Leaf.Gate (CompiledCircuits.MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G E))) z) : (¬ On z → Leaf.Gate Leaf.RealLg z) ∧ ∀ q ∈ tag z, ∃ y, (q.1, y) ∈ E ∧ q.2 y :=
  ⟨fun o a => (g a).imp fun _ => .imp_left (if_neg o).mp, fun q m => by
    unfold tag at m; dsimp only at m; split_ifs at m with a <;> cases m
    obtain ⟨hi, u, v⟩ := g a.1; obtain ⟨y, m, u⟩ := (if_pos a.2).mp u; exact ⟨y, mem_pull.1 m, hi, u, v⟩⟩
theorem shown (c : s.Code E n) (m : s.miss E n = none) : s.g.Shown s.kg (O E) (s.Ex E) (· ∈ D E) n.id (s.g.tab (D E) n) := by
  simp only [miss, prs, List.find?_eq_none, decide_eq_true_eq, not_not, List.forall_mem_append, Gt.pts, List.forall_mem_map, List.mem_filter, Bool.not_eq_true', and_imp] at m
  refine ⟨⟨fun p a e => (m.1 p a e).2, fun ⟨x, c⟩ ⟨a, p, u, e, b⟩ => by dsimp only at a b; subst a b; exact mem_pull.2 (m.1 p u e).1⟩, fun i j l => ?_⟩
  have z : RowChecker.blk (s.g.tab (D E) n ∘ s.μ n.id) j ∈ s.blks E n := by rw [blks, if_pos i]; exact List.mem_map_of_mem (List.mem_range.2 l)
  exact gate (c _ z) fun q u => ⟨_, m.2 q (List.mem_filterMap.2 ⟨_, z, u⟩)⟩
theorem unshown (f : ∀ x c c', (x, c) ∈ E → (x, c') ∈ E → c = c') (h : s.g.Shown s.kg (O E) (s.Ex E) (· ∈ D E) n.id (s.g.tab (D E) n)) : s.Code E n ∧ s.miss E n = none := by
  have k : ∀ z ∈ s.blks E n, Leaf.Gate (CompiledCircuits.MaskedVerifierText.Hy (TowerProofs.ChildLayoutSteps.prim (· ∈ G E))) z := fun z m => by
    unfold blks at m; split_ifs at m with i; swap; cases m
    obtain ⟨j, l, rfl⟩ := List.mem_map.1 m; exact h.2 i j (List.mem_range.1 l)
  simp only [miss, prs, List.find?_eq_none, decide_eq_true_eq, not_not, List.forall_mem_append, Gt.pts, List.forall_mem_map, List.mem_filter, Bool.not_eq_true', and_imp]
  refine ⟨fun z m => (ungate (k z m)).1, fun p m e => ⟨mem_pull.1 (h.1.2 (RootCheck.wi p.a, O E (RootCheck.wi p.a)) ⟨rfl, p, m, e, rfl⟩), h.1.1 p m e⟩, fun q m => ?_⟩
  obtain ⟨z, m, u⟩ := List.mem_filterMap.1 m; obtain ⟨y, a, b⟩ := (ungate (k z m)).2 q u
  have m : (q.1, od E q.1) ∈ E := epsilon_spec (p := fun c => (q.1, c) ∈ E) ⟨y, a⟩; exact ⟨m, f _ _ _ a m ▸ b⟩
theorem Walk.det {l r r'} (a : s.Walk E l r) (b : s.Walk E l r') : r = r' := by
  induction a with
  | down _ _ _ _ _ i => cases b with | down _ _ _ _ b => exact i b | _ => simp_all
  | _ => cases b <;> simp_all
theorem verdict_eq {r} (a : s.Walk E [n] r) : s.verdict E n = r := (dif_pos ⟨r, a⟩).trans ((Exists.choose_spec ⟨r, a⟩).det a)
theorem Walk.of {r} (e : s.verdict E n = some r) : s.Walk E [n] (some r) := by
  unfold verdict at e; split_ifs at e with h; exact e ▸ h.choose_spec
theorem Walk.closed {l r} (a : s.Walk E l r) (e : r = some .pass) : ∃ S, s.g.Closed s.kg (O E) (s.Ex E) (D E) S ∧ ∀ y ∈ l, S y := by
  induction a with
  | nil => exact ⟨fun _ => False, nofun, nofun⟩
  | @down n _ _ _ d m _ _ i =>
    obtain ⟨S, c, u⟩ := i e
    exact ⟨fun y => y = n ∨ S y, fun y s a => s.elim (fun s => by subst s; exact ⟨shown d m, fun z w => .inr (u z (List.mem_append_left _ w))⟩) fun s => (c y s a).imp_right fun k z w => .inr (k z w),
      List.forall_mem_cons.2 ⟨.inl rfl, fun y w => .inr (u y (List.mem_append_right _ w))⟩⟩
  | _ => cases e
theorem Walk.pair {l r q} (a : s.Walk E l r) (e : r = some (.halt q)) : (∃ y, y.id ∈ s.g.R.ids ∧ q ∈ s.prs E y) ∧ ¬ ((q.1, od E q.1) ∈ E ∧ q.2 (od E q.1)) := by
  induction a with
  | halt u _ m => cases e; exact ⟨⟨_, u.1, List.mem_of_find?_eq_some m⟩, have := List.find?_some m; of_decide_eq_true this⟩
  | down _ _ _ _ _ i => exact i e
  | _ => cases e
theorem refuses {q} {ω : Pt → Cell} (c : ∀ e ∈ E, ω e.1 = e.2) (v : s.verdict E n = some (.halt q)) (l : ∃ e ∈ E, e.1 = q.1) : ¬ q.2 (ω q.1) := fun p =>
  have m : (q.1, od E q.1) ∈ E := epsilon_spec (p := fun c => (q.1, c) ∈ E) (have ⟨e, a, b⟩ := l; ⟨e.2, b ▸ a⟩)
  ((Walk.of v).pair rfl).2 ⟨m, (show ω q.1 = od E q.1 from c _ m) ▸ p⟩
theorem court_len (h) {W : Wd} {q m E l} (w : W.Bound q m) : ((s.court W E l).calls h).length ≤ q + m := by
  induction W generalizing q m E l with
  | stop => exact Nat.zero_le _
  | call x k i => have := i _ (E := insert (h x) E) (l := l) (w.2 (h x)); have := w.1; simp only [court, OP.calls, List.length_cons]; omega
  | hear n k i =>
    have j := fun b C D l => (Nat.succ_le_succ (i b C (E := D) (l := l) (w.2 b C))).trans (show q + (m - 1) + 1 ≤ q + m by have := w.1; omega)
    unfold court; split_ifs; swap; exact Nat.le_of_succ_le (j ..)
    split; exact Nat.zero_le _; exact Nat.le_of_succ_le (j ..); exact Nat.le_of_succ_le (j ..)
    split_ifs; exact Nat.le_of_succ_le (j ..)
    simp only [OP.calls, List.length_cons]; split_ifs; exacts [(Nat.le_add_left 1 _).trans (j false E E l), j ..]
variable (t : s.Ok)
include t
theorem dens (m : n.id ∈ s.g.R.ids) : ∀ q ∈ s.prs E n, (#{c | q.2 c} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card Cell := List.forall_mem_append.2 ⟨List.forall_mem_map.2 (Gt.dens t.1 _ m _), fun q u => by
  obtain ⟨z, -, u⟩ := List.mem_filterMap.1 u; unfold tag at u; dsimp only at u; split_ifs at u; cases u
  generalize TowerProofs.ChildLayoutSteps.own _ = x, HiddenVerifierText.cv (Leaf.d4 z 184) = d
  have k : (#{c : Cell | BlakeCipher.low (c x.2) = d} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card Cell := by
    convert cell_density (J := 257) x.2 (BlakeCipher.low · = d) (p := 1 / 2 ^ 256) (le_trans (le_of_eq (congrArg _ (card_equiv (t := {y | y.lo = d}) (BlakeCipher.outp default) fun _ => by simp [BlakeCipher.outp]))) (by simpa using BlakeCipher.low_density {d}))
  exact le_trans (Fmt.card_mono fun c ⟨_, e, _⟩ => congrArg (·.lo) e) k⟩
variable (c : s.Calm E)
include c
theorem step (a : s.g.R.Acc (· ∈ D E) n) : s.g.Sat (D E) n ∧ (s.g.Shown s.kg (O E) (s.Ex E) (· ∈ D E) n.id (s.g.tab (D E) n) → s.Fine E n ∧ ∀ y ∈ s.kds E n, s.g.R.Acc (· ∈ D E) y ∧ s.g.R.Edge (D E) (s.g.pts s.kg) y n) :=
  have u := Gt.steps t.1 c.1.1.1.1 c.1.1.1.2 c.1.1.2
  ⟨⟨a.1, (u.2 n a).1.2⟩, fun h => have v := (u.2 n a).2 _ _ h
    ⟨⟨v.1, fun i R j p L gh m e r => Gt.slots s.h t.1 u c.1.2 c.2 n _ _ R j p L gh m e a (t.2 _ i) r (h.2 i)⟩, fun y m => ⟨(v.2 y m).1, (v.2 y m).2.2⟩⟩⟩
theorem walks (a : s.g.R.Acc (· ∈ D E) n) : ∀ l, (∃ r, s.Walk E l (some r)) → ∃ r, s.Walk E (n :: l) (some r) := by
  induction n using (not_not.1 fun u => c.1.1.2 (.inr u)).induction with | _ n i =>
  intro l w; obtain ⟨b, u⟩ := step t c a
  by_cases d : s.Code E n; swap; exact ⟨_, .code b d⟩
  cases m : s.miss E n with
  | some q => exact ⟨_, .halt b d m⟩
  | none =>
    obtain ⟨f, k⟩ := u (shown d m)
    suffices ∀ ks ⊆ s.kds E n, ∃ r, s.Walk E (ks ++ l) (some r) from (this _ fun _ => id).imp fun _ => .down b d m f
    intro ks; induction ks with
    | nil => exact fun _ => w
    | cons y ks j => exact fun u => have z := k y (u (.head _)); i y z.2 z.1 _ (j fun _ x => u (.tail _ x))
/-- refusing is no way out -/
theorem pass_iff (f : ∀ x c c', (x, c) ∈ E → (x, c') ∈ E → c = c') (a : s.g.R.Acc (· ∈ D E) n) : s.verdict E n = some .pass ↔ ∃ S, s.g.Closed s.kg (O E) (s.Ex E) (D E) S ∧ S n := by
  refine ⟨fun e => ((Walk.of e).closed rfl).imp fun _ => .imp_right (· n (.head _)), fun ⟨S, k, m⟩ => ?_⟩
  obtain ⟨r, w⟩ := walks t c a [] ⟨_, .nil⟩
  rw [verdict_eq w]
  have : ∀ y ∈ [n], S y ∧ s.g.R.Acc (· ∈ D E) y := List.forall_mem_singleton.2 ⟨m, a⟩
  generalize [n] = l at w this; generalize e : some r = x at w
  induction w with
  | nil => rfl
  | code _ u => obtain ⟨m, a⟩ := this _ (.head _); exact (u (unshown f (k _ m a).1).1).elim
  | halt _ _ u => obtain ⟨m, a⟩ := this _ (.head _); rw [(unshown f (k _ m a).1).2] at u; cases u
  | down _ _ _ _ _ i =>
    obtain ⟨m, a⟩ := this _ (.head _)
    exact i (fun y w => (List.mem_append.1 w).elim (fun w => ⟨(k _ m a).2 y w, (((step t c a).2 (k _ m a).1).2 y w).1⟩) fun w => this y (.tail _ w)) e
  | _ => cases e
theorem heads (a : s.g.R.Acc (· ∈ D E) n) {S} (k : s.g.Closed s.kg (O E) (s.Ex E) (D E) S) (m : S n) : s.Heads E n := by
  obtain ⟨L, j, z⟩ := (Gt.unfolds t.1 c.1.1.1.1 c.1.1.1.2 c.1.1.2 _ a).2 (O E) (s.g.Shown s.kg (O E) (s.Ex E) (· ∈ D E)) S (fun n m a => (k n m a).imp_left fun y => ⟨y.1, y⟩) m
  replace j := (show ∀ M, (s.g.rdT s.kg (O E) _).Lk M → (s.g.rdT s.kg (O E) (s.Ex E)).Lk M from fun M j => by induction M with | nil => trivial | cons _ _ i => exact ⟨j.1, i j.2⟩) _ j
  have v := fun y m => (z y m).imp_right fun ⟨a, _, _, p⟩ => ((step t c a).2 p).1
  obtain ⟨T, u, y⟩ := Gt.few t.1 c.1.1.1.1
  refine ⟨(v _ (.head _)).2, _, ⟨List.nodup_dedup _, (List.card_toFinset _).ge.trans ((card_le_card fun x m => ?_).trans u)⟩, ⟨fun s m => (j.1 s m).imp fun _ => .imp_left List.mem_dedup.2, j.2.dedup⟩, fun x m => ?_⟩
  · obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact y x (z x (.tail _ n)).2.1
  obtain ⟨x, n, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 m); exact ⟨x, rfl, v x (.tail _ n)⟩
omit c
attribute [local irreducible] Heads verdict Rg.Acc
theorem upheld (ω : Pt → Cell) {W : Wd} {E l} (h : ∀ x ∈ l, s.Heads x.1 x.2) (e : ¬ (rf Pt Cell).Ever (¬ s.Calm ·) ω (s.court W E l) E) (u : ¬ s.Luck ω W E) :
    s.Upheld ((s.court W E l).run ((rf Pt Cell).ans ω)) := by
  induction W generalizing E l with
  | stop => exact ⟨l, rfl, h⟩
  | call x k i => exact i _ h (fun y => e (.inr y)) u
  | hear n k i =>
    have c : s.Calm E := by_contra fun c => e (by generalize s.court _ E l = A; cases A; exacts [c, .inl c])
    unfold court at e ⊢; unfold Luck at u; split_ifs at e u ⊢ with a; swap; exact i _ _ h e u
    obtain ⟨r, w⟩ := walks t c a [] ⟨_, .nil⟩
    rw [verdict_eq w] at e u ⊢
    rcases r with _ | _ | q
    · exact i _ _ (List.forall_mem_cons.2 ⟨have ⟨_, k, m⟩ := w.closed rfl; heads t c a k (m _ (.head _)), h⟩) e u
    · exact i _ _ h e u
    dsimp only at e u ⊢; split_ifs at e u ⊢; exact i _ _ h e u
    replace e := fun y => e (.inr y)
    simp only [OP.run, if_neg fun y => u (.inl y)] at e ⊢
    exact i _ _ h e fun y => u (.inr y)
theorem luck_le {W : Wd} {q m E} (w : W.Bound q m) : (#{ω ∈ (rf Pt Cell).con E | s.Luck ω W E} : ℝ) ≤ m / 2 ^ 256 * #((rf Pt Cell).con E) := by
  have z : ∀ {W E} (m : ℕ) (_ : Unit), (∀ ω, ¬ s.Luck ω W E) → (#{ω ∈ (rf Pt Cell).con E | s.Luck ω W E} : ℝ) ≤ m / 2 ^ 256 * #((rf Pt Cell).con E) := fun m _ h =>
    (Nat.cast_eq_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun _ m => h _ (mf.1 m).2))).trans_le (by positivity)
  induction W generalizing q m E with
  | stop => exact z _ () fun _ => id
  | call x k i => exact fib (rf Pt Cell) E x (fun e ω => s.Luck ω (k e) (insert e E)) fun e => i e (w.2 e)
  | hear n k i =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.1.ne'
    have j := fun b => (i b E (E := E) (w.2 b E)).trans (show _ ≤ (m.succ : ℕ) / 2 ^ 256 * (#((rf Pt Cell).con E) : ℝ) by gcongr; omega)
    by_cases a : s.g.R.Acc (· ∈ D E) n; swap; · convert j false using 4; simp only [Luck, a, if_false]
    rcases v : s.verdict E n with _ | _ | _ | p
    · exact z _ () fun _ => by simp only [Luck, a, v, if_true, not_false_eq_true]
    · convert j true using 4; simp only [Luck, a, v, if_true]
    · convert j false using 4; simp only [Luck, a, v, if_true]
    by_cases f : ∃ e ∈ E, e.1 = p.1; · convert j false using 4; simp only [Luck, a, v, f, if_true]
    obtain ⟨⟨_, x, y⟩, -⟩ := (Walk.of v).pair rfl
    have b := rf_step (x := p.1) (D := E) (R := fun C => ∃ e ∈ C, e.1 = p.1 ∧ p.2 e.2) (β := 1 / 2 ^ 256) (by positivity) (fun ⟨e, u, z⟩ => f ⟨e, u, z.1⟩) fun _ =>
      le_trans (Fmt.card_mono fun c ⟨e, u, z⟩ => (mem_insert.1 u).elim (fun s => by subst s; exact z.2) fun u => (f ⟨e, u, z.1⟩).elim) (dens t x p y)
    have c := add_le_add b (fib (rf Pt Cell) E p.1 (fun e ω => s.Luck ω (k false (insert e E)) (insert e E)) fun e => by convert i false _ (w.2 false _))
    rw [← Nat.cast_add] at c
    refine le_trans (Nat.cast_le.mpr ((card_le_card fun ω z => ?_).trans (card_union_le _ _))) (c.trans (le_of_eq (by push_cast; ring)))
    simp only [mem_filter, mem_union, Luck, a, v, f, if_true, if_false] at z ⊢
    exact z.2.imp (fun s => ⟨z.1, _, mem_insert_self _ _, rfl, s⟩) fun s => ⟨z.1, s⟩
theorem calm0 (Q : ℕ) : let n : ℝ := #s.g.R.ids.toFinset; (rf Wi Cell).Rare (¬ s.g.Calm s.kg ·) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256)) := have o : s.g.R.Ok := okR_ok (Gt.spT t.1).1
  CipherLift.Rare.imp (fun _ u => by_contra fun v => u ⟨⟨by_contra fun s => v (.inl (.inl s)), by_contra fun s => v (.inl (.inr s))⟩, fun s => v (.inr s)⟩) (CipherLift.Rare.or (CipherLift.Rare.or (Rg.step_rare o Q) (Rg.last_rare o Q)) (Rg.loop_rare o (Gt.dens t.1) Q))
attribute [local irreducible] Gt.Calm HiddenChild.okAll ServiceTables.okAll
variable (k : (HiddenChild.okAll (HiddenChild.chid s.c.chid) && CompiledPolyTest.omOk (HiddenChild.SP s.c.chid) && (ServiceTables.okAll (ServiceTables.chid s.c.chid) && ServicePolyTest.omOk (ServiceTables.SP s.c.chid))) = true)
include k
theorem calm (Q : ℕ) : let n : ℝ := #s.g.R.ids.toFinset; (rf Pt Cell).Rare (¬ s.Calm ·) ∅ Q ((Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) +
    (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256)) := by
  simp only [Bool.and_eq_true, CompiledPolyTest.omOk_eq, ServicePolyTest.omOk_eq] at k
  exact CipherLift.Rare.imp (fun _ u => by_contra fun v => u ⟨⟨by_contra fun s => v (.inl (.inl s)), by_contra fun s => v (.inl (.inr s))⟩, by_contra fun s => v (.inr s)⟩)
    (CipherLift.Rare.or (CipherLift.Rare.or (Rare.pull (ι := .inl) (calm0 t Q)) (Rare.pull (ι := .inr) (HiddenChild.all_rf k.1.1 k.1.2 Q))) (Rare.pull (ι := .inr) (ServiceTables.all_rf k.2.1 k.2.2 Q)))
/-- The main theorem with slots: q calls, m hearings, Q = q + m. Terms: proofs; folds; order; late pairs; history; service; the judge's cells -/
theorem judge {W : Wd} {q m : ℕ} (w : W.Bound q m) : let n : ℝ := #s.g.R.ids.toFinset; let Q := q + m
    (rf Pt Cell).PrC ∅ (fun ω => ¬ s.Upheld ((s.court W ∅ []).run ((rf Pt Cell).ans ω))) ≤ (Q * (1 / 2 ^ 132) + 2049 * (Q + Q ^ 2 / 2) / 2 ^ 256) +
    (Q * (n * (1 / 2 ^ 184)) + (2049 + n * 66) * (Q + Q ^ 2 / 2) / 2 ^ 256) + ((2048 * Q + 2049 * (Q ^ 2 / 2)) / 2 ^ 256 + Q ^ 2 / 2 / 2 ^ 256) +
    (Q * (1 / 2 ^ 160) + Q ^ 2 / 2 / 2 ^ 256) + (Q * (1 / 2 ^ 140) + Q ^ 2 / 2 / 2 ^ 256) + m / 2 ^ 256 :=
  (Ideal.PrC_mono _ fun ω _ u => by_contra fun v => u (upheld t ω nofun (fun s => v (.inl s)) fun s => v (.inr s))).trans ((Ideal.PrC_or ..).trans (add_le_add
    (calm t k _ _ _ fun _ => court_len _ w) (div_le_of_le_mul₀ (by positivity) (by positivity) (by convert luck_le t w))))
#print axioms judge
#print axioms pass_iff
#print axioms refuses
end Ct
end RecursiveGate.HistoryJudge
