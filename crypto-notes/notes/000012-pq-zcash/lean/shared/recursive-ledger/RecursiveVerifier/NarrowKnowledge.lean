import RecursiveVerifier.PinnedCommitment
import RecursiveVerifier.NarrowFront
import TowerProofs.ChildOracleProof
import TowerProofs.NlLeafSoundness
/-! Level 0, and the knowledge theorem for narrow shapes with a pinned second level. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
/-- level 0: n points, 2^k0 rows, agreement a, list bound L, MCA bound B; pos = places of the pads in the mask; nk words come with the root and decode the columns -/
structure NarrowIop (F K Q Q' Msg Cell S : Type) [Field F] [Field K] [Algebra F K] where
  P : Pn F K Q Msg Cell S
  N : Fr K Cell
  (n t k0 lo a L B nk : ℕ)
  pos : ℕ → ℕ
  d0 : Msg → S → ℕ → K
  qc : Cell → Option (Q' × K)
  ps : Q' → Fin t → Fin n
variable {F K Q Q' Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q] [Fintype Q']
local notation "ι" => algebraMap F K
def f1 (rs : List K) (s : ℕ → K) (ρ : ℕ) : K := if ρ = 0 then s 0 else folds rs (fun i => s (i + 1)) (ρ - 1)
theorem f1_cons (y rs) (s : ℕ → K) : f1 rs (fun ρ => s (2 * ρ - 1) + y * (s (2 * ρ) - 1 * s (2 * ρ - 1))) = f1 (y :: rs) s := funext fun ρ => by
  unfold f1; split; simp
  rw [folds_cons]; congr 1; funext i; simp only [TowerProofs.fold, one_mul]; rfl
theorem coin0 [Fintype Cell] {ε : ℝ} (e0 : 0 ≤ ε) {Φ T n} {k : Cell → IOP Msg Cell S α} (h : ∀ c, (k c).Safe ε Φ T) : (IOP.coin n k).Safe ε Φ T := by
  show (_ : ℝ) ≤ _; rw [filter_false_of_mem fun c _ => not_not.2 (h c), card_empty, Nat.cast_zero]; positivity
theorem bind3 {β γ} (p : IOP Msg Cell S α) (f : α → IOP Msg Cell S β) (g : β → IOP Msg Cell S γ) : (p.bind f).bind g = p.bind fun a => (f a).bind g := by induction p <;> simp only [IOP.bind, *]
theorem then_bind {β γ} (p : IP Msg Cell α) (f : α → IOP Msg Cell S β) (g : β → IOP Msg Cell S γ) : (p.andThen f).bind g = p.andThen fun a => (f a).bind g := by induction p <;> simp only [IOP.bind, andThen, *]
theorem readF_bind {β} (l) (g : α → IOP Msg Cell S β) : ∀ t x k, (readF l t x k).bind g = readF l t x fun c => (k c).bind g
  | 0, _, _ => rfl
  | t + 1, _, _ => congrArg _ (funext fun _ => readF_bind l g t _ _)
namespace NarrowIop
variable (Z : NarrowIop F K Q Q' Msg Cell S)
abbrev m : ℕ := Z.P.mh + (Z.P.kk + Z.P.mm)
abbrev kd : ℕ := 2 ^ Z.P.kk * Z.P.k
def pt (x : ℕ) : K := ι (Z.P.pt x)
def z3 (c : K) : IP Msg Cell (K × K) := if Z.N.zk then send 6 fun e => chal Z.P.ch fun y => .ret (y, Z.P.dE e 0 + y * c + y * y * Z.P.dE e 1) else .ret (1, c)
/-- A i ρ = the weight of row ρ at place i -/
noncomputable def opn (d : S → ℕ → K) (A : ℕ → ℕ → K) (c : K) (l : List K) : IOP Msg Cell S Unit :=
  ((sr Z.P.dE Z.P.ch Z.k0 c l).bind fun o => (Z.z3 o.2.1).bind fun y => .ret (o, y)).andThen fun z => .commit 0 <|
  (chal Z.P.seed fun s => send (Z.P.k + Z.P.r + 1) fun g => .ret (s, g)).andThen fun s => ask Z.qc Z.ps 0 fun w cs => Z.P.gad 1 s.1 s.2
    (fun i => z.2.1 * mle z.1.1 (A i) + (if Z.N.zk then push (range z.1.2.2.length) (z.1.2.2.getD · 0) (fun j => some (Z.pos j)) i else 0) + ∑ j : Fin Z.t, w.2 ^ (j.1 + 1) * xw (Z.pt (Z.ps w.1 j)) i)
    (z.2.2 + ∑ j : Fin Z.t, w.2 ^ (j.1 + 1) * (mle z.1.1 (fun ρ => d (cs j) (ρ + 1)) + z.2.1 * d (cs j) 0))
/-- word y of the table -/
def wd (f : ℕ → ℕ → K) (y : ℕ) : K := f (y % 256 / 2 ^ Z.lo + 1) (y % 2 ^ Z.lo + 2 ^ Z.lo * (y / 256))
def ix (i ρ : ℕ) : ℕ := i % 2 ^ Z.lo + 2 ^ Z.lo * (ρ + 2 ^ Z.k0 * (i / 2 ^ Z.lo))
/-- The verifier, with the true values of the two claims; Mg x = the glue of the circuit that the statement x names; returns the statement and the words sent with the root -/
noncomputable def V (Mg : Msg → ℕ → ℕ → ℕ → K) : IOP Msg Cell S (Msg × Msg) := .send 8 fun x => .coin 0 fun _ => .commit 0 <| .send Z.nk fun e =>
  (({ Z.N with Mg := Mg x }).front Z.P.dE fun j => ι (Z.P.dF x j)).andThen fun o => (Z.opn (Z.d0 e) (fun i ρ => o.1 (Z.ix i ρ)) o.2.1 o.2.2).bind fun _ => .ret (x, e)
def pd (f : ℕ → ℕ → K) (i : ℕ) : K := if Z.N.zk then trunc (2 ^ Z.m) (f 0) (Z.pos i) else 0
abbrev Cd := Cand Z.pt Z.n Z.kd Z.a
noncomputable abbrev Ag := ag Z.pt Z.n Z.kd
/-- a member of the list for which the claim is true has Ψ of its points -/
def Dead (Ψ : Finset (Fin Z.n) → Prop) (h : ℕ) (u : Orc K) (A : ℕ → ℕ → K) (c : K) (l : List K) : Prop := ∀ f, Z.Cd (2 ^ h + 1) u f → (c = pdot l (Z.pd f) + ∑ i ∈ range (2 ^ Z.m), ip h (A i) fun ρ => f (ρ + 1) i) → Ψ (Z.Ag (2 ^ h + 1) u f)
abbrev Ou := List K × K × (Fin (Z.P.r + 1) → F × F) × Msg
/-- opn, returning the fold coins, the seeds and g -/
noncomputable def opnK (d : S → ℕ → K) (A : ℕ → ℕ → K) (c : K) (l : List K) : IOP Msg Cell S Z.Ou :=
  ((sr Z.P.dE Z.P.ch Z.k0 c l).bind fun o => (Z.z3 o.2.1).bind fun y => .ret (o, y)).andThen fun z => .commit 0 <|
  (chal Z.P.seed fun s => send (Z.P.k + Z.P.r + 1) fun g => .ret (s, g)).andThen fun s => ask Z.qc Z.ps 0 fun w cs => (Z.P.gad 1 s.1 s.2
    (fun i => z.2.1 * mle z.1.1 (A i) + (if Z.N.zk then push (range z.1.2.2.length) (z.1.2.2.getD · 0) (fun j => some (Z.pos j)) i else 0) + ∑ j : Fin Z.t, w.2 ^ (j.1 + 1) * xw (Z.pt (Z.ps w.1 j)) i)
    (z.2.2 + ∑ j : Fin Z.t, w.2 ^ (j.1 + 1) * (mle z.1.1 (fun ρ => d (cs j) (ρ + 1)) + z.2.1 * d (cs j) 0))).bind fun _ => .ret (z.1.1, z.2.1, s)
noncomputable def VK (Mg : Msg → ℕ → ℕ → ℕ → K) : IOP Msg Cell S ((Msg × Msg) × Z.Ou) := .send 8 fun x => .coin 0 fun _ => .commit 0 <| .send Z.nk fun e =>
  (({ Z.N with Mg := Mg x }).front Z.P.dE fun j => ι (Z.P.dF x j)).andThen fun o => (Z.opnK (Z.d0 e) (fun i ρ => o.1 (Z.ix i ρ)) o.2.1 o.2.2).bind fun k => .ret ((x, e), k)
theorem V_eq (Mg) : Z.V Mg = (Z.VK Mg).bind fun o => .ret o.1 := by simp only [V, VK, opn, opnK, ask, IOP.bind, then_bind, readF_bind, bind3]
/-- the points where the message f of tree 1 meets the folded columns of tree 0 -/
noncomputable def pts (u : Tab S) (d : S → ℕ → K) (o : Z.Ou) (f : ℕ → K) : Finset (Fin Z.n) := {x | ∃ c, u x = some c ∧ (cmb XP Z.kd f).eval (Z.pt x) = mle o.1 (fun ρ => d c (ρ + 1)) + o.2.1 * d c 0}
def Pin (Ψ : Finset (Fin Z.n) → Prop) (u v : Tab S) (d : S → ℕ → K) (o : Z.Ou) : Prop := ∃ f, Sup Z.kd f ∧ Z.P.Fit v o.2.2.1 o.2.2.2 f ∧ Z.a ≤ #(Z.pts u d o f) ∧ Ψ (Z.pts u d o f)
/-- The extractor: decode tree 1 uniquely on the points of g, then interpolate tree 0 on the points of that message -/
def Dec (T : List (Tab S)) (o : (Msg × Msg) × Z.Ou) (f : ℕ → ℕ → K) : Prop := let u := T.headD fun _ => none
  Z.Cd (2 ^ Z.k0 + 1) (fun x => (u x).map (Z.d0 o.1.2)) f ∧ Z.Pin (· ⊆ Z.Ag (2 ^ Z.k0 + 1) (fun x => (u x).map (Z.d0 o.1.2)) f) u (T.getD 1 fun _ => none) (Z.d0 o.1.2) o.2
variable [Fintype Cell]
structure OK (ε : ℝ) : Prop where
  P : Z.P.OK ε
  pt : Function.Injective fun x : Fin Z.n => Z.pt x
  ka : Z.kd ≤ Z.a
  j : (Z.n : ℤ) * (Z.a - (Z.kd - 1 : ℕ)) < (Z.L + 1) * (Z.a ^ 2 - Z.n * (Z.kd - 1 : ℕ))
  mca : MCA Z.pt Z.n Z.kd Z.a Z.B
  ch : Draw ε ((Z.B + Z.L * 2) / Fintype.card K) Z.P.ch
  q : QOk Z.qc Z.ps ε Z.a
  sz : Z.lo + Z.k0 = 8 ∧ Z.m = Z.lo + Z.N.nb
  nz : Z.N.zk = false → ∀ e s, Z.d0 e s 0 = 0
variable {Z} {ε : ℝ} (h : Z.OK ε) {Ψ : Finset (Fin Z.n) → Prop} (an : ∀ I J, I ⊆ J → Ψ J → Ψ I)
include h
section
include an
theorem lv0 : ∀ n u A c l, Z.Dead Ψ n u A c l → Safe ε (fun o => Z.Dead Ψ 0 (fun x => (u x).map (f1 o.1)) (fun i => folds o.1 (A i)) o.2.1 o.2.2) (sr Z.P.dE Z.P.ch n c l)
  | 0, u, A, c, l, x => by
    have : f1 ([] : List K) = id := funext₂ fun s ρ => by cases ρ <;> rfl
    simpa only [sr, Safe, this, Option.map_id, id, folds_nil] using x
  | n + 1, u, A, c, l, x => fun e => by
    obtain ⟨P, p1, p2⟩ := list h.pt h.j (2 ^ (n + 1) + 1) u
    have w := pow_succ 2 n
    refine safe_chal h.ch (fun y => ¬ Z.Dead Ψ n (fun x => (u x).map fun s ρ => s (2 * ρ - 1) + y * (s (2 * ρ) - 1 * s (2 * ρ - 1))) (fun i => fold y (A i)) (nx c (Z.P.dE e 0) (Z.P.dE e 1) y) (pl l y)) ?_ fun y z =>
      (lv0 n _ _ _ _ (not_not.1 z)).bind fun o b => by simpa only [Safe, Option.map_map, Function.comp_def, f1_cons, folds_cons] using b
    rw [add_div, mul_div_assoc]
    refine le_trans (pr_or fun y b => or_iff_not_imp_left.2 fun g => ?_) (add_le_add (par h.pt h.mca h.ka (2 * · - 1) (2 * ·) 1 (N := 2 ^ n + 1) (N' := 2 ^ (n + 1) + 1) (fun _ _ => by omega) (fun i _ => ⟨(i + 1) / 2, by omega, by omega⟩) u)
      (pr_fin {f ∈ P | ¬ Ψ (Z.Ag _ u f)} (by positivity) ((card_filter_le _ _).trans p1) fun f m => nx_pr (c := c) (l := l) (p := Z.pd f) (t := fun y => ∑ i ∈ range (2 ^ Z.m), ip n (fold y (A i)) (fold y fun ρ => f (ρ + 1) i)) (Deg.sum _ fun _ _ => ip_deg _ _ _)
        (by simpa only [ip_succ, sum_add_distrib] using mt (x f ((p2 f).1 (mem_filter.1 m).1)) (mem_filter.1 m).2) (Z.P.dE e 0) (Z.P.dE e 1)))
    simp only [Dead, not_forall] at b; obtain ⟨f, s, b, n⟩ := b
    obtain ⟨f', s', sb, t⟩ := not_not.1 fun z => g ⟨f, s, z⟩
    refine ⟨f', mem_filter.2 ⟨(p2 _).2 s', mt (an _ _ sb) n⟩, b.trans (congrArg₂ _ (congrArg _ ?_) (sum_congr rfl fun i _ => sum_congr rfl fun ρ m => congrArg _ ?_))⟩
    · unfold pd; rw [show f 0 = f' 0 from funext fun i => by simpa using t 0 (by positivity) i]
    · exact (t _ (Nat.succ_lt_succ (mem_range.1 m)) i).trans (by rw [TowerProofs.fold, one_mul]; rfl)
theorem z3_safe {u A c l} (nz : Z.N.zk = false → ∀ x s, u x = some s → s 0 = 0) (x : Z.Dead Ψ 0 u A c l) : Safe ε (fun y => ∀ g, Z.Cd 1 (fun x => (u x).map fun s _ => s 1 + y.1 * s 0) g →
    y.2 = ip Z.m (fun i => y.1 * A i 0 + if Z.N.zk then push (range l.length) (l.getD · 0) (fun j => some (Z.pos j)) i else 0) (g 0) → Ψ (Z.Ag 1 (fun x => (u x).map fun s _ => s 1 + y.1 * s 0) g)) (Z.z3 c) := by
  simp only [Dead, ip, pow_zero, sum_range_one, zero_add] at x
  unfold z3; cases zk : Z.N.zk
  · intro g s e
    refine (fun sb => an _ _ sb (x (fun ρ => if ρ = 1 then g 0 else 0) ⟨fun ρ i o => by beta_reduce; split; exacts [s.1 _ _ (by omega), rfl], s.2.trans (card_le_card sb)⟩ (by simpa [pd, zk, ip, pdot, dot] using e))) fun y m => ?_
    obtain ⟨_, a, b⟩ := (mem_filter.1 m).2; obtain ⟨t, a', rfl⟩ := Option.map_eq_some_iff.1 a
    refine mem_filter.2 ⟨mem_univ _, t, a', fun ρ v => ?_⟩
    have := nz zk _ _ a'; interval_cases ρ; simp [cmb, this]; simpa [this] using b 0 one_pos
  intro e
  obtain ⟨P, p1, p2⟩ := list h.pt h.j 2 u
  generalize hB : push (range l.length) (l.getD · 0) (fun j => some (Z.pos j)) = B
  refine safe_chal h.ch _ ?_ fun y z => not_not.1 z
  rw [add_div, mul_div_assoc]
  refine le_trans (pr_or fun y b => or_iff_not_imp_left.2 fun g => ?_) (add_le_add (par h.pt h.mca h.ka (fun _ => 1) (fun _ => 0) 0 (N := 1) (N' := 2) (fun _ _ => by omega) (fun i _ => ⟨0, by omega, by omega⟩) u)
    (pr_fin {f ∈ P | ¬ Ψ (Z.Ag _ u f)} (by positivity) ((card_filter_le _ _).trans p1) fun f m => pow_ne (n := 3) (a := ([Z.P.dE e 0, c, Z.P.dE e 1].getD · 0)) (b := ([ip Z.m B (f 1), ip Z.m B (f 0) + ip Z.m (A · 0) (f 1), ip Z.m (A · 0) (f 0)].getD · 0))
      ⟨1, by omega, fun e => (mem_filter.1 m).2 (x f ((p2 f).1 (mem_filter.1 m).1) (Eq.trans e (congrArg (· + _) ?_)))⟩ (by norm_num)))
  · simp only [Safe, not_forall, if_true] at b; obtain ⟨f, s, b, n⟩ := b
    simp only [zero_mul, sub_zero] at g
    obtain ⟨f', s', sb, t⟩ := not_not.1 fun z => g ⟨f, s, z⟩
    refine ⟨f', mem_filter.2 ⟨(p2 _).2 s', mt (an _ _ sb) n⟩, ?_⟩
    simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one, List.getD_cons_zero, List.getD_cons_succ, ip, mul_sum, ← sum_add_distrib, t 0 one_pos] at b ⊢
    exact Eq.trans (by ring) (b.trans (sum_congr rfl fun _ _ => by ring))
  · exact hB ▸ (dot_push _ _ _ _ _).trans (by simp [pdot, dot, pd, zk])
theorem opn_safe {u : Tab S} {d A c l} (nz : Z.N.zk = false → ∀ s, d s 0 = 0) (x : Z.Dead Ψ Z.k0 (fun x => (u x).map d) A c l) : (Z.opnK d A c l).Safe ε (fun T o => Z.Pin Ψ u (T.getD 1 fun _ => none) d o) [u] := by
  refine (safe_andThen _ _).2 ((lv0 h an _ _ _ _ _ x).bind fun o x => (z3_safe h an (fun z y s e => ?_) x).bind fun y x u' => (safe_andThen _ _).2 (Pn.pin h.P (T := [u] ++ [u']) (l := 1) rfl fun s b g => ?_))
  · simp only [Option.map_map, Option.map_eq_some_iff] at e; obtain ⟨_, -, rfl⟩ := e; exact nz z _
  obtain ⟨f, f1, f2⟩ := b g
  have km : Z.kd ≤ 2 ^ Z.m := by rw [pow_add, pow_add, mul_comm, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.P.sz.1)
  have ev : ∀ z, ip Z.m (xw z) f = (cmb XP Z.kd f).eval z := fun z => by rw [cmb_ev]; exact (sum_subset (range_mono km) fun i _ n => by rw [f1 i (by simpa using n), mul_zero]).symm
  by_cases k : Z.Pin Ψ u u' d (o.1, y.1, s, g)
  · exact ask_true h.P.e0 fun _ _ => (IOP.safe_bind ..).2 (IOP.safe_of_true h.P.e0 _ fun T _ ⟨_, t⟩ => t ▸ k)
  have no := fun A c z => (IOP.safe_bind (Φ := fun T o => Z.Pin Ψ u (T.getD 1 fun _ => none) d o) _ (fun _ => .ret (o.1, y.1, s, g)) _).2 (IOP.Safe.mono le_rfl (fun _ _ _ z => z.elim) (f2 A c z))
  by_cases ft : Z.P.Fit u' s g f; swap; exact ask_true h.P.e0 fun _ _ => no _ _ fun z => (ft z).elim
  have sb : Z.pts u d (o.1, y.1, s, g) f ⊆ Z.Ag 1 (fun x => (((u x).map d).map (RecursiveVerifier.f1 o.1)).map fun s _ => s 1 + y.1 * s 0) fun ρ => if ρ = 0 then f else 0 := fun y m => by
    obtain ⟨c, a, b⟩ := (mem_filter.1 m).2
    exact mem_filter.2 ⟨mem_univ _, _, congrArg (fun z => Option.map _ (Option.map _ (Option.map d z))) a, fun ρ v => by cases Nat.lt_one_iff.1 v; exact b⟩
  refine ask_safe h.q (u := u) rfl (y.2 - ip Z.m (fun i => y.1 * mle o.1 (A i) + if Z.N.zk then push (range o.2.2.length) (o.2.2.getD · 0) (fun j => some (Z.pos j)) i else 0) f)
    (fun x c => mle o.1 (fun ρ => d c (ρ + 1)) + y.1 * d c 0 - ip Z.m (xw (Z.pt x)) f) (or_iff_not_imp_left.2 fun z => not_le.1 fun a => ?_) fun w cs n => no _ _ fun _ e => n ?_
  · simp only [sub_eq_zero, ev, eq_comm (b := eval _ _)] at a
    exact k ⟨f, f1, ft, a, an _ _ sb (x _ ⟨fun ρ i o => by beta_reduce; split; exacts [f1 i (o.resolve_left (by omega)), rfl], a.trans (card_le_card sb)⟩ (sub_eq_zero.1 (not_not.1 z)))⟩
  · simp only [ip, add_mul _ (∑ _, _), sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
    simp only [ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e
end
omit h in
theorem ds (i : Function.Injective fun x : Fin Z.n => Z.pt x) (ka : Z.kd ≤ Z.a) (φ : K →+* K) (a : ∀ x, φ (ι x) = ι x) {N u f ρ} (c : Z.Cd N u f) (b : ∀ x s, u x = some s → φ (s ρ) = s ρ) (j) : φ (f ρ j) = f ρ j := by
  by_cases z : N ≤ ρ ∨ Z.kd ≤ j; rw [c.1 _ _ z, map_zero]
  refine same i (f := fun j => φ (f ρ j)) (ka.trans c.2) (fun x m => ?_) j (by omega)
  obtain ⟨s, e, t⟩ := (mem_filter.1 m).2
  rw [t ρ (by omega), ← b _ _ e, ← t ρ (by omega), ← eval_map_apply, cmb_map, pt, a, cmb_ev]; simp only [mul_comm]
theorem ip_wd (A : ℕ → K) (f) : ip (Z.N.nb + 8) A (Z.wd f) = ∑ i ∈ range (2 ^ Z.m), ip Z.k0 (fun ρ => A (Z.ix i ρ)) fun ρ => f (ρ + 1) i := by
  have e : 256 = 2 ^ Z.lo * 2 ^ Z.k0 := by rw [← pow_add, h.sz.1]; rfl
  rw [ip, h.sz.2, pow_add, pow_add, mul_comm, show 2 ^ 8 = 256 from rfl, sum_split, sum_split]; refine sum_congr rfl fun b _ => ?_
  simp only [ip]; rw [sum_comm, sum_congr rfl fun y m => by rw [wd, (dm (mem_range.1 m) b).1, (dm (mem_range.1 m) b).2], e, sum_split]
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun j m => ?_
  have := dm (mem_range.1 m)
  rw [ix, (this _).1, (this _).2, (this _).2, add_assoc, mul_assoc, ← mul_add, (this _).1]
/-- the extractor names one table -/
theorem Dec.one {T o f f'} (a : Z.Dec T o f) (b : Z.Dec T o f') : f = f' := by
  obtain ⟨c, g, s, ⟨l, t⟩, p, q⟩ := a; obtain ⟨c', g', s', ⟨-, t'⟩, -, q'⟩ := b
  obtain rfl : g = g' := funext fun i => by
    by_cases z : Z.kd ≤ i; rw [s i z, s' i z]
    have := h.P.As
    rw [← Nat.mod_add_div i (2 ^ Z.P.kk)]
    refine same (pt := fun x => ι (Z.P.pt x)) ((ι).injective.comp h.P.pt) (f := fun j => g (_ + _ * j)) (g := fun j => g' (_ + _ * j)) (I := _ \ (_ ∪ _)) (le_trans (by omega) ((Nat.sub_le_sub_left ((card_union_le _ _).trans (add_le_add t t')) _).trans
      ((Nat.sub_le_sub_right l _).trans (le_card_sdiff _ _)))) (fun x m => ?_) _ (Nat.div_lt_of_lt_mul (not_le.1 z))
    simp only [mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_and, not_not] at m
    obtain ⟨⟨c, e, a⟩, u, v⟩ := m; rw [u c e a _ (Nat.mod_lt _ (by positivity)), v c e a _ (Nat.mod_lt _ (by positivity))]
  refine funext₂ fun ρ i => ?_
  by_cases z : 2 ^ Z.k0 + 1 ≤ ρ ∨ Z.kd ≤ i; rw [c.1 _ _ z, c'.1 _ _ z]
  refine same h.pt (h.ka.trans p) (fun x m => ?_) i (by omega)
  obtain ⟨_, e, a⟩ := (mem_filter.1 (q m)).2; obtain ⟨_, e', a'⟩ := (mem_filter.1 (q' m)).2; cases e.symm.trans e'; rw [a ρ (by omega), a' ρ (by omega)]
variable {δ} (Mg : Msg → ℕ → ℕ → ℕ → K) (hN : ∀ x, ({ Z.N with Mg := Mg x }).OK δ) (l : Z.L * δ ≤ ε) (φ : K →+* K) (a : ∀ x, φ (algebraMap F K x) = algebraMap F K x) (b : ∀ e s ρ, φ (Z.d0 e s (ρ + 1)) = Z.d0 e s (ρ + 1))
    (c : ∀ y, φ y = y → y = ∑ b ∈ range 64, Z.N.be b * Z.N.cd y b)
include hN l a b c
/-- The knowledge theorem (narrow, one lane, pinned level 1): round by round, the extractor's table lies over the small field and satisfies the rows of the circuit named by x -/
theorem know : (Z.VK Mg).Safe ε (fun T o => ∃ f, Z.Dec T o f ∧ (∀ y, φ (Z.wd f y) = Z.wd f y) ∧ ({ Z.N with Mg := Mg o.1.1 }).Rel (fun j => ι (Z.P.dF o.1.1 j)) (Z.wd f)) [] := fun x => by
  refine coin0 h.P.e0 fun _ u e => ?_
  have fx : ∀ f, Z.Cd (2 ^ Z.k0 + 1) (fun x => (u x).map (Z.d0 e)) f → ∀ y, φ (Z.wd f y) = Z.wd f y := fun f m y => ds h.pt h.ka φ a m (fun _ s t => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 t; exact b ..) _
  obtain ⟨P, p1, p2⟩ := list h.pt h.j (2 ^ Z.k0 + 1) fun x => (u x).map (Z.d0 e)
  refine (OracleLayers.safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans p1)) (hN x).e0).trans l) (OracleLayers.safe_all {f ∈ P | ¬ ({ Z.N with Mg := Mg x }).Rel (fun j => ι (Z.P.dF x j)) (Z.wd f)} fun f m =>
    Fr.front_safe Z.P.dE _ (hN x) (fun y => c _ (fx f ((p2 f).1 (mem_filter.1 m).1) y)) (Z.pd f) (mem_filter.1 m).2)).andThen fun o y => (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl ?_
    (opn_safe h (Ψ := fun I => ∃ f, I ⊆ Z.Ag _ _ f ∧ f ∈ P ∧ ({ Z.N with Mg := Mg x }).Rel (fun j => ι (Z.P.dF x j)) (Z.wd f)) (fun _ _ s ⟨f, t, v⟩ => ⟨f, s.trans t, v⟩) (fun z => h.nz z e) fun f m v =>
      ⟨f, Subset.rfl, (p2 f).2 m, by_contra fun n => y f (mem_filter.2 ⟨(p2 f).2 m, n⟩) (ip_wd h _ f ▸ v)⟩))
  rintro _ k ⟨_, rfl⟩ ⟨g, g1, g2, g3, f, s, m, r⟩
  exact ⟨f, ⟨(p2 f).1 m, g, g1, g2, g3, s⟩, fx f ((p2 f).1 m), r⟩
theorem sound : (Z.V Mg).Safe ε (fun T o => ∃ f, Z.Cd (2 ^ Z.k0 + 1) (fun x => (T.headD (fun _ => none) x).map (Z.d0 o.2)) f ∧
      (∀ y, φ (Z.wd f y) = Z.wd f y) ∧ ({ Z.N with Mg := Mg o.1 }).Rel (fun j => ι (Z.P.dF o.1 j)) (Z.wd f)) [] :=
  V_eq Z Mg ▸ (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ _ _ ⟨f, s, t⟩ => ⟨f, s.1, t⟩) (know h Mg hN l φ a b c))
#print axioms sound
#print axioms Dec.one
end NarrowIop
end RecursiveVerifier
