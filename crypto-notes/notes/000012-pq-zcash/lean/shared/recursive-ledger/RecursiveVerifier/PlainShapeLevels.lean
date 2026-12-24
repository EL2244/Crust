import RecursiveVerifier.NarrowKnowledge
/-! Plain shapes: any number of list levels with an outside point, then the pinned level; any front. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
/-- a list level: n points, 2^R rows of dimension k <= 2^m -/
structure Lw (K Cell S : Type) where
  (n t d R k m a L B : ℕ)
  dec : S → ℕ → K
  qc : Cell → Option ((Fin t → Fin d) × K)
  ps : (Fin t → Fin d) → Fin t → Fin n
variable {F K Q Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q]
local notation "ι" => algebraMap F K
namespace Pn
variable (P : Pn F K Q Msg Cell S)
def pK (x : ℕ) : K := ι (P.pt x)
/-- table l is of level L; the levels r follow, then the pinned one -/
noncomputable def opw : List (Lw K Cell S) → Lw K Cell S → ℕ → (ℕ → ℕ → K) → K → IOP Msg Cell S Unit
  | [], L, l, A, c => (sr P.dE P.ch L.R c []).andThen fun o => .commit 0 <| (chal P.seed fun s => send (P.k + P.r + 1) fun g => .ret (s, g)).andThen fun s => ask L.qc L.ps l fun w cs =>
      P.gad (l + 1) s.1 s.2 (fun i => mle o.1 (A i) + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * xw (P.pK (L.ps w.1 j)) i) (o.2.1 + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * mle o.1 (L.dec (cs j)))
  | L' :: r, L, l, A, c => (sr P.dE P.ch L.R c []).andThen fun o => .commit 0 <| (chal P.ch fun z => send 4 fun y => .ret (z, y)).andThen fun z => ask L.qc L.ps l fun w cs =>
      opw r L' (l + 1) (fun i ρ => let i := ρ + 2 ^ L'.R * i; mle o.1 (A i) + w.2 * xw z.1 i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i)
        (o.2.1 + w.2 * P.dE z.2 0 + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * mle o.1 (L.dec (cs j)))
def Dead (L : Lw K Cell S) (h : ℕ) (u : Orc K) (A : ℕ → ℕ → K) (c : K) : Prop := ∀ f, Cand P.pK L.n L.k L.a (2 ^ h) u f → c ≠ ∑ i ∈ range (2 ^ L.m), ip h (A i) (f · i)
/-- word y of the first table, lo low bits -/
def wd (lo : ℕ) (f : ℕ → ℕ → K) (y : ℕ) : K := f (y % 256 / 2 ^ lo) (y % 2 ^ lo + 2 ^ lo * (y / 256))
noncomputable def VW (r : List (Lw K Cell S)) (L : Lw K Cell S) (fr : Msg → IP Msg Cell ((ℕ → K) × K × List K)) : IOP Msg Cell S Msg := .send 8 fun x => .coin 0 fun _ => .commit 0 <|
  (fr x).andThen fun o => (P.opw r L 0 (fun i ρ => o.1 (i % 2 ^ (8 - L.R) + 2 ^ (8 - L.R) * (ρ + 2 ^ L.R * (i / 2 ^ (8 - L.R))))) o.2.1).bind fun _ => .ret x
variable [Fintype Cell] (ε : ℝ)
def Lv (L : Lw K Cell S) : Prop := (Function.Injective fun x : Fin L.n => P.pK x) ∧ (L.k ≤ L.a ∧ L.k ≤ 2 ^ L.m ∧ 0 < L.a) ∧ (L.n : ℤ) * (L.a - (L.k - 1 : ℕ)) < (L.L + 1) * (L.a ^ 2 - L.n * (L.k - 1 : ℕ)) ∧
  MCA P.pK L.n L.k L.a L.B ∧ Draw ε ((L.B + L.L * 2) / Fintype.card K) P.ch
def Chain : List (Lw K Cell S) → Lw K Cell S → Prop
  | [], L => P.Lv ε L ∧ QOk L.qc L.ps ε L.a ∧ L.k = 2 ^ P.kk * P.k ∧ L.m = P.mh + (P.kk + P.mm)
  | L' :: r, L => P.Lv ε L ∧ (∃ μ, 0 ≤ μ ∧ (∀ I : Finset (Fin L.n), #I < L.a → (pr fun w => ∀ j, L.ps w j ∈ I) ≤ μ) ∧ Draw ε (μ + L'.L * ((L.t + 1 : ℕ) / Fintype.card K)) L.qc) ∧
      L.k = 2 ^ L'.R * L'.k ∧ L.m = L'.R + L'.m ∧ Draw ε (L'.L * (L'.L * (2 ^ L.m / Fintype.card K))) P.ch ∧ Chain r L'
variable {P ε} {L : Lw K Cell S}
theorem Chain.hd {r} (h : P.Chain ε r L) : P.Lv ε L := by cases r <;> exact h.1
theorem lvw (h : P.Lv ε L) : ∀ n u A c l, P.Dead L n u A c → Safe ε (fun o => P.Dead L 0 (fun x => (u x).map (folds o.1)) (fun i => folds o.1 (A i)) o.2.1) (sr P.dE P.ch n c l)
  | 0, u, A, c, l, x => by simpa only [sr, Safe, show folds ([] : List K) = id from rfl, Option.map_id, id] using x
  | n + 1, u, A, c, l, x => fun e => by
    obtain ⟨J, p1, p2⟩ := list h.1 h.2.2.1 (2 ^ (n + 1)) u
    have w := pow_succ 2 n
    refine safe_chal h.2.2.2.2 (fun y => ¬ P.Dead L n (fun x => (u x).map (fold y)) (fun i => fold y (A i)) (nx c (P.dE e 0) (P.dE e 1) y)) ?_ fun y z =>
      (lvw h n _ _ _ _ (not_not.1 z)).bind fun o b => by simpa only [Safe, Option.map_map, Function.comp_def, ← folds_cons] using b
    rw [add_div, mul_div_assoc]
    refine le_trans (pr_or fun y b => or_iff_not_imp_left.2 fun g => ?_) (add_le_add (par h.1 h.2.2.2.1 h.2.1.1 (2 * ·) (2 * · + 1) 1 (N := 2 ^ n) (N' := 2 ^ (n + 1)) (fun _ _ => by omega) (fun i _ => ⟨i / 2, by omega, by omega⟩) u)
      (pr_fin J (by positivity) p1 fun f m => nx_pr (c := c) (l := []) (p := 0) (t := fun y => ∑ i ∈ range (2 ^ L.m), ip n (fold y (A i)) (fold y (f · i))) (Deg.sum _ fun _ _ => ip_deg _ _ _)
        (by simpa only [ip_succ, sum_add_distrib, pdot_zero, zero_add] using x f ((p2 f).1 m)) (P.dE e 0) (P.dE e 1)))
    simp only [Dead, not_forall, not_not] at b; obtain ⟨f, s, b⟩ := b
    simp only [one_mul] at g
    obtain ⟨f', s', -, t⟩ := not_not.1 fun z => g ⟨f, s, z⟩
    exact ⟨f', (p2 _).2 s', by rw [pdot_zero, zero_add]; exact b.trans (sum_congr rfl fun i _ => sum_congr rfl fun ρ m => congrArg _ (t _ (mem_range.1 m) i))⟩
theorem ev_ip (h : P.Lv ε L) {f : ℕ → K} (s : Sup L.k f) (z) : ip L.m (xw z) f = (cmb XP L.k f).eval z := by
  rw [cmb_ev]; exact (sum_subset (range_mono h.2.1.2.1) fun i _ n => by rw [s i (by simpa using n), mul_zero]).symm
theorem few (h : P.Lv ε L) {u : Tab S} {rs A c f} (x : P.Dead L 0 (fun x => ((u x).map L.dec).map (folds rs)) A c) (s : Sup L.k f) (e : c = ip L.m (A · 0) f) :
    #{x : Fin L.n | ∃ c, u x = some c ∧ mle rs (L.dec c) - ip L.m (xw (P.pK x)) f = 0} < L.a := not_le.1 fun a => x (fun ρ => if ρ = 0 then f else 0)
  ⟨fun ρ i o => by beta_reduce; split; exacts [s i (o.resolve_left (by omega)), rfl], a.trans (card_le_card fun y m => by
    obtain ⟨c, a, b⟩ := (mem_filter.1 m).2
    exact mem_filter.2 ⟨mem_univ _, _, congrArg (fun z => Option.map _ (Option.map _ z)) a, fun ρ v => by cases Nat.lt_one_iff.1 v; exact (ev_ip h s _).symm.trans (sub_eq_zero.1 b).symm⟩)⟩ (by simpa [ip] using e)
theorem opw_safe (h : P.OK ε) : ∀ r (L : Lw K Cell S) {T l A c} {u : Tab S}, P.Chain ε r L → T.length = l → P.Dead L L.R (fun x => (u x).map L.dec) A c → (P.opw r L l A c).Safe ε (fun _ _ => False) (T ++ [u])
  | [], L, T, l, A, c, u, ⟨a, q, k, m⟩, hT, x => (lvw a _ _ _ _ _ x).andThen fun o x u' => (safe_andThen _ _).2 (pin h (T := T ++ [u] ++ [u']) (l := l + 1) (u := u') (by simp [← hT]) fun s b g => by
      obtain ⟨f, f1, f2⟩ := b g; rw [← k] at f1; rw [← m] at f2
      refine ask_safe q (u := u) (by simp [← hT]) (o.2.1 - ip L.m (fun i => mle o.1 (A i)) f) _ (or_iff_not_imp_left.2 fun z => few a x f1 (sub_eq_zero.1 (not_not.1 z))) fun w cs n => f2 _ _ fun _ e => n ?_
      simp only [ip, add_mul _ (∑ _, _), sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
      simp only [ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e)
  | L' :: r, L, T, l, A, c, u, ⟨a, ⟨μ, μ0, hq, hd⟩, k, m, dr, ch⟩, hT, x => (lvw a _ _ _ _ _ x).andThen fun o x u' => by
    obtain ⟨J, p1, p2⟩ := list ch.hd.1 ch.hd.2.2.1 (2 ^ L'.R) fun x => (u' x).map L'.dec
    let fl := fun (f : ℕ → ℕ → K) i => f (i % 2 ^ L'.R) (i / 2 ^ L'.R)
    have s : ∀ g ∈ J, Sup L.k (fl g) := fun g v i t => ((p2 g).1 v).1 _ _ (.inr ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm, ← k])))
    refine (safe_andThen _ _).2 (safe_chal dr (fun z => ∃ g ∈ J, ∃ g' ∈ J, fl g ≠ fl g' ∧ ip L.m (xw z) (fl g) = ip L.m (xw z) (fl g')) (pr_fin J (by positivity) p1 fun g v => pr_fin J (by positivity) p1 fun g' v' => ?_) fun z n y => ?_)
    · by_cases j : fl g = fl g'; rw [pr_false fun _ z => z.1 j]; positivity
      refine le_trans (pr_mono fun z e => ?_) ((poly_pr (P := cmb XP (2 ^ L.m) (fl g) - cmb XP (2 ^ L.m) (fl g')) (natDegree_le_of_degree_le (deg_sub_lt (cmb_deg XP_mon _ _) (cmb_deg XP_mon _ _)).le) (sub_ne_zero.2 fun e => j (funext fun i => ?_))).trans (by simp))
      · rw [eval_sub, cmb_ev, cmb_ev]; exact sub_eq_zero.2 e.2
      · have := a.2.1.2.1; by_cases t : i < 2 ^ L.m; exacts [cmb_eq e i t, by rw [s g v i (by omega), s g' v' i (by omega)]]
    let E := fun g (x : Fin L.n) c => mle o.1 (L.dec c) - ip L.m (xw (P.pK x)) (fl g)
    let G := fun g (w : Fin L.t → Fin L.d) (cs : Fin L.t → S) (γ : K) => o.2.1 - ip L.m (fun i => mle o.1 (A i)) (fl g) + γ * (P.dE y 0 - ip L.m (xw z) (fl g)) + ∑ j : Fin L.t, γ ^ (j.1 + 2) * E g (L.ps w j) (cs j)
    obtain ⟨I, hI, i⟩ : ∃ I : Finset (Fin L.n), #I < L.a ∧ ∀ g ∈ J, o.2.1 = ip L.m (fun i => mle o.1 (A i)) (fl g) → P.dE y 0 = ip L.m (xw z) (fl g) → ∀ (x : Fin L.n) c, u x = some c → E g x c = 0 → x ∈ I := by
      by_cases b : ∃ g ∈ J, o.2.1 = ip L.m (fun i => mle o.1 (A i)) (fl g) ∧ P.dE y 0 = ip L.m (xw z) (fl g); swap; exact ⟨∅, a.2.1.2.2, fun g v e e' => (b ⟨g, v, e, e'⟩).elim⟩
      obtain ⟨g, v, e, e'⟩ := b
      exact ⟨_, few a x (s g v) e, fun g' v' _ t x c b d => mem_filter.2 ⟨mem_univ _, c, b, by rwa [show fl g = fl g' from by_contra fun j => n ⟨g, v, g', v', j, e'.symm.trans t⟩]⟩⟩
    refine (safe_andThen _ _).2 (safe_chal hd (fun w => ∃ cs : Fin L.t → S, (∀ j, u (L.ps w.1 j) = some (cs j)) ∧ ∃ g ∈ J, G g w.1 cs w.2 = 0) ((pr_prod2 (by positivity) fun w b => ?_).trans (add_le_add (hq I hI) le_rfl))
      fun w b => readF_safe _ _ _ fun cs t => opw_safe h r L' ch (by simp [hT]) fun g v e => b ⟨cs, by simpa [← hT] using t, g, (p2 g).2 v, ?_⟩)
    · by_cases t : ∃ cs : Fin L.t → S, ∀ j, u (L.ps w j) = some (cs j); swap
      · rw [pr_false fun _ s => t (s.imp fun _ a => a.1)]; positivity
      obtain ⟨cs, t⟩ := t
      refine le_trans (pr_mono fun γ e => ?_) (pr_fin (p := fun g γ => G g w cs γ = 0) J (by positivity) p1 fun g v => le_trans (pr_mono fun γ e => ?_) (pow_pr (L.t + 1) (fun i => if i = 0 then o.2.1 - ip L.m (fun i => mle o.1 (A i)) (fl g) else
        if i = 1 then P.dE y 0 - ip L.m (xw z) (fl g) else if h : i - 2 < L.t then E g (L.ps w ⟨_, h⟩) (cs ⟨_, h⟩) else 0) ?_))
      · obtain ⟨cs', s, e⟩ := e
        obtain rfl : cs' = cs := funext fun j => Option.some.inj ((s j).symm.trans (t j)); exact e
      · rw [sum_range_succ', sum_range_succ', sum_range, ← e]; simp [G]; ring
      · by_contra s; push Not at s
        exact b fun j => i g v (by simpa [sub_eq_zero] using s 0) (by simpa [sub_eq_zero] using s 1) _ _ (t j) (by simpa using s (j + 2) (by omega))
    · have : ∀ B : ℕ → K, ∑ i ∈ range (2 ^ L'.m), ip L'.R (fun ρ => B (ρ + 2 ^ L'.R * i)) (g · i) = ip L.m B (fl g) := fun B => by
        rw [m, ip, pow_add, sum_split]; exact sum_congr rfl fun i _ => sum_congr rfl fun ρ v => by simp only [fl, dm (mem_range.1 v)]
      rw [this fun i => mle o.1 (A i) + w.2 * xw z i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i] at e
      simp only [ip, add_mul, sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
      simp only [G, E, ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e
theorem ip_wd {lo R} (z : lo + R = 8) (nb) (A : ℕ → K) (f) : ip (nb + 8) A (wd lo f) = ∑ i ∈ range (2 ^ (lo + nb)), ip R (fun ρ => A (i % 2 ^ lo + 2 ^ lo * (ρ + 2 ^ R * (i / 2 ^ lo)))) (f · i) := by
  have e : 256 = 2 ^ lo * 2 ^ R := by rw [← pow_add, z]; rfl
  rw [ip, pow_add, pow_add, mul_comm, show 2 ^ 8 = 256 from rfl, sum_split, sum_split]; refine sum_congr rfl fun b _ => ?_
  simp only [ip, Pn.wd]; rw [sum_comm, sum_congr rfl fun y m => by rw [(dm (mem_range.1 m) b).1, (dm (mem_range.1 m) b).2], e, sum_split]
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun j m => ?_
  have := dm (mem_range.1 m)
  rw [(this _).1, (this _).2, (this _).2, add_assoc, mul_assoc, ← mul_add, (this _).1]
/-- The knowledge theorem for plain shapes with any number of levels, over any front that keeps broken tables false -/
theorem soundW (h : P.OK ε) {r δ nb fr} (ch : P.Chain ε r L) (sz : L.R ≤ 8 ∧ L.m = 8 - L.R + nb) (d0 : 0 ≤ δ) (l : L.L * δ ≤ ε) (φ : K →+* K) (a : ∀ x, φ (ι x) = ι x) (b : ∀ s ρ, φ (L.dec s ρ) = L.dec s ρ)
    {Rel : Msg → (ℕ → K) → Prop} (hf : ∀ x W, (∀ y, φ (W y) = W y) → ¬ Rel x W → Safe δ (fun o => o.2.1 ≠ ip (nb + 8) o.1 W) (fr x)) :
    (P.VW r L fr).Safe ε (fun T x => ∃ f, Cand P.pK L.n L.k L.a (2 ^ L.R) (fun y => (T.headD (fun _ => none) y).map L.dec) f ∧ (∀ y, φ (wd (8 - L.R) f y) = wd (8 - L.R) f y) ∧ Rel x (wd (8 - L.R) f)) [] := fun x => by
  refine coin0 h.e0 fun _ u => ?_
  have v := ch.hd
  have fx : ∀ f, Cand P.pK L.n L.k L.a (2 ^ L.R) (fun y => (u y).map L.dec) f → ∀ ρ j, φ (f ρ j) = f ρ j := fun f c ρ j => by
    by_cases z : 2 ^ L.R ≤ ρ ∨ L.k ≤ j; rw [c.1 _ _ z, map_zero]
    refine same v.1 (f := fun j => φ (f ρ j)) (v.2.1.1.trans c.2) (fun x m => ?_) j (by omega)
    obtain ⟨_, e, t⟩ := (mem_filter.1 m).2; obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t ρ (by omega), ← b, ← t ρ (by omega), ← eval_map_apply, cmb_map, pK, a, cmb_ev]; simp only [mul_comm]
  by_cases g : ∃ f, Cand P.pK L.n L.k L.a (2 ^ L.R) (fun y => (u y).map L.dec) f ∧ Rel x (wd (8 - L.R) f)
  · obtain ⟨f, m, t⟩ := g
    exact (safe_true h.e0 _ fun _ => trivial).andThen fun _ _ => (IOP.safe_bind ..).2 (IOP.safe_of_true h.e0 _ fun T _ ⟨_, e⟩ => ⟨f, e ▸ m, fun _ => fx f m _ _, t⟩)
  obtain ⟨J, p1, p2⟩ := list v.1 v.2.2.1 (2 ^ L.R) fun y => (u y).map L.dec
  refine (OracleLayers.safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 p1) d0).trans l) (OracleLayers.safe_all J fun f m => hf x _ (fun _ => fx f ((p2 f).1 m) _ _) fun t => g ⟨f, (p2 f).1 m, t⟩)).andThen
    fun o y => (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl (fun _ _ _ z => z.elim) (opw_safe h r L ch (T := []) rfl fun f m e => y f ((p2 f).2 m) (e.trans (sz.2 ▸ (ip_wd (Nat.sub_add_cancel sz.1) nb _ f).symm))))
#print axioms soundW
end Pn
end RecursiveVerifier
