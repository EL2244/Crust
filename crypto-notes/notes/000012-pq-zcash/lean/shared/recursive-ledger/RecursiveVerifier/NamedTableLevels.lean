import RecursiveVerifier.PlainShapeLevels
/-! Many levels with a NAMED table: decode the pinned tree on the points of g, then interpolate level by level. -/
open Finset Polynomial Classical
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option linter.deprecated false
namespace RecursiveVerifier
open TowerProofs TowerProofs.IP TowerProofs.HiddenFolds SeededPinCounts
variable {F K Q Msg Cell S α : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K] [CharP F 2] [CharP K 2] [Fintype Q]
local notation "ι" => algebraMap F K
namespace Pn
variable (P : Pn F K Q Msg Cell S)
/-- fold coins of each level, seeds, g -/
abbrev Ow := List (List K) × (Fin (P.r + 1) → F × F) × Msg
noncomputable def opwK : List (Lw K Cell S) → Lw K Cell S → ℕ → (ℕ → ℕ → K) → K → IOP Msg Cell S P.Ow
  | [], L, l, A, c => (sr P.dE P.ch L.R c []).andThen fun o => .commit 0 <| (chal P.seed fun s => send (P.k + P.r + 1) fun g => .ret (s, g)).andThen fun s => ask L.qc L.ps l fun w cs =>
      (P.gad (l + 1) s.1 s.2 (fun i => mle o.1 (A i) + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * xw (P.pK (L.ps w.1 j)) i) (o.2.1 + ∑ j : Fin L.t, w.2 ^ (j.1 + 1) * mle o.1 (L.dec (cs j)))).bind fun _ => .ret ([o.1], s)
  | L' :: r, L, l, A, c => (sr P.dE P.ch L.R c []).andThen fun o => .commit 0 <| (chal P.ch fun z => send 4 fun y => .ret (z, y)).andThen fun z => ask L.qc L.ps l fun w cs =>
      (opwK r L' (l + 1) (fun i ρ => let i := ρ + 2 ^ L'.R * i; mle o.1 (A i) + w.2 * xw z.1 i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i)
        (o.2.1 + w.2 * P.dE z.2 0 + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * mle o.1 (L.dec (cs j)))).bind fun k => .ret (o.1 :: k.1, k.2)
theorem opw_eq (q : IOP Msg Cell S α) : ∀ r L l A c, ((P.opw r L l A c).bind fun _ => q) = (P.opwK r L l A c).bind fun _ => q
  | [], _, _, _, _ => by simp only [opw, opwK, ask, IOP.bind, then_bind, readF_bind, bind3]
  | _ :: r, _, _, _, _ => by simp only [opw, opwK, ask, IOP.bind, then_bind, readF_bind, bind3, opw_eq q r]
noncomputable def VWK (r : List (Lw K Cell S)) (L : Lw K Cell S) (fr : Msg → IP Msg Cell ((ℕ → K) × K × List K)) : IOP Msg Cell S (Msg × P.Ow) := .send 8 fun x => .coin 0 fun _ => .commit 0 <|
  (fr x).andThen fun o => (P.opwK r L 0 (fun i ρ => o.1 (i % 2 ^ (8 - L.R) + 2 ^ (8 - L.R) * (ρ + 2 ^ L.R * (i / 2 ^ (8 - L.R))))) o.2.1).bind fun k => .ret (x, k)
theorem VW_eq (r L fr) : P.VW r L fr = (P.VWK r L fr).bind fun o => .ret o.1 := by simp only [VW, VWK, IOP.bind, then_bind, bind3, opw_eq]
/-- the points where the message f meets the folded columns of u -/
noncomputable def pts (L : Lw K Cell S) (u : Tab S) (rs : List K) (f : ℕ → K) : Finset (Fin L.n) := {x | ∃ c, u x = some c ∧ mle rs (L.dec c) - ip L.m (xw (P.pK x)) f = 0}
/-- G is the table of level L that lies on the points of f -/
def On (L : Lw K Cell S) (u : Tab S) (rs : List K) (f : ℕ → K) (G : ℕ → ℕ → K) : Prop := Cand P.pK L.n L.k L.a (2 ^ L.R) (fun y => (u y).map L.dec) G ∧ L.a ≤ #(P.pts L u rs f) ∧ P.pts L u rs f ⊆ ag P.pK L.n L.k (2 ^ L.R) (fun y => (u y).map L.dec) G
/-- the message under tree l, read off the trees from l on; rs = coins from level l on -/
def Ms (T : List (Tab S)) (s : Fin (P.r + 1) → F × F) (g : Msg) : List (Lw K Cell S) → ℕ → List (List K) → (ℕ → K) → Prop
  | [], l, _, f => Sup (2 ^ P.kk * P.k) f ∧ P.Fit (T.getD l fun _ => none) s g f
  | L :: r, l, rs, f => ∃ f' G, Ms T s g r (l + 1) rs.tail f' ∧ P.On L (T.getD l fun _ => none) (rs.headD []) f' G ∧ f = fun i => G (i % 2 ^ L.R) (i / 2 ^ L.R)
/-- The extractor -/
def DecW (r : List (Lw K Cell S)) (L : Lw K Cell S) (T : List (Tab S)) (o : P.Ow) (G : ℕ → ℕ → K) : Prop := ∃ f, P.Ms T o.2.1 o.2.2 r 1 o.1.tail f ∧ P.On L (T.getD 0 fun _ => none) (o.1.headD []) f G
def DeadK (L : Lw K Cell S) (Ψ : Finset (Fin L.n) → Prop) (h : ℕ) (u : Orc K) (A : ℕ → ℕ → K) (c : K) : Prop :=
  ∀ f, Cand P.pK L.n L.k L.a (2 ^ h) u f → c = ∑ i ∈ range (2 ^ L.m), ip h (A i) (f · i) → Ψ (ag P.pK L.n L.k (2 ^ h) u f)
variable [Fintype Cell] {ε : ℝ} {P} {L : Lw K Cell S}
theorem On.one (h : P.Lv ε L) {u rs f G G'} (a : P.On L u rs f G) (b : P.On L u rs f G') : G = G' := funext₂ fun ρ i => by
  by_cases z : 2 ^ L.R ≤ ρ ∨ L.k ≤ i; rw [a.1.1 _ _ z, b.1.1 _ _ z]
  refine same h.1 (h.2.1.1.trans a.2.1) (fun x m => ?_) i (by omega)
  obtain ⟨_, e, p⟩ := (mem_filter.1 (a.2.2 m)).2; obtain ⟨_, e', p'⟩ := (mem_filter.1 (b.2.2 m)).2; cases e.symm.trans e'; rw [p ρ (by omega), p' ρ (by omega)]
theorem Ms.one (h : P.OK ε) {T s g} : ∀ r (L : Lw K Cell S) l rs f f', P.Chain ε r L → P.Ms T s g r l rs f → P.Ms T s g r l rs f' → f = f'
  | [], _, _, _, f, f', _, ⟨s, l, t⟩, ⟨s', _, t'⟩ => funext fun i => by
    by_cases z : 2 ^ P.kk * P.k ≤ i; rw [s i z, s' i z]
    have := h.As
    rw [← Nat.mod_add_div i (2 ^ P.kk)]
    refine same (pt := fun x => ι (P.pt x)) ((ι).injective.comp h.pt) (f := fun j => f (_ + _ * j)) (g := fun j => f' (_ + _ * j)) (I := _ \ (_ ∪ _)) (le_trans (by omega) ((Nat.sub_le_sub_left ((card_union_le _ _).trans (add_le_add t t')) _).trans
      ((Nat.sub_le_sub_right l _).trans (le_card_sdiff _ _)))) (fun x m => ?_) _ (Nat.div_lt_of_lt_mul (not_le.1 z))
    simp only [mem_sdiff, mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_and, not_not] at m
    obtain ⟨⟨c, e, a⟩, u, v⟩ := m; rw [u c e a _ (Nat.mod_lt _ (by positivity)), v c e a _ (Nat.mod_lt _ (by positivity))]
  | L' :: r, _, _, _, _, _, c, ⟨_, _, a, b, e⟩, ⟨_, _, a', b', e'⟩ => by
    have c := c.2.2.2.2.2; cases Ms.one h r L' _ _ _ _ c a a'; rw [e, e', b.one c.hd b']
/-- the extractor names one table -/
theorem DecW.one (h : P.OK ε) {r T o G G'} (c : P.Chain ε r L) (a : P.DecW r L T o G) (b : P.DecW r L T o G') : G = G' := by
  obtain ⟨_, a, p⟩ := a; obtain ⟨_, b, q⟩ := b; cases Ms.one h r L _ _ _ _ c a b; exact p.one c.hd q
section
variable {Ψ : Finset (Fin L.n) → Prop} (h : P.Lv ε L) (an : ∀ I J, I ⊆ J → Ψ J → Ψ I)
include h an
theorem lvwK : ∀ n u A c l, P.DeadK L Ψ n u A c → Safe ε (fun o => P.DeadK L Ψ 0 (fun x => (u x).map (folds o.1)) (fun i => folds o.1 (A i)) o.2.1) (sr P.dE P.ch n c l)
  | 0, u, A, c, l, x => by simpa only [sr, Safe, show folds ([] : List K) = id from rfl, Option.map_id, id] using x
  | n + 1, u, A, c, l, x => fun e => by
    obtain ⟨J, p1, p2⟩ := list h.1 h.2.2.1 (2 ^ (n + 1)) u
    have w := pow_succ 2 n
    refine safe_chal h.2.2.2.2 (fun y => ¬ P.DeadK L Ψ n (fun x => (u x).map (fold y)) (fun i => fold y (A i)) (nx c (P.dE e 0) (P.dE e 1) y)) ?_ fun y z =>
      (lvwK n _ _ _ _ (not_not.1 z)).bind fun o b => by simpa only [Safe, Option.map_map, Function.comp_def, ← folds_cons] using b
    rw [add_div, mul_div_assoc]
    refine le_trans (pr_or fun y b => or_iff_not_imp_left.2 fun g => ?_) (add_le_add (par h.1 h.2.2.2.1 h.2.1.1 (2 * ·) (2 * · + 1) 1 (N := 2 ^ n) (N' := 2 ^ (n + 1)) (fun _ _ => by omega) (fun i _ => ⟨i / 2, by omega, by omega⟩) u)
      (pr_fin {f ∈ J | ¬ Ψ (ag P.pK L.n L.k _ u f)} (by positivity) ((card_filter_le _ _).trans p1) fun f m => nx_pr (c := c) (l := []) (p := 0) (t := fun y => ∑ i ∈ range (2 ^ L.m), ip n (fold y (A i)) (fold y (f · i))) (Deg.sum _ fun _ _ => ip_deg _ _ _)
        (by simpa only [ip_succ, sum_add_distrib, pdot_zero, zero_add] using mt (x f ((p2 f).1 (mem_filter.1 m).1)) (mem_filter.1 m).2) (P.dE e 0) (P.dE e 1)))
    simp only [DeadK, not_forall] at b; obtain ⟨f, s, b, k⟩ := b
    simp only [one_mul] at g
    obtain ⟨f', s', sb, t⟩ := not_not.1 fun z => g ⟨f, s, z⟩
    exact ⟨f', mem_filter.2 ⟨(p2 _).2 s', mt (an _ _ sb) k⟩, by rw [pdot_zero, zero_add]; exact b.trans (sum_congr rfl fun i _ => sum_congr rfl fun ρ m => congrArg _ (t _ (mem_range.1 m) i))⟩
theorem fewK {u : Tab S} {rs A c f} (x : P.DeadK L Ψ 0 (fun x => ((u x).map L.dec).map (folds rs)) A c) (s : Sup L.k f) (e : c = ip L.m (A · 0) f) (a : L.a ≤ #(P.pts L u rs f)) : Ψ (P.pts L u rs f) :=
  (fun sb => an _ _ sb (x (fun ρ => if ρ = 0 then f else 0) ⟨fun ρ i o => by beta_reduce; split; exacts [s i (o.resolve_left (by omega)), rfl], a.trans (card_le_card sb)⟩ (by simpa [ip] using e))) fun y m => by
    obtain ⟨c, a, b⟩ := (mem_filter.1 m).2
    exact mem_filter.2 ⟨mem_univ _, _, congrArg (fun z => Option.map _ (Option.map _ z)) a, fun ρ v => by cases Nat.lt_one_iff.1 v; exact (ev_ip h s _).symm.trans (sub_eq_zero.1 b).symm⟩
end
theorem opwK_safe (h : P.OK ε) : ∀ r (L : Lw K Cell S) {T l A c} {u : Tab S} {Ψ : Finset (Fin L.n) → Prop}, (∀ I J, I ⊆ J → Ψ J → Ψ I) → P.Chain ε r L → T.length = l → P.DeadK L Ψ L.R (fun x => (u x).map L.dec) A c →
    (P.opwK r L l A c).Safe ε (fun U o => ∃ f, P.Ms U o.2.1 o.2.2 r (l + 1) o.1.tail f ∧ L.a ≤ #(P.pts L u (o.1.headD []) f) ∧ Ψ (P.pts L u (o.1.headD []) f)) (T ++ [u])
  | [], L, T, l, A, c, u, Ψ, an, ⟨a, q, k, m⟩, hT, x => (lvwK a an _ _ _ _ _ x).andThen fun o x u' => (safe_andThen _ _).2 (pin h (T := T ++ [u] ++ [u']) (l := l + 1) (u := u') (by simp [← hT]) fun s b g => by
      obtain ⟨f, f1, f2⟩ := b g; rw [← m] at f2
      by_cases v : P.Fit u' s g f ∧ L.a ≤ #(P.pts L u o.1 f) ∧ Ψ (P.pts L u o.1 f)
      · exact ask_true h.e0 fun _ _ => (IOP.safe_bind ..).2 (IOP.safe_of_true h.e0 _ fun U _ ⟨_, t⟩ => ⟨f, ⟨f1, by simpa [← t, ← hT] using v.1⟩, v.2⟩)
      have no := fun A c z => (IOP.safe_bind (Φ := fun U (o : P.Ow) => ∃ f, P.Ms U o.2.1 o.2.2 [] (l + 1) o.1.tail f ∧ L.a ≤ #(P.pts L u (o.1.headD []) f) ∧ Ψ (P.pts L u (o.1.headD []) f)) _ (fun _ => .ret ([o.1], s, g)) _).2
        (IOP.Safe.mono le_rfl (fun _ _ _ z => z.elim) (f2 A c z))
      by_cases ft : P.Fit u' s g f; swap; exact ask_true h.e0 fun _ _ => no _ _ fun z => (ft z).elim
      refine ask_safe q (u := u) (by simp [← hT]) (o.2.1 - ip L.m (fun i => mle o.1 (A i)) f) (fun x c => mle o.1 (L.dec c) - ip L.m (xw (P.pK x)) f)
        (or_iff_not_imp_left.2 fun z => not_le.1 fun y => v ⟨ft, y, fewK a an x (k ▸ f1) (sub_eq_zero.1 (not_not.1 z)) y⟩) fun w cs n => no _ _ fun _ e => n ?_
      simp only [ip, add_mul _ (∑ _, _), sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
      simp only [ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e)
  | L' :: r, L, T, l, A, c, u, Ψ, an, ⟨a, ⟨μ, μ0, hq, hd⟩, k, m, dr, ch⟩, hT, x => (lvwK a an _ _ _ _ _ x).andThen fun o x u' => by
    obtain ⟨J0, p0, p2⟩ := list ch.hd.1 ch.hd.2.2.1 (2 ^ L'.R) fun x => (u' x).map L'.dec
    let fl := fun (f : ℕ → ℕ → K) i => f (i % 2 ^ L'.R) (i / 2 ^ L'.R)
    obtain ⟨J, p1, p3⟩ : ∃ J : Finset (ℕ → ℕ → K), #J ≤ L'.L ∧ ∀ g, g ∈ J ↔ g ∈ J0 ∧ ¬ (L.a ≤ #(P.pts L u o.1 (fl g)) ∧ Ψ (P.pts L u o.1 (fl g))) := ⟨J0.filter _, (card_filter_le _ _).trans p0, fun _ => mem_filter⟩
    have s : ∀ g ∈ J, Sup L.k (fl g) := fun g v i t => ((p2 g).1 ((p3 g).1 v).1).1 _ _ (.inr ((Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm, ← k])))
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
      exact ⟨P.pts L u o.1 (fl g), not_le.1 fun y => ((p3 g).1 v).2 ⟨y, fewK a an x (s g v) e y⟩, fun g' v' _ t x c b d => mem_filter.2 ⟨mem_univ _, c, b, by rwa [show fl g = fl g' from by_contra fun j => n ⟨g, v, g', v', j, e'.symm.trans t⟩]⟩⟩
    refine (safe_andThen _ _).2 (safe_chal hd (fun w => ∃ cs : Fin L.t → S, (∀ j, u (L.ps w.1 j) = some (cs j)) ∧ ∃ g ∈ J, G g w.1 cs w.2 = 0) ((pr_prod2 (by positivity) fun w b => ?_).trans (add_le_add (hq I hI) le_rfl))
      fun w b => readF_safe _ _ _ fun cs t => (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl ?_ (opwK_safe h r L' (Ψ := fun I => ∃ g, I ⊆ ag P.pK L'.n L'.k (2 ^ L'.R) (fun x => (u' x).map L'.dec) g ∧ g ∈ J0 ∧ g ∉ J)
        (fun _ _ s ⟨g, t, v⟩ => ⟨g, s.trans t, v⟩) ch (by simp [hT]) fun g v e => ⟨g, Subset.rfl, (p2 g).2 v, fun j => b ⟨cs, by simpa [← hT] using t, g, j, ?_⟩⟩)))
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
    · rintro _ q ⟨U, rfl⟩ ⟨f, f1, f2, g, g1, g2, g3⟩
      exact ⟨fl g, ⟨f, g, f1, by rw [show (T ++ [u] ++ [u'] ++ U).getD (l + 1) (fun _ => none) = u' by simp [← hT]]; exact ⟨(p2 g).1 g2, f2, g1⟩, rfl⟩, not_not.1 fun z => g3 ((p3 g).2 ⟨g2, z⟩)⟩
    · have : ∀ B : ℕ → K, ∑ i ∈ range (2 ^ L'.m), ip L'.R (fun ρ => B (ρ + 2 ^ L'.R * i)) (g · i) = ip L.m B (fl g) := fun B => by
        rw [m, ip, pow_add, sum_split]; exact sum_congr rfl fun i _ => sum_congr rfl fun ρ v => by simp only [fl, dm (mem_range.1 v)]
      rw [this fun i => mle o.1 (A i) + w.2 * xw z i + ∑ j : Fin L.t, w.2 ^ (j.1 + 2) * xw (P.pK (L.ps w.1 j)) i] at e
      simp only [ip, add_mul, sum_add_distrib, sum_mul, mul_assoc] at e; rw [sum_comm] at e
      simp only [G, E, ip, mul_sub, sum_sub_distrib, mul_sum]; linear_combination e
/-- The knowledge theorem for plain shapes with any number of levels: the extractor's table lies over the small field and satisfies the relation -/
theorem knowW (h : P.OK ε) {r δ nb fr} (ch : P.Chain ε r L) (sz : L.R ≤ 8 ∧ L.m = 8 - L.R + nb) (d0 : 0 ≤ δ) (l : L.L * δ ≤ ε) (φ : K →+* K) (a : ∀ x, φ (ι x) = ι x) (b : ∀ s ρ, φ (L.dec s ρ) = L.dec s ρ)
    {Rel : Msg → (ℕ → K) → Prop} (hf : ∀ x W, (∀ y, φ (W y) = W y) → ¬ Rel x W → Safe δ (fun o => o.2.1 ≠ ip (nb + 8) o.1 W) (fr x)) :
    (P.VWK r L fr).Safe ε (fun T o => ∃ f, P.DecW r L T o.2 f ∧ (∀ y, φ (wd (8 - L.R) f y) = wd (8 - L.R) f y) ∧ Rel o.1 (wd (8 - L.R) f)) [] := fun x => by
  refine coin0 h.e0 fun _ u => ?_
  have v := ch.hd
  have fx : ∀ f, Cand P.pK L.n L.k L.a (2 ^ L.R) (fun y => (u y).map L.dec) f → ∀ ρ j, φ (f ρ j) = f ρ j := fun f c ρ j => by
    by_cases z : 2 ^ L.R ≤ ρ ∨ L.k ≤ j; rw [c.1 _ _ z, map_zero]
    refine same v.1 (f := fun j => φ (f ρ j)) (v.2.1.1.trans c.2) (fun x m => ?_) j (by omega)
    obtain ⟨_, e, t⟩ := (mem_filter.1 m).2; obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [t ρ (by omega), ← b, ← t ρ (by omega), ← eval_map_apply, cmb_map, pK, a, cmb_ev]; simp only [mul_comm]
  obtain ⟨J, p1, p2⟩ := list v.1 v.2.2.1 (2 ^ L.R) fun y => (u y).map L.dec
  refine (OracleLayers.safe_le ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((card_filter_le _ _).trans p1)) d0).trans l) (OracleLayers.safe_all {f ∈ J | ¬ Rel x (wd (8 - L.R) f)} fun f m =>
    hf x _ (fun _ => fx f ((p2 f).1 (mem_filter.1 m).1) _ _) (mem_filter.1 m).2)).andThen fun o y => (IOP.safe_bind ..).2 (IOP.Safe.mono le_rfl ?_
    (opwK_safe h r L (T := []) (Ψ := fun I => ∃ f, I ⊆ ag P.pK L.n L.k (2 ^ L.R) (fun y => (u y).map L.dec) f ∧ f ∈ J ∧ Rel x (wd (8 - L.R) f)) (fun _ _ s ⟨f, t, v⟩ => ⟨f, s.trans t, v⟩) ch rfl fun f m e =>
      ⟨f, Subset.rfl, (p2 f).2 m, by_contra fun n => y f (mem_filter.2 ⟨(p2 f).2 m, n⟩) (e.trans (sz.2 ▸ (ip_wd (Nat.sub_add_cancel sz.1) nb _ f).symm))⟩))
  rintro _ k ⟨_, rfl⟩ ⟨g, g1, g2, f, s, m, t⟩
  exact ⟨f, ⟨g, g1, (p2 f).1 m, g2, s⟩, fun _ => fx f ((p2 f).1 m) _ _, t⟩
#print axioms knowW
#print axioms DecW.one
#print axioms VW_eq
end Pn
end RecursiveVerifier
