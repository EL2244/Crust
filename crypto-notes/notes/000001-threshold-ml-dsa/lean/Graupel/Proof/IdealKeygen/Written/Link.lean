import Common.Tools.Given
import Graupel.Proof.IdealKeygen.Opened.Outer
import Graupel.Proof.IdealKeygen.Written.Lift
open Common.Hop Graupel.Proof.Text
/-! # Graupel after the ideal key generation: from the game on one coin to the PRF's game with random functions -/
noncomputable section
namespace Graupel.IdealKeygen.Written
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Out
open Common (avg avg_pure lazy_map via_sample)
open Graupel.Proof.Text (via_twice map_twice map_then then_map then_assoc pure_then lazy_of_fixed fixed_sample)
open Graupel.Tamper (Short mm)
open Graupel.Tamper.Release (Opens entries)
open Graupel.Tamper.Release.Top (Noted hosted ended begun entries_ok)
open Graupel.IdealKeygen.Top (choosing choosing_onto picked kept play_kept)
open Graupel.IdealKeygen.Seeding (shown Now)
open Graupel.Release (Entry)
open Graupel.Release.Up (judge)
open scoped ENNReal
variable {Ω : Type} (coin : Coin Ω) {E : Evaluator} {F : Primitives E} {T N : ℕ} (C : Finset Party) (count : Count)
attribute [local irreducible] Short

/-! ## From the coin to uniform seeds -/
/-- The game on uniform and independent seeds. -/
def plain (B : IdealKeygen.Adversary F T N) : Prog Cell Cell.Ans Prop :=
  sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun t => onSeeds C count ρ t B
theorem mean_given (φ : Key → Ω → ℝ≥0∞) :
    mean coin.law (fun ω => φ (coin.rho ω) ω) = mean (coin.law.map coin.rho) fun ρ => mean (coin.given ρ) (φ ρ) := by
  have one (ρ) : coin.law.map coin.rho ρ * mean (coin.given ρ) (φ ρ) = ∑' ω, if ρ = coin.rho ω then coin.law ω * φ ρ ω else 0 := by
    refine Eq.trans ?_ ((mul_mean_given coin.law (coin.rho · = ρ) (φ ρ)).trans (tsum_congr fun ω => ?_))
    · exact congrArg (· * _) ((PMF.toOuterMeasure_apply_singleton ..).symm.trans (PMF.toOuterMeasure_map_apply ..))
    · by_cases h : coin.rho ω = ρ
      · simp [h]
      · simp [h, Ne.symm h]
  refine Eq.symm ((tsum_congr one).trans (ENNReal.tsum_comm.trans (tsum_congr fun ω => ?_)))
  exact (tsum_eq_single (coin.rho ω) fun ρ n => if_neg n).trans (if_pos rfl)
theorem later (A : Adversary F T N Ω) (ρ t) : lazy Cell.dist (onSeeds C count ρ t (recoined coin F T N A)) (fun _ => none) True =
    mean (coin.given ρ) fun ω => lazy Cell.dist (onSeeds C count ρ t (shown (coin.seed ω) fun y => A (ω, y))) (fun _ => none) True := by
  refine Eq.trans ?_ (show lazy Cell.dist (sample (coin.given ρ) >>= fun ω => onSeeds C count ρ t (shown (coin.seed ω) fun y => A (ω, y)))
    (fun _ => none) True = _ from PMF.bind_apply ..)
  suffices e : ∀ g, fixed g (onSeeds C count ρ t (recoined coin F T N A)) =
      fixed g (sample (coin.given ρ) >>= fun ω => onSeeds C count ρ t (shown (coin.seed ω) fun y => A (ω, y))) from
    le_antisymm (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).le) (Witness.lazy_le_lazy _ _ _ _ fun g => (congrArg (· True) (e g)).ge)
  intro g
  refine Eq.trans ?_ (show (coin.given ρ).bind (fun ω => fixed g (onSeeds C count ρ t (shown (coin.seed ω) fun y => A (ω, y)))) = _ from rfl)
  iterate 9 refine Eq.trans (congrArg (PMF.bind _) (funext fun _ => ?_)) (PMF.bind_comm ..)
  rfl
theorem forge_le_plain (blind : Blind E) (A : Adversary F T N Ω) : forge coin F T N C count A ≤
    coin.distance + (lazy Cell.dist (plain C count (recoined coin F T N A)) (fun _ => none) True).toReal := by
  let W (ρ s) (B : IdealKeygen.Adversary F T N) := lazy Cell.dist (onSeeds C count ρ s B) (fun _ => none) True
  have left : forge coin F T N C count A = (mean coin.law fun ω => W (coin.rho ω) (coin.seed ω) fun y => A (ω, y)).toReal :=
    congrArg ENNReal.toReal ((congrArg (· True) (law_random ..)).trans (PMF.bind_apply ..))
  have right : lazy Cell.dist (plain C count (recoined coin F T N A)) (fun _ => none) True =
      mean (unif Key) fun ρ => mean (coin.given ρ) fun ω => W ρ (coin.seed ω) fun y => A (ω, y) := by
    refine (PMF.bind_apply ..).trans (tsum_congr fun ρ => congrArg _ ((PMF.bind_apply ..).trans ?_))
    refine (tsum_congr fun t => congrArg _ ((later coin C count A ρ t).trans (congrArg _ (funext fun ω =>
      (seeds_eq blind (coin.seed ω) t C count ρ _).symm)))).trans ?_
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [left, right, mean_given coin fun ρ ω => W ρ (coin.seed ω) fun y => A (ω, y), add_comm]
  exact sub_le_iff_le_add'.1 (le_of_abs_le (abs_mean_sub_le _ _ fun ρ => mean_le _ fun _ _ => PMF.coe_le_one ..))

/-! ## The hosts -/
abbrev host := hosting F T N cell fun p x (u : Unit) => (·, u) <$> route F C cell Out.tabled p x
/-- The states of the game and of the host, whose record is no longer. -/
def Same (s : Now F T N) (t : Option Unit × Noted F T N Unit) : Prop :=
  t.1.isNone = s.1 ∧ t.2.2.1.2 = (s.2.1.2.2, ()) ∧ t.2.2.1.1.ok = s.2.1.2.1.ok ∧ (t.2.2.2 ⊆ s.2.2 ∧ (count = .released → t.2.2.2 = s.2.2)) ∧
  (s.1 = false → s.2.1.1 = false ∧ t.2.2.2 = []) ∧
    if s.2.1.1 then t.2.1 = some (decide (Short s.2.1.2.1)) else t.2.1 = none ∧ t.2.2.1.1 = s.2.1.2.1
theorem entries_le {κ κ' : Keys} (ok : κ'.ok = κ.ok) (c x r) : entries F T N Opens κ' c x r ⊆ entries F T N count.test κ c x r := by
  rw [entries_ok F T N ok]
  cases count
  exacts [entries_sub F T N _ _ _ _ _, entries_sub F T N _ _ _ _ _, List.Subset.refl _]
/-- Both hosts give one reply from one draw, and their states stay related. -/
def Coupled (g : (c : Cell) → c.Ans) (x : Call F T N) (s : Now F T N) (t : Option Unit × Noted F T N Unit) : Prop :=
  ∃ (γ : Type) (μ : PMF γ) (r : γ → Reply F T N x) (s' : γ → Now F T N) (t' : γ → Option Unit × Noted F T N Unit),
    fixed g (answer F T N C count x s) = μ.map (fun y => (r y, s' y)) ∧
    fixed g (picked F T N C (host C) x t) = μ.map (fun y => (r y, t' y)) ∧ ∀ y, Same count (s' y) (t' y)
theorem coupled (g x) (s : Now F T N) (t) (e : Same count s t) : Coupled C count g x s t := by
  have same : primitives F C = fun p x (u : Unit) => (·, u) <$> route F C cell Out.tabled p x :=
    funext fun p => funext fun x => funext fun u => primitives_eq F C p x u
  obtain ⟨b₁, ⟨b, κ, s⟩, n⟩ := s; obtain ⟨b₀, b', ⟨κ', u₁⟩, n'⟩ := t; obtain ⟨e₀, e₁, ok, sub, early, e⟩ := e
  dsimp only at e₀ e₁ ok sub early e
  subst e₁ e₀
  have still {x : Call F T N} (r : Reply F T N x) (a : answer F T N C count x (b₀.isNone, (b, κ, s), n) = pure (r, b₀.isNone, (b, κ, s), n))
      (a' : picked F T N C (host C) x (b₀, b', (κ', s, ()), n') = pure (r, b₀, b', (κ', s, ()), n')) :
      Coupled C count g x (b₀.isNone, (b, κ, s), n) (b₀, b', (κ', s, ()), n') :=
    ⟨Unit, .pure (), fun _ => r, fun _ => (b₀.isNone, (b, κ, s), n), fun _ => (b₀, b', (κ', s, ()), n'),
      (congrArg (fixed g) a).trans (PMF.pure_map (fun _ => (r, b₀.isNone, (b, κ, s), n)) ()).symm,
      (congrArg (fixed g) a').trans (PMF.pure_map (fun _ => (r, b₀, b', (κ', s, ()), n')) ()).symm, fun _ => ⟨rfl, rfl, ok, sub, early, e⟩⟩
  have some' : b'.isSome = b := by
    cases b
    exacts [congrArg Option.isSome (show b' = none ∧ κ' = κ from e).1, congrArg Option.isSome (show b' = some (decide (Short κ)) from e)]
  rcases x with (x | d) | c
  · by_cases u : b₀.isNone ∧ b ∨ x.isOracle
    · refine ⟨_, fixed g (host C x (s, ())), (·.1), fun y => (b₀.isNone, (b, κ, y.2.1), entries F T N count.test κ s x y.1 ++ n),
        fun y => (b₀, b', (κ', y.2), entries F T N Opens κ' s x y.1 ++ n'), ?_, ?_, fun y => ⟨rfl, rfl, ok, ⟨List.append_subset.2
          ⟨fun _ m => List.mem_append_left _ (entries_le count ok _ _ _ m), fun _ m => List.mem_append_right _ (sub.1 m)⟩, fun z => ?_⟩,
          fun z => ⟨(early z).1, ?_⟩, e⟩⟩
      · exact (congrArg (fixed g) (if_pos u)).trans ((fixed_map ..).trans (congrArg (fun p => PMF.map _ (fixed g (hosting F T N ora p x _))) same))
      · exact (congrArg (fixed g) ((if_pos (u.imp_left (·.1))).trans ((congrArg (_ <$> ·)
          (if_pos (u.imp_left fun v => some'.trans v.2))).trans (map_twice ..)))).trans (fixed_map ..)
      · subst z
        exact congrArg₂ (· ++ ·) (congrFun (congrFun (congrFun (entries_ok F T N ok) s) x) y.1) (sub.2 rfl)
      · obtain ⟨-, rfl⟩ := early z
        rcases x with _ | _ | _ | _
        · rfl
        all_goals exact (u.elim (fun v => Bool.false_ne_true (z.symm.trans v.1)) Bool.false_ne_true).elim
    · by_cases v : b₀.isNone ∨ x.isOracle
      · exact still (Tamper.refusal F T N x) (if_neg u) ((if_pos v).trans (congrArg (_ <$> ·)
          (if_neg fun w => u (v.elim (fun v => w.imp_left fun w => ⟨v, some'.symm.trans w⟩) .inr))))
      · exact still (Tamper.refusal F T N x) (if_neg u) (if_neg v)
  · cases b₀
    swap; · exact still () rfl rfl
    cases b
    · obtain ⟨rfl, rfl⟩ : b' = none ∧ κ' = κ := e
      exact ⟨Unit, .pure (), fun _ => (), fun _ => (true, (true, d.moved κ', d.config F T N C κ' s), n),
        fun _ => (none, some (decide (Short (d.moved κ'))), (κ', d.config F T N C κ' s, ()), n'), by rw [PMF.pure_map]; rfl,
        by rw [PMF.pure_map]; rfl, fun _ => ⟨rfl, rfl, rfl, sub, nofun, (if_pos rfl).mpr rfl⟩⟩
    · obtain rfl : b' = some (decide (Short κ)) := e
      exact still () rfl rfl
  · cases b₀
    · exact still none rfl rfl
    obtain ⟨rfl, rfl⟩ : b = false ∧ n' = [] := early rfl
    obtain ⟨rfl, rfl⟩ : b' = none ∧ κ' = κ := e
    exact ⟨_, c.draw κ', fun k => some (bodies k), fun k => (true, (false, k, fillConfig F T N (bodies k) s), []),
      fun k => (none, none, (k, fillConfig F T N (bodies k) s, ()), []),
      (fixed_ora ..).trans ((fixed_map ..).trans (congrArg _ (fixed_sample ..))), (fixed_map ..).trans (congrArg _ (fixed_sample ..)),
      fun _ => ⟨rfl, rfl, rfl, ⟨List.Subset.refl _, fun _ => rfl⟩, nofun, (if_neg nofun).mpr ⟨rfl, rfl⟩⟩⟩
/-- The last step of the game. -/
def last (f : Forgery types) (s : Now F T N) : Prog Cell Cell.Ans Bool :=
  (fun b : Prop => decide (s.2.1.1 ∧ Short s.2.1.2.1 ∧ b)) <$> (count.goal F T N s.2.2 f s.2.1.2.2).via ora
theorem plain_eq (B : IdealKeygen.Adversary F T N) : lazy Cell.dist (plain C count B) (fun _ => none) True = lazy Cell.dist
    (Hop.play ((fun y => (y.1, false, (false, y.2), [])) <$> (opening F T N C).via ora) (answer F T N C count) (last count) B) (fun _ => none) true := by
  have one (p : PMF Prop) : p True = p.map (fun b => decide b) true := by
    rw [map_true]
    refine Eq.symm ((tsum_eq_single True fun b n => ?_).trans (by simp [indB]))
    simp [indB, show ¬ b from fun h => n (eq_true h)]
  rw [one, ← lazy_map]
  refine congrArg (lazy _ · _ true) ?_
  have keys : keyGen = sample (unif Key) >>= fun ρ => sample (unif Key) >>= fun t => keysAt ρ t := rfl
  simp only [plain, onSeeds, onKeys, rest, last, Hop.play, opening, Tamper.opening, Tamper.dealer, keys, Hop.via_map, Hop.via_bind, via_sample,
    Hop.via_pure, then_map, map_then, map_twice, then_assoc, pure_then]
  iterate 6 refine bind_congr fun _ => ?_
  exact congrArg (· <$> _) (funext fun _ => by congr)
theorem first_same (g) (G : _ → ℝ≥0∞) (G' : _ → ℝ≥0∞) : ∃ (μ : PMF (Given E × Keys × Conf F T N)),
    avg (fixed g ((fun y => (y.1, false, (false, y.2), ([] : List Entry))) <$> (opening F T N C).via ora)) G =
      avg μ (fun y => G (hide y.1, false, (false, y.2), [])) ∧
    avg (fixed g (IdealKeygen.Top.shown F T N C cell ())) G' = avg μ fun y => G' (hide y.1, some (), none, (y.2.1, y.2.2, ()), []) := by
  refine ⟨fixed g ((Tamper.opening F T N C).via cell), ?_, ?_⟩
  · rw [opening, Hop.via_map, fixed_map, fixed_map, avg_map, avg_map]; rfl
  · rw [IdealKeygen.Top.shown, begun, fixed_map, fixed_map, avg_map, avg_map]; rfl
section
variable (l : Forgery types → Noted F T N Unit → Prog Cell Cell.Ans Bool) (B : IdealKeygen.Adversary F T N)
theorem start_same (y : Given E × Keys × Conf F T N) : Same count (false, (false, y.2), []) (some (), none, (y.2.1, y.2.2, ()), []) :=
  ⟨rfl, rfl, rfl, ⟨List.Subset.refl _, fun _ => rfl⟩, fun _ => ⟨rfl, rfl⟩, (if_neg nofun).mpr ⟨rfl, rfl⟩⟩
theorem link_le (ends : ∀ g a s t, Same count s t → fixed g (last count a s) true ≤ fixed g (l a t.2) true) :
    lazy Cell.dist (plain C count B) (fun _ => none) True ≤
      lazy Cell.dist (kept F T N C cell () (host C) B >>= fun y => l y.1 y.2) (fun _ => none) true := by
  rw [plain_eq, ← play_kept]
  refine lazy_of_fixed _ fun g => play_le g (Same count) (fun G G' le => ?_) (fun x s t G G' e le => ?_) (ends g) B
  · obtain ⟨μ, a, a'⟩ := first_same C g G G'
    exact a.trans_le ((avg_le_avg fun y _ => le _ _ _ (start_same count y)).trans_eq a'.symm)
  · obtain ⟨γ, μ, r, s', t', a, a', h⟩ := coupled C count g x s t e
    rw [a, a', avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ (h y)
theorem link_ge (ends : ∀ g a s t, Same count s t → fixed g (l a t.2) true ≤ fixed g (last count a s) true) :
    lazy Cell.dist (kept F T N C cell () (host C) B >>= fun y => l y.1 y.2) (fun _ => none) true ≤
      lazy Cell.dist (plain C count B) (fun _ => none) True := by
  rw [plain_eq, ← play_kept]
  refine lazy_of_fixed _ fun g => play_le g (fun t s => Same count s t) (fun G' G le => ?_) (fun x t s G' G e le => ?_)
    (fun a t s => ends g a s t) B
  · obtain ⟨μ, a, a'⟩ := first_same C g G G'
    exact a'.trans_le ((avg_le_avg fun y _ => le _ _ _ (start_same count y)).trans_eq a.symm)
  · obtain ⟨γ, μ, r, s', t', a, a', h⟩ := coupled C count g x s t e
    rw [a, a', avg_map, avg_map]; exact avg_le_avg fun y _ => le _ _ _ (h y)
end
/-- The last step reads the goal if the change passed, and it is lost otherwise. -/
theorem last_cases {s : Now F T N} {t} (e : Same count s t) (g a) : (t.2.1 = some true ∧ last count a s =
    (fun b : Prop => decide b) <$> (count.goal F T N s.2.2 a s.2.1.2.2).via ora) ∨
    (t.2.1 = none ∨ t.2.1 = some false) ∧ fixed g (last count a s) true = 0 := by
  have e := e.2.2.2.2.2
  by_cases ok : s.2.1.1 = true ∧ Short s.2.1.2.1
  · exact .inl ⟨((if_pos ok.1).mp e).trans (congrArg some (decide_eq_true ok.2)), congrArg (· <$> _)
      (funext fun b => decide_eq_decide.2 ⟨fun h => h.2.2, fun h => ⟨ok.1, ok.2, h⟩⟩)⟩
  refine .inr ⟨?_, ?_⟩
  · by_cases b : s.2.1.1 = true
    exacts [.inr (((if_pos b).mp e).trans (congrArg some (decide_eq_false fun h => ok ⟨b, h⟩))), .inl ((if_neg b).mp e).1]
  · rw [last, fixed_map, map_true]
    simp only [← and_assoc, ok, false_and, decide_false, indB, Bool.false_eq_true, if_false, avg_const]
/-- A shorter record excuses fewer messages. -/
theorem judge_le (g a) (s : Conf F T N) {l l' : List Entry} (sub : l ⊆ l') :
    fixed g (judge F T N cell a ((s, ()), l')) true ≤ fixed g (judge F T N cell a ((s, ()), l)) true := by
  have up {w y z c r} (h : Graupel.Release.Released F T N l w y z c r) : Graupel.Release.Released F T N l' w y z c r :=
    h.imp_right (.imp fun _ => .imp_right fun m => sub m)
  have form (l : List Entry) : judge F T N cell a ((s, ()), l) = (fun v : Prop => @decide (v ∧ ∀ y z, (model F T N).New s.log
      (Graupel.Release.Released F T N l s.log y z) true 4 a) (propDecidable _)) <$> ((model F T N).valid s.log 4 a).via cell :=
    (congrArg ((fun b : Prop => decide b) <$> ·) (Hop.via_map ..)).trans (mm ..)
  rw [form, form, fixed_map, fixed_map, map_true, map_true]
  refine avg_le_avg fun v _ => ?_
  have one {x y : Prop} (h : x → y) : indB (@decide x (propDecidable _)) ≤ indB (@decide y (propDecidable _)) := by
    by_cases u : x <;> simp [u, h, indB]
  refine one (.imp_right ?_)
  exact fun h y z k m ⟨r, own, enough, all, exact⟩ => h y z k m ⟨r, own, enough.trans (Finset.card_le_card fun c n =>
    Finset.mem_filter.2 ((Finset.mem_filter.1 n).imp_right (.imp_left up))), fun c n v => up (all c n v), exact⟩
/-- At the later counts, the game lies under that of Claim.Random. -/
theorem plain_le_late (late : count ≠ .opened) (B : IdealKeygen.Adversary F T N) : (lazy Cell.dist (plain C count B) (fun _ => none) True).toReal ≤
    (prf F false).chance fun _ => (toPrf F T N C).run B () := by
  rw [IdealKeygen.Top.prf_false]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (link_le C count (ended F T N (judge F T N cell) false) B fun g a s t e => ?_)
  rcases last_cases count e g a with ⟨u, v⟩ | ⟨-, v⟩
  swap; · exact v.trans_le zero_le
  have goal : count.goal F T N s.2.2 = Graupel.Release.goal F T N s.2.2 := by cases count; exacts [(late rfl).elim, rfl, rfl]
  rw [v, goal, ended, u, e.2.1]
  exact (judge_le g a _ e.2.2.2.1.1).trans_eq (congrArg (fixed g · true) (id_map _).symm)
theorem late_le_plain (B : IdealKeygen.Adversary F T N) : (prf F false).chance (fun _ => (toPrf F T N C).run B ()) ≤
    (lazy Cell.dist (plain C .released B) (fun _ => none) True).toReal := by
  rw [IdealKeygen.Top.prf_false]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (link_ge C .released (ended F T N (judge F T N cell) false) B fun g a s t e => ?_)
  rcases last_cases _ e g a with ⟨u, v⟩ | ⟨u | u, -⟩
  · rw [v, ended, u, e.2.1, e.2.2.2.1.2 rfl]
    exact (congrArg (fixed g · true) (id_map _)).le
  · rw [ended, u]; exact (PMF.pure_apply_of_ne false true nofun).trans_le zero_le
  · obtain ⟨_, _, t⟩ := t
    cases u
    exact (Tamper.Release.Top.ended_lost ..).trans_le zero_le
/-- The run with no record. -/
theorem kept_bare (B : IdealKeygen.Adversary F T N) :
    (fun r => (r.1, r.2.1, r.2.2.1)) <$> kept F T N C cell () (host C) B = Opened.Top.kept F T N C cell () (host C) B := by
  simp only [kept, Opened.Top.kept, begun, Tamper.Top.begun, map_then, then_map, map_twice]
  let φ (s : Noted F T N Unit) : Tamper.Top.Late F T N Unit := (s.1, s.2.1)
  refine congrArg _ (funext fun y => Eq.symm ((congrArg _ (serve_onto (H := picked F T N C (host C)) (fun s => (s.1, φ s.2))
    (choosing_onto _ _ φ (fun x s => ?_) (fun _ _ => rfl) fun _ _ => rfl) _ (some (), none, (y.2.1, y.2.2, ()), [])).symm).trans
      (map_twice ..)))
  dsimp only [φ]
  rcases x with x | d <;> simp only [hosted, Tamper.Top.hosted] <;> split_ifs <;> first | rfl | exact map_twice ..
/-- At the first online round, the game is the PRF's game with random functions for the reduction of Opened. -/
theorem plain_eq_opened (B : IdealKeygen.Adversary F T N) : (lazy Cell.dist (plain C .opened B) (fun _ => none) True).toReal =
    (prf F false).chance fun _ => (Opened.toPrf F T N C).run B () := by
  rw [Opened.Top.prf_false, Opened.Top.routed, ← kept_bare, map_then]
  let l (a) (s : Noted F T N Unit) := Tamper.Top.ended F T N (fun f g => verdict F T N .opened cell f g.1) false a (s.1, s.2.1)
  have same (g a s t) (e : Same (F := F) (T := T) (N := N) .opened s t) : fixed g (last .opened a s) true = fixed g (l a t.2) true := by
    obtain ⟨_, _, ⟨κ, c⟩, n⟩ := t
    obtain rfl : c = _ := e.2.1
    rcases last_cases _ e g a with ⟨u, v⟩ | ⟨u | u, v⟩ <;> cases u
    · exact congrArg (fixed g · true) (v.trans (id_map _).symm)
    · exact v.trans (PMF.pure_apply_of_ne false true nofun).symm
    · exact v.trans (Tamper.Top.ended_lost ..).symm
  exact congrArg _ (le_antisymm (link_le C .opened l B fun g a s t e => (same g a s t e).le)
    (link_ge C .opened l B fun g a s t e => (same g a s t e).ge))
end Graupel.IdealKeygen.Written
