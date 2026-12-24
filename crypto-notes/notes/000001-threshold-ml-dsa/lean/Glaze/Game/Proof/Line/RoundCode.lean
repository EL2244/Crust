import Glaze.Game.Proof.Line.RoundRead
/-! # The round as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open JointTest Heavy Spec Classical
open Finset hiding image
open Cost Cost.Val
open Cost.Ladder (size_log)
open Cost.Leak (ev_pair ev_eq)
open Cost.Nilas (lib)
open Cost.Short (sized_up ev_fst ev_ff ev_sf)
open Data (code)
open Cost.Nilas (ex_bind')
variable {E : Library} {v w : Val} {k k' : Cost.Code} {a b m m' n : ℕ} {ρ : Row} {Q : Type} {R : Q → Type} {J : Port Q R}

/-! ## The round on the entries of the cheaters -/
section
variable (x : Party ρ → Option Entry) (c : Chal) (h : ℕ)
def meansOf : ℕ := ∏ l, (x l).elim 1 fun y => massBy (slope ρ c (tilt ρ) y)
def twistOf (j : Fin 3) (l : Party ρ) : PMF (Option (Twist .spec)) := (x l).elim (some <$> twistBy) (turnedBy ρ c (side j) (lift ρ j))
def scoresOf (ω : Party ρ → Twist .spec) (l : Party ρ) : Prop × ℤ × ℤ :=
  (x l).elim (True, 0, 0) fun y => (y.InRange ρ (ω l) c, utmost ρ c 1 y (ω l), utmost ρ c (-1) y (ω l))
def edgeOf (ρ : Row) (j : Fin 3) : ℤ := if j = 1 then ρ.start + Row.window - 1 else ρ.start
def gapOf (T : Party ρ → Prop × ℤ × ℤ) (j : Fin 3) (v : ℤ) : ℤ := side j * (v - edgeOf ρ j) + if j = 1 then ∑ l, (T l).2.2 else ∑ l, (T l).2.1
def lastOf (j : Fin 3) (v : ℤ) (ω : Party ρ → Twist .spec) : PMF (Option (Drawn ρ)) := let T := scoresOf x c ω
  if (∀ l, (T l).1) ∧ 0 ≤ gapOf T j v then keepBy (lift ρ j * gapOf T j v * fix 700 unit / 2 ^ 60) (ω, v) else pure none
def drawOf (j : Fin 3) : PMF (Option (Drawn ρ)) := ((pointBy ρ j).map point).bind fun y => (scoresBy ρ h j).bind fun o => o.elim (pure none) fun n =>
  (allBy ρ.N (twistOf x c j)).bind fun o => o.elim (pure none) (lastOf x c j (y + n))
end
theorem draw_eq {A B G : Type} (p : PMF A) (q : PMF (Option ℤ)) (r : PMF (Option B)) (f : A → ℤ) (k : ℤ → B → PMF (Option G)) :
    (do let y ← OptionT.lift p; let n ← OptionT.mk q; let ω ← OptionT.mk r; OptionT.mk (k (f y + n) ω) : OptionT PMF G).run =
    (p.map f).bind fun y => q.bind fun o => o.elim (pure none) fun n => r.bind fun o => o.elim (pure none) (k (y + n)) := by
  rw [run_bind, PMF.bind_map]
  refine (PMF.bind_map ..).trans (congrArg (PMF.bind p) (funext fun y => ?_))
  refine (run_bind ..).trans (congrArg (PMF.bind q) (funext fun o => ?_))
  cases o with
  | none => rfl
  | some n => exact run_bind ..
theorem edge_eq (h : ℕ) (j : Fin 3) : (proposal ρ h j).edge ρ = edgeOf ρ j := by fin_cases j <;> rfl
theorem round_eq {C : Finset (Party ρ)} {e c h} (all : ∀ l ∈ C, ∃ y ∈ e l, Small ρ c y) :
    roundBy C e c h = (partBy ρ h (meansOf (cheats C e) c)).bind (drawOf (cheats C e) c h) := by
  have m : means C e c = meansOf (cheats C e) c := prod_congr rfl fun l _ => by unfold cheats; split_ifs <;> rfl
  have t (j : Fin 3) : (fun l => if l ∈ C then (e l).elim (pure none) (turnedBy ρ c (side j) (lift ρ j)) else some <$> twistBy) = twistOf (cheats C e) c j :=
    funext fun l => by
      unfold twistOf cheats; split_ifs with g
      · obtain ⟨y, hy, -⟩ := all l g; rw [show e l = some y from hy]; rfl
      · rfl
  have p (ω) : Provable C e ω c ↔ ∀ l, (scoresOf (cheats C e) c ω l).1 := forall_congr' fun l => by
    unfold scoresOf cheats; split_ifs with g
    · obtain ⟨y, hy, -⟩ := all l g; simp [show e l = some y from hy, g]
    · simp [g]
  have s (σ : ℤ) (ω : Party ρ → Twist .spec) (f : Prop × ℤ × ℤ → ℤ) (f0 : f (True, 0, 0) = 0)
      (f1 : ∀ y l, f (y.InRange ρ (ω l) c, utmost ρ c 1 y (ω l), utmost ρ c (-1) y (ω l)) = utmost ρ c σ y (ω l)) :
      ∑ l, f (scoresOf (cheats C e) c ω l) = ∑ l ∈ C, utmost ρ c σ ((e l).getD ⟨0, 0, 0, 0⟩) (ω l) := by
    rw [← sum_subset (subset_univ C) fun l _ g => by rw [scoresOf, cheats, if_neg g]; exact f0]
    refine sum_congr rfl fun l g => ?_
    obtain ⟨y, hy, -⟩ := all l g
    rw [scoresOf, cheats, if_pos g, show e l = some y from hy]; exact f1 y l
  have hx : ∀ l ∈ C, e l = some ((e l).getD ⟨0, 0, 0, 0⟩) := fun l g => by obtain ⟨y, hy, -⟩ := all l g; rw [show e l = some y from hy]; rfl
  have g (j : Fin 3) (v ω) : side j * (v - (proposal ρ h j).edge ρ) + (if side j = 1 then most C e ω c else -least C e ω c) =
      gapOf (scoresOf (cheats C e) c ω) j v := by
    rw [gapOf, s 1 ω (·.2.1) rfl fun _ _ => rfl, s (-1) ω (·.2.2) rfl fun _ _ => rfl, sum_utmost C e c hx (.inl rfl), sum_utmost C e c hx (.inr rfl)]
    rw [edge_eq]; fin_cases j <;> simp [side]
  rw [roundBy, if_pos all, m]
  refine congrArg _ (funext fun j => ?_)
  rw [drawOf, ← draw_eq]
  simp only [drawBy, t, lastOf, g, p, apply_ite OptionT.mk]

/-! ## Code -/
theorem mean_made (hρ : ρ ∈ rows) (law : MassNear) (mass : MassCode) (sl : SlopeCode) : Cost.Made (2 ^ 20 + 2 ^ 14 + 100) fun k => ∀ E c (o : Option Entry) u w,
    Fit c → chal c u → maybe (good ρ c) o w → Ev E (.pair u w) (o.elim 1 fun y => massBy (slope ρ c (tilt ρ) y)) (sized 800) k (2 ^ 32 + 2 ^ 30 + 100) := by
  have sl : Cost.Made (2 ^ 14) _ := sl ρ hρ
  have mass : Cost.Made (2 ^ 20) _ := mass
  have t := (rows_small ρ hρ).2.2
  have s : (tilt ρ).size ≤ 7 := Nat.size_le.2 (by omega)
  exact ⟨_, fun E c o u w f p q => (Ev.caseOption (fun o : Option Entry => o.elim 1 fun y => massBy (slope ρ c (tilt ρ) y)) (ev_snd q)
    ((ev_num 1 2).as fun _ z => sized_up (by norm_num) z) fun z =>
      (((ev_pair (ev_pair (ev_ff p) (ev_num (tilt ρ) 8 (by omega))) (ev_snd z.ok.1)).comp fun y g => sl.spec E c (tilt ρ) z.a y f z.ok.2 t g).comp
        fun y g => (⟨_, _, rfl, g.2, le_rfl⟩ : Ev E y _ (sized 720) .snd 1)).comp fun y g =>
          have le := (law ρ c 1 (tilt ρ) z.a ⟨hρ, f, .inl rfl, le_rfl, z.ok.2⟩).choose_spec.2.2.2.2
          mass.spec E _ y (g.1 ▸ Cost.Leak.held_lt (k := 643) (le.trans_lt (by norm_num))) le).le (by omega),
    Sized.out.trans (by norm_num [size_log] at s ⊢; omega)⟩
theorem means_made (hρ : ρ ∈ rows) (law : MassNear) (mass : MassCode) (sl : SlopeCode) : Cost.Made (2 ^ 20 + 2 ^ 14 + 300) fun k => ∀ E x c h w,
    Fit c → ready ρ (x, c, h) w → Ev E w (meansOf x c) (sized 16001) k (2 ^ 37) := by
  have n := (rows_small ρ hρ).1
  have s : ρ.N.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed ρ.N := ⟨⟩
  apply Exists.intro
  refine ⟨fun E x c h w f p => ?_, ?_⟩
  · let g (l : Party ρ) : ℕ := (x l).elim 1 fun y => massBy (slope ρ c (tilt ρ) y)
    have one := fun i : Cost.Held (sized (wd ρ.N) : Rep (Fin ρ.N)) =>
      have a : Ev E (.pair w i.w) x (table (maybe (good ρ c))) (.comp .fst .fst) 3 := ⟨_, _, rfl, p.1, le_rfl⟩
      ((⟨_, _, rfl, p.2.1, le_rfl⟩ : Ev E (.pair w i.w) c chal (.comp .fst (.comp .snd .fst)) 5).via
        (inferInstance : Ev E (.pair w i.w) (x i.a) (maybe (good ρ c)) _ _) fun u u' => (mean_made hρ law mass sl).spec E c (x i.a) u u' f).le
        (n := 2 ^ 32 + 2 ^ 30 + 200) (by simp only [wd_eq]; omega)
    refine (Ev.gather (f := g) (g := .op .mul) (k := 16001 * 800) (fun i s => s = num (∏ j ∈ range i, wide_tight g 1 j) ∧ (∏ j ∈ range i, wide_tight g 1 j).size ≤ 799 * i + 1)
      evFixedUpto one (ev_num 1 2) (fun _ u => ⟨u.1, by simp⟩) (fun i l s t u q => ?_) fun s u => ?_).le ?_
    · obtain ⟨rfl, q'⟩ := (sized_num (x := g ⟨i, l⟩)).1 q; obtain ⟨rfl, u⟩ := u
      have := size_mul (∏ j ∈ range i, wide_tight g 1 j) (g ⟨i, l⟩)
      exact ⟨_, _, rfl, by rw [prod_range_succ, wide_lt l]; exact ⟨rfl, by omega⟩, Nat.mul_le_mul (by simp only [Val.nat, fst]; omega) q'⟩
    · have e : ∏ j ∈ range ρ.N, wide_tight g 1 j = meansOf x c := by rw [prod_range]; exact prod_congr rfl fun i _ => wide_lt i.isLt
      rw [e] at u; exact sized_num.2 ⟨u.1, by have := u.2; omega⟩
    · have := Nat.mul_le_mul n (show 1 + (1 + (2 ^ 32 + 2 ^ 30 + 200) + 1) + 1 + 16001 * 800 + 1 + 2 * ρ.N.size + 17 ≤ 2 ^ 32 + 2 ^ 31 by omega)
      simp only [wd_eq]; omega
  · exact Sized.out.trans (by generalize ρ.N.size = j at s ⊢; norm_num [size_log]; omega)
theorem part_made (hρ : ρ ∈ rows) : Cost.Made 100 fun k => ∀ E (j : Fin 3), Ev E (num j) (side j, lift ρ j) (both (int 6) (sized 8)) k 100 := by
  have t := (rows_small ρ hρ).2.2
  have s : (tilt ρ).size ≤ 7 := Nat.size_le.2 (by omega)
  have : Fixed (tilt ρ) := ⟨⟩
  exact ⟨_, fun E j => have : Has (sized 3) j (num j) := ⟨⟨rfl, (Small.out j).trans (by decide +kernel)⟩⟩
    Ev.mono (r := both (sized _) (sized _)) (by unfold side lift; infer_instance)
      (fun _ q => ⟨sized_up (by decide +kernel) q.1, sized_up (by simp only [wd_eq]; omega) q.2⟩) (by norm_num [wd_eq, size_log] at s ⊢; omega),
    Sized.out.trans (by norm_num [size_log] at s ⊢; omega)⟩
theorem cheats_at (hρ : ρ ∈ rows) {c : Chal} (f : Fit c) (j : Fin 3) {y : Entry} (s : Small ρ c y) : Cheats ρ c (side j) (lift ρ j) y :=
  ⟨hρ, f, by unfold side; split_ifs <;> simp, by unfold lift; split_ifs <;> simp, s⟩
/-- On (what is ready, the part). -/
theorem twists_made (hρ : ρ ∈ rows) (turn : TurnedCode) (tw : TwistCode) : Cost.Made (2 ^ 24 + 2 ^ 16 + 1000) fun k => ∀ x c h w (j : Fin 3), Fit c →
    ready ρ (x, c, h) w → Plays (.pair w (num j)) (allBy ρ.N (twistOf x c j)) (maybe (table twist)) k 900000100000000000 := by
  have n := (rows_small ρ hρ).1
  have s : ρ.N.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed ρ.N := ⟨⟩
  have turn : Cost.Made (2 ^ 24) _ := turn ρ hρ
  have tw : Cost.Made (2 ^ 16) _ := tw
  apply Exists.intro
  refine ⟨fun x c h w j f p Q R J => ?_, ?_⟩
  · have one := fun i : Fin ρ.N =>
      have : Has (sized (wd ρ.N)) i (num i) := ⟨(index i le_rfl).ok⟩
      have a : Ev lib (.pair (.pair w (num j)) (num i)) x (table (maybe (good ρ c))) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1, le_rfl⟩
      (Ex.caseOption (J := J) (δ := 0) (fun o : Option Entry => sample (o.elim (some <$> twistBy) (turnedBy ρ c (side j) (lift ρ j))))
        (inferInstance : Ev lib (.pair (.pair w (num j)) (num i)) (x i) (maybe (good ρ c)) _ _)
        ((Ex.alike (alike_map _ _) (Cost.Leak.ex_map (f := some) (r' := maybe twist) (tw.spec _ Q R J) fun z => (ev_snd z.ok).tag 1 fun _ u => ⟨rfl, u⟩)).mono
          (fun _ _ => id) (n' := 45000000000001000) (by norm_num))
        fun z => (Ex.from (ev_pair (ev_pair (⟨_, _, rfl, p.2.1, le_rfl⟩ : Ev lib (.pair (.pair (.pair w (num j)) (num i)) z.w) c chal
            (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9) (evAfter (c' := .comp .snd (.comp .fst .fst)) ((part_made hρ).spec lib j) rfl)) (ev_snd z.ok.1))
          fun u q => turn.spec c _ _ z.a u (cheats_at hρ f j z.ok.2) q Q R J).mono (fun _ _ => id) (n' := 45000000000001000) (by norm_num)).mono
        (fun _ _ => id) (n' := 45000000000002000) (by simp only [wd_eq]; omega)
    refine (ex_all evFixedUpto one).mono (fun _ _ => id) ?_
    have := Nat.mul_le_mul n (show 45000000000002000 + 20 * ρ.N.size + 300 ≤ 45000000000003000 by omega)
    simp only [wd_eq]; omega
  · exact Sized.out.trans (by generalize ρ.N.size = j at s ⊢; norm_num [size_log]; omega)
theorem scores_made (hρ : ρ ∈ rows) (sc : ScoreCode) : Cost.Made (2 ^ 16 + 300) fun k => ∀ E x c h w (ω : Party ρ → Twist .spec) u, Fit c →
    ready ρ (x, c, h) w → table twist ω u → Ev E (.pair w u) (scoresOf x c ω) (table (both (sized 2) (both (int 2400) (int 2400)))) k (2 ^ 51) := by
  have n := (rows_small ρ hρ).1
  have s : ρ.N.size ≤ 5 := Nat.size_le.2 (by omega)
  have : Fixed ρ.N := ⟨⟩
  have sc : Cost.Made (2 ^ 16) _ := sc ρ hρ
  apply Exists.intro
  refine ⟨fun E x c h w ω u f p q => ?_, ?_⟩
  · have one := fun i : Cost.Held (sized (wd ρ.N) : Rep (Fin ρ.N)) =>
      have a : Ev E (.pair (.pair w u) i.w) x (table (maybe (good ρ c))) (.comp .fst (.comp .fst .fst)) 5 := ⟨_, _, rfl, p.1, le_rfl⟩
      (Ev.caseOption (fun o : Option Entry => o.elim (True, 0, 0) fun y => (y.InRange ρ (ω i.a) c, utmost ρ c 1 y (ω i.a), utmost ρ c (-1) y (ω i.a)))
        (r' := both (sized 2) (both (int 2400) (int 2400))) (inferInstance : Ev E (.pair (.pair w u) i.w) (x i.a) (maybe (good ρ c)) _ _)
        ((inferInstance : Ev E (.pair (.pair w u) i.w) (True, (0 : ℤ), (0 : ℤ)) (both (sized 2) (both (sized 3) (sized 3))) _ _).as
          fun _ g => ⟨g.1, sized_up (by norm_num) g.2.1, sized_up (by norm_num) g.2.2⟩) fun z =>
        have b : Ev E (.pair (.pair (.pair w u) i.w) z.w) ω (table twist) (.comp .snd (.comp .fst .fst)) 5 := ⟨_, _, rfl, q, le_rfl⟩
        (ev_pair (ev_pair (⟨_, _, rfl, p.2.1, le_rfl⟩ : Ev E (.pair (.pair (.pair w u) i.w) z.w) c chal (.comp .fst (.comp .snd (.comp .fst (.comp .fst .fst)))) 9)
          (ev_snd z.ok.1)) (b.op .get (k := 2 * wd ρ.N) (inferInstance : Ev E _ i.a (sized (wd ρ.N)) _ _) fun _ _ g g' => ⟨g'.1 ▸ g i.a, Nat.mul_le_mul_left 2 g'.2⟩)).comp fun y g => sc.spec E c z.a (ω i.a) y f z.ok.2 g).le
        (n := 2 ^ 46 + 200) (by simp only [wd_eq]; omega)
    refine ((evTable (f := scoresOf x c ω) (hn := ⟨evFixedUpto⟩) (s := fun _ => both (sized 2) (both (int 2400) (int 2400))) (h := one)).as (e' := scoresOf x c ω) fun _ g => g).le ?_
    have := Nat.mul_le_mul n (show 2 ^ 46 + 200 + 2 * ρ.N.size + 11 + 2 * ρ.N.size + 17 ≤ 2 ^ 46 + 300 by omega)
    simp only [wd_eq]; omega
  · exact Sized.out.trans (by generalize ρ.N.size = j at s ⊢; norm_num [size_log]; omega)
theorem edges_small (hρ : ρ ∈ rows) : (ρ.start + Row.window - 1).natAbs < 2 ^ 44 ∧ ρ.start.natAbs < 2 ^ 44 := by
  rw [Qty.start_eq hρ, Qty.window_eq]
  exact (by decide +kernel : ∀ ρ ∈ rows, (Qty.unitsAt (ρ.level / 100) Qty.lnHi + 2081966214290 - 1).natAbs < 2 ^ 44 ∧
    (Qty.unitsAt (ρ.level / 100) Qty.lnHi).natAbs < 2 ^ 44) ρ hρ
theorem unit_small : (fix 700 unit).natAbs < 2 ^ 701 := by
  have := Qty.unit_mem
  have a : 0 ≤ fix 700 unit := Int.floor_nonneg.2 (mul_nonneg (by positivity) (by linarith [this.1]))
  have b : fix 700 unit ≤ 2 ^ 700 := Int.floor_le_iff.2 (by push_cast; nlinarith [this.2, show (0 : ℝ) < 2 ^ 700 by positivity])
  omega
/-- On (the scores, the part, the sum): the test and the exponent. -/
theorem gap_made (hρ : ρ ∈ rows) : Cost.Made 4000 fun k => ∀ E (Z : (Party ρ → Prop × ℤ × ℤ) × Fin 3 × ℤ) w,
    both (table (both (sized 2) (both (int 2400) (int 2400)))) (both (sized 3) (int 100)) Z w →
    Ev E w ((∀ l, (Z.1 l).1) ∧ 0 ≤ gapOf Z.1 Z.2.1 Z.2.2, lift ρ Z.2.1 * gapOf Z.1 Z.2.1 Z.2.2 * fix 700 unit / 2 ^ 60) (both (sized 2) (int 3200)) k 10000000 := by
  have n := (rows_small ρ hρ).1
  have U (E v) : Up E v ρ.N 20 (.num ρ.N) 6 := ⟨_, _, rfl, ⟨rfl, n⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
  have : Sized (.num ρ.N) 6 := ⟨Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
  apply Exists.intro
  refine ⟨fun E Z w p => ?_, ?_⟩
  · have : Has _ Z w := ⟨p⟩
    have e₁ := (const_made (edges_small hρ).1).spec E; have e₂ := (const_made (edges_small hρ).2).spec E; have e₃ := (const_made unit_small).spec E
    have s := (⟨_, _, rfl, ⟨p.2.1.1, rfl⟩, le_rfl⟩ : Ev E w Z.2.1 (fun j u => u = num j ∧ j = Z.2.1) (.comp .fst .snd) 3).comp fun u q => q.1 ▸ (part_made hρ).spec E Z.2.1
    have s₁ := s.comp fun u q => (⟨_, _, rfl, q.1, le_rfl⟩ : Ev E u (side Z.2.1) (int 6) .fst 1)
    have s₂ := s.comp fun u q => (⟨_, _, rfl, q.2, le_rfl⟩ : Ev E u (lift ρ Z.2.1) (sized 8) .snd 1)
    have g : Ev E w (gapOf Z.1 Z.2.1 Z.2.2) (int 2420) _ 3000000 :=
      Ev.mono (r := sized _) (by unfold gapOf edgeOf; infer_instance) (fun _ => sized_up (by decide +kernel)) (by decide +kernel)
    have t := (inferInstance : Ev E w (∀ l, (Z.1 l).1) (sized 2) _ _)
    exact Ev.mono (r := both (sized _) (sized _)) inferInstance (fun _ q => ⟨q.1, sized_up (by decide +kernel) q.2⟩) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem twist_made : Cost.Made 2000 fun k => ∀ E (x : Twist .spec) w, twist x w → Ev E w x (sized 8000000) k 100000000 :=
  ⟨_, fun E x w p =>
    have a := (⟨_, _, rfl, p.1.1, le_rfl⟩ : Ev (α := Fin 257 → Fin 129 → Words) E w x.word (table pairs) (.comp .fst .fst) 3).encoded
    have b := (⟨_, _, rfl, p.1.2, le_rfl⟩ : Ev E w x.coins (table (table (sized 28))) (.comp .snd .fst) 3).encoded
    have d := (⟨_, _, rfl, p.2, le_rfl⟩ : Ev E w (x.shift, x.shift') shifts .snd 1).encoded
    ((codePair (h := a) (h' := codePair (h := b) (h' := d))).as fun _ q => ⟨q.1, q.2.trans (by decide +kernel)⟩).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance : Encodes twist 8000000 twist_made.code 100000000 := ⟨fun E z => twist_made.spec E z.a z.w z.ok⟩
theorem drawn_made (hρ : ρ ∈ rows) : Cost.Made 2500 fun k => ∀ E (ω : Party ρ → Twist .spec) (v : ℤ) u w, table twist ω u → int 100 v w →
    Ev E (.pair u w) ((ω, v) : Drawn ρ) (fun x w => w = code x) k (2 ^ 32) := by
  have n := (rows_small ρ hρ).1
  have U (E v) : Up E v ρ.N 20 (.num ρ.N) 6 := ⟨_, _, rfl, ⟨rfl, n⟩, Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
  have : Sized (.num ρ.N) 6 := ⟨Nat.succ_le_succ (Nat.size_le.2 (by omega))⟩
  exact ⟨_, fun E ω v u w p q => ((codePair (h := (ev_fst p).written (hn := U E _)) (h' := ev_snd q)).as fun _ g => g.1).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem ex_by {α : Type} {P : Prop} {p : Prog Q R α} {r : Rep α} {k'' : Cost.Code} {m'' : ℕ} (h : Ev lib v P (sized b) k m)
    (h' : P → Ex lib 0 J v p r k' m') (h'' : ¬ P → Ex lib 0 J v p r k'' m'') : Ex lib 0 J v p r (.ite k k' k'') (m + max m' m'' + 1) :=
  ⟨Sim.test h (fun _ _ e => (h' e).out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩) fun _ _ e => (h'' e).out.mono fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩⟩
theorem ex_eq {α : Type} {p p' : PMF α} {r : Rep α} (e : p = p') (h : Ex lib 0 J v (sample p') r k m) : Ex lib 0 J v (sample p) r k m := e ▸ h
theorem ex_none {α : Type} {r : Rep α} : Ex lib 0 J v (sample (pure none : PMF (Option α))) (maybe r) (.num 0) 1 :=
  Ex.alike (.sure _ _) (Ex.pure (h := ⟨_, _, rfl, rfl, le_rfl⟩))
theorem ex_then {α β : Type} {p : PMF (Option α)} {f : α → PMF (Option β)} {r : Rep α} {r' : Rep β} (h : Ex lib 0 J v (sample p) (maybe r) k m)
    (h' : ∀ u, ∀ z : Cost.Held r, Ex lib 0 J (.pair (.pair v u) z.w) (sample (f z.a)) (maybe r') k' m') :
    Ex lib 0 J v (sample (p.bind fun o => o.elim (pure none) f)) (maybe r') (.comp (orElse .snd k' (.num 0)) (.pair .id k)) (m + m' + 16) :=
  (Ex.alike (alike_bind _ _) (ex_bind' h fun o => Ex.caseOption (fun o : Option α => sample (o.elim (pure none) f)) (ev_snd o.ok) ex_none (h' _))).mono
    (fun _ _ => id) (by omega)
/-- On ((what is ready, the twists), the part, the sum). -/
theorem last_made' (hρ : ρ ∈ rows) (sc : ScoreCode) : Cost.Made (2 ^ 16 + 9000) fun k => ∀ x c h w (ω : Party ρ → Twist .spec) u (j : Fin 3) (v : ℤ) z, Fit c →
    ready ρ (x, c, h) w → table twist ω u → int 100 v z →
    Plays (.pair (.pair w u) (.pair (num j) z)) (lastOf x c j v ω) (maybe fun x w => w = code x) k (2 ^ 51 + 2 ^ 33) :=
  ⟨_, fun x c h w ω u j v z f p q q' Q R J =>
    have s : Ev lib (.pair (.pair w u) (.pair (num j) z)) (j, v) (both (sized 3) (int 100)) .snd 1 :=
      ⟨_, _, rfl, ⟨⟨rfl, (Small.out j).trans (by decide +kernel)⟩, q'⟩, le_rfl⟩
    have g := (ev_pair (evAfter (c' := .fst) ((scores_made hρ sc).spec lib x c h w ω u f p q) rfl) s).comp ((gap_made hρ).spec lib (scoresOf x c ω, j, v))
    (Ex.once (x := ()) (fun _ => sample (lastOf x c j v ω)) (g.as (r' := fun _ y => both (sized 2) (int 3200) _ y) fun _ y => y) fun y => ex_by
      (⟨_, _, rfl, y.ok.1, le_rfl⟩ : Ev lib _ _ (sized 2) (.comp .fst .snd) 3)
      (fun e => ex_eq (if_pos e) (Ex.from ((⟨_, _, rfl, y.ok.2, le_rfl⟩ : Ev lib _ _ (int 3200) (.comp .snd .snd) 3).two
        (evAfter (c' := .pair (.comp .snd (.comp .fst .fst)) (.comp .snd (.comp .snd .fst))) ((drawn_made hρ).spec lib ω v u z q q') rfl))
        fun _ ⟨a, b, e, ha, hb⟩ => e ▸ keep_made.spec _ _ _ _ 3200 a b ha hb Q R J)) fun e => ex_eq (if_neg e) ex_none).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- On (what is ready, the part). -/
theorem draw_made (hρ : ρ ∈ rows) (pt : PointCode) (ss : ScoresCode) (turn : TurnedCode) (tw : TwistCode) (sc : ScoreCode) :
    Cost.Made (2 ^ 24 + 2 ^ 22 + 2 ^ 19) fun k => ∀ x c h w (j : Fin 3), Fit c → ready ρ (x, c, h) w →
    Plays (.pair w (num j)) (drawOf x c h j) (maybe fun x w => w = code x) k 920000000000000000 :=
  have pt : Cost.Made (2 ^ 16) _ := pt ρ hρ
  have ss : Cost.Made (2 ^ 22 + 2 ^ 18) _ := ss ρ hρ
  ⟨_, fun x c h w j f p Q R J => (Ex.alike (alike_bind _ _) (ex_bind' ((pt.spec j Q R J).after (c' := .snd) rfl) fun y => ex_then
      ((ss.spec h p.2.2.2 j Q R J).after (v := .pair (.pair w (num j)) y.w) (c' := .pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .snd .fst)) (k := 11)
        (by rw [← p.2.2.1]; rfl))
      fun u n => ex_then (((twists_made hρ turn tw).spec x c h w j f p Q R J).after (c' := .comp .fst (.comp .fst .fst)) rfl) fun u' ω =>
        have : Has _ y.a y.w := ⟨y.ok⟩
        have s := (inferInstance : Ev lib (.pair (.pair (.pair (.pair (.pair (.pair w (num j)) y.w) u) n.w) u') ω.w) (y.a + n.a) (sized _) _ _)
        Ex.from ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib (.pair (.pair (.pair (.pair (.pair (.pair w (num j)) y.w) u) n.w) u') ω.w) ()
            (fun _ t => t = .pair w ω.w) (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) .snd) 13).two
          ((⟨_, _, rfl, rfl, le_rfl⟩ : Ev lib _ () (fun _ t => t = num j) (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11).two s))
          fun _ ⟨_, _, e, e₁, _, b, e₂, e₃, g⟩ => e ▸ e₁ ▸ e₂ ▸ e₃ ▸
            (last_made' hρ sc).spec x c h w ω.a ω.w j _ b f p ω.ok (sized_up (by decide +kernel) g) Q R J)).mono (fun _ _ => id) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
theorem maybe_code {α : Type} [Data α] : ∀ (o : Option α) w, maybe (fun x w => w = code x) o w → w = code o
  | none, _, h => h
  | some _, .pair _ _, h => congrArg₂ Val.pair h.1 h.2
  | some _, .num _, h => absurd h.1 (by simp [fst])
theorem roundCode (law : MassNear) (mass : MassCode) (sl : SlopeCode) (pa : PartCode) (pt : PointCode) (ss : ScoresCode) (turn : TurnedCode)
    (tw : TwistCode) (sc : ScoreCode) : RoundCode := fun ρ hρ =>
  have pa : Cost.Made (2 ^ 18) _ := pa ρ hρ
  ⟨_, fun C e c h o Q R J =>
    have h7 := o.most.trans (rows_small ρ hρ).2.1
    (Ex.from ((read_made hρ).spec lib C e c h h7 o.fit) fun w p => ex_by
      ((entries_made hρ).spec lib _ _ w p) (fun all => ex_eq (round_eq (C := C) (e := e) (c := c) all) (Ex.from ((ready_made hρ).spec lib _ C e c h w p all) fun u q =>
        Ex.alike (alike_bind _ _) (ex_bind' (r := fun (j : Fin 3) t => t = num j) (Ex.from ((⟨_, _, rfl, q.2.2.1, le_rfl⟩ : Ev lib u () (fun _ t => t = num h) (.comp .snd .snd) 3).two
            ((means_made hρ law mass sl).spec lib _ c h u o.fit q)) fun _ ⟨_, b, e, e', g⟩ => e ▸ e' ▸ (pa.spec h h7 _ b g Q R J).mono (fun _ _ t => t.1) le_rfl)
          fun j => j.ok ▸ (draw_made hρ pt ss turn tw sc).spec _ c h u j.a o.fit q Q R J)))
      fun all => ex_eq (if_neg all) ex_none).mono maybe_code (by omega),
    Sized.out.trans (by decide +kernel)⟩

end Glaze.Game.Line
