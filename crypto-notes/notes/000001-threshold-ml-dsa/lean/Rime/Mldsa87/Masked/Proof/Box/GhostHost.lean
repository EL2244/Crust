import Common.Hops.Proof.Eval
import Rime.Mldsa87.Masked.Proof.Box.GhostLaw
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.MaskedForm.Constants (Table)
open Shared.Games.Lifted (fixed_bind fixed_map fixed_sample leaves_fixed)
open scoped ENNReal
variable (F : Frame) (φ : Figures)
abbrev Both := State × Cover × List Bytes
def Admits (a : Try F.t) (s : State) : Prop := ¬ s.lost ∧ s.atts.length < F.na ∧ a.V ∈ F.widths ∧ 1 ≤ a.h ∧ F.least ≤ a.M
def file {t : ℕ} (a : Try t) (coins : List Bool) (s : State) : Option Kept → Option (High × Option Pick) × State
  | some k => (some (cellOf k.w, k.pick), { s with atts := s.atts ++ [⟨a.mu, k.pick, coins, k.Z, ∅⟩], set := k.set })
  | none => (none, { s with lost := true })
def coinLaw {t : ℕ} (a : Try t) : PMF (List Bool) := (each a.h fun _ => Constants.coin (1 / a.M)).map List.ofFn
theorem answer_draw (G : Bytes → Out) (m : Mode) {a : Try F.t} {s : State} {d g} (hd : s.dealt = some d) (hg : s.g = some g)
    (h : Admits F a s) : fixed G (answer F m (.draw a) s) = (coinLaw a).bind fun c =>
      (fixed G (attempt F s.A (some g) d.1 d.2 a m (c.all id) s.set)).map (file a c s) := by
  simp only [answer, hd]
  rw [if_pos (show ¬ s.lost ∧ _ from h)]
  simp only [fixed_bind, fixed_sample, fixed_map, coinLaw, PMF.bind_map, hg]
  refine congrArg _ (funext fun c => congrArg (PMF.map · _) (funext fun k => ?_))
  cases k <;> simp only [file, hd, hg]
theorem answer_refuses (m : Mode) {a : Try F.t} {s : State} (h : s.dealt = none ∨ ¬ Admits F a s) :
    answer F m (.draw a) s = pure (none, s) := by
  simp only [answer]
  split
  · rename_i hd; exact if_neg (h.resolve_left (by simp [hd]))
  · rfl
def drawLaw (a : Try F.t) (g : Table) (d : Vec 8 Fq × Vec 8 Fq) (t : Both) : PMF (Option (High × Option Pick) × Both) :=
  (coinLaw a).bind fun c => (joint F t.1.A g d.1 d.2 a (c.all id) t.1.set t.2.1 t.2.2).map fun r =>
    ((file a c t.1 (r.map (·.1))).1, (file a c t.1 (r.map (·.1))).2, r.elim t.2 (·.2))
def send : (x : Call F.t) → Both → P (x.Reply × Both)
  | .draw a, t => match t.1.dealt, t.1.g with
    | some d, some g => if Admits F a t.1 then sample (drawLaw F a g d t) else pure (none, t)
    | _, _ => pure (none, t)
  | x, t => (fun r => (r.1, r.2, t.2)) <$> answer F (.loop .kept) x t.1
def look (b : Bool) (t : Both) (y : Bytes) : P Out := read t.1.g (if b ∧ y ∈ t.2.2 then t.2.1 else t.1.set) y
def begin : P ((Key × Mat) × State) := do
  let (rho, A, g) ← sample (unif (Key × Mat × Table))
  let t ← sample (if false then F.dist.exact.map (image A) else unif _)
  pure ((rho, A), (⟨rho, A, some g, fun _ => t, none, true && decide (¬ (φ.Good A ∧ φ.Even g)), [], fun _ => none⟩ : State))
abbrev Told {t : ℕ} : Option (Call t) → Type | none => State | some x => x.Reply
def ghostHost : Hide.Host (Told (t := F.t)) (fun _ : Bytes => Out) (fun _ : Bytes => Out) where
  σ := Both
  ν _ := unif Out
  start := (fun y => (y.2, fun _ => none, [])) <$> begin F φ
  send | none, t => pure (t.1, t) | some x, t => send F x t
  read := look
  hit t y := pure (decide (y ∈ t.2.2))
def serves (b : Bool) : (c : Hide.Call (Option (Call F.t)) Bytes) → Both → P (c.Reply Told (fun _ => Out) × Both)
  | .send none, t => pure (t.1, t)
  | .send (some x), t => send F x t
  | .ask y, t | .look y, t => (·, t) <$> look b t y
theorem ghosts_answer (b : Bool) : (ghostHost F φ).answer b = serves F b := by funext c t; rcases c with (_ | x) | y | y <;> rfl
theorem noDraw_read (g : Option Table) (s : Cover) (y : Bytes) : NoDraw (read g s y) := by
  unfold read
  cases s y with
  | some v => trivial
  | none =>
    cases g with
    | none => exact noDraw_call y
    | some g => simp only [Option.elim, base]; split_ifs; exacts [trivial, noDraw_call y]
theorem ghosts_ok : (ghostHost F φ).Ok := by
  refine ⟨fun b t y => noDraw_read .., fun _ _ => trivial, fun G t y h => ?_⟩
  have : y ∉ t.2.2 := fun k => by
    have := congrArg PMF.support ((fixed_ret G _).symm.trans h)
    simp [k] at this
  simp only [ghostHost, look, this, and_false]
theorem begin_sound : Leaves (fun y => Sound F φ y.2 ∧ y.2.atts = [] ∧ y.2.set = (fun _ => none) ∧ y.1 = (y.2.rho, y.2.A)) (begin F φ) :=
  fun y _ => ⟨⟨⟨y.2.2, rfl, fun l => by simpa using l⟩, Nat.zero_le _⟩, rfl, rfl, rfl⟩

abbrev Seeker (t : ℕ) := Hide.Player (Told (t := t)) (fun _ : Bytes => Out) (Option Bytes)
def bare : (c : Hide.Call (Option (Call F.t)) Bytes) → State → P (c.Reply Told (fun _ => Out) × State)
  | .send none, s => pure (s, s)
  | .send (some x), s => answer F (.loop .kept) x s
  | .ask y, s | .look y, s => (·, s) <$> read s.g s.set y
variable (G : Bytes → Out)
def one (E : Prop) : ℝ≥0∞ := if E then 1 else 0
def names (E : Bytes → Prop) (p : Seeker F.t) (s : State) : ℝ≥0∞ :=
  val (fun c s => fixed G (bare F c s)) (fun o _ => o.elim 0 fun y => one (E y)) p s
variable {F}
theorem names_split (E : Bytes → Prop) (p : Seeker F.t) (s : State) :
    names F G E p s = ∑' y, if E y then names F G (· = y) p s else 0 := by
  have e (o : Option Bytes) : (o.elim 0 fun y => one (E y)) = ∑' y, if E y then o.elim 0 (fun x => one (x = y)) else 0 := by
    cases o with
    | none => simp
    | some x => rw [tsum_eq_single x fun y h => by simp [one, h.symm]]; simp [one]
  rw [names, val, avg]
  simp only [e, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun y => by split_ifs; exacts [rfl, by simp]
theorem names_le (p : Seeker F.t) (s : State) : names F G (fun _ => True) p s ≤ 1 :=
  le_trans (b := avg _ fun _ => 1) (avg_mono fun r => by rcases r with ⟨_ | _, _⟩ <;> simp [one]) (avg_const _ 1).le
theorem names_add (S S' : List Bytes) (p : Seeker F.t) (s : State) : names F G (· ∈ S') p s ≤
    names F G (· ∈ S) p s + ∑' y, if y ∈ S' ∧ y ∉ S then names F G (· = y) p s else 0 := by
  rw [names_split, names_split G (· ∈ S), ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun y => by by_cases a : y ∈ S <;> by_cases b : y ∈ S' <;> simp [a, b]
variable {φ}
variable (F) in
def left (ε : ℝ≥0∞) (s : State) : ℝ≥0∞ := if s.lost then 0 else (F.na - s.atts.length : ℕ) * ε
theorem left_le {ε} {s t : State} (k : Keeps F s t) : left F ε t ≤ left F ε s := by
  unfold left
  split_ifs with a b b
  exacts [le_rfl, zero_le, (a (k.2.2.1 b)).elim, mul_le_mul_left (Nat.cast_le.2 (Nat.sub_le_sub_left k.2.2.2.1 _)) _]
theorem hidden_at (fit : F.Fit φ) (p : Seeker F.t) (t : Both) (ht : Sound F φ t.1) :
    val (fun c t => fixed G (serves F false c t)) (fun o t => o.elim 0 fun y => one (y ∈ t.2.2)) p t ≤
      names F G (· ∈ t.2.2) p t.1 + left F (2 * (F.tries + 1) * (.ofReal φ.e * .ofReal φ.cell)) t.1 := by
  set ε := 2 * (F.tries + 1 : ℝ≥0∞) * (.ofReal φ.e * .ofReal φ.cell)
  unfold names
  induction p generalizing t with
  | ret o => rw [val_ret, val_ret]; exact le_self_add
  | draw q k ih => rw [val_draw, val_draw, ← avg_const q (left F ε t.1), ← avg_add]; exact avg_mono fun b => ih b t ht
  | ask c k ih =>
    rw [val_ask, val_ask]
    have plain (keep : Leaves (fun r => Keeps F t.1 r.2) (bare F c t.1))
        (e : fixed G (serves F false c t) = (fixed G (bare F c t.1)).map fun r => (r.1, r.2, t.2)) :
        (avg (fixed G (serves F false c t)) fun r => val (fun c t => fixed G (serves F false c t))
          (fun o t => o.elim 0 fun y => one (y ∈ t.2.2)) (k r.1) r.2) ≤
        (avg (fixed G (bare F c t.1)) fun r => names F G (· ∈ t.2.2) (k r.1) r.2) + left F ε t.1 := by
      rw [e, avg_map, ← avg_const (fixed G (bare F c t.1)) (left F ε t.1), ← avg_add]
      exact avg_mono_on fun r hr => (ih r.1 (r.2, t.2) (ht.keeps (leaves_fixed G keep r hr))).trans
        (add_le_add le_rfl (left_le (leaves_fixed G keep r hr)))
    have same : Keeps F t.1 t.1 := ⟨rfl, rfl, id, le_rfl, id⟩
    have reading (y) : fixed G ((·, t) <$> look false t y) = (fixed G ((·, t.1) <$> read t.1.g t.1.set y)).map fun r => (r.1, r.2, t.2) := by
      simp only [look, fixed_map, PMF.map_comp, Bool.false_eq_true, false_and, if_false]; rfl
    rcases c with (_ | x) | y | y
    · exact plain same (by simp only [serves, bare, fixed_ret, PMF.pure_map])
    swap; · exact plain (leaves_map _ fun _ => same) (reading y)
    swap; · exact plain (leaves_map _ fun _ => same) (reading y)
    have keep := answer_keeps (.loop .kept) x t.1
    cases x with
    | f y => exact plain keep (by simp only [serves, bare, send, fixed_map])
    | deal r => exact plain keep (by simp only [serves, bare, send, fixed_map])
    | peek i j => exact plain keep (by simp only [serves, bare, send, fixed_map])
    | draw a =>
      obtain ⟨g, hg, good⟩ := ht.1
      by_cases h : t.1.dealt = none ∨ ¬ Admits F a t.1
      · refine plain keep ?_
        simp only [bare, answer_refuses F _ h, serves, send, hg]
        split
        · rename_i hd _; rw [if_neg (h.resolve_left (by simp [hd]))]; simp only [fixed_ret, PMF.pure_map]
        · simp only [fixed_ret, PMF.pure_map]
      push Not at h
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h.1
      simp only [bare, answer_draw F G _ hd hg h.2, serves, send, hg, hd, if_pos h.2, fixed_sample, drawLaw,
        avg_bind', avg_map, ← joint_kept F _ g _ _ a G _ _ t.2.1 t.2.2]
      rw [← avg_const (coinLaw a) (left F ε t.1), ← avg_add]
      refine avg_mono fun c => ?_
      let N (E : Bytes → Prop) (r : Option Kept) := names F G E (k (file a c t.1 r).1) (file a c t.1 r).2
      let J := joint F t.1.A g d.1 d.2 a (c.all id) t.1.set t.2.1 t.2.2
      have l : left F ε t.1 = (F.na - (t.1.atts.length + 1) : ℕ) * ε + ε := by
        have := h.2.2.1
        rw [left, if_neg h.2.1, show F.na - t.1.atts.length = F.na - (t.1.atts.length + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul]
      calc _ ≤ avg J fun r => N (· ∈ t.2.2) (r.map (·.1)) + (F.na - (t.1.atts.length + 1) : ℕ) * ε +
            ∑' y, if y ∈ t.2.2 then 0 else marked y (fun k => N (· = y) (some k)) r := by
            refine avg_mono fun r => (ih _ _ (ht.keeps ?_)).trans ?_
            · cases r
              exacts [⟨rfl, rfl, fun _ => rfl, le_rfl, id⟩, ⟨rfl, rfl, id, by simp [file], fun _ => by simpa [file] using h.2.2.1⟩]
            cases r with
            | none => exact le_add_right (add_le_add le_rfl (by simp [left, file]))
            | some r =>
              refine (add_le_add (names_add G t.2.2 ..) le_rfl).trans (le_of_eq ?_)
              rw [add_right_comm]
              congr 2
              · simp [left, file, h.2.1]
              · funext y; by_cases a : y ∈ t.2.2 <;> simp [marked, a, N]
        _ ≤ _ := by
            rw [avg_add, avg_add, avg_const, l, add_assoc]
            refine add_le_add le_rfl (add_le_add le_rfl ?_)
            calc _ = ∑' y, avg J fun r => if y ∈ t.2.2 then 0 else marked y (fun k => N (· = y) (some k)) r := by
                  simp only [avg, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
              _ ≤ ∑' y, ε * avg J fun r => r.elim 0 fun r => N (· = y) (some r.1) := by
                  refine ENNReal.tsum_le_tsum fun y => ?_
                  split_ifs with a
                  · exact (avg_zero _).trans_le zero_le
                  · exact joint_mass y _ fit (good h.2.1).2 (flat_of fit (good h.2.1).1 h.2.2.2.1 h.2.2.2.2.1) _ _ _ a
              _ = ε * avg J fun r => ∑' y, r.elim 0 fun r => N (· = y) (some r.1) := by
                  simp only [avg, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
              _ ≤ ε * avg J fun _ => 1 := by
                  refine mul_le_mul_right (avg_mono fun r => ?_) _
                  cases r with
                  | none => simp
                  | some r => exact le_trans (by rw [names_split]; simp [N]) (names_le G (k (file a c t.1 (some r.1)).1) (file a c t.1 (some r.1)).2)
              _ = ε := by rw [avg_const, mul_one]
theorem ghosts_hidden (T : Tools) (fit : F.Fit φ) : Hide.Hidden (ghostHost F φ) (2 * (F.na * (F.tries + 1) : ℕ) * φ.e * φ.cell) := fun p => by
  have e0 : 0 ≤ φ.e := zero_le_one.trans fit.1.e.1
  have c0 : 0 ≤ φ.cell := fit.1.signs.2.2.1
  let out : Option Bytes → Both → P Bool := fun o s => o.elim (pure false) ((ghostHost F φ).hit s)
  have x := T.fixes Unit _ _ _ _ _ _ (fun _ : Bytes => unif Out) (((), ·) <$> (ghostHost F φ).start) (serves F false) out fun _ => p
  have := x.2.2 _ (pure false) (pure false) 0 (.ofReal (2 * (F.na * (F.tries + 1) : ℕ) * φ.e * φ.cell)) (by simp) (by simp) fun G => by
    rw [x.1 G]
    refine le_add_left ?_
    simp only [ghostHost, fixed_map, avg_map]
    refine (avg_mono_on fun y hy => ?_).trans (avg_const _ _).le
    obtain ⟨s, a, -⟩ := leaves_fixed G (begin_sound F φ) y hy
    refine le_trans (le_of_eq ?_) ((hidden_at G fit p (y.2, fun _ => none, []) s).trans ?_)
    · congr 1; funext o t
      cases o with
      | none => exact (congrFun (congrArg _ (fixed_ret G false)) true).trans (by simp)
      | some z => exact (congrFun (congrArg _ (fixed_ret G _)) true).trans (by by_cases h : z ∈ t.2.2 <;> simp [h, one])
    · rw [names_split]
      simp only [List.not_mem_nil, if_false, tsum_zero, zero_add, left, a]
      split_ifs
      · exact zero_le
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
        exact le_of_eq (by simp only [List.length_nil, Nat.sub_zero]; push_cast; ring)
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by simp [lazy_pure])))
  simp only [Hide.names, Hide.chance, play, ghosts_answer]
  congr 3
end Rime.Mldsa87.MaskedForm.Core
