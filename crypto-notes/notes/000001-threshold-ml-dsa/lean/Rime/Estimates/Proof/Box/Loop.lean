import Common.Hops.Proof.Basic
import Rime.Estimates.Proof.Box.End
import Rime.Estimates.Proof.Box.LoopLaw
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Function Shared.Games Shared.GamesRime Common
open Rime.Constants (Table)
open Shared.Games.Lifted (fixed_bind fixed_map fixed_sample leaves_fixed)
open scoped ENNReal
variable {F : Frame} {φ : Figures}

theorem chance_avg {β : Type} (p : PMF β) (E : β → Prop) : chance p E = Common.avg p fun x => if E x then 1 else 0 := by
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun x => by by_cases h : E x <;> simp [Set.indicator, h]
theorem pick_ge (fit : F.Fit φ) (A : Mat) {g : Table} (hg : φ.Even g) (key : Vec 6 Fq) (a : Try F.t) :
    .ofReal φ.p0 ≤ pickRate F A g key a := by
  refine (avg_const (unif (Vec 6 Fq)) _).ge.trans (avg_mono fun w => (fit.1.rate g hg key (a.cells F A w)).trans_eq ?_)
  rw [chance_avg, pickLaw, avg_map, ← avg_take]
  exact congrArg _ (funext fun o => by simp only [Option.isSome_map]; rfl)
theorem flat_of (fit : F.Fit φ) {A : Mat} (hA : φ.Good A) {a : Try F.t} (hV : a.V ∈ F.widths) (hh : 1 ≤ a.h) :
    Flat F A a (.ofReal φ.e) := fun _ => fit.1.flat A hA _ hV _ hh _
theorem room (fit : F.Fit φ) : 0 < 1 - (1 - φ.p0 / (8 * φ.e)) ^ F.tries ∧ 1 - (1 - φ.p0 / (8 * φ.e)) ^ F.tries ≤ 1 ∧
    0 ≤ 1 - φ.p0 / (8 * φ.e) := by
  obtain ⟨e1, -⟩ := fit.1.e
  obtain ⟨p1, p2⟩ := fit.1.half
  have a : 0 < φ.p0 / (8 * φ.e) := by positivity
  have b : φ.p0 / (8 * φ.e) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have := pow_lt_one₀ (sub_nonneg.2 b) (sub_lt_self 1 a) (Nat.one_le_iff_ne_zero.1 fit.2.2.1)
  exact ⟨by linarith, by linarith [pow_nonneg (sub_nonneg.2 b) F.tries], by linarith⟩
theorem one_le_loopFactor (fit : F.Fit φ) : 1 ≤ loopFactor F φ :=
  (one_le_div (room fit).1).2 ((room fit).2.1.trans (one_le_pow₀ fit.1.e.1))
theorem cap_paid (fit : F.Fit φ) {A : Mat} {g : Table} (hg : φ.Even g) (star key : Vec 6 Fq) {a : Try F.t}
    (h : Flat F A a (.ofReal φ.e)) :
    ENNReal.ofReal φ.e ^ 2 ≤ .ofReal (loopFactor F φ) * (1 - missRate F A g star key a ^ F.tries) := by
  obtain ⟨r1, -, r3⟩ := room fit
  have e0 : 0 < φ.e := zero_lt_one.trans_le fit.1.e.1
  have p0 : 0 ≤ φ.p0 := by linarith [fit.1.half.1]
  have y : ENNReal.ofReal (φ.p0 / (8 * φ.e)) ≤ hitRate F A g star key a := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    refine ENNReal.div_le_of_le_mul ((pick_ge fit A hg key a).trans ((rates h).2.trans_eq (by ring)))
  have m : missRate F A g star key a ≤ .ofReal (1 - φ.p0 / (8 * φ.e)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top ((add_le_add_left y _).trans_eq (hit_miss ..))
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (tsub_le_tsub_left (pow_le_pow_left' m _) 1) _)
  rw [← ENNReal.ofReal_pow r3, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (pow_nonneg r3 _),
    ← ENNReal.ofReal_mul (zero_le_one.trans (one_le_loopFactor fit)), loopFactor, div_mul_cancel₀ _ r1.ne', ENNReal.ofReal_pow e0.le]

def Keeps (F : Frame) (s t : State) : Prop := t.g = s.g ∧ t.A = s.A ∧ (s.lost → t.lost) ∧ s.atts.length ≤ t.atts.length ∧
  (s.atts.length ≤ F.na → t.atts.length ≤ F.na)
theorem answer_keeps (m : Mode) (x : Call F.t) (s : State) : Leaves (fun r => Keeps F s r.2) (answer F m x s) := by
  have same : Keeps F s s := ⟨rfl, rfl, id, le_rfl, id⟩
  cases x with
  | f y => exact leaves_map _ fun _ => same
  | deal rest => simp only [answer]; split_ifs; exacts [same, same]
  | draw a =>
    simp only [answer]; split
    · split_ifs with h
      · exact fun _ => leaves_map _ fun
          | some k => ⟨rfl, rfl, id, by simp, fun _ => by simpa using h.2.1⟩
          | none => ⟨rfl, rfl, fun _ => rfl, le_rfl, id⟩
      · exact same
    · exact same
  | peek n i =>
    simp only [answer]; split
    · split_ifs <;> first | exact same | exact ⟨rfl, rfl, id, by simp, by simp⟩
    · exact same
def Sound (F : Frame) (φ : Figures) (s : State) : Prop :=
  (∃ g, s.g = some g ∧ (¬ s.lost → φ.Good s.A ∧ φ.Even g)) ∧ s.atts.length ≤ F.na
theorem Sound.keeps {s t : State} (h : Sound F φ s) (k : Keeps F s t) : Sound F φ t := by
  obtain ⟨⟨g, a, b⟩, c⟩ := h
  exact ⟨⟨g, k.1.trans a, fun l => k.2.1 ▸ b fun l' => l (k.2.2.1 l')⟩, k.2.2.2.2 c⟩
theorem ending_lost (G : Bytes → Out) (w : Win) (o : Bytes × Bytes) {s : State} (h : s.lost) : fixed G (ending w o s) true = 0 := by
  unfold ending
  cases s.dealt with
  | none => exact (congrFun (congrArg _ (fixed_ret G false)) true).trans (by simp)
  | some d => simp [h]
theorem modes (T : Tools) {I : Type} {f : P (I × State)} (hf : Leaves (fun y => Sound F φ y.2) f) (w : Win) (m m' : Mode) (c : ℝ)
    (hc : 1 ≤ c)
    (h : ∀ G A g star key (a : Try F.t) ok s ψ, φ.Good A → φ.Even g → a.V ∈ F.widths → 1 ≤ a.h → ψ none = 0 →
      Common.avg (fixed G (attempt F A (some g) star key a m ok s)) ψ ≤ .ofReal c * Common.avg (fixed G (attempt F A (some g) star key a m' ok s)) ψ)
    (B : I → Prog (Call F.t) Call.Reply (Bytes × Bytes)) : (Game.on (fun _ : Bytes => unif Out) f (answer F m) (ending w)).chance B ≤
      c ^ F.na * (Game.on (fun _ : Bytes => unif Out) f (answer F m') (ending w)).chance B := by
  have c1 : 1 ≤ ENNReal.ofReal c := ENNReal.one_le_ofReal.2 hc
  refine dom T c hc F.na (·.atts.length) (Sound F φ) (·.lost) (fun G => leaves_fixed G hf)
    (fun G x s hs r hr => ?_) (fun G o s _ => ?_) (fun G x s n ψ hs hl hψ => ?_) B
  · have k := leaves_fixed G (answer_keeps m x s) r hr
    exact ⟨hs.keeps k, k.2.2.1, fun _ => ⟨k.2.2.2.1, k.2.2.2.2 hs.2⟩⟩
  · split_ifs with l
    exacts [ending_lost G w o l, le_rfl]
  have same (p : PMF (x.Reply × State)) : Common.avg p ψ ≤ .ofReal c ^ n * Common.avg p ψ := le_mul_of_one_le_left' (one_le_pow₀ c1)
  cases x with
  | f y => exact same _
  | deal rest => exact same _
  | peek i j => exact same _
  | draw a =>
    obtain ⟨⟨g, hg, good⟩, -⟩ := hs
    simp only [answer]; split
    · split_ifs with k
      · simp only [fixed_bind, fixed_map, fixed_sample, avg_bind', avg_map, hg]
        rw [← avg_mul]
        refine avg_mono fun coins => ?_
        have z : ψ (none, { s with g := some g, lost := true }) = 0 := by by_contra e; exact (hψ _ e).1 rfl
        cases n with
        | zero =>
          refine (avg_mono fun r => ?_).trans ((avg_zero _).trans_le zero_le)
          cases r with
          | none => exact z.le
          | some r => by_contra e; simpa using (hψ _ fun z => e z.le).2
        | succ n =>
          exact (h G _ g _ _ a _ _ _ (good hl).1 (good hl).2 k.2.2.1 k.2.2.2.1 z).trans
            (mul_le_mul_left (le_self_pow₀ c1 n.succ_ne_zero) _)
      · exact same _
    · exact same _
theorem loops_from (T : Tools) (fit : F.Fit φ) {I : Type} {f : P (I × State)} (hf : Leaves (fun y => Sound F φ y.2) f) (w : Win)
    (B : I → Prog (Call F.t) Call.Reply (Bytes × Bytes)) :
    (Game.on (fun _ : Bytes => unif Out) f (answer F .plain) (ending w)).chance B ≤
      loopFactor F φ ^ F.na * (Game.on (fun _ : Bytes => unif Out) f (answer F (.loop .kept)) (ending w)).chance B ∧
    (Game.on (fun _ : Bytes => unif Out) f (answer F (.loop .kept)) (ending w)).chance B ≤
      φ.e ^ (2 * F.na) * (Game.on (fun _ : Bytes => unif Out) f (answer F .plain) (ending w)).chance B := by
  have e1 : 1 ≤ ENNReal.ofReal φ.e := ENNReal.one_le_ofReal.2 fit.1.e.1
  refine ⟨modes T hf w _ _ _ (one_le_loopFactor fit) (fun G A g star key a ok s ψ hA hg hV hh z => ?_) B, ?_⟩
  · exact (attempt_le s ψ G (flat_of fit hA hV hh) e1 z ok).1 _ (ENNReal.one_le_ofReal.2 (one_le_loopFactor fit))
      (cap_paid fit hg star key (flat_of fit hA hV hh)) ENNReal.ofReal_ne_top
  · rw [pow_mul]
    refine modes T hf w _ _ _ (one_le_pow₀ fit.1.e.1) (fun G A g star key a ok s ψ hA _ hV hh z => ?_) B
    rw [ENNReal.ofReal_pow (zero_le_one.trans fit.1.e.1)]
    exact (attempt_le s ψ G (flat_of fit hA hV hh) e1 z ok).2
theorem loops (T : Tools) : Loops := fun _ _ B fit w =>
  loops_from T fit (fun y _ => ⟨⟨y.2.2, rfl, fun l => by simpa using l⟩, Nat.zero_le _⟩) w B
theorem hinted_loop (T : Tools) (fit : F.Fit φ) (w : Win) (B : Reader F.t) :
    (hinted F φ true .plain w).chance B ≤ loopFactor F φ ^ F.na * (hinted F φ true (.loop .kept) w).chance B :=
  (loops_from T fit (fun y _ => ⟨⟨y.2.2, rfl, fun l => by simpa using l⟩, Nat.zero_le _⟩) w B).1
end Rime.Estimates.Rest.Core
