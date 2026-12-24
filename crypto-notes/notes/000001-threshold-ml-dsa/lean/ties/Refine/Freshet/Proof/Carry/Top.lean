import Refine.Freshet.Proof.Carry.Simple
import Refine.Freshet.Proof.Carry.Deal
import Refine.Freshet.Proof.Carry.Take
import Refine.Freshet.Proof.Carry.Echo
import Refine.Freshet.Proof.Carry.Spares
import Refine.Freshet.Proof.Carry.Vouch
import Refine.Freshet.Proof.Carry.Votes
import Refine.Freshet.Proof.Carry.Model
import Refine.Freshet.Proof.Carry.Forged
import Refine.Freshet.Proof.Carry.Met
import Refine.Freshet.Proof.Carry.Frame
import Refine.Freshet.Proof.Carry.Win
import Refine.Freshet.Proof.Carry.Hidden.Sane
/-! # From the code's game to the model's -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust freshet Spec Prepare Classical Function MeasureTheory
open Refine.Nilas (label bodyBytes padBytes byteList)
open Refine.Nilas.Code (value sigOf keyOf)
open Refine.RangeKeys (Wide A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack seedBytes lagrange points blend inner subVals addVals)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}

namespace Top
variable {T : Y.Table} {a : Rho × Mat} {k : Pairs Y}
theorem follows : ∀ y, Follows T a k y
  | .point z => follows_point z
  | .parcel _ i _ pc => follows_parcel i pc
  | .enrol keys => follows_enrol keys
  | .sign i b => follows_sign i b
  | .guess x => follows_guess x
  | .ask _ _ .hello => follows_hello
  | .ask _ _ (.join h lives) => follows_join h lives
  | .ask _ _ (.deal req) => follows_deal req
  | .ask _ _ (.take i front pc) => follows_take i front pc
  | .ask _ _ .check => follows_check
  | .ask _ _ (.echoDeal req) => follows_echoDeal req
  | .ask _ _ (.spares tags) => follows_spares tags
  | .ask _ _ (.show dealers) => follows_show dealers
  | .ask _ _ (.echoPlan req) => follows_echoPlan req
  | .ask _ _ (.open tags) => follows_open tags
  | .ask _ _ (.vouch req columns) => follows_vouch req columns
  | .ask _ _ (.notarize M) => follows_notarize M
  | .ask _ _ (.finalize M b) => follows_finalize M b
  | .ask _ _ (.pass final view) => follows_pass final view
theorem closes_eq {g s κ l c R p p' r} : closes g T a k s κ l c R p p' r = if ¬ s.hall.Admits κ c p'.read then pure ((none, none), { s with
      sound := s.sound ∧ ∀ κ', s.hall.names κ' = some (Frame.noted g T a s κ l c R p.read p'.read r).sid → shapeOf (Y.sh κ') = shapeOf (Y.sh κ) })
    else (fun y => ((y, (Frame.closed g T a s κ l c R p p' r).1), (Frame.closed g T a s κ l c R p p' r).2)) <$>
      signed (fun b => sample (Y.sign (k l).2 b)) r := rfl
omit [Lock] in
theorem coupled_left {α β : Type} {S : α → β → Prop} {u : PMF α} (q : PMF β) (h : ∀ x ∈ u.support, ∀ y, S x y) : Coupled S 1 0 u q :=
  fun F F' _ hF => by
  rw [one_mul, add_zero]
  exact mean_le _ fun x hx => le_mean _ fun y _ => hF x y (h x hx y)
/-- A link that has failed stays failed. -/
theorem unsound (y : Move Y) {s : State Y} (h : ¬ s.sound) : ∀ r ∈ (Common.fixed (fun _ => ()) (host T a k y s)).support, ¬ r.2.sound := by
  have done {v : y.Reply × State Y} (hv : ¬ v.2.sound) : ∀ r ∈ (Common.fixed (fun _ => ()) (pure v : Play _)).support, ¬ r.2.sound :=
    fun r hr => by rw [Fix.pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ hv
  have mapped {α : Type} {p : Play α} {f : α → y.Reply × State Y} (hf : ∀ x, ¬ (f x).2.sound) :
      ∀ r ∈ (Common.fixed (fun _ => ()) (f <$> p)).support, ¬ r.2.sound := fun r hr => by
    rw [Fix.map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, -, rfl⟩ := hr
    exact hf x
  cases y with
  | point z => exact done h
  | parcel κ i l pc => exact done h
  | enrol keys =>
    refine done ?_
    split
    · split <;> exact h
    · exact h
  | sign i b => rw [host]; split; exacts [mapped fun _ => h, done h]
  | guess x => exact done fun c => h c.1
  | ask κ l c =>
    rw [host]; split
    · split
      · exact done h
      · intro r hr
        rw [Fix.bind, PMF.mem_support_bind_iff] at hr
        obtain ⟨R, -, hr⟩ := hr
        revert r
        dsimp only
        generalize value _ = v
        rcases v with _ | ⟨p', r⟩
        · exact done h
        · rw [Option.elim_some, closes_eq]; split
          exacts [done fun c => h c.1, mapped fun _ c => h (Frame.closed_sound c).1]
    · exact done h
theorem unsound_run {α : Type} (p : Prog (Move Y) Move.Reply α) {s : State Y} (h : ¬ s.sound) :
    ∀ r ∈ (Common.fixed (fun _ => ()) (p.serve (host T a k) s)).support, ¬ r.2.sound := by
  induction p using Prog.induction_do generalizing s with
  | hp v => intro r hr; rw [serve_pure, Fix.pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | hs β l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h r hb
  | hc y f ih =>
    intro r hr
    rw [serve_seq, serve_call, Fix.bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih _ (unsound y h b hb) r hr
open Hid
theorem stays_run {α : Type} (p : Prog (Move Y) Move.Reply α) {t : Kept Y} (h : t.Stopped) (w m) :
    ∀ r ∈ (below T a k (p.serve (watch a fun i => (k i).1) (t, w)) m).support, r.1.2.1.Stopped := by
  induction p using Prog.induction_do generalizing t w m with
  | hp v => intro r hr; rw [serve_pure, below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | hs β l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h w m r hb
  | hc y f ih =>
    intro r hr
    rw [serve_seq, serve_call, below_bind, PMF.mem_support_bind_iff, watch, below_map] at hr
    obtain ⟨_, hb, hr⟩ := hr
    obtain ⟨b, hb', rfl⟩ := (PMF.mem_support_map_iff ..).1 hb
    exact ih _ (stays T a k y h m b hb') _ _ r hr
omit [Lock] in
/-- A coupling relates values of the supports. -/
theorem coupled_support {α β : Type} {S : α → β → Prop} {u : PMF α} {q : PMF β} (h : Coupled S 1 0 u q) :
    Coupled (fun x y => S x y ∧ x ∈ u.support ∧ y ∈ q.support) 1 0 u q := fun F F' h1 hF => by
  rw [mean_congr u (g' := fun x => if x ∈ u.support then F x else 0) fun x hx => (if_pos hx).symm,
    mean_congr q (g' := fun y => if y ∈ q.support then F' y else 1) fun y hy => (if_pos hy).symm]
  refine h _ _ (fun x => by split; exacts [h1 x, zero_le]) fun x y r => ?_
  split
  · split; exacts [hF x y ⟨r, ‹_›, ‹_›⟩, h1 x]
  · exact zero_le
/-- The reduction follows the code along a whole run, and the watch finds what the game finds, or a link fails, or the reduction stops. -/
theorem follows_run {α : Type} (p : Prog (Move Y) Move.Reply α) {s t w m} (h : Rel T a k s t m) (W : Watched s t w) :
    Coupled (fun u v => ¬ u.2.sound ∨ v.1.2.1.Stopped ∨ u.1 = v.1.1 ∧ Rel T a k u.2 v.1.2.1 v.2 ∧ Watched u.2 v.1.2.1 v.1.2.2) 1 0
      (Common.fixed (fun _ => ()) (p.serve (host T a k) s)) (below T a k (p.serve (watch a fun i => (k i).1) (t, w)) m) := by
  have failed {p : Prog (Move Y) Move.Reply α} {s} (q : PMF ((α × Kept Y × Watch Y) × Dealing.State Y.G)) (hs : ¬ s.sound) :
      Coupled (fun u v => ¬ u.2.sound ∨ v.1.2.1.Stopped ∨ u.1 = v.1.1 ∧ Rel T a k u.2 v.1.2.1 v.2 ∧ Watched u.2 v.1.2.1 v.1.2.2) 1 0
        (Common.fixed (fun _ => ()) (p.serve (host T a k) s)) q := coupled_left q fun x hx _ => .inl (unsound_run p hs x hx)
  induction p using Prog.induction_do generalizing s t w m with
  | hp v => exact Coupled.pure (.inr (.inr ⟨rfl, h, W⟩))
  | hs β l f ih => exact ((Coupled.refl l).bind fun b _ e => e ▸ ih b h W).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
  | hc y f ih =>
    by_cases hs : s.sound
    swap
    · exact failed _ hs
    rw [serve_seq, serve_call, serve_seq, serve_call, watch, bind_map_left, below_bind, Fix.bind]
    refine ((coupled_support (follows y s t m h hs)).bind fun u v r => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
    obtain ⟨r | r | ⟨e, r⟩, hu, hv⟩ := r
    · exact failed _ r
    · exact Coupled.of_forall _ fun b hb _ => .inr (.inl (stays_run _ r _ _ b hb))
    · exact e ▸ ih u.1 r (W.next h hu hv e r)
theorem rel_start (ok : Y.Ok) : Rel T a k .start .start .empty :=
  ⟨ok, by simp [Kept.Stopped, Kept.start], id, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ h => (by cases h)⟩,
    fun _ h => (by cases h), fun _ _ _ => ⟨rfl, rfl⟩, ⟨rfl, fun _ h => (by cases h), fun _ h => (by cases h)⟩, id, id, fun _ _ _ h => (by cases h)⟩
/-- The union bound over the verdict and both events. -/
theorem whole_split (p : Dealing.O Y.G (End Y)) :
    whole (p >>= fun e => (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged e) ≤ whole (p >>= judged) +
      (whole ((fun e => e.t.forged.isSome) <$> p) + whole ((fun e => e.t.met) <$> p)) := by
  simp only [whole_eq_lazy, ← Env.law_random, Env.law_true, mean_lawWith_seq, mean_lawWith_map, ← mean_add]
  refine mean_mono _ fun s _ => mean_mono _ fun r _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun w _ => (ind_or_le ..).trans (add_le_add le_rfl (ind_or_le ..))
end Top
open Refine.Freshet.Whole.Top
open Hid in
/-- For each table, a win on the code with all links sound is a forgery in the model, or the reduction stops, or a guess meets a hidden value. -/
theorem game_le (ok : Y.Ok) (T : Y.Table) (E) {A : Adversary Y} {q n u : ℕ} (hc : Counted A q n u) :
    Common.fixed (fun _ => ()) ((fun e => e.1 ∧ e.2) <$> game T A) True ≤
      Common.fixed T (played E A >>= fun e => (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged e) True + left u n (.start : Kept Y) [] := by
  simp only [← mean_ind_true, game, played, Fix.bind, Fix.map, Fix.sample, Fix.pure, Fix.each, mean_bind, mean_map, mean_pure, ← mean_add_const]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  let φ (r : (Dealing.Forgery Y.G × Kept Y) × Dealing.State Y.G) := mean (Common.fixed T (judged ⟨a, k, r.1.1, r.1.2, r.2⟩))
    fun w => ind (w ∨ r.1.2.forged.isSome ∨ r.1.2.met)
  have stop {r} (h : Kept.Stopped (Y := Y) r.1.2) : 1 ≤ φ r := le_mean _ fun w _ => (ind_pos (.inr h)).ge
  let w₀ : Watch Y := ⟨[], ⊥, False, False⟩
  have e : mean (below T a k (finish a (fun i => (k i).1) E A) .empty) φ = mean (below T a k
      ((A (a, fun i => (k i).1)).serve (watch a fun i => (k i).1) (.start, w₀)) .empty) fun r =>
        mean (below T a k (Win.closing a E r.1.1 r.1.2.1) r.2) φ := by
    rw [Win.finish_eq, below_bind, mean_bind, ← serve_abs (h := watch a fun i => (k i).1) Prod.fst (fun _ _ => by
      rw [watch, Functor.map_map]; exact id_map _) _ (.start, w₀), below_map, mean_map]
  have none : Spread (.start : Kept Y) := fun _ _ _ _ _ he => by cases he
  have found : Hid.finds T a k (fun i => (k i).1) (A (a, fun i => (k i).1)) .start w₀ .empty ≤ left u n (.start : Kept Y) [] := by
    refine le_trans (le_mean _ fun S _ => ?_) (odds_le (T := T) (a := a) (k := k) (pub := fun i => (k i).1) (w := w₀) (m := .empty) ok
      (A (a, fun i => (k i).1)) (hc _).2.2 (hc _).2.1 none id)
    rw [ind_pos, one_mul]
    · exact le_rfl
    · exact fun c => c.elim nofun fun c => c fun _ _ _ _ _ he => by cases he
  simp only [mean_add_const]
  refine le_trans ?_ (add_le_add e.ge found)
  rw [Hid.finds, ← mean_add]
  refine (follows_run _ (rel_start ok) (w := w₀) ⟨rfl, le_rfl, id, id, nofun, nofun, nofun, nofun⟩ _ _ (fun _ => ind_le_one _)
    fun u v r => ?_).trans (by rw [one_mul, add_zero])
  rcases r with r | r | ⟨e, r, W⟩
  · exact (ind_neg fun c => r c.2).le.trans zero_le
  · exact (ind_le_one _).trans (le_add_right (le_mean _ fun x hx => stop (Win.closing_stopped r x hx)))
  by_cases hit : u.2.found
  · exact (ind_le_one _).trans (le_add_left (ind_pos (W.found hit)).ge)
  by_cases win : Forged T a u.1 u.2
  · refine (ind_le_one _).trans (le_add_right (le_mean _ fun x hx => (Win.wins r (e ▸ win) hit x hx).elim stop fun h => ?_))
    simp only [φ, h, mean_pure, true_or, ind_true, le_refl]
  · exact (ind_neg fun c => win c.1).le.trans zero_le
theorem Top.left_eq (n u : ℕ) : Hid.left u n (.start : Kept Y) [] = .ofReal (guessed Y n u) := by
  rw [guessed, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ u + n * Y.s.n * Y.lots by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ n * Y.s.n by positivity), ENNReal.ofReal_add (Nat.cast_nonneg u) (show (0 : ℝ) ≤ n * Y.s.n * Y.lots by positivity),
    ENNReal.ofReal_add (show (0 : ℝ) ≤ Y.U * Y.s.n by positivity) (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, Hid.left, List.countP_nil, List.length_nil, Nat.cast_zero, add_zero, Hid.ε, Hid.ε', div_eq_mul_inv, one_mul]
  ring
/-- A win is a forgery in the model, or the reduction stops, or a guess meets a hidden value, or a link fails. -/
theorem Top.chance_le (ok : Y.Ok) (E) {A : Adversary Y} {q n u : ℕ} (hc : Counted A q n u) : chance A (·.1) ≤
    whole (played E A >>= fun e => (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged e) + .ofReal (guessed Y n u) + chance A (¬ ·.2) := by
  let _ : ∀ z : Point Y.G, MeasurableSpace z.Ans := fun _ => ⊤
  have : ∀ z : Point Y.G, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have m (p : Dealing.O Y.G Prop) : Measurable fun T : Y.Table => Common.fixed T p True := by
    simp only [← mean_ind_true]; exact measurable_fixed p ind
  have c (x : ℝ≥0∞) : x = ∫⁻ _ : Y.Table, x ∂Measure.infinitePi fun z => (Point.law z).toMeasure := by rw [lintegral_const, measure_univ, mul_one]
  rw [whole, chance, chance, ← left_eq, c (Hid.left ..), ← lintegral_add_left (m _), ← lintegral_add_left ((m _).add_const _)]
  refine lintegral_mono fun T => le_trans ?_ (add_le_add (game_le ok T E hc) le_rfl)
  simp only [← mean_ind_true, Fix.map, mean_map, ← mean_add]
  exact mean_mono _ fun e _ => (ind_mono (by tauto)).trans (ind_or_le ..)
theorem Top.whole_le (ok : Y.Ok) (E) {A : Adversary Y} {q n u : ℕ} (h : Counted A q n u) :
    whole (played E A >>= fun e => (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged e) + .ofReal (guessed Y n u) ≤
      .ofReal (Dealing.chance (toModel E A) Dealing.Ending.Forged + loss E A q n + guessed Y n u) := by
  have e (i) : 0 ≤ Y.scheme.euf World.rom.env (toForger E A i) := Env.pr_nonneg _ _
  have s := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => e i
  have c : 0 ≤ Dealing.chance (toModel E A) Dealing.Ending.Forged := ENNReal.toReal_nonneg
  rw [loss, ENNReal.ofReal_add (by positivity) (by unfold guessed; positivity)]
  refine add_le_add ((whole_split _).trans ?_) le_rfl
  rw [model_eq, ENNReal.ofReal_add c (by positivity), ENNReal.ofReal_add s (by positivity)]
  refine add_le_add le_rfl (add_le_add (forged_le E A) ((met_le ok E h).trans_eq ?_))
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
omit [Lock] in
theorem carried : Carried := fun Y E A _ _ _ ok h =>
  ⟨fit ok, (chance_le ok E h).trans (add_le_add (whole_le ok E h) le_rfl), tokens_hold E A, counts E h⟩
omit [Lock] in
theorem secure : Secure := by
  intro _ Y E A q n u ok hc W eS μ e δ o₀ hfit he near hδ
  obtain ⟨v, win, zero, calls, -⟩ := carried Y E A q n u ok hc
  have b := Dealing.Joint.unforgeable Y.G 0 v ⟨trivial, fun _ _ => trivial⟩ W eS μ e δ hfit he near hδ o₀ (toModel E A) _ _
    (fun i => (calls i).1) fun i => (calls i).2
  rw [Dealing.bound, zero, zero_add] at b
  refine win.trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
omit [Lock] in
theorem secureLate : SecureLate := by
  intro _ Y E A q n u ok hc W eS μ e δ hfit he near hδ
  obtain ⟨v, win, zero, calls, -⟩ := carried Y E A q n u ok hc
  have b := Dealing.Joint.unforgeableLate Y.G 0 v ⟨trivial, fun _ _ => trivial⟩ W eS μ e δ hfit he near hδ (toModel E A) _ _
    (fun i => (calls i).1) fun i => (calls i).2
  rw [Dealing.boundLate, zero, zero_add] at b
  refine win.trans ?_
  rw [add_comm]
  exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith))

end Refine.Freshet.Whole
