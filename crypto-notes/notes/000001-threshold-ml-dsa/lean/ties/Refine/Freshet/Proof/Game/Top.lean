import Freshet.Main
import Refine.Freshet.Proof.Game.Simple
import Refine.Freshet.Proof.Game.Votes
import Refine.Freshet.Proof.Game.Model
import Refine.Freshet.Proof.Game.Forged
import Refine.Freshet.Proof.Game.ForgerCalls
import Refine.Freshet.Proof.Game.Met
import Refine.Freshet.Proof.Game.Rows
import Refine.Freshet.Proof.Game.Win
import Refine.Freshet.Proof.Game.Verifier
/-! # From the code's game to the model's -/
noncomputable section
namespace Refine.Freshet.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical Function MeasureTheory
open Refine.RangeKeys.Spec (cut pack zeros)
open Refine.RangeKeys (Wide)
open Refine.Nilas.Code (value sigOf Hashed)
open _root_.Freshet
open scoped ENNReal
variable [Lock] {Y : Setting}

variable {C : Calls Y} {g : Y.Table} {a : Rho × Mat} {k : Pairs Y} {x : setting.Setting}
theorem follows (hw : Wide) (hx : SettingIs x Y.s) : ∀ y, Follows C g a k x y
  | .point z => follows_point z
  | .key κ r o => follows_key κ r o
  | .nonces κ r => follows_nonces κ r
  | .deal v ψ => follows_deal v ψ
  | .enrol keys => follows_enrol hw hx keys
  | .hold i b o => follows_hold hw hx i b o
  | .notarize i M => follows_notarize hw i M
  | .finalize i M b => follows_finalize hw hx i M b
  | .pass i final view => follows_pass hw i final view
  | .other i b => follows_other i b
theorem stays_run {α : Type} (p : Prog (Move Y) Move.Reply α) {t : Notes Y} (h : t.Stopped) (m) :
    ∀ r ∈ (below g a k (p.serve (relay C.base a fun i => (k i).1) t) m).support, r.1.2.Stopped := by
  induction p using Prog.induction_do generalizing t m with
  | hp v => intro r hr; rw [serve_pure, below_pure, PMF.mem_support_pure_iff] at hr; exact hr ▸ h
  | hs β l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b h m r hb
  | hc y f ih =>
    intro r hr
    rw [serve_seq, serve_call, below_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih _ (stays C g a k y h m b hb) _ r hr
/-- The reduction follows the code along a whole run, or it stops. -/
theorem follows_run (hf : ∀ y, Follows C g a k x y) {α : Type} (p : Prog (Move Y) Move.Reply α) {s t m} (h : Rel C g a k s t m) :
    Coupled (fun u v => v.1.2.Stopped ∨ u.1 = v.1.1 ∧ Rel C g a k u.2 v.1.2 v.2) 1 0
      (Common.fixed g (p.serve (@host _ Y (C.X (C.O g a)) x a k) s))
      (below g a k (p.serve (relay C.base a fun i => (k i).1) t) m) := by
  induction p using Prog.induction_do generalizing s t m with
  | hp v => exact Coupled.pure (.inr ⟨rfl, h⟩)
  | hs β l f ih => exact Refine.Nilas.Code.coupled_each l fun b => ih b h
  | hc y f ih =>
    rw [serve_seq, serve_call, serve_seq, serve_call, below_bind, fixed_then]
    refine ((hf y s t m h).bind fun u v r => ?_).mono (fun _ _ r => r) (one_mul 1).le (add_zero 0).le
    rcases r with r | ⟨e, r⟩
    · exact Coupled.of_forall _ fun b hb _ => .inl (stays_run _ r _ b hb)
    · exact e ▸ ih u.1 r
theorem rel_start (ok : Y.Ok) : Rel C g a k ⟨.empty, none, fun _ => none, [], [], False, false⟩
    ⟨fun _ => none, fun _ => False, fun _ => False, none, fun _ => none, [], none, False⟩ .empty :=
  ⟨ok, by simp [Notes.Stopped], rfl, shaped_empty, ⟨rfl, rfl, rfl⟩, rfl, fun _ => by simp [Views.State.empty],
    fun _ => by simp [Views.State.empty], rfl, by simp, fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ _ => by simp [Views.State.empty], by simp, id, by simp, by simp⟩
/-- For each table, a win on the code is a win in the model, or one of three events. -/
theorem game_le (hw : Wide) (ok : Y.Ok) (C : Calls Y) (g : Y.Table) (final : Bool) (A : Adversary Y) :
    Common.fixed g (game C g final A) True ≤ Common.fixed g (played C.base A >>= fun e =>
      (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged final e) True := by
  have n : (⟨.ofNat _ Y.s.n⟩ : Usize).val = Y.s.n := by
    have := ok.1.2
    show Y.s.n % 2 ^ System.Platform.numBits = _
    exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq <;> simp [*] <;> omega)
  obtain ⟨r, er, hr⟩ := spec_imp_exists (setting_new_spec ⟨.ofNat _ Y.s.n⟩)
  rw [n, if_pos ok.1] at hr
  obtain ⟨x, rfl, hx⟩ := hr
  simp only [← mean_ind_true, game, played, Refine.Nilas.Code.value_ok er, fixed_then, fixed_over, fixed_draw, fixed_now, mean_bind,
    mean_map, mean_pure]
  refine mean_mono _ fun a _ => mean_mono _ fun k _ => ?_
  let φ (r : (Output × Notes Y) × Views.State Y.St) := mean (Common.fixed g (judged final ⟨a, k, r.1.1, r.1.2, r.2⟩))
    fun w => ind (w ∨ r.1.2.forged.isSome ∨ r.1.2.met)
  have stop {r} (h : Notes.Stopped (Y := Y) r.1.2) : 1 ≤ φ r := le_mean _ fun w _ => (ind_pos (.inr h)).ge
  have e : mean (below g a k (run C.base a (fun i => (k i).1) A) .empty) φ = mean (below g a k
      ((A (a, fun i => (k i).1)).serve (relay C.base a fun i => (k i).1) _) .empty) fun r =>
        mean (below g a k (closing a r.1.1 r.1.2) r.2) φ :=
    (congrArg (mean · φ) (below_bind g a k _ (fun r : Output × Notes Y => closing a r.1 r.2) _)).trans (mean_bind ..)
  refine le_trans ?_ e.ge
  refine (follows_run (follows hw hx) _ (rel_start ok) _ _ (fun _ => ind_le_one _) fun u v r => ?_).trans
    (by rw [one_mul, add_zero])
  rcases r with r | ⟨e, r⟩
  · rw [closing_stopped _ r, below_pure, mean_pure]
    exact (ind_le_one _).trans (stop r)
  · by_cases win : @wins _ Y (C.X (C.O g a)) (C.O g a) x final u.1 u.2
    · obtain ⟨t', e', h⟩ := r.wins hw hx win
      rw [← e, e', mean_pure]
      refine (ind_le_one _).trans (h.elim (fun h => stop h) fun h => ?_)
      simp only [φ, h, mean_pure, true_or, ind_true, le_refl]
    · exact (ind_neg win).le.trans zero_le
/-- The union bound over the verdict and the three events. -/
theorem whole_split (p : Views.O Y.St (End Y)) (final : Bool) :
    whole (p >>= fun e => (fun w => w ∨ e.t.forged.isSome ∨ e.t.met) <$> judged final e) ≤ whole (p >>= judged final) +
      (whole ((fun e => e.t.forged.isSome ∧ ¬ e.Seeded) <$> p) + whole (End.Seeded <$> p) + whole ((fun e => e.t.met) <$> p)) := by
  simp only [whole_eq_lazy, ← Env.law_random, Env.law_true, mean_lawWith_seq, mean_lawWith_map, ← mean_add]
  refine mean_mono _ fun s _ => mean_mono _ fun r _ => ?_
  rw [← mean_add_const]
  refine mean_mono _ fun w _ => (ind_or_le ..).trans (add_le_add le_rfl ((ind_or_le ..).trans (add_le_add ?_ le_rfl)))
  exact (ind_mono (by tauto)).trans (ind_or_le ..)
omit [Lock] in
theorem carried : Carried := by
  intro _ Y C A k qH qG qA hw ok hk h
  refine ⟨valid ok, fun final => ?_, counts ok C.base hk h, forger_counts ok C.base hk h⟩
  have e (i) : 0 ≤ Y.K.scheme.euf World.rom.env (toForger C.base A i) := Env.pr_nonneg _ _
  have s := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => e i
  refine (lintegral_mono fun g => game_le hw ok C g final A).trans ((whole_split _ final).trans ?_)
  rw [model_eq, loss, ENNReal.ofReal_add (show 0 ≤ Views.chance _ _ _ from ENNReal.toReal_nonneg) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add s (by positivity)]
  refine add_le_add le_rfl (add_le_add (add_le_add (forged_le C A) ((seeded_le ..).trans_eq ?_)) ((met_le ok _ hk h).trans_eq ?_))
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
omit [Lock] in
theorem secure : Secure := by
  intro _ Y C A k qH qG qA hw ok hk hc W eS μ e δ o₀ fit he near hδ
  obtain ⟨v, win, calls, -⟩ := carried Y C A k qH qG qA hw ok hk hc
  exact (win true).trans (ENNReal.ofReal_le_ofReal (add_le_add (Views.unforgeable Y.St W eS μ e δ v fit he near hδ o₀ _ _ _ _
    (fun a => (calls a).1) (fun a => (calls a).2.1) fun a => (calls a).2.2) le_rfl))
omit [Lock] in
theorem secureNotarize : SecureNotarize := by
  intro _ Y C A k qH qG qA hw ok hk hc W eS μ o₀ fit
  obtain ⟨v, win, calls, -⟩ := carried Y C A k qH qG qA hw ok hk hc
  exact (win false).trans (ENNReal.ofReal_le_ofReal (add_le_add (Views.unforgeableNotarize Y.St W eS μ v fit o₀ _ _ _ _
    (fun a => (calls a).1) (fun a => (calls a).2.1) fun a => (calls a).2.2) le_rfl))
omit [Lock] in
theorem verifier : Verifier := verifier_core

end Refine.Freshet.Code
