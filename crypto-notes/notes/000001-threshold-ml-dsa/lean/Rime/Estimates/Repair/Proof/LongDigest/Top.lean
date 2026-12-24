import Rime.Estimates.Repair.Proof.LongDigest.Form
import Rime.Estimates.Repair.Proof.LongDigest.Plant
import Rime.Estimates.Repair.Proof.LongDigest.Sim
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Cd
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen.Toss
open scoped ENNReal
variable {G : Setting} {T : Signer G}
def regroup : (z : Spot G ⊕ Low₀ T) → (z' : Masks G ⊕ (Bool × Place G) ⊕ Low₀ T) × (Two Masks.Ans (Far T) z' → Two Spot.Ans (Below T) z)
  | .inl (.inl m) => ⟨.inl m, id⟩ | .inl (.inr a) => ⟨.inr (.inl a), id⟩ | .inr z => ⟨.inr (.inr z), id⟩
theorem formed_le (tl : Tools) (hc : ∀ x, Countable (T.A x)) (hh : Honest G.W.h) (C' : PieceSet G) (ld : Party G) (c : Win) (B : Caller T)
    (y₀ : Key × Dig × Mat) : pr (laws Masks.law (low T)) ((run C' ld c B 10 (start y₀)).via formed) ≤
      pr (laws (digest T).ν (low T)) (.draw (unif (Key × Dig × Mat)) (layered C' ld c B)) := by
  have k := keeps_of tl (ν := laws (digest T).ν (low T)) (ν' := laws Masks.law (far T)) regroup
    (by rintro ((a | a) | a) ((b | b) | b) e <;> simp_all [regroup]) (by rintro ((a | a) | a) <;> exact PMF.map_id _)
  have (z : Masks G) : Countable z.Ans := by cases z <;> infer_instance
  rw [← k]
  refine pr_pin _ fun f => ?_
  have e : (fun z => ((regroup (T := T) z).2 <$> call (regroup z).1).via (pin f)) = settle f := by
    funext z; rcases z with (z | z) | z <;> rfl
  rw [via_via, via_via, funext (formed_pin f), plant C' ld c B f tl]
  exact ((avg_le_avg fun y _ => sim C' ld f c B hc hh y y₀).trans (pr_draw ..).ge).trans_eq
    (congrArg (fun r => pr (far T) ((Prog.draw _ (layered C' ld c B)).via r)) e.symm)
theorem forms (tl : Tools) : Forms := fun G T c C' ld w B v M fit hv hM => by
  have one (y) := (form_hop C' ld c B tl (w := w) hv hM (start y)).trans (add_le_add
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (formed_le tl fit.count fit.honest C' ld c B y)) le_rfl)
  show (boxed C' ld 10 T c).chance B ≤ _
  rw [chance_boxed, chance_layered]
  refine ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (one 0)) ((avg_le_avg fun y _ => ?_).trans (avg_const ..).le)
  exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (ENNReal.toReal_nonneg.trans (one 0))).2 (one y)

variable {α : Type}
theorem weigh_look (d : Opened G) (z : Ora T) (k : ℕ) : Weigh Op.isOra k (look (reads d z)) (max k 2) := by
  have o (z : Ora T) : Weigh Op.isOra k (look (ora z)) (max k 2) := weigh_below rfl (le_max_left ..)
  have r (b a) : Weigh Op.isOra k (look (row (T := T) b a)) (max k 2) := weigh_side _ (by omega)
  cases z with
  | h x =>
    cases x with
    | coin p j c =>
      simp only [reads]; split
      exacts [o _, weigh_mono (n := 2) ⟨by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩ (le_max_right ..)]
    | rho V c => simp only [reads]; (repeat' split) <;> first | exact r .. | trivial
    | _ => exact o _
  | _ => exact o _
theorem digest_profile : (digest T).Profile Op.isOra Op.isOra (max · 2) := fun x s h => by
  cases x <;> first | exact (Bool.false_ne_true h).elim | exact ⟨_, rfl, weigh_look _ _⟩
theorem look_calls {p : Look T α} {n : ℕ} (h : Law.Calls (onBelow fun _ => true) p n) : Law.Calls (onBelow Op.isOra) (look p) n :=
  Law.calls_mono (calls_via (k := 1) h fun | .inl _ => calls_call _ le_rfl | .inr _ => calls_call _ le_rfl) (one_mul _).le
theorem look_sends (p : Look T α) : Law.Calls (onBelow (!Op.isOra ·)) (look p) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask z k ih => rcases z with z | z <;> exact ⟨le_rfl, ih⟩
theorem host_counts (x : Op T) (s : Dig × Opened G) (hx : ¬ x.isOra) :
    Law.Calls (onBelow Op.isOra) (host x s) (G.n + 1) ∧ Law.Calls (onBelow (!Op.isOra ·)) (host x s) 1 := by
  cases x <;> first | exact (hx rfl).elim | exact ⟨Law.calls_map.2 (calls_call _ (Nat.zero_le _)), Law.calls_map.2 (calls_one _)⟩ | skip
  refine ⟨calls_le (n := G.n * 0) (look_calls (calls_each fun j => ?_)) (fun _ => calls_add (n := G.n * 1) (look_calls (calls_each fun j => ?_))
    fun _ => calls_le (n := 0) (m := 1) (calls_call _ le_rfl) (fun r => ?_) le_rfl) (by omega),
    calls_le (look_sends _) (fun _ => calls_le (look_sends _) (fun _ => calls_add (m := 0) (calls_one _) fun r => ?_) le_rfl) le_rfl⟩
  · split
    exacts [trivial, Law.calls_map.2 (calls_call _ le_rfl)]
  · split
    exacts [trivial, calls_one _]
  · cases r
    exacts [trivial, Law.calls_map.2 (look_calls (calls_one _))]
  · cases r
    exacts [trivial, Law.calls_map.2 (look_sends _)]
theorem digest_passes (tl : Tools) {B : Caller T} {v : Gains} {M : ℕ} (hv : v.Bounds Op.isOra B) (hM : Sends Op.isOra B M) :
    (v.under (max · 2) ((G.n + 1) * (M + 2))).Bounds Op.isOra ((digest T).run B) ∧ Sends Op.isOra ((digest T).run B) M := by
  have ps := tl.passes _ _ _ _ _ _ _ _ (digest T) _ _ _ digest_profile
  have ow (c) := tl.owns _ _ _ _ _ _ _ _ (digest T) _ c B M hM
  refine ⟨ps.1 ⟨(0, none)⟩ B v _ ((ow _).1 (fun _ => True) _ ⟨fun _ => trivial,
      fun x s hx _ => spends_of (host_counts x s hx).1 (leaves_true _), fun _ _ _ => trivial⟩) hv,
    ps.2.1 B _ ((ow _).2.1 (fun _ m => m) _ ⟨fun _ => le_rfl, fun x s m hx => ?_, fun _ _ _ => trivial⟩)⟩
  exact Law.spends_of_calls (host_counts x s hx).2 (by omega) fun _ _ l => by omega
theorem closes_of (tl : Tools) (opens : Opens) (ends : Ends @Keygen.bottom) : Closes := fun G T c C' ld w B v M fit hv hM => by
  obtain ⟨hv', hM'⟩ := digest_passes tl hv hM
  have a := forms tl G T c C' ld w B v M fit hv hM
  obtain ⟨b, d⟩ := opens G T c C' ld w _ _ M fit hv' hM'
  have e := ends G T c C' ld w _ _ M fit hv' hM'
  dsimp only at a b d e ⊢
  rw [bottom, tl.composes, toll]
  linarith
end Rime.Estimates.Repair.Still.Keygen.Cd
