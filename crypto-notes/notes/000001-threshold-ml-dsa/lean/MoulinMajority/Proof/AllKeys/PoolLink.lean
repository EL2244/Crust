import MoulinMajority.Proof.All
import MoulinMajority.Proof.AllKeys.PoolKeep
import MoulinMajority.Proof.AllKeys.PoolStep
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
set_option exponentiation.threshold 700
namespace MoulinMajority.AllKeys.Totals
open Classical Shared.Games Moulin.Proof Common Shared.Gauss
open Moulin.Proof.Up (serve_bind)
open scoped ENNReal
variable {G : Setup} (g : Oracles)

theorem val_le_kept {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : σ → τ → Prop) (Dead : σ → Prop) (Inv : τ → Prop)
    (zero : ∀ a s, Dead s → fin a s = 0) (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2) (last : ∀ a s t, Rel s t → Inv t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → ¬ Dead s → (∀ r s', Dead s' → F (r, s') = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) (s t) (rel : Rel s t) (inv : Inv t) : val h fin p s ≤ val h' fin' p t :=
  val_le_live (fun s t => Rel s t ∧ Inv t) Dead zero stays (fun a s t e => last a s t e.1 e.2) (fun x s t F F' e live dead le =>
    (step x s t F (fun r => if Inv r.2 then F' r else ⊤) e.1 live dead fun r s' t' e' => by
      dsimp only; split_ifs with i; exacts [le r s' t' ⟨e', i⟩, le_top]).trans_eq
      (Up.mean_congr _ fun r hr => if_pos (keep x t e.2 r hr))) p s t ⟨rel, inv⟩

def cappedPay : Pay (onSign G g) Win := fun o s =>
  avg (onBox G g (Sim.last o s.1) s.2) fun r => fixed g (cappedLast G.caps r.1 r.2) true
theorem capped_links (A : Prog (Move G) Move.Reply Win) (hG : G.Ok) :
    worth Task.plan (midMode g) (lined g) A (GameState.init.2, false) ≤ worth Task.plan (simMode g) (cappedPay g) A (GameState.init.2, []) := by
  refine val_le_kept (UpLinked g) Void (fun z => Orderly z.1.committed z.2.2) (fun _ _ d => if_pos d) (void_stays parts) orderly_stays
    (fun o z z' link inv => (wins G g z z' o hG link).trans_eq (Up.mean_congr _ fun r hr => ?_))
    (fun x z z' F F' => link_step hG x z z' F F') A _ _
    ⟨[], [], 0, rfl, (kept_holds G g hG).1, ⟨rfl, nofun, nofun, rfl, nofun⟩, rfl, rfl⟩ fun _ => ⟨.nil, nofun, le_rfl⟩
  rw [last_within _ (takes_last o _ _ (within_of_linked hG link inv) r hr)]
theorem capped_unrolls (A : Adversary G Win) : fixed g ((capped G.caps).play ((simulator G).run A)) true =
    worth Task.plan (simMode g) (cappedPay g) (A ()) (GameState.init.2, []) := by
  let H := host (mode (Sim.hooks (G := G)) Sim.firstCommit)
  let B := IdealSigner.answer G.caps (IdealSigner.step G.caps)
  have e : (capped G.caps).play ((simulator G).run A) = (A ()).serve (Law.nest H B) (GameState.init, []) >>= fun r =>
      (Sim.last r.1 r.2.1.2).serve B r.2.2 >>= fun y => cappedLast G.caps y.1 y.2 := by
    rw [show (capped G.caps).play ((simulator G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, sim_run, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc, H, B, cappedLast]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : GameState G × List KeyState) =>
    (Sim.last o z.1.2).serve B z.2 >>= fun y => cappedLast G.caps y.1 y.2) (A ()) (GameState.init, [])).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) (GameState.init, [])).symm
  · simp only [step, StateT.run]
    rw [(boxHom_carries g).answer Task.plan x z.1.1]
    simp only [boxHom, Law.nest, H, B, host, Up.fixed_map, PMF.map_comp]
    rw [show ∀ p : OverIdeal (x.Reply × GameState G), fixed g (p.serve (IdealSigner.answer G.caps (IdealSigner.step G.caps)) z.2) = onBox G g p z.2
      from fun _ => rfl, onBox_map, PMF.map_comp]
    rfl
  · rw [Up.fixed_bind]
    exact (bind_true _ _).symm
theorem capped_upper (A : Adversary G Win) (ok : G.Ok) : upper g (adversaryWins true) A ≤
    G.maxRuns / 2 ^ 690 + .ofReal (samplerFactor G) * fixed g ((capped G.caps).play ((simulator G).run A)) true :=
  (cuts G g A).trans (add_le_add (handsSplit_holds G g _ ok) ((wides_of keeps planned G Win g _ _ _ ok).trans
    ((mul_le_mul_right ((Round.sums_of keeps planned passed G Win g _ _ _ ok).trans
      (mul_le_mul_right ((capped_links g _ ok).trans_eq (capped_unrolls g A).symm) _)) _).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; rfl))))

theorem counts_holds : Counts := by
  intro G A ok
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game (adversaryWins true)).play A) true ≤
      ENNReal.ofReal (samplerFactor G) * fixed g ((capped G.caps).play ((simulator G).run A)) true +
        fixed g (.ret false : Box.X Bool) true + d := by
    obtain ⟨hU, he⟩ := ends G Win g (adversaryWins true) A ok (outer_verdict true)
    rw [he]
    refine (earlyOpenings G Win (later G g) (paid g (adversaryWins true)) (A ()) _ ok hU).trans
      ((add_le_add (capped_upper g A ok) le_rfl).trans (le_of_eq ?_))
    rw [fixed, PMF.pure_apply, if_neg (by decide), hd]
    ring
  have l := lazy_le Box.Ora.law _ _ _ _ d fix
  rw [lazy, PMF.pure_apply, if_neg (by decide), add_zero] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := samplerFactor G)) (PMF.apply_ne_top (lazy Box.Ora.law
    ((capped G.caps).play ((simulator G).run A)) fun _ => none) true)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨m, dt⟩) l
  rw [ENNReal.toReal_add m dt, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ samplerFactor G from (Real.exp_pos _).le)] at this
  rw [chance_eq, chance_eq, add_comm]
  exact this.trans (add_le_add le_rfl (terms_le G.maxRuns))
end MoulinMajority.AllKeys.Totals
