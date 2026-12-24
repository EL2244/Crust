import MoulinMajority.Counted.Proof.Coordinator.JudgeStub
import MoulinMajority.Counted.Proof.Coordinator.LastGrant
import MoulinMajority.Counted.Proof.Coordinator.LastWins
import MoulinMajority.Counted.Proof.Coordinator.PlanLast
import MoulinMajority.Counted.Proof.Programs.GameBroken
open Cost MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}

theorem size_pos (w : Val) : 1 ≤ w.size := by cases w <;> simp [Val.size]
theorem parts_made (k : Kit G) (level : ℕ) : Made (2 ^ 23 - 2 ^ 10) fun g => ∀ E β π [Lends E G k β π] δ f (z : ℕ → Search G) b ψ [Searches E z b ψ] N n
    (o : LayerOutput G (End G)) (s : State G) u w a t x, 1 ≤ b → n + N < 2 ^ 299 → logs β n o.2.2 u → state β n s w → sized 2 o.2.1.1 a →
    sized β o.1.1 t → maybe (account N) o.1.2.1 x →
    _root_.Cost.Ex E δ (oraPort β f) (pair (pair (pair (pair u w) a) t) x) (lost' level o s) (sized 2) g
                  (2 ^ 43 + 2 ^ 21 + 2 ^ 21 * π + 21 * f + 2 ^ 9 * ψ + N * (7 * 2 ^ 47 + 2 ^ 21 + 2 ^ 11 * π) + n * (482 * 2 ^ 38 + 3811 * π + f)) :=
  ⟨_, fun E β π L δ f z b ψ _ N n o s u w a t x b1 e h h' p q r => by
    have : Has (logs β n) o.2.2 u := ⟨h⟩; have : Has (state β n) s w := ⟨h'⟩; have : Has (sized 2) o.2.1.1 a := ⟨p⟩
    have : Has (sized β) o.1.1 t := ⟨q⟩
    have g := Chain.Ex.next (E := E) (δ := δ) (J := oraPort β f) (v := pair (pair (pair (pair u w) a) t) x) (r' := sized 2)
      (k := fun named => outputWins o.2.1 o.2.2 s o.1.1 >>= fun a => broken' () s >>= fun a' =>
        pure (a || a' || decide (SharesMisfiled o.2.2 s ∨ Ungranted' o.2.2 s) || named))
      (Ex.caseOption (fun x : Option (ByteBlame.Account G) => x.elim (pure false) fun y => pure (decide (Ended (BlameFails level) y s)))
        (ev_snd r) (Chain.Ex.done (ev false)) fun y => Chain.Ex.done ((use2 (ev y.a) (ev s) fun u w =>
          (ended_made k level).spec E β π z b ψ N n y.a s u w b1 e).bool decide_eq_true_iff))
      fun named x₀ h₀ => have : Has (sized 2) named x₀ := ⟨h₀⟩
      Chain.Ex.next (((ev (pair (pair (pair u w) a) t) (r := fun x y => y = x) (c := .comp .fst .fst) (m := 3) (h := ⟨_, _, rfl, rfl, le_rfl⟩))
        |> Ex.from) fun _ e₀ => e₀ ▸ (wins_made k).spec E β π δ f n o.2.2 s o.2.1 o.1.1 u w a t (by omega) h h' p q)
      fun won x₁ h₁ => have : Has (sized 2) won x₁ := ⟨h₁⟩
      Chain.Ex.next (exUse2 (ev s) (ev s) fun u w _ => (broken_made k).spec E β π δ f n s u w (by omega))
      fun lost x₂ h₂ => have : Has (sized 2) lost x₂ := ⟨h₂⟩
      have g₁ := evOr (use2 (ev o.2.2 (h := Var.out E)) (ev s) fun u w => (unfiled_made k).spec E β π n o.2.2 s u w (by omega))
        (use2 (ev o.2.2 (h := Var.out E)) (ev s) fun u w => (ungranted_made k).spec E β π n o.2.2 s u w (by omega))
      Chain.Ex.done ((evOr (evOr (evOr (ev (won = true)) (ev (lost = true))) g₁) (ev (named = true))).bool (by simp))
    simp only [lost', ends_eq]
    exact g.mono (fun _ _ => id) (by clear g b1 e; rw [max_eq_right (by omega)]; ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
theorem last_proved (k : Kit G) (K : ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)) (hK : ∀ β j d w, K β j d w → logs β j d w.fst) :
    LastCert k K lost' (2 ^ 23) ⟨2 ^ 44, 2 ^ 21, 0, 0, 0, 21⟩ ⟨7 * 2 ^ 47 + 2 ^ 21, 2 ^ 12, 0, 0, 0, 1⟩ := fun level =>
  ⟨.comp (parts_made k level).code (.pair (.pair (.pair (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd)
      (.comp .fst (.comp .fst (.comp .snd .fst)))) (.comp .fst (.comp .fst .fst))) (.comp .fst (.comp .snd (.comp .fst .fst)))),
    fun E β π L δ φ z b ψ _ N N' j o s wo ws e eb ⟨⟨h₀, h₁, _⟩, ⟨h₂, _⟩, j', ej, h₃⟩ hs => by
    refine (((parts_made k level).spec E β π δ φ.ora z b ψ N (j + N') o s wo.snd.snd.fst ws wo.snd.fst.fst wo.fst.fst wo.fst.snd.fst
      ((size_pos _).trans h₀.2) (by omega) ((hK _ _ _ _ h₃).mono (by omega)) (hs.mono (by omega)) h₂ (sized_le (by omega) h₀) h₁).after
      (k := 31) rfl).mono (fun _ _ => id) ?_
    simp only [Price.at]; ring_nf; omega, Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Counted.Cheaters
