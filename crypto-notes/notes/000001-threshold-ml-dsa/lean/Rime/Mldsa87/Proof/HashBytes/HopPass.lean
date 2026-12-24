import Common.Hops.Proof.SolverShape
import Rime.Mldsa87.Proof.GainsPass
import Rime.Mldsa87.Proof.HashBytes.Hop
import Rime.Mldsa87.Proof.KeyGeneration.Plan
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Streamed
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
variable {G : Setting} {T : Signer G} (S : Streams T) {α : Type}
theorem route_calls (c : Ask G T.P → Bool) (z : Ask G T.P) : Law.Calls c (S.route z) (1 * (c z).toNat) := by
  cases z
  · exact Law.calls_map.2 (calls_call _ (by omega))
  all_goals exact calls_call _ (by omega)
theorem step_calls {c : Ask G T.P → Bool} {p : Prog (Ask G T.P) (Ask.Reply T.A) α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls c (p.via S.route) n := by simpa only [one_mul] using calls_via h (route_calls S c)
theorem fit {C' ld w} (h : Keygen.Fit T C' ld w) (count : ∀ x, Countable (S.A x)) : Keygen.Fit S.signer C' ld w :=
  ⟨h.pos, h.le, h.honest, h.sub, h.lead, h.small, count, h.sound, fun g a r x l =>
    ⟨step_calls S (h.work g a r x l).1, step_calls S (h.work g a r x l).2⟩⟩
theorem calls_low {Z : Type} {V : Z → Type} {c : Z → Bool} {p : Prog Z V α} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls (onSide c) (lower p) n := by
  have := calls_via (c' := onSide c) (k := 1) (r := fun z => call (R := Two Nothing V) (Sum.inr z)) h
    fun z => calls_call _ (by simp)
  rwa [one_mul] at this
theorem calls_dry {Q Z : Type} {R : Q → Type} {V : Z → Type} {c : Z → Bool} {r : (x : Q) → Prog Z V (R x)}
    (h : ∀ x, Law.Calls c (r x) 0) (p : Prog Q R α) : Law.Calls c (p.via r) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact calls_add (n := 0) (m := 0) (h x) ih
theorem answer_calls {w : ℕ} (h : ∀ g a r x l, Law.Calls (fun _ => true) (T.step g a r x l) w) (C' : PieceSet G)
    (x : Dealt.Call S.signer) (s) (hx : ¬ x.isOra) : Law.Calls (watched S) (Dealt.answer C' x s) w := by
  cases x with
  | s x => exact (hx rfl).elim
  | f y => exact (hx rfl).elim
  | tries => exact calls_ite (Law.calls_map.2 (calls_sample _)) trivial
  | request i l free y =>
    rw [Dealt.answer]; split
    · rename_i k _ _
      refine Law.calls_map.2 ?_
      have (z : Ask G T.P) : Law.Calls (watched S) (Dealt.serves (T := S.signer) i k z) (1 * true.toNat) := by
        cases z with
        | pair j u => exact calls_ite (calls_one _) trivial
        | _ => exact calls_one _
      simpa only [one_mul] using calls_via (step_calls S (h ..)) this
    · trivial
  | _ => trivial
theorem finish_calls (c o s) : Law.Calls (watched S) (finish (T := S.signer) c o s) 0 := by
  refine calls_ite trivial ?_
  cases s.group with
  | none => trivial
  | some g =>
    show Law.Calls _ (verdict ..) 0
    rw [Sess.verdict_via]
    exact calls_dry (fun _ => calls_call _ le_rfl) _
theorem hop {μ : ℝ} (hμ : 0 ≤ μ) (H : S.Sound μ) (a : ∀ x, Countable (T.A x)) (z : ∀ x, Countable (S.Z x)) {w : ℕ}
    (h : ∀ g a r x l, Law.Calls (fun _ => true) (T.step g a r x l) w) (c : Win) (C' : PieceSet G) {B} {v : Gains} {N : ℕ}
    (b : v.Bounds Dealt.Call.isOra B) (n : Sends Dealt.Call.isOra B N) :
    (dealtGame S.signer c C').chance B ≤ (dealtGame T c C').chance (S.toValues.run B) + max 0 (v.search 1 (w * (N + 2)) μ) := by
  refine (until_short S C' H a z c B).trans (add_le_add_right ?_ _)
  have own : (onStreams S C' c).Own Dealt.Call.isOra (onSide (watched S)) B (w * (N + 2)) :=
    (tools.owns _ _ _ _ _ _ _ _ _ _ _ B N n).1 (fun _ => True) w ⟨fun _ _ _ _ _ _ _ => trivial,
      fun x s hx _ => Law.calls_iff.1 (calls_low (answer_calls S h C' x s hx)),
      fun o s _ => Law.calls_mono (calls_low (finish_calls S c o s)) (Nat.zero_le _)⟩
  have pro : (onStreams S C' c).Profile Dealt.Call.isOra (fun _ => false) fun _ => 1 := by
    intro x s hx
    cases x <;> try cases hx
    · exact ⟨lower (call (Dealt.Ora.s _)), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · exact ⟨lower (call (Dealt.Ora.f _)), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  refine ((tools.collides _ _ _ _ (onStreams S C' c) Dealt.Call.isOra (watched S) B).2 v 1 _ pro b).2 (shorts S) μ hμ
    (fun y hy => ?_) own
  cases y <;> try cases hy
  exact H.rare _

def valueAns (_ : Unit) (x : Dealt.Call S.signer) := Prod.fst <$> S.toValues.host x ()
theorem values_reads : S.toValues.Reads Dealt.Call.isOra Dealt.Call.isOra (fun _ => ()) (valueAns S) (· + 1) := by
  refine ⟨fun _ x _ => by cases x <;> rfl, fun _ x k e => ?_⟩
  cases x <;> try cases e
  · exact ⟨rfl, by omega, fun _ => ⟨by omega, fun _ => trivial⟩⟩
  · exact ⟨rfl, by omega, fun _ => trivial⟩
theorem values_steps (c : Dealt.Call T ⊕ T.P → Bool) (n : ℕ) (e : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ n) :
    S.toValues.Steps Dealt.Call.isOra c (fun _ => True) n := by
  refine ⟨fun _ => trivial, fun x _ u _ => ?_, fun _ _ _ => trivial⟩
  cases x
  case s | f => exact (u rfl).elim
  all_goals exact ⟨e _ nofun, fun _ => trivial⟩
theorem leads_values (j : ℕ) :
    ShapedAbove S.toValues Dealt.Call.isOra Dealt.Call.isOra (fun _ => ()) (fun _ => True) (· + 1) 0 1 j False :=
  ⟨_, _, values_reads S, values_steps S _ 0 fun _ e => (congrArg Bool.toNat (eq_false_of_ne_true e)).le,
    values_steps S _ 1 fun _ _ => Bool.toNat_le _, fun _ _ => trivial, False.elim⟩
theorem values_pass {B} {N : ℕ} (n : Sends Dealt.Call.isOra B N) (v : Gains) (g : More) : let B' := S.toValues.run B
    Sends Dealt.Call.isOra B' N ∧ (v.Bounds Dealt.Call.isOra B → (v.under (· + 1) 0).Bounds Dealt.Call.isOra B') ∧
    (g.Bounds Dealt.Call.isOra B → (g.under (· + 1) 0).Bounds Dealt.Call.isOra B') ∧
    (g.Marks Dealt.Call.isOra B → (g.under (· + 1) 0).Marks Dealt.Call.isOra B') := by
  have p := (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (values_reads S)).1
  have P := tools.passes _ _ _ _ _ _ _ _ S.toValues Dealt.Call.isOra Dealt.Call.isOra _ p
  have O := tools.owns _ _ _ _ _ _ _ _ S.toValues Dealt.Call.isOra
  have own : S.toValues.Own Dealt.Call.isOra (onBelow Dealt.Call.isOra) B 0 := by
    simpa only [zero_mul] using (O _ B N n).1 _ 0 (values_steps S _ 0 fun _ e => (congrArg Bool.toNat (eq_false_of_ne_true e)).le)
  have m := More.passes _ _ _ _ _ _ _ _ S.toValues _ _ _ B g 0 p ⟨()⟩ own
  refine ⟨P.2.1 B N ((O _ B N n).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x s m u => ?_, fun _ _ _ => trivial⟩),
    P.1 ⟨()⟩ B v 0 own, m.1, m.2 ⟨2, by decide⟩⟩
  cases x
  case s | f => exact (u rfl).elim
  all_goals exact ⟨Nat.le_add_left .., fun _ => le_rfl⟩
end Rime.Mldsa87.Streamed
