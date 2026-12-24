import Refine.GraupelReshare.Statement.RawGame
import Refine.GraupelReshare.Raw
import Refine.GraupelReshare.Main
import Refine.Graupel.RawGame
/-! # The crates graupel and graupel-reshare: the bound against an adversary that reads the bytes of the hashes -/
set_option exponentiation.threshold 500
noncomputable section
namespace Refine.GraupelReshare.Raw
open Classical Common Common.Threshold _root_.Graupel MeasureTheory Refine.Graupel
open Graupel.Reshare (Oracles Seat)
open Refine.Graupel.Raw (Point Block answered up lift moved up_via up_answered serve_answered aside_lift aside_first aside_last aside_map
  costs_up costs_aside fixed_via fixed_each decided)
open Graupel.Proof.Whole (Costs costs_call costs_map costs_le costs_ite costs_elim costs_via costs_serve costs_of_calls costs_drawn)

variable {L : ℕ} (D : Deployment) (moment : Moment) (C : Finset (Seat D.L)) (A : Attacker D L)
instance (c : Calls) : Fintype (Replies L c) := by cases c <;> infer_instance
instance (c : Calls) : MeasurableSingletonClass (Replies L c) := ⟨fun _ => trivial⟩
/-- The relay, and the model's game, with the calls for bytes passed on. -/
abbrev rules := Reshare.model (kem := D.M.kem) D.F
abbrev won := Reshare.goal (kem := D.M.kem) D.F
def relayed (v : D.τ.Pub × (Seat D.L → Option D.model.State)) :
    Prog (Move D.model ⊕ Point) (Two Move.Reply fun _ => Block L) (Forgery D.τ) := Prod.fst <$>
  (A (v.1, fun s => (v.2 s).map D.machine)).serve (lift D.host)
    ⟨v.1, [], fun r => ⟨fun i => (v.2 (r, i)).isSome, [], fun _ _ => .idle, fun _ _ => none,
      if r = 0 then D.file (D.names v.1.2 0) 0 v.1.1 else []⟩, fun _ => 0, fun _ _ => none⟩
def whole : Prog Calls (Replies L) Prop := up D.model.setup >>= fun d =>
  (relayed D A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (lift (rules D).answer)
    ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩ >>= fun r => up (won D moment r.1 r.2)
theorem on_bytes (g : Point → Block L) : (rules D).game C (won D moment)
    (D.relay fun v => (A v).via (answered g)) = (whole D moment C A).via (answered g) := by
  simp only [whole, via_bind, up_answered, Model.game, Model.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun d => congrArg (· >>= _) ?_)
  rw [← serve_answered]
  unfold relayed Deployment.relay
  rw [via_map, serve_answered]
/-- The calls of plain as moves of the model's game. -/
def plainMoves : (c : Move D.model ⊕ Point) →
    Prog (Move D.model ⊕ Kept) (Two Move.Reply (Held L)) (Two Move.Reply (fun _ => Block L) c)
  | .inl m => call (R := Two Move.Reply (Held L)) (.inl m)
  | .inr x => (plain L (.inr x)).via fun
    | .inl z => call (R := Two Move.Reply (Held L)) (.inl (.oracle z))
    | .inr k => call (R := Two Move.Reply (Held L)) (.inr k)
theorem relay_behind (v) : D.relay (behind D A) v = aside (held D.σ L) ((relayed D A v).via (plainMoves D)) := by
  unfold relayed Deployment.relay behind
  rw [via_map, aside_map, aside_lift, moved (h := lift D.host) (a' := plainMoves D) ?_]
  rintro (x | y) s
  · rw [plainOn, serve_call, lift, lift]; exact (up_via (a := plainMoves D) (fun _ => rfl) (D.host x s)).symm
  · rw [plainOn, serve_via, lift, via_map, via_call, plainMoves, ← serve_still]
    exact congrArg (fun h => Prog.serve h _ s) (funext fun c => funext fun s => by cases c <;> rfl)
theorem on_table : (rules D).game C (won D moment) (D.relay (behind D A)) =
    aside (held D.σ L) ((whole D moment C A).via (plain L)) := by
  have e {α : Type} (p : Prog Oracles Oracles.Ans α) : (up p).via (plain L) = up p := up_via (fun _ => rfl) p
  simp only [whole, via_bind, e, aside_first, aside_last, Model.game, Model.play, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun d => congrArg (· >>= _) ?_)
  rw [relay_behind, aside_lift]
  rw [moved (h := lift (rules D).answer) (a' := plain L) ?_]
  rintro (x | y) s
  · rw [plainMoves, serve_call, lift, lift, e]
  · rw [plainMoves, serve_via, lift, via_map, via_call, ← via_self (plain L (.inr y)), ← serve_still, via_self]
    exact congrArg (fun h => Prog.serve h _ s) (funext fun c => funext fun s => by cases c <;> rfl)
variable {D A} {qH M : ℕ}
theorem costs_relayed (a b : ℕ) (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) (v) :
    Costs (Sum.elim (fun m => if m.isOracle then a else b) fun _ => a) (relayed D A v) (a * qH + b * M) := by
  refine costs_map (costs_serve (w := fun c => a * (hashes D c).toNat + b * (!hashes D c).toNat) (fun c s => ?_)
    ((costs_of_calls (h _).1 fun _ => le_rfl).plus (costs_of_calls (h _).2 fun _ => le_rfl)) _)
  rcases c with x | y
  · refine costs_up (((costs_of_calls (w := fun m => a * (Move.isOracle m).toNat) (D.host_calls id x s).law fun _ => le_rfl).plus
      (costs_of_calls (w := fun m => b * (!Move.isOracle m).toNat) (D.host_calls (!·) x s).law fun _ => le_rfl)).weaken (fun m => ?_) ?_)
    · cases e : m.isOracle <;> simp [e]
    · simp [hashes]
  · exact costs_map (costs_call _ (by simp [hashes]))
theorem costs_answer (x g) : Costs (fun _ => 1) ((rules D).answer x g) (if x.isOracle then 1 else 8960) := by
  rcases x with z | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => costs_drawn fun _ => costs_le (m := 0) (n := 8960)
      (costs_serve (w := fun _ => 1) ?_ (costs_via (w := fun _ => 1) (fun _ => costs_call _ le_rfl)
        (costs_map (costs_serve ?_ ((Reshare.rated_core (d := 1) (b := 0) (e := 0) ..).mono (by decide)) _))) _) (fun _ => trivial) le_rfl) trivial
    · rintro (z | z) u; exacts [costs_map (costs_call _ le_rfl), z.elim]
    · rintro (z | z | z) u; exacts [costs_map (costs_call _ le_rfl), trivial, trivial]
  · trivial
  · exact x.elim
attribute [local irreducible] Reshare.rings in
theorem asks_whole (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) :
    Asks (whole D moment C A) (qH + 2 ^ 14 * (M + 1)) := by
  refine Costs.calls (w := fun _ => 1) (costs_le (n := 3) (m := 1 * qH + 8960 * M + 4) (costs_up ?_) (fun d => costs_le
    (costs_serve (fun c s => ?_) (costs_relayed 1 8960 h _) _) (fun r => costs_up ?_) le_rfl) (by omega)) fun _ => le_rfl
  · refine costs_le (n := 0) (m := 3) (Reshare.costs_closed (Reshare.rings D.L D.M.kem)) (fun _ => costs_le (n := 3) (m := 0)
      (costs_via (w := fun _ => 1) (fun _ => costs_call _ le_rfl) ?_) (fun _ => trivial) le_rfl) le_rfl
    exact fun _ _ _ _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  · rcases c with x | y; exacts [costs_up (costs_answer x s), costs_map (costs_call _ le_rfl)]
  · exact ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun _ => trivial⟩⟩⟩⟩
theorem bounded (h : ∀ v, Law.Calls (hashes D) (A v) qH ∧ Law.Calls (!hashes D ·) (A v) M) :
    ∀ v, Law.Calls Move.isOracle (D.relay (behind D A) v) qH ∧ Law.Calls (!Move.isOracle ·) (D.relay (behind D A) v) M := fun v => by
  have side (a b : ℕ) : Costs (fun m => if m.isOracle then a else b) (D.relay (behind D A) v) (a * qH + b * M) := by
    rw [relay_behind]
    refine costs_aside _ (costs_via (fun c => ?_) (costs_relayed a b h v))
    rcases c with x | y
    · exact costs_call _ le_rfl
    · refine costs_via (w := Sum.elim (fun _ => a) fun _ => 0) (by rintro (z | z) <;> exact costs_call _ le_rfl) ?_
      rw [plain]
      split
      exacts [⟨le_rfl, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => trivial⟩]
  exact ⟨((side 1 0).mono (by omega)).calls fun m => by cases m.isOracle <;> simp,
    ((side 0 1).mono (by omega)).calls fun m => by cases m.isOracle <;> simp⟩
attribute [local irreducible] whole in
theorem unforgeable : Unforgeable := fun D L moment C ε A qH M hL hC hε hE hA => by
  let G := (whole D moment C A).via (reading D.σ L)
  have : IsProbabilityMeasure (drawn L) := by unfold drawn; infer_instance
  refine ⟨fun r => (Env.fixed r).Pr G, Integrable.of_bound (Refine.Tables.measurable_pr G).aestronglyMeasurable 1 (.of_forall fun r => ?_),
    fun r => ((Main.carried D moment C _).1 _).trans_eq ?_, ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (by norm_num) (Env.pr_nonneg _ _), Env.pr_le_one _ _⟩
  · let a : Bytes' L | .inl z => table D.σ r z | .inr x => r (.inr x)
    simp only [Model.adv, Env.Pr, Env.law_fixed, on_bytes, G]
    rw [fixed_via (table D.σ r) _ a (by rintro (z | x) <;> rfl), fixed_via r _ a ?_]
    rintro (z | x)
    · rw [reading, Threshold.Witness.fixed_bind]
      refine (PMF.pure_bind ..).trans ?_
      rw [Threshold.Witness.fixed_bind, fixed_each r _ _ (fun k => r (.inr (spot z k))) fun _ => rfl, PMF.pure_bind]
      rfl
    · rfl
  · have s := (step D.σ L ((fun a => decide a) <$> whole D moment C A) _ hL (Law.calls_map.2 (asks_whole moment C hA))).1
    rw [via_map, via_map, aside_map, lazy_map, lazy_map, decided, decided, ← on_table] at s
    have b : Reshare.forge (kem := D.M.kem) D.F moment C (D.relay (behind D A)) ≤ boundAt (kem := D.M.kem) D.F C ε qH M (D.relay (behind D A)) moment := by
      cases moment
      · exact Reshare.unforgeable D.E D.L D.M.kem D.F C ε _ qH M hC hε hE (bounded hA)
      · exact Reshare.unforgeable_at_last_message D.E D.L D.M.kem D.F C ε _ qH M hC hε hE (bounded hA)
    rw [drawn, Refine.Tables.integral_pr]
    simp only [Reshare.forge, Model.adv, Env.Pr, Env.law_random] at b ⊢
    linarith [(abs_le.1 s).2]
end Refine.GraupelReshare.Raw
