import Refine.GyreHelpedBatch.Witness.Counted
import Refine.GyreHelpedBatch.Witness.HashedShown
import Refine.GyreHelpedBatch.Proof.Play.Hashed.Raw
/-! # The game on bytes can be won and played, and its counts are met -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Witness
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open _root_.GyreHelped.Engine.Witness (KeyDone relayKey)
open Refine.GyreHelped.Witness (Can)
open Refine.GyreHelpedBatch.Play.Witness (calm calm_ok cooked tables_support)
open MeasureTheory
variable {c : Scene} {α : Type}

/-- A request of the game under one random function, as a request of the game on bytes. -/
def onBytes : (x : Query c) → Prog (Raw.Query c) Raw.Query.Reply x.Reply
  | .inl a => call (R := Raw.Query.Reply) (.inl a)
  | .inr z => pure z.law.support_nonempty.some
theorem serve_onBytes {B : Asks c α} (h : B.Calls Sum.isRight 0) (key r ω st) :
    (B.via onBytes).serve (Raw.host key r ω) st = B.serve (host key (Raw.read r) ω) st := by
  induction B generalizing st with
  | ret => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b (h b) st)
  | ask x k ih =>
    rcases x with a | z
    · exact congrArg _ (funext fun y => ih _ (h.2 _) _)
    · exact absurd h.1 (by simp)
theorem relay_quiet (r : Run c.p) (out : Run c.p × Bytes × Bytes) : (relay c r >>= fun _ => pure out).Calls Sum.isRight 0 :=
  Prog.Calls.bind_le (b := 0) (Prog.Calls.via (k := 1) (o := fun _ => false) (fun mv => by
    unfold pass; split
    exacts [.call_zero rfl _, trivial]) (.none _ 0)) (fun _ => trivial) le_rfl

/-- **The game on bytes can be won** with positive chance. In the proof the forger relays one key generation and hands in a published signature. -/
theorem raw_winnable [Wide] (c : Scene) (named : Keys c) (r : Run c.p) (h : 1 ≤ c.groups) (n : ℕ) :
    ∃ B : Raw.Forger c, 0 < Raw.chance (Raw.game named 1 n B) := by
  obtain ⟨k, m, sig, hk⟩ := Play.Witness.drawn
  obtain ⟨ω, hd⟩ := some_table r h k
  let γ₀ : (z : Seat c) → z.V := fun z => (Seat.law z).support_nonempty.some
  have pos : W.env.law (strict named 1 n (relay c r >>= fun _ => pure (r, m, sig)) γ₀) True ≠ 0 := by
    obtain ⟨⟨_, st⟩, ⟨rfl, K, done, e⟩, can, -⟩ := can_aside (β := Unit) calm_ok (q := (relay c r >>= fun _ => pure (r, m, sig)).serve (host (keysAt named γ₀) (funAt γ₀) ω) first)
      (Φ := fun y => y.1 = (r, m, sig) ∧ ∃ K, KeyDone GyreHelped.expand slots (Play.Witness.own c) ω r k K y.2.record ∧
        y.2 = { first with record := y.2.record }) ((key_made r hd).bind (Ψ := fun a s => a = (r, m, sig) ∧ ∃ K,
        KeyDone GyreHelped.expand slots (Play.Witness.own c) ω r k K s.record ∧ s = { first with record := s.record }) fun K s hy => ⟨rfl, K, hy⟩)
    refine (PMF.mem_support_iff _ _).1 (Can.bind (.sample (tables_support ω)) (Can.bind can (.pure (eq_true ?_).symm)))
    obtain ⟨⟨pub, hp⟩, ver⟩ := hk c r
    dsimp only at done e
    refine ⟨by rw [e]; exact id, by rw [e]; exact id, ?_, by rw [done.rest]; simp, ?_, by rw [done.rest]; simp, fun _ _ => ?_⟩
    · simp only [done.key]; exact ⟨pub, hp, ver pub hp⟩
    · rintro ⟨x, hx, -⟩; rw [e] at hx; cases hx
    · rw [e]; simp [State.lanes, first]
  refine ⟨(relay c r >>= fun _ => pure (r, m, sig)).via onBytes, ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 pos)
    (le_iInf fun G => le_iInf fun _ => le_iInf fun b => le_trans (by simp) (lintegral_mono (f := fun _ =>
      W.env.law (strict named 1 n (relay c r >>= fun _ => pure (r, m, sig)) γ₀) True) fun ρ => le_trans ?_ (b ρ)))))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const
      (iInf_le_of_le (fun _ => PMF.coe_le_one _ _) (by simp)))))⟩
  have e : Raw.game named 1 n ((relay c r >>= fun _ => pure (r, m, sig)).via onBytes) ρ =
      game named 1 n (relay c r >>= fun _ => pure (r, m, sig)) (Raw.readAll ρ) := by
    simp only [Raw.game, serve_onBytes (relay_quiet r _)]; rfl
  rw [e, strict_same (γ' := Raw.readAll ρ) fun ω => by
    rw [serve_bind', serve_bind', relay, serve_keyed _ (keysAt named (Raw.readAll ρ)) (funAt (Raw.readAll ρ))]
    exact congrArg _ (funext fun y => by rw [serve_ret, serve_ret])]
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1
    (show W.Pr (strict named 1 n _ _) ≤ W.Pr (game named 1 n _ _) from
      Prog.Below.pr (.right _ fun _ => .right _ fun _ => .pure fun h => And.intro h.1 (.inr h.2.2)) _)
theorem asks_quiet {l : List (Query c)} (h : ∀ q ∈ l, ToSigner q) : (asks l).Calls Sum.isRight 0 := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    refine Prog.Calls.bind_le (a := 0) (b := 0) (.call_zero ?_ 0) (fun _ => ?_) le_rfl
    · rcases a with a | z
      exacts [rfl, (h _ List.mem_cons_self).elim]
    · exact (ih fun q hq => h q (List.mem_cons_of_mem _ hq)).bind_le (b := 0) (fun _ => True.intro) le_rfl
/-- **The crate's signers play on bytes.** Under each draw of blocks and keys, requests that are computed from them make the honest
signers of a request take a lane and answer round 1, as in `shown_keys`. -/
theorem raw_played [Wide] (c : Scene) (named : Keys c) (r : Run c.p) (h : 1 ≤ c.groups) {msg : Bytes} (hm : msg.length < 2 ^ 31)
    (ρ : (z : Raw.Seat c) → z.V) : ∃ (l : List (Query c)) (y : Prop × State c),
    Refine.GyreHelped.Witness.Can y (sample (tables c.p lock) >>= fun ω => aside Oracle.law
      (((relay c r >>= fun _ => asks l).via onBytes).serve (Raw.host (keysOf named fun x y r => ρ (.inr (r, x, y))) (fun z => (ρ (.inl z)).1) ω)
        first)) ∧ y.1 ∧ ¬ y.2.failed ∧ ¬ y.2.void ∧ r ∈ y.2.record.born ∧ y.2.Signed r msg ∧ (y.2.lanes r).Nonempty := by
  obtain ⟨l, y, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := shown_keys c named r h hm (Raw.readAll ρ)
  refine ⟨l, y, ?_, h3, h4, h5, h6, h7, h8⟩
  have q : (relay c r >>= fun _ => asks l).Calls Sum.isRight 0 := Prog.Calls.bind_le (b := 0) (Prog.Calls.via (k := 1)
    (o := fun _ => false) (fun mv => by
      unfold pass; split
      exacts [.call_zero rfl _, trivial]) (.none _ 0)) (fun _ => asks_quiet h1) le_rfl
  exact (congrArg (fun f => Refine.GyreHelped.Witness.Can y (sample (tables c.p lock) >>= f))
    (funext fun ω => congrArg (aside Oracle.law) (serve_onBytes q _ _ ω first))).mpr h2
/-- **A forger on bytes is within counts**: it relays a key generation and reads one block. -/
theorem raw_counted (r : Run c.p) (z : Inp) (out : Run c.p × Bytes × Bytes) :
    Raw.Bounds (((relayKey GyreHelped.expand slots (Play.Witness.own c) r).via (fun mv => (pass mv).via onBytes) >>= fun _ =>
      call (R := Raw.Query.Reply) (.inr z)) >>= fun _ => pure out) (0 + 1) (21 + 0) (0 + 0) (1 + 0) (0 + 0) (0 + 0) := by
  obtain ⟨a, -, d⟩ := key_counts (Play.Witness.own c) r
  refine ⟨then_calls out ?_ (.none _ 0) (.call _), then_calls out ?_ a (.call_zero rfl 0), then_calls out ?_ (.none _ 0) (.call_zero rfl 0),
    then_calls out ?_ d (.call_zero rfl 0), then_calls out ?_ (.none _ 0) (.call_zero rfl 0), then_calls out ?_ (.none _ 0) (.call_zero rfl 0)⟩
  all_goals
    intro mv
    unfold pass
    split
    · exact ⟨by cases mv <;> first | exact le_rfl | (rename_i x _ _; cases x <;> exact le_rfl), fun _ => trivial⟩
    · trivial
end Refine.GyreHelpedBatch.Play.Hashed.Witness
