import MoulinUnaided.Refused.Engine.Mono
import MoulinUnaided.Refused.Active.Statement
import MoulinUnaided.Proof.Active.Plan
import MoulinUnaided.Proof.Active.Split
import MoulinUnaided.Proof.Active.Clash
import MoulinUnaided.Proof.Active.Top
import MoulinUnaided.Proof.Active.Logs
import MoulinUnaided.Proof.Active.Board
import MoulinUnaided.Proof.Active.GameCalls
import MoulinUnaided.Active.Main
import MoulinUnaided.Proof.Active.KeysDrawn
import MoulinUnaided.Proof.Active.InUseFigure
import MoulinUnaided.Proof.Active.WrittenFigure
import MoulinUnaided.Proof.Active.KeysTop
import MoulinUnaided.Active.InUse
import MoulinUnaided.Active.Written
import MoulinUnaided.Active.KeysFirst
import MoulinUnaided.Refused.OneKey.Proof
/-! # The last steps read only that the key was born -/
noncomputable section
open Common.Threshold.Refused.Proof (new_bearing protects_bearing bearingPlain)
section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream)
open EngineWire (Limits Read)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α : Type}
variable (Q T L n) in
def watchedBorn : LogGoal (heard Q T L n) (Forgery τ) := fun a w => timely (logged ((board Q T L n).bearing.unanswered 4) a w)
def OnBoardBorn : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n
  (B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ)) (E : Env (Ora (Z.setup C R)) (Ora.Ans _)), Quiet B →
  (board Q T L n).adv E C (watchedBorn Q T L n).onBoard (Apart.simulator 2 B) ≤
    E.Pr (timely ((EngineWire.Named.game T.wider (rules n) L (MoulinUnaided.Joined.Refused.after Q Z C R) (lowered B)).via widen))
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools Stream keyFor seat seat_card)
open EngineWire (Limits Read)
open EngineWire.Apart (Sides Cut marking)
open IdealSigner (Oracle)
open Crossed (Side)
open KeyChain (lookup_half keeps_inr setAt_apply)
open Exchanges (setAt setAt_self setAt_ne)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ}
theorem right_eqBorn (B : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ)) :
    Prod.fst <$> (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board Q T L n) C (watchedBorn Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())).serve early' (.init, fun _ => none) =
    ((readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).serve right (⊥, fun _ => none, .init, fun _ => none)).bind
      fun r => .ret (r.1 ∧ ¬ r.2.2.2.1.late) := by
  unfold aside Channels.Apart.game
  rw [serve_map, serve_map, serve_map, lower_eq _ (⊥, fun _ => none, .init, fun _ => none),
    show watchedBorn Q T L n = fun a w => logged ((board Q T L n).bearing.unanswered 4) a w >>= _ from rfl, read_then (τ := τ), ← read_serve (τ := τ), serve_seq, serve_map,
    serve_serve_pair]
  generalize readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B = N
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← serve_abs (fun u : Right T => ((), u)) (h := right) (fun _ _ => by rw [right, Functor.map_map]) N (⊥, fun _ => none, .init, fun _ => none), bind_map_left]
  rfl
theorem split_leBorn (B : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ))
    (hB : (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).Calls stray 0) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart
      ((readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).via sides))) ≤
    (env _).Pr (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (board Q T L n) C (watchedBorn Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())) := by
  rw [env_pr, left_eq, right_eqBorn]
  generalize readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B = N at hB ⊢
  exact Prog.Le.pr _ (half_serve (Rel := Tied) step _ hB ⟨fun _ _ => by simp, fun _ _ => by simp [Sides.init], fun _ _ => False.elim, id, fun _ _ => rfl, fun _ _ => rfl⟩
    _ _ fun r r' e => .ret fun w => ⟨e.1 ▸ w.1, fun l => w.2 (e.2.late l)⟩)
end MoulinUnaided.Active
end

section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools collision_eq)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ}
variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (A : Player Q T L n κ σ X (Forgery τ))
theorem clash_leBorn : collision (.random IdealSigner.Oracle.law) (fun x => pure (flat T x)) (Crossed.toClash (flat T)
    (Crossed.apart (Crossed.judged party F₀ (game ((board Q T L n).bearing.unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))) ≤ Refused.collisions party F₀ A := by
  rw [Refused.collisions, collision_eq, collision_eq, Refused.toHash, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream tiny)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (Ψ : MadeKeys.Storing T) (A : Player Q T L n κ σ X (Forgery τ))
omit [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] in
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each in
theorem read_fitsBorn (hF : EngineWire.Forgets) {RX : X → Type} (B : Beside (heard Q T L n) T.suite RX (Forgery τ))
    (hB : ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) 0) :
    (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) B).Calls
      (Sum.elim (Sum.elim (fun y => stray (T := T) (.inl (.inl y))) fun _ => false) fun _ => false) 0 := by
  let o : Ora (Z.setup C R) → Bool := fun y => stray (T := T) (.inl (.inl y))
  have inn {β : Type} (p : Prog Oracle Oracle.Answer β) : (inner (G := Z.setup C R) p).Calls o 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine read_calls (τ := τ) (o := o) _ C _ _ ?_ (fun a w => ?_) (fun i k x c s => ?_) (fun bad c y z => ?_) hB
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · exact Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) (inn _) fun _ => trivial) fun _ => trivial
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  · rcases y with _ | _ | _ | y
    · exact (inn _).map
    · trivial
    · trivial
    · refine .ite trivial (Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x w => ?_) (hF _ _ _ _ _ _ _ y _).2 _))
      rcases x with x | x
      exacts [inn _, ⟨(one_mul _).ge, fun _ => trivial⟩]
attribute [local irreducible] readGame in
theorem no_strayBorn (hR : Readers) (hF : EngineWire.Forgets) :
    (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (declaring party F₀ A)).Calls stray 0 := by
  refine (Prog.Calls.or (read_fitsBorn hF (declaring party F₀ A) fun w => ?_) ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le (by rintro ((_ | _) | _) <;> simp [stray])
  refine .sample_bind fun v => Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0)
    (o := Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) (fun y U => ?_)
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)) _)
  · rcases y with y | (_ | _ | ⟨j, c, x⟩) | ⟨s, a, u, c⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · trivial
    · trivial
    · simp only [within, dealer, via_map, public_via', KeyChain.publicSide, byOrigin, Suite.lookup]
      cases Channels.slotOf (fun s => (v.2 s).1) j c none; · trivial
      simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
    · simp only [within, dealer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs compileParts in
theorem net_leBorn (hG : Gives) (hT : MoulinUnaided.Joined.Refused.Translates) (ok : Z.Ok C) {Γ : EngineWire.Suite (Z.setup C R)}
    (B : EngineWire.Asker (rest Q Z C R).face Γ (Forgery τ)) : let ν := naming L (Z.setup C R)
    (Engine.Shared.game ν (rules n) (MoulinUnaided.Joined.Refused.after Q Z C R)).chance (compileParts L B) ≤
      Engine.Shared.trapdoorTerms ν (rules n) (MoulinUnaided.Joined.Refused.drawn Q Z C R) (compileParts L B) + Engine.soundnessError n + Engine.factor n *
        (Engine.Shared.hidingTerms ν (rules n) (MoulinUnaided.Joined.Refused.drawn Q Z C R) (compileParts L B) + MoulinUnaided.Refused.forgery Q C (JoinedReal.reduceParts L n B)) := by
  have e := MoulinUnaided.Joined.drawn_sameBorn (Q := Q) (R := R) hG ok
  have := EngineWire.sharedDrawnWith _ (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) (naming L _) (compileParts L B) (setup_ok ok) (EngineWire.names _ L (setup_ok ok))
    (rules_ok n) (draw_right hG ok)
  refine ((JoinedReal.shared_eq (MoulinUnaided.Joined.Refused.after Q Z C R) _ e ..).symm.trans_le this).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    ((ideal_eq (MoulinUnaided.Joined.Refused.after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)) _) (Real.exp_pos _).le) _
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] game collisions Crossed.terms Crossed.faults compileParts Crossed.judged readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr JoinedReal.reduceParts alone declaring in
theorem toSchemeBorn (hK : Crossed.Claim) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : OnBoardBorn) (hA : Asking)
    (hE : EngineWire.Apart.Compiles) (hG : Gives) (hT : MoulinUnaided.Joined.Refused.Translates) : Refused.ToScheme := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b ok inj
  obtain ⟨quiet, bud, asks⟩ := hA Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have a := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) (game ((board Q T L n).bearing.unanswered 4) A) (.random Oracle.law) inj
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))
  have c := clash_leBorn party F₀ A
  have d := ((((((judged_same party F₀ ((board Q T L n).bearing.unanswered 4) A).serve Crossed.marking ⟨fun _ => False, fun _ => False, False⟩).map
    fun r => r.1 ∧ ¬ r.2.late).serve (keeps fun _ => unif Stream) fun _ => none).map Prod.fst).pr (.random Oracle.law)).trans_le
    (split_leBorn _ (no_strayBorn party F₀ A hR hF))
  rw [← alone_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watchedBorn Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE.ending (rest Q Z C R) (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok n) JoinedReal.blind asks
  have h := net_leBorn (L := L) (n := n) hG hT ok (plainly party F₀ A)
  have u : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 :=
    figure τ rounds T.suite _ _ _ (card_octets 32) (card_octets 64) (card_octets 64) le_rfl (Nat.le_of_ble_eq_true rfl) b.caps.1 le_rfl
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {r P c c' k₁ k₂ P₁ P₂ P₃ N Y u u' s m g t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (h : N ≤ Y) (u₁ : u ≤ u') : r ≤ Y + g + u' + (s + 256 * m) / t + c' + (k₁ + k₂) := by
    rw [add_div]; linarith
  unfold Refused.total Refused.keyTerms
  rw [← t]
  exact sum a c d e f g h u
omit [AddCommGroup (Octets 32)] in
theorem scheme_leBorn (hC : MoulinUnaided.Refused.Secure) (B : Adversary (scheme Q) (Forgery τ)) {k M α} (c : ∀ i, Law.Calls Move.isOracle (B i) k)
    (c' : Sends Move.isOracle B M) (hQ : Q.names = 1) (hα : IdealSigner.Range Q.signer α) (le : k + 558 * M ≤ 2 ^ 256) :
    MoulinUnaided.Refused.forgery Q C B ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer (reduction Q C B)) + Q.extra k M ∧
      MoulinUnaided.Refused.forgery Q C B ≤ IdealSigner.bound Q.resharings Q.attempts α
        (IdealSigner.toForgery Q.signer (reduction Q C B) + hashed k M / 2 ^ 512) + Q.extra k M := hC Q C B α k _ ⟨hQ, hα, c, c', le⟩
theorem total_monoBorn {s m q} {x y : ℝ} (h : x ≤ y) : Refused.total party F₀ Ψ A s m q x ≤ Refused.total party F₀ Ψ A s m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [Refused.total, mul_add]; linarith
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] reduce forgery total Law.Calls Sends MoulinUnaided.forgery reduction in
theorem secureBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b α ok inj hQ hα le
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  obtain ⟨h₁, h₂⟩ := scheme_leBorn (C := C) hC _ c c' hQ hα le
  have e := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  exact ⟨e.trans (total_monoBorn party F₀ Ψ A h₁), e.trans (total_monoBorn party F₀ Ψ A h₂)⟩
omit [AddCommGroup (Octets 32)] in
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms Crossed.Hard Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure_ofBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) (hP : Crossed.Priced) (hF : Crossed.Numbers) : Refused.Figure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b ε ε' ok inj ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ hn hf hγ e0' e1' hard
  have hs' := b.caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have h := scheme_leBorn (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
  have kt := (hP _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ _ ε ε' hard).trans
    (mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (by positivity))
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 130 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, s3⟩ := hs _ T.engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.forgery party F₀ Ψ A ≤ 2 ^ 38 * (ε + 3 * ε') + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_monoBorn party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 134) ≤ Engine.factor n * (1 / 2 ^ 130) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 134 ≤ 1 * (1 / 2 ^ 130 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 130 - 1 / 2 ^ 137 by norm_num)]
    simp only [Refused.total, Refused.lattices, Refused.keyTerms, mul_add, mul_sub] at v s1 kt ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
end MoulinUnaided.Active
end

section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function
open MoulinUnaided.Joined
open OneKey (Tools)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}
variable {b : Book Q T L n} {w : Log (scheme Q)} (h : Logs b w)
include h
theorem Logs.winsBorn (f : Forgery τ) (p : (board Q T L n).bearing.Protects b.1 (strictAt 4) f.origin ∧ (board Q T L n).bearing.New b.1 b.1.Answered true 4 f) :
    (model Q).bearing.Protects w (strictAt 4) f.origin ∧ (model Q).bearing.New w w.Answered true 4 f := by
  refine ⟨⟨by simpa only [Log.Born, Log.Party, h.both] using p.1.1, fun _ _ => trivial⟩,
    new_bearing.2 fun x l t => new_bearing.1 p.2 x (h.line l) ?_⟩
  · obtain ⟨r, t1, t2, t3, t4⟩ := t
    exact ⟨r, t1, h.enough ▸ h.answered ▸ t2, h.honest ▸ h.answered ▸ t3, fun e c c1 c2 =>
      ⟨(t4 e c (h.honest ▸ c1) (h.answered ▸ c2)).1, nofun⟩⟩
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider Read)
open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
variable (Q) in
def topBorn : (x : Top (rest Q Z C R).face ⊕ Read (Z.setup C R)) → (Cfg Q × Lives) × Tossed (Z.setup C R) → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × (Cfg Q × Lives) × Tossed (Z.setup C R))
  | .inl x, k => inner ((MoulinUnaided.Joined.Refused.after Q Z C R).around x k)
  | .inr y, k => .ask (.inr (.inr y)) fun r => .ret (r, k)
def realBorn (T : Tools (Z.setup C R)) (L₀ : Limits) (n : ℕ) :
    (y : (EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine) ⊕ EngineWire.Apart.Cut (Z.setup C R)) → Under Q T →
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (Two (EngineWire.Asking _ T.engine) (fun _ => Unit) y × Under Q T)
  | .inl y, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (EngineWire.Named.lines T.wider (rules n) L₀ s y t.1).serve (topBorn Q) t.2
  | .inr p, t => .ask (.inr (.inl (.inl p))) fun r => .ret (r, t)
def descendBorn (x : Move (heard Q T L₀ n).onBoard) (u : Book Q T L₀ n × Under Q T) :
    Prog (Ora (Z.setup C R)) (Ora.Ans _) (x.Reply × Book Q T L₀ n × Under Q T) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (lowering s x u.1).serve (realBorn s T L₀ n) u.2
theorem below_realBorn (x) (t : Under Q T) : (below x : Lower Q T _).serve (realBorn s T L₀ n) t =
    (fun r => (some r.1, t.1, (r.2, t.2.1.2), t.2.2)) <$> inner (gate Q t.2.1.2 (model Q).answer x t.2.1.1) := by
  rw [below, JoinedWhole.below, via_call]
  refine (serve_call ..).trans ?_
  rw [realBorn, lines_base (F := (rest Q Z C R).face) (x := Sum.inl x) _ _ _ _ rfl]
  show _ <$> (inner ((rest Q Z C R).functionality layout (.inl x) t.2) >>= _) = _
  simp only [Engine.Rest.functionality]
  erw [inner_map, inner_map]
  simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
theorem engine_realBorn {y : EngineWire.Move (rest Q Z C R).face T.engine ⊕ EngineWire.Small T.engine} (hy : ∀ x, y ≠ .inl (.base x)) (w) (g : Cfg Q)
    (z : Store Z C R) : let φ (z : Store Z C R) := ((g.setSh ((z.1.1, 0), g.shared.2), z.1.2), z.2)
    (realBorn s T L₀ n (.inl y) (w, φ z)).Same ((fun r => (r.1.1, r.1.2, φ r.2)) <$> (EngineWire.Named.lines T.wider (rules n) L₀ s y w).serve (onStore Q) z) := by
  intro φ
  refine Prog.Same.trans ((serve_hosts (B := fun _ => True) (φ := φ) (h := onStore Q) (h' := topBorn Q) (mark := Sum.elim outside fun _ => false)
    (fun _ _ _ _ => Leaves.of_forall (fun _ => trivial) _) (fun x z m _ => ?_) _
    (calls_lines (e := outside) T.wider L₀ (rules n) s (fun _ _ => rfl) (fun _ _ => rfl) hy w) z trivial).map fun r => (r.1.1, r.1.2, r.2)) (.of_eq (Functor.map_map ..))
  rcases x with x | x
  swap; · rfl
  refine (congrArg inner ?_).trans (inner_map ..)
  rcases x with (x | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩ <;> first | cases m | skip
  · show ite _ _ _ = _ <$> ite _ _ _
    split_ifs <;> rfl
  · rfl
  · refine (if_pos trivial).trans ?_
    show _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _ = _ <$> ite (Takes Q C z.1.1 v.sid (taskOf v.key e.t)) _ _
    split_ifs
    · exact congrArg (Prog.draw _) (funext fun _ => rfl)
    · rfl
theorem moveBorn (hN : NoName) (x) (hx : streams x = false) {u : Book Q T L₀ n × Under Q T} (hu : Inv u) : ∃ p, Leaves (fun r => Inv r.2) p ∧ (descendBorn s x u).Same p ∧
    ((board Q T L₀ n).answer x (raised s u)).Same ((fun r => (r.1, raised s r.2)) <$> p) := by
  obtain ⟨⟨L, run⟩, w, ⟨g, live⟩, coins⟩ := u
  by_cases he : ∃ c y, x = .ideal c (.inl (.engine y)) ∧ (∀ i ∈ c, L.Corrupt i) ∧ ∀ x, y ≠ .inl (.base x)
  · obtain ⟨c, y, rfl, h1, hy⟩ := he
    have h2 : ¬ isBase Q T.engine y = true := by
      rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl (hy _) | exact nofun
    have eg : g.setSh ((g.prep, 0), g.shared.2) = g := by rw [← hu.2]; rfl
    have := engine_realBorn (n := n) (L₀ := L₀) (T := T) s hy w g ((g.prep, live), coins)
    dsimp only at this
    rw [eg] at this
    rw [Model.answer, if_pos (by exact h1), descendBorn, lowering, if_pos h1]
    dsimp only
    rw [if_neg h2, if_neg h2, show ∀ f : _ → _ × Book Q T L₀ n, (Prog.ask (.inl y) fun r => .ret (f r) : Lower Q T _) = f <$> call (R := Two (EngineWire.Asking _ T.engine) fun _ => Unit) (Sum.inl y) from fun _ => rfl,
      serve_map, serve_call]
    refine ⟨_, ?_, (this.map _).map _, .of_eq ?_⟩
    · exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu.1, rfl⟩) _)))
    · simp only [Functor.map_map]; rfl
  suffices h : _ ∧ _ from ⟨_, h.1, .refl _, h.2⟩
  have still {x : Move (heard Q T L₀ n).onBoard} (r : x.Reply)
      (h1 : lowering s x (L, run) = pure (r, L, run))
      (h2 : (board Q T L₀ n).answer x (raised s ((L, run), w, (g, live), coins)) = pure (r, raised s ((L, run), w, (g, live), coins))) :
      Leaves (fun r => Inv r.2) (descendBorn s x ((L, run), w, (g, live), coins)) ∧ ((board Q T L₀ n).answer x
        (raised s ((L, run), w, (g, live), coins))).Same ((fun r => (r.1, raised s r.2)) <$> descendBorn s x ((L, run), w, (g, live), coins)) := by
    rw [h2, descendBorn, h1]; exact ⟨hu, .refl _⟩
  obtain ⟨hl, hk⟩ : Logs (L, run) g.log ∧ g.key = 0 := hu
  have hb : L.Corrupt = g.log.Corrupt := funext fun i => propext (hl.corrupt i)
  rcases x with (z | (p | z) | z) | ⟨i, k, x⟩ | i | ⟨c, y | y⟩
  · rw [descendBorn, lowering, serve_map, below_realBorn]
    exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · exact ⟨fun _ => ⟨hl, hk⟩, .refl _⟩
  · cases hx
  · cases hx
  · by_cases h1 : ¬ L.Corrupt i ∧ (board Q T L₀ n).allows L i k x ∧ (x.isLeft → ∀ t, ¬ L.Started i k t)
    swap
    · exact still none (if_neg h1) (if_neg h1)
    have quiet (h : ∀ t, x = .inl t → ∃ r, t = .sign r) : Inv ((L.add (.step i k x none []), run), w, (g, live), coins) :=
      ⟨hl.quiet h1.2.2 h, hk⟩
    have same : @update _ _ (fun _ _ => propDecidable _) (fun j => (g.state j, run j)) i (g.state i, run i) = fun j => (g.state j, run j) :=
      @update_eq_self _ _ (_) _ _
    rw [Model.answer, if_pos (by exact h1), descendBorn, lowering, if_pos h1]
    by_cases h2 : x.isRight ∧ k ∉ run i
    · rw [if_pos h2]
      refine ⟨quiet fun t e => (by rw [e] at h2; cases h2.1), .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      simp only [raised]
      erw [if_pos h2]
      exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    rw [if_neg h2, serve_map, below_realBorn]
    have asks : ((heard Q T L₀ n).onBoard.step i k x () (g.state i, run i)).serve ((heard Q T L₀ n).onBoard.link L.Corrupt i)
        (raised s ((L, run), w, (g, live), coins)).shared = if Open Q live (.step i k x) then (fun r => ((r.1.1, r.1.2, insert k (run i)), r.2)) <$>
          ((((g.state i).step i k x |>.via (JoinedWhole.pass Q T.engine)).via raise).via (heard Q T L₀ n).route).serve
            ((heard Q T L₀ n).onBoard.link L.Corrupt i) (raised s ((L, run), w, (g, live), coins)).shared
        else pure (((none, []), g.state i, run i), (raised s ((L, run), w, (g, live), coins)).shared) := by
      show Prog.serve _ (Prog.via _ ((heard Q T L₀ n).step i k x () _)) _ = _
      rw [heard_step]
      simp only [if_neg h2, open_iff]
      cases asked x with
      | none => simp only [Option.elim_none, pure_bind, if_true, via_map, serve_map]; exact (if_pos trivial).symm
      | some y =>
        have e : ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) = live y.1 y.2 := propext ⟨And.right, fun h => ⟨⟨i, rfl, h1.1⟩, h⟩⟩
        show Prog.serve _ (Prog.via _ (Prog.via _ (@ite _ ((∃ j ∈ some i, ¬ L.Corrupt j) ∧ live y.1 y.2) (propDecidable _) _ _))) _ = _
        by_cases h : live y.1 y.2
        · rw [if_pos (e.mpr h), if_pos (by exact h), via_map, via_map, serve_map]
        · rw [if_neg (mt e.mp h), if_neg (by exact h)]; rfl
    by_cases h3 : Open Q live (.step i k x)
    swap
    · rw [show gate Q live (model Q).answer (.step i k x) g = pure (none, g) from if_neg h3]
      refine ⟨quiet fun t e => ?_, .trans (Prog.Same.sample_pure ..) (.of_eq ?_)⟩
      · subst e; rcases t with _ | _ | r | _ | _ | _ <;> first | exact ⟨_, rfl⟩ | exact absurd trivial h3
      · erw [asks, if_neg h3]
        exact congrArg (fun f => (pure (some (none, []), (⟨L.add (.step i k x none []), f,
          (raised s ((L, run), w, (g, live), coins)).shared⟩ : Config _)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) same
    have h4 : ¬ g.log.Corrupt i ∧ (model Q).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t) :=
      ⟨hb ▸ h1.1, le_trans (Set.encard_le_encard fun a ha => by
        obtain ⟨h, S, m, e⟩ := ha
        exact ⟨h, S, m, e.imp id fun ⟨j, k, e⟩ => ⟨j, k, hl.started_up e⟩⟩) h1.2.1,
        fun e t st => h1.2.2 e t (hl.started_up st)⟩
    rw [gate_open h3, step_eq, if_pos h4]
    refine ⟨fun _ => Leaves.map _ (Leaves.map _ (Leaves.map _ (WireKeys.leaves_via (Leaves.map _ ((leaves_serve (link_kept g.shared) _ (hN ..) _
      ⟨rfl, rfl, rfl, fun _ => ⟨fun _ => rfl, id⟩⟩).mono fun r hr => ⟨hl.step h1.2.2 h2, hr.2.2.1.trans hk⟩)) _))), Prog.Same.right _ fun _ => ?_⟩
    erw [asks, if_pos h3]
    rw [bind_map_left, hb]
    refine ((step_real hN g.log.Corrupt i k x (g.state i) (s, w) live coins g.shared hk).left _).trans (.of_eq ?_)
    show _ = _ <$> _ <$> _ <$> _ <$> inner (_ <$> Prog.serve _ _ _)
    simp only [inner_map, Functor.map_map, bind_map_left, bind_pure_comp]
    refine congrArg (· <$> _) (funext fun r => congrArg (fun f => (some r.1.1, (⟨L.add (.step i k x r.1.1.1 r.1.1.2), f,
      ((s, w), (r.2.1.1, live), coins), r.2.2⟩ : Config _))) (funext fun j => ?_))
    by_cases e : j = i
    · subst e; simp
    · simp [raised, e]
  · exact still none rfl (by simp only [Model.answer, board, capped, Model.static, false_and, if_false])
  · by_cases h1 : ∀ i ∈ c, L.Corrupt i
    swap
    · exact still none (if_neg h1) (if_neg h1)
    rcases y with ⟨sid, t, new⟩ | ⟨sid, a⟩ | _ | y
    · refine still (some none) (if_pos h1) ((if_pos h1).trans ?_)
      rcases c with _ | c
      · rfl
      · have : g.prep.may L.Corrupt c sid t new = none := by
          simp only [Prep.may, Option.bind_eq_none_iff]; exact fun _ _ => if_neg fun h => h.2.1 (h1 c rfl)
        simp only [raised, Prep.answer, this]; rfl
    · refine still (some False) (if_pos h1) ((if_pos h1).trans ?_)
      exact congrArg (fun P => (pure (some P, raised s ((L, run), w, (g, live), coins)) : Prog (Ora (Z.setup C R)) (Ora.Ans _) _)) (eq_false fun h : (∃ i ∈ c, ¬ L.Corrupt i) ∧ live sid a => h.1.elim fun i hi => hi.2 (h1 i hi.1))
    · exact still (some s) (if_pos h1) (if_pos h1)
    obtain ⟨x, rfl⟩ : ∃ x, y = .inl (.base x) := by_contra fun h => he ⟨c, y, rfl, h1, fun x e => h ⟨x, e⟩⟩
    exact still (some none) (if_pos h1) (if_pos h1)
  · have hn : ¬ Move.names (Q := Q) (.ideal c (.inr y)) := id
    rw [descendBorn, lowering, serve_map, below_realBorn, gate_open (show Open Q live (.ideal c (.inr y)) from trivial)]
    refine ⟨?_, .of_eq ?_⟩
    · obtain ⟨p, hp⟩ := answer_still (x := .ideal c (.inr y)) id hn g.log
      rw [hp g rfl, inner_map]
      exact Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.map _ (Leaves.of_forall (fun _ => ⟨hl, hk⟩) _))))
    · simp only [Model.answer, raised, hb]
      split_ifs with h
      · rcases y with y | y
        · rcases c with _ | c
          · rfl
          · simp only [if_pos (h c rfl)]; rfl
        · rfl
      · rfl
theorem playBorn (hN : NoName) (p : Prog (Move (heard Q T L₀ n).onBoard) Move.Reply (Forgery τ)) (hp : p.Calls streams 0) (u) (hu : Inv u) :
    (p.serve (board Q T L₀ n).answer (raised s u) >>= fun r => timely ((board Q T L₀ n).bearing.unanswered 4 r.1 r.2)).Below
      (p.serve (descendBorn s) u >>= fun r => timely (inner (MoulinUnaided.Joined.verdictBorn r.1 r.2.2.2.1.1.log))) := by
  induction p generalizing u with
  | ret a =>
    show (timely ((board Q T L₀ n).bearing.unanswered 4 a (raised s u))).Below (timely (inner (MoulinUnaided.Joined.verdictBorn a u.2.2.1.1.log)))
    refine timely_below (v := inner (G := Z.setup C R) ((protocol Q).verify () a.origin.key a.msg a.sig)) (A := fun v => (v ∧ _) ∧ _)
      (B := fun v => (v ∧ _) ∧ _) ?_ ?_ fun v h => let w := hu.1.winsBorn a ⟨h.1.2, h.2⟩; ⟨⟨h.1.1, w.1⟩, w.2⟩
    all_goals simp only [← bind_pure_comp, Joined.verdictBorn, Model.unanswered, Model.forged, Model.valid, LawfulMonad.bind_assoc, pure_bind,
      inner, via_bind, via_pure]
    all_goals rfl
  | draw d f ih => exact Prog.Below.right (sample d) fun b => ih b (hp b) u hu
  | ask x f ih =>
    have m : streams x = false := by have := hp.1; cases e : streams x <;> simp_all
    obtain ⟨p, h1, h2, h3⟩ := moveBorn s hN x m hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ × σ → Prog (Ora (Z.setup C R)) (Ora.Ans _) Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (Prog.Below.of_same (h3.left _)).trans (.trans ?_ (.of_same (h2.left _).symm))
    rw [bind_map_left]
    exact below_leaves h1 fun r hr => ih r.1 (by simpa [m] using hp.2 r.1) r.2 hr
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider Read)
open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
omit s
theorem game_boardBorn (B : Adversary (heard Q T L₀ n).onBoard (Forgery τ)) :
    (board Q T L₀ n).game C (watchedBorn Q T L₀ n).onBoard B = EngineWire.constants >>= fun s =>
    (B (input C)).serve (board Q T L₀ n).answer (raised s (begin Q T L₀ n)) >>= fun r => timely ((board Q T L₀ n).bearing.unanswered 4 r.1 r.2) := by
  have e : input C = ((), fun j => @ite _ (j ∈ C) (propDecidable _) (some (Machine.init, ∅)) none) :=
    Prod.ext rfl (funext fun k => by by_cases h : k ∈ C <;> simp [input, h])
  rw [show (watchedBorn Q T L₀ n).onBoard = fun a g => timely ((board Q T L₀ n).bearing.unanswered 4 a g) from rfl]
  generalize (board Q T L₀ n).bearing.unanswered 4 = win
  rw [e, Model.game, Model.play]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, pure_bind]
  congr! 5
  exact Prod.ext rfl (funext fun _ => by dsimp only; congr)
theorem host_widenBorn (s : Crs (Z.setup C R)) (y) (t : Under Q T) :
    (EngineWire.Named.host (RX := fun _ : EngineWire.Apart.Cut (Z.setup C R) => Unit) T.wider (rules n) L₀ s (MoulinUnaided.Joined.Refused.after Q Z C R) y t).via widen =
      realBorn s T L₀ n y t := by
  rcases y with y | y
  swap; · rfl
  show Prog.via _ (_ <$> _) = _ <$> _
  erw [via_map, via_serve]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun x k => ?_)
  rcases x with x | x
  exacts [widen_inl _, rfl]
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Crs Tossed Top Face Rules)
open EngineWire (Limits Wider Read)
open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] Prog.Same Prog.Below layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L₀ : Limits} (s : Crs (Z.setup C R))
omit s
variable (B : Apart.Cutter (heard Q T L₀ n) T.suite (Forgery τ))
theorem whole_eqBorn : timely ((EngineWire.Named.game T.wider (rules n) L₀ (MoulinUnaided.Joined.Refused.after Q Z C R) (lowered B)).via widen) = EngineWire.constants >>= fun s =>
    (Apart.simulator 2 B (input C)).serve (descendBorn s) (begin Q T L₀ n) >>= fun r => timely (inner (MoulinUnaided.Joined.verdictBorn r.1 r.2.2.2.1.1.log)) := by
  rw [EngineWire.Named.game, timely]
  erw [via_bind, constants_via, LawfulMonad.bind_assoc]
  refine congrArg (EngineWire.constants >>= ·) (funext fun s => ?_)
  show Prog.via _ ((lowered B (((), fun i => if i ∈ C then some .init else none), s)).serve
    (EngineWire.Named.host T.wider (rules n) L₀ s (MoulinUnaided.Joined.Refused.after Q Z C R)) (begin Q T L₀ n).2 >>=
    (fun r => (· = true) <$> ((decide ·) <$> MoulinUnaided.Joined.verdictBorn r.1 r.2.2.1.1.log).via fun y => .ask (.inl y) .ret)) >>= _ = _
  erw [via_bind, via_serve, funext₂ (host_widenBorn s)]
  have last (r : Forgery τ × Under Q T) : (((· = true) <$> ((decide ·) <$> MoulinUnaided.Joined.verdictBorn r.1 r.2.2.1.1.log).via fun y => .ask (.inl y) .ret :
      Prog (Oracle ⊕ EngineWire.Apart.Cut (Z.setup C R) ⊕ Read (Z.setup C R)) _ Prop).via widen) = inner (MoulinUnaided.Joined.verdictBorn r.1 r.2.2.1.1.log) := by
    rw [via_map, widen_inl, inner_map, Functor.map_map]
    simp only [decide_eq_true_eq, id_map']
  erw [funext last]
  rw [lowered]
  erw [serve_map, serve_serve_pair, LawfulMonad.bind_assoc, bind_map_left, bind_map_left]
  rfl
theorem onBoardBorn (hN : NoName) (hS : Apart.SameCalls) : OnBoardBorn := fun Q Z C R T L n B E hB => by
  have none := (hS τ _ _ _ rounds (heard Q T L n) T.suite B 2 0).1 _ false (fun _ => false) hB
  rw [whole_eqBorn]
  show E.Pr ((board Q T L n).game C (watchedBorn Q T L n).onBoard _) ≤ _
  rw [game_boardBorn]
  exact (Prog.Below.right _ fun s => playBorn s hN _ (none _) _ inv_begin).pr E
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools closed)
open JoinedWhole (Want isBase)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem last_callsBorn {o : Ora (Z.setup C R) → Bool} {c : Oracle → Bool} {l : ℕ} (e : ∀ z, o (.inl z) = c z)
    (h : ∀ u v x y, ((protocol Q).verify u v x y).Calls c l) (a : Forgery τ) (w : Log (heard Q T L n).onBoard) :
    (logged ((board Q T L n).bearing.unanswered 4) a w).Calls o l :=
  Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (inner_calls e (h w.pub ..)) fun _ => trivial) fun _ => trivial
theorem game_asksBorn {A : Player Q T L n κ σ X (Forgery τ)} {k s m w p d : ℕ} (hA : Bounded A k s m w p d) :
    Crossed.Asking (game ((board Q T L n).bearing.unanswered 4) A) (k + 39 * s + 5) (1280 * (s + m)) d := by
  have steps := upward_calls (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ) (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 39) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (last_callsBorn (c := fun _ => true) (fun _ => rfl) fun _ _ _ _ => Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outside) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (fun _ => trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  have early := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A)
    (o := (· matches .inr (.inr _))) (b := Want.isMessage) (a := 0) (u := 1280) (l := 0) (k := 0) (setup_free _)
    (last_callsBorn (c := fun _ => false) (fun _ => rfl) fun _ _ _ _ => .none _ 0)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y
      · exact (inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _)).map
      · trivial
      · trivial
      refine .ite trivial (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x u => ?_) (EngineWire.reads_lines _ _ _ _ y _) _).mono ?_))
      · rcases x with x | x
        exacts [inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _), ⟨le_rfl, fun _ => trivial⟩]
      · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl)
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) steps
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.messages)
  have later := read_streams (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (b := 2) (fun i k x c z => by
    rw [heard_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (JoinedWhole.acts_joined i k x c z)) steps
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp), (Prog.Calls.via (k := 1) (fun y => ?_) (early.or later)).mono
    (le_of_eq (by show _ * (_ + (2 * 2 + 1) * 256 * s) = _; ring)), fun j => (Prog.Calls.via (k := 1) (fun y => ?_)
    (read_further (τ := τ) (board Q T L n) C _ (upward A) (upward_calls (o := fun _ => false)
      (fun x => (Prog.Calls.none _ 0)) (hA.opens j)))).mono (one_mul d).le⟩
  all_goals rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
end MoulinUnaided.Active
end

section
namespace MoulinUnaided
open Common.Channels
theorem active_to_schemeBorn : Active.Refused.ToScheme := Active.toSchemeBorn crossed_keys named_readers engine_forgets apart_realizes
  (Active.onBoardBorn Joined.noName apart_same_calls) (Active.asking apart_same_calls) engine_apart_compiles engine_gives joined_translatesBorn
theorem active_secureBorn : Active.Refused.Secure := Active.secureBorn active_to_schemeBorn active_counts (composesBorn Moulin.IdealSigner.secure_classical)
theorem active_numbersBorn : Active.Refused.Figure := Active.figure_ofBorn active_to_schemeBorn active_counts (composesBorn Moulin.IdealSigner.secure_classical)
  real_numbers crossed_priced crossed_numbers
end MoulinUnaided
end

section
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace MoulinUnaided.Active.Drawn
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open KeysFirst (Drawn judgedAt aloneAt lowerAt plainlyAt)
open OneKey (Tools Stream closed isWhole isSmall)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (Want isBase translate_calls calls_compileParts)
open IdealSigner (Oracle)
open Crossed (Side)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ)} {v : Drawn κ σ}
variable (party F₀ A v)
attribute [local irreducible] readGame in
theorem no_strayBorn (hR : Readers) (hF : EngineWire.Forgets) :
    (readGame (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (declaringAt party F₀ A v)).Calls stray 0 := by
  refine (Prog.Calls.or (read_fitsBorn hF (declaringAt party F₀ A v) fun w => ?_) ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le (by rintro ((_ | _) | _) <;> simp [stray])
  refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0)
    (o := Sum.elim (realMoves (τ := τ) (fun y => stray (T := T) (.inl (.inl y))) false fun _ => false) fun _ => false) (fun y U => ?_)
    (Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => ?_) (.none _ 0)) _)
  · rcases y with y | (_ | _ | ⟨j, c, x⟩) | ⟨s, a, u, c⟩
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
    · trivial
    · trivial
    · simp only [within, dealer, via_map, public_via', KeyChain.publicSide, byOrigin, Suite.lookup]
      cases Channels.slotOf (fun s => (v.2 s).1) j c none; · trivial
      simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
    · simp only [within, dealer]; split_ifs; exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial]
  · rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
end MoulinUnaided.Active.Drawn
end

section
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace MoulinUnaided.Active.Drawn
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open KeysFirst (Drawn judgedAt aloneAt lowerAt plainlyAt)
open OneKey (Tools Stream closed isWhole isSmall)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (Want isBase translate_calls calls_compileParts)
open IdealSigner (Oracle)
open Crossed (Side)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ)} {v : Drawn κ σ}
attribute [local irreducible] game compileParts judgedAt readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr aloneAt declaringAt in
theorem ideal_leBorn (hS : Apart.SameCalls) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : OnBoardBorn) (hE : EngineWire.Apart.Compiles)
    {k s m w p d} (b : Active.Bounded A k s m w p d) (ok : Z.Ok C) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart (judgedAt party F₀ (game ((board Q T L n).bearing.unanswered 4) A) v))) ≤
      (Engine.Shared.game (naming L (Z.setup C R)) (rules n) (MoulinUnaided.Joined.Refused.after Q Z C R)).chance (compileParts L (plainlyAt party F₀ A v)) +
        (EngineWire.guesses T.engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256) := by
  obtain ⟨quiet, bud, asks⟩ := asking (party := party) (F₀ := F₀) (v := v) hS b
  have d := split_leBorn _ (no_strayBorn party F₀ A v hR hF)
  rw [← alone_eq, ← judged_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watchedBorn Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE.ending (rest Q Z C R) (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok n) JoinedReal.blind asks
  have u : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 :=
    figure τ rounds T.suite _ _ _ (card_octets 32) (card_octets 64) (card_octets 64) le_rfl (Nat.le_of_ble_eq_true rfl) b.caps.1 le_rfl
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {P P₁ P₂ P₃ N u u' s m g t : ℝ} (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (u₁ : u ≤ u') : P ≤ N + (g + u' + (s + 256 * m) / t) := by
    rw [add_div]; linarith
  rw [← t]
  exact sum d e f g u
end MoulinUnaided.Active.Drawn
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open InUse (Laid slots_le)
open OneKey (Tools Stream tiny)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms InUse.Hard Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure_in_useBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) (hP : InUse.Priced) : InUse.Refused.Figure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b t ε ε' ok inj ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11⟩ laid ht sh op hf hγ hard
  have hs' := b.caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have h := scheme_leBorn (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  have hU : σ.U ≤ 2 ^ 29 := by simpa using (Fintype.card_le_of_injective party inj).trans (show Fintype.card (Fin Z.n) ≤ 2 ^ 29 by simpa using h11)
  have hn : σ.n ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) := (slots_le laid).trans (Nat.mul_le_mul_right _ hU)
  have kt := hP _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ _ t _ _ ε ε' ⟨game_further _ A sh, game_further _ A op⟩ laid hγ hard
  have kf : 5 * σ.n * κ.failure + (σ.n + 4 * t) * ((2 ^ 62 + 2 ^ 55 : ℕ) : ℝ) * (1 / 2 ^ 240) ≤ 1 / 2 ^ 79 := by
    have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
    have n' : (σ.n : ℝ) ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) := by exact_mod_cast hn
    have t' : (t : ℝ) ≤ 2 ^ 71 := by exact_mod_cast ht
    exact le_trans (b := 5 * (2 ^ 29 * (2 ^ 62 + 2 ^ 55)) * (1 / 2 ^ 174) + (2 ^ 29 * (2 ^ 62 + 2 ^ 55) + 4 * 2 ^ 71) * ((2 ^ 62 + 2 ^ 55 : ℕ) : ℝ) *
      (1 / 2 ^ 240)) (by gcongr) (by norm_num)
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 78 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, s3⟩ := hs _ T.engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.forgery party F₀ Ψ A ≤ ε + 4 * t * ε' + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_monoBorn party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 78 - 1 / 2 ^ 137 by norm_num)]
    simp only [Refused.total, Refused.lattices, Refused.keyTerms, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open InUse (Laid slots_le)
open OneKey (Tools Stream tiny keyFor seat AtCaps)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)
attribute [local irreducible] readGame in
theorem risesBorn (hF : EngineWire.Forgets) : Written.Refused.Rises := fun Q Z C R T L n K₀ X κ σ _ _ _ _ _ _ A _ _ _ _ _ _ _ => by
  have early {h : EngineWire.Handle (Z.setup C R)} {k} (hk : (MadeKeys.plan T).root (.inl h) = some k) : k.1.2 = h.2 := by
    rcases h with ⟨⟨_, _⟩ | _, _⟩ <;> (cases hk; rfl)
  have later {h : T.suite.Handle} {k} (hk : (MadeKeys.plan T).root (keyFor T h) = some k) : k.1.2.1 ≤ k.1.2.2 := by
    rcases e₁ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.1 with _ | a
    · exact absurd hk (by simp only [keyFor, e₁]; nofun)
    rcases e₂ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.2 with _ | b
    · exact absurd hk (by simp only [keyFor, e₁, e₂]; nofun)
    obtain ⟨nm, e⟩ : ∃ nm, keyFor T h = .inl (nm, min a b, max a b) := ⟨_, by simp only [keyFor, e₁, e₂]; rfl⟩
    rw [early (e ▸ hk)]; exact min_le_max
  have fits := read_fitsBorn (Q := Q) (L := L) (n := n) hF (upward A) fun w => Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by
    rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (.none _ 0)
  show Written.Rising (π := plan T) (game _ A)
  unfold Written.Rising game
  refine Prog.Calls.via (k := 1) (fun y => ?_) fits
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, h, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · refine ⟨?_, fun _ => trivial⟩
    by_cases c : x.handle.2.1 < x.handle.2.2
    · refine le_trans (le_of_eq (congrArg Bool.toNat (@decide_eq_false _ (_) fun ⟨k, hk, q⟩ => ?_))) (Nat.zero_le _)
      have e := early (h := x.handle) hk
      exact lt_asymm c (by rw [← e]; exact q)
    · refine (Bool.toNat_le _).trans (le_of_eq ?_)
      rw [one_mul]
      exact (congrArg Bool.toNat (@decide_eq_true _ (_) fun q => c q.1)).symm
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_of_eq (congrArg Bool.toNat (@decide_eq_false _ (_) fun ⟨k, hk, q⟩ => not_lt.2 (later hk) q)), fun _ => trivial⟩
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure_keysBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) :
    Always fun Q Z C _ _ L n _ _ _ _ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ x : ℝ, Z.Ok C → Injective party → AtCaps Q Z L n k m w p →
      Refused.keyTerms party F₀ Ψ A ≤ x + 1 / 2 ^ 79 → let D := reduction Q C (reduce party F₀ A)
      let rest := x + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68
      Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
      Refused.forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b x ok inj ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ kt
  have hs' := b.caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have h := scheme_leBorn (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 78 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, -⟩ := hs _ T.engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.forgery party F₀ Ψ A ≤ x + Refused.lattices party F₀ A + Refused.collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_monoBorn party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 78 - 1 / 2 ^ 137 by norm_num)]
    simp only [Refused.total, Refused.lattices, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
attribute [local irreducible] reduce forgery reduction collisions lattices Crossed.terms Crossed.faults game Written.clash Written.Random in
theorem figure_writtenBorn (hS : Refused.ToScheme) (hN : Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) (hP : Written.Priced) (hR : Written.Refused.Rises)
    (hF : Crossed.Numbers) : Written.Refused.Figure := by
  intro Q Z C R T L n K₀ Dg κ σ _ _ _ hash number party G Ψ A k s m w p d x₀ ε ε' φ F₀ E V N b ok inj good num caps hf hγ e0 e1 rnd D Holds
  have pr := hP _ _ _ _ _ _ (plan T) φ κ σ party G Ψ.prf (flat T) V E x₀ ⟨num, fun _ _ a b => Prod.ext a b, inj, good⟩
    (hR Q Z C R T L n K₀ _ κ σ party F₀ Ψ A k s m w p d b) ε ε' rnd
  have fig (x) := figure_keysBorn hS hN hC hs Q Z C R T L n K₀ _ κ σ party F₀ Ψ A k s m w p d b x ok inj caps
  refine ⟨(hs _ T.engine L n m (w + p) 0 caps.2.2.2.2.2.1 caps.2.2.2.2.1 (card_octets 32) caps.2.2.2.2.2.2.2.1 caps.2.2.2.2.2.2.2.2.1
    (by positivity)).2.2, fun hn a => fig _ ?_, fun t laid ht u a => fig _ ?_⟩
  · have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
    have := mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (show 0 ≤ ε + 3 * ε' by positivity)
    have small : (1 : ℝ) / 2 ^ 134 ≤ 1 / 2 ^ 79 := by norm_num
    have := pr.1 a
    unfold Refused.keyTerms; linarith
  · have hU : σ.U ≤ 2 ^ 29 := by
      simpa using (Fintype.card_le_of_injective party inj).trans (show Fintype.card (Fin Z.n) ≤ 2 ^ 29 by simpa using caps.2.2.2.2.2.2.2.2.2.2)
    have := large_faults hU laid ht hf
    have := pr.2 t _ _ u laid hγ a
    unfold Refused.keyTerms; linarith
end MoulinUnaided.Active
end

section
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace MoulinUnaided.KeysFirst
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Active (plan Plain Hashes card_octets scheme_le large_faults game_asks)
open OneKey (Tools Stream tiny AtCaps collision_eq)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (translate_calls)
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {K₀ X X' : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] Prog.Same layout handed redrawn Engine.crs in
theorem net_leBorn (hG : Gives) (hT : MoulinUnaided.Joined.Refused.Translates) (ok : Z.Ok C) (B) : let ν := naming L (Z.setup C R)
    (Engine.Shared.game ν (rules n) (MoulinUnaided.Joined.Refused.after Q Z C R)).chance B ≤
      Engine.Shared.trapdoorTerms ν (rules n) (MoulinUnaided.Joined.Refused.drawn Q Z C R) B + Engine.soundnessError n + Engine.factor n *
        (Engine.Shared.hidingTerms ν (rules n) (MoulinUnaided.Joined.Refused.drawn Q Z C R) B + MoulinUnaided.Refused.forgery Q C (translate Q (Z := Z) (C := C) (R := R)
          ((Engine.Shared.simulator (F := (rest Q Z C R).face) ν (rules n)).run B))) := by
  have e := MoulinUnaided.Joined.drawn_sameBorn (Q := Q) (R := R) hG ok
  have := EngineWire.sharedDrawnWith _ (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) (naming L _) B (setup_ok ok) (EngineWire.names _ L (setup_ok ok))
    (rules_ok n) (draw_right hG ok)
  refine ((JoinedReal.shared_eq (MoulinUnaided.Joined.Refused.after Q Z C R) _ e ..).symm.trans_le this).trans ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right
    ((ideal_eq (MoulinUnaided.Joined.Refused.after Q Z C R) _ e _).trans_le (hT Q Z C R _ ok)) _) (Real.exp_pos _).le) _
end MoulinUnaided.KeysFirst
end

section
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace MoulinUnaided.KeysFirst
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Active (plan Plain Hashes card_octets scheme_le large_faults game_asks)
open OneKey (Tools Stream tiny AtCaps collision_eq)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (translate_calls)
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {K₀ X X' : Type} {κ : Capsule K₀} {σ : Slots}
variable [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {T : Publics κ σ → Tools (Z.setup C R)} {party : Fin σ.U → Fin Z.n} {tag : Publics κ σ → X → X'}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plans T).all κ σ X') → Octets 32} {Ψ : Storing T} {A : ∀ e, Active.Player Q (T e) L n κ σ X (Forgery τ)}
  {x₀ : (plans T).all.H}
theorem clash_leBorn : collision (.random Oracle.law) (fun x => pure (x.1, Active.flat (T x.1) x.2))
    (toTwo (P := plans T) tag party F₀ (fun e => Active.flat (T e)) (Refused.games A) x₀) ≤ Refused.collisions party tag F₀ A x₀ := by
  rw [Refused.collisions, collision_eq, collision_eq, Refused.toHash, Functor.map_map]
  refine Env.pr_mono_map _ _ fun ⟨⟨e, x⟩, e', x'⟩ _ h => ?_
  dsimp only at h ⊢
  obtain ⟨rfl, h'⟩ := Prod.mk.inj h.2
  have ex := Active.clash (T := T e) (x := x) (x' := x') (fun c => h.1 (by rw [c])) h'
  rw [dif_pos ex]
  exact ⟨fun c => ex.choose_spec.2.2.1 (Prod.mk.inj c).2, Prod.ext rfl ex.choose_spec.2.2.2⟩
theorem total_monoBorn {s m q} {x y : ℝ} (h : x ≤ y) : Refused.total party tag F₀ Ψ A x₀ s m q x ≤ Refused.total party tag F₀ Ψ A x₀ s m q y := by
  have : Engine.factor n * x ≤ Engine.factor n * y := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  simp only [Refused.total, mul_add]; linarith
end MoulinUnaided.KeysFirst
end

section
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
namespace MoulinUnaided.KeysFirst
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Active (plan Plain Hashes card_octets scheme_le large_faults game_asks)
open OneKey (Tools Stream tiny AtCaps collision_eq)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (translate_calls)
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {K₀ X X' : Type} {κ : Capsule K₀} {σ : Slots}
attribute [local irreducible] Active.game collisions Crossed.terms Crossed.faults compileParts plainlyAt judgedAt toTwo Env.Pr joint in
theorem toSchemeBorn (hK : Claim) (hS : Apart.SameCalls) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : Active.OnBoardBorn)
    (hE : EngineWire.Apart.Compiles) (hG : Gives) (hT : MoulinUnaided.Joined.Refused.Translates) : Refused.ToScheme := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d b ok inj tg
  have a := hK _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (Refused.games A) (.random Oracle.law) inj tg x₀
  have c := clash_leBorn (party := party) (tag := tag) (F₀ := F₀) (A := A) (x₀ := x₀)
  have e := mixed_le (.random Oracle.law) (Engine.Shared.game (naming L (Z.setup C R)) (rules n) (MoulinUnaided.Joined.Refused.after Q Z C R)) (drawAll (κ := κ) (σ := σ))
    (c := EngineWire.guesses (T x₀.1).engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256) (by unfold EngineWire.guesses; positivity)
    fun v : Drawn κ σ => Active.Drawn.ideal_leBorn (party := party) (F₀ := fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (v := v) hS hR hF hW hB hE (b v.keys) ok
  have h := net_leBorn (L := L) (n := n) hG hT ok (mixed party tag F₀ A)
  have sum {r P c c' k₁ k₂ N Y g u t : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (e : P ≤ N + (g + u + t)) (h : N ≤ Y) :
    r ≤ Y + g + u + t + c' + (k₁ + k₂) := by linarith
  exact sum a c e h
attribute [local irreducible] Active.game Law.Calls compileParts plainlyAt joint in
theorem countedBorn (hS : Apart.SameCalls) (hM : EngineWire.Apart.SameMoves) (hJ : Counts) (hK : Crossed.Solvers) (hU : InUse.Counted)
    (hW : Written.Counted) : Refused.Counted := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d b
  have c (v : Drawn κ σ) := Active.Drawn.compiled (party := party) (F₀ := fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (v := v) hS (b v.keys) hM
  have draw {o} {k} {i} (h : ∀ v : Drawn κ σ, Law.Calls o (compileParts L (plainlyAt party (T := T v.keys)
      (fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (A v.keys) v) i) k) : Law.Calls o (mixed party tag F₀ A i) k := by
    show Law.Calls o (.draw _ _) k
    unfold Law.Calls
    exact fun v _ => h v
  have a := (hJ _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (Refused.games A) (.random Oracle.law)).1 _ _ _ fun e => MoulinUnaided.Active.game_asksBorn (b e)
  have g := hK _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf (fun x => Active.flat (T x.1) x.2) _ (.random Oracle.law) _ _ _ a
  exact ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => draw fun v => (c v i).1) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => draw fun v => (c v i).2) i, g, (g.clash _).map,
    fun t u => hU _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf _ _ (.random Oracle.law) t _ _ u a.oracles a.streams,
    fun W G enc => hW _ _ _ _ _ _ _ (plans T).all κ σ party F₀ Ψ.prf _ _ (.random Oracle.law) W G enc _ _ _ a⟩
attribute [local irreducible] reduce forgery total Law.Calls Sends MoulinUnaided.forgery reduction in
theorem secureBorn (hS : Refused.ToScheme) (hN : Refused.Counted) (hC : MoulinUnaided.Refused.Secure) : Refused.Secure := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d₀ b α ok inj tg hQ hα le
  obtain ⟨c, c', -⟩ := hN Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b
  obtain ⟨h₁, h₂⟩ := MoulinUnaided.Active.scheme_leBorn (C := C) hC _ c c' hQ hα le
  have e := hS Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b ok inj tg
  exact ⟨e.trans (total_monoBorn h₁), e.trans (total_monoBorn h₂)⟩
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions keyTerms mixed in
set_option exponentiation.threshold 600 in
theorem figure_keysBorn (hS : Refused.ToScheme) (hN : Refused.Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) :
    Each fun Q Z C _ L n _ _ _ _ _ _ _ _ _ party tag F₀ Ψ A x₀ k _ m w p _ => ∀ x : ℝ, Z.Ok C → Injective party → (∀ e, Injective (tag e)) →
      AtCaps Q Z L n k m w p → Refused.keyTerms party tag F₀ Ψ A ≤ x + 1 / 2 ^ 79 → let D := reduction Q C (reduce party tag F₀ A)
      let rest := x + Refused.lattices party tag F₀ A + Refused.collisions party tag F₀ A x₀ + 1 / 2 ^ 68
      Refused.forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
      Refused.forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) := by
  intro Q Z C R L n K₀ X X' κ σ _ _ _ T party tag F₀ Ψ A x₀ k s m w p d₀ b x ok inj tg ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ kt
  have hs' := (b x₀.1).caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b
  have h := MoulinUnaided.Active.scheme_leBorn (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R L n K₀ X X' κ σ T party tag F₀ Ψ A x₀ k s m w p d₀ b ok inj tg
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 78 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, -⟩ := hs _ (T x₀.1).engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.Refused.forgery Q C (reduce party tag F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce party tag F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.forgery party tag F₀ Ψ A ≤ x + Refused.lattices party tag F₀ A + Refused.collisions party tag F₀ A x₀ + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_monoBorn (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 78 - 1 / 2 ^ 137 by norm_num)]
    simp only [Refused.total, Refused.lattices, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party tag F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
attribute [local irreducible] reduce forgery reduction collisions lattices Crossed.terms Crossed.faults Active.game Written.clash Written.Random joint
  Written.toTasks in
theorem figureBorn (hS : Refused.ToScheme) (hN : Refused.Counted) (hC : MoulinUnaided.Refused.Secure) (hs : JoinedReal.Small) (hP : Written.Priced) (hR : Written.Refused.Rises)
    (hF : Crossed.Numbers) (hJ : Counts) (hT : Tasks) : Refused.Figure := by
  intro Q Z C R L n K₀ Dg κ σ _ _ _ T hash number t₀ party G Ψ A k s m w p d x₀ y₀ ε ε' φ tag F₀ E V h N b ok inj good num caps hf hγ e0 e1 rnd D tasks Holds ν
  have j := hJ _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (Refused.games A) E
  have pr := hP _ _ _ _ _ _ (plans T).all φ κ σ party G Ψ.prf h V E y₀
    ⟨fun t => num t.2, fun _ _ a b => Prod.ext (Prod.mk.inj a).1 (Prod.ext (Prod.mk.inj a).2 b), inj, good⟩
    (j.2.2 fun e => hR Q Z C R (T e) L n K₀ _ κ σ party (fun _ _ => 0) ⟨Ψ.prf, Ψ.agrees e⟩ (A e) k s m w p d (b e)) ε ε' rnd
  have tk : Written.clash φ party G Ψ.prf h V E y₀ ≤ tasks := (hT _ _ _ _ Stream _ _ _ κ σ (plans T) hash Prod.fst number _ t₀ party G).2 Ψ.prf h (Refused.games A) E y₀ |>.1
  have fig (x) := figure_keysBorn hS hN hC hs Q Z C R L n K₀ _ _ κ σ T party tag F₀ Ψ A x₀ k s m w p d b x ok inj
    (fun _ ⟨_, _⟩ ⟨_, _⟩ q => by cases q; rfl) caps
  refine ⟨(hs _ (T x₀.1).engine L n m (w + p) 0 caps.2.2.2.2.2.1 caps.2.2.2.2.1 (card_octets 32) caps.2.2.2.2.2.2.2.1 caps.2.2.2.2.2.2.2.2.1
    (by positivity)).2.2, fun hn a => fig _ ?_, fun t laid ht u a => fig _ ?_⟩
  · have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
    have := mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (show 0 ≤ ε + 3 * ε' by positivity)
    have small : (1 : ℝ) / 2 ^ 134 ≤ 1 / 2 ^ 79 := by norm_num
    have := pr.1 a
    unfold Refused.keyTerms; linarith
  · have hU : σ.U ≤ 2 ^ 29 := by
      simpa using (Fintype.card_le_of_injective party inj).trans (show Fintype.card (Fin Z.n) ≤ 2 ^ 29 by simpa using caps.2.2.2.2.2.2.2.2.2.2)
    have := large_faults hU laid ht hf
    have := pr.2 t _ _ (j.2.1 t u) laid hγ a
    unfold Refused.keyTerms; linarith
end MoulinUnaided.KeysFirst
end

section
namespace MoulinUnaided
open Common.Channels
theorem in_use_numbersBorn : InUse.Refused.Figure :=
  Active.figure_in_useBorn active_to_schemeBorn active_counts (composesBorn Moulin.IdealSigner.secure_classical) real_numbers in_use_priced
end MoulinUnaided
end

section
namespace MoulinUnaided
open Common.Channels
attribute [local irreducible] Active.game
theorem written_risesBorn : Written.Refused.Rises := Active.risesBorn engine_forgets
theorem written_numbersBorn : Written.Refused.Figure := Active.figure_writtenBorn active_to_schemeBorn active_counts (composesBorn Moulin.IdealSigner.secure_classical)
  real_numbers written_priced written_risesBorn crossed_numbers
end MoulinUnaided
end

section
namespace MoulinUnaided
open Common.Channels
attribute [local irreducible] Active.game KeysFirst.forgery
theorem keys_first_to_schemeBorn : KeysFirst.Refused.ToScheme := KeysFirst.toSchemeBorn keys_first_streams apart_same_calls named_readers engine_forgets apart_realizes
  (Active.onBoardBorn Joined.noName apart_same_calls) engine_apart_compiles engine_gives joined_translatesBorn
theorem keys_first_solversBorn : KeysFirst.Refused.Counted :=
  KeysFirst.countedBorn apart_same_calls engine_apart_moves keys_first_counts crossed_solvers in_use_counts written_counts
theorem keys_first_secureBorn : KeysFirst.Refused.Secure := KeysFirst.secureBorn keys_first_to_schemeBorn keys_first_solversBorn (composesBorn Moulin.IdealSigner.secure_classical)
theorem keys_first_numbersBorn : KeysFirst.Refused.Figure := KeysFirst.figureBorn keys_first_to_schemeBorn keys_first_solversBorn (composesBorn Moulin.IdealSigner.secure_classical)
  real_numbers written_priced written_risesBorn crossed_numbers keys_first_counts keys_first_tasks
end MoulinUnaided
end

noncomputable section
namespace MoulinUnaided
open Common Common.Threshold Common.Channels Common.Threshold.Refused.Proof
theorem activeLarger : Refused.ActiveLarger := ⟨(by
    intro Q Z C R T L n K₀ X κ σ _ party F₀ Ψ A; unfold Active.forgery Active.Refused.forgery Active.chance Active.game
    exact Crossed.chance_mono _ _ _ _ ((readGame_paired (τ := τ) _ _ (fun _ _ => unanswered_paired _ _ _ _) _).via _) _),
  (by
    intro K₀ κ σ Q Z C R L n X X' _ party T tag F₀ Ψ A; unfold KeysFirst.forgery KeysFirst.Refused.forgery
    refine KeysFirst.chance_mono _ _ _ _ _ (fun e => ?_) _
    unfold KeysFirst.games KeysFirst.Refused.games Active.game
    exact (readGame_paired (τ := τ) _ _ (fun _ _ => unanswered_paired _ _ _ _) _).via _)⟩
end MoulinUnaided
end
