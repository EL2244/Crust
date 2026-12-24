import MoulinUnaided.Statement.KeysFirst
import MoulinUnaided.Proof.Active.Counts
import MoulinUnaided.Proof.Active.Top
/-! # The reduction under an active network, on keys and ciphertexts that were drawn -/
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
noncomputable section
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
section
variable (party F₀ A v)
def declaringAt : Beside (heard Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ) := fun x =>
  Prod.fst <$> (upward A x).serve (within (dealer party F₀ v)) (fun _ => none, fun _ => none)
theorem judged_eq (win) : judgedAt party F₀ (game win A) v = (readGame (board Q T L n) C (logged win) (declaringAt party F₀ A v)).via sides := by
  unfold declaringAt
  rw [judgedAt, ← read_serve (τ := τ), via_map, via_serve, game, serve_map, serve_serve_pair, serve_via, Functor.map_map, Functor.map_map,
    show ((fun _ => none, fun _ => none) : _ × _) = Prod.swap ((fun _ => none, fun _ => none) : Dealt T κ σ X) from rfl,
    ← serve_abs Prod.swap (h := fun x s => (beneath (dealer party F₀ v) x s).via sides), Functor.map_map]
  rintro (((z | (_ | _) | ⟨i, x⟩) | y | ⟨s, a, u, c⟩) | ⟨i, h, x⟩) ⟨U, V⟩
  iterate 4 rfl
  · simp only [beneath, dealer, via_map, public_via', Functor.map_map]
    simp only [Prog.serve, Crossed.judge, KeyChain.siding, Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, Prod.swap]
  · simp only [beneath, dealer, Prog.serve, Crossed.judge, Prod.swap]
    split_ifs
    iterate 2
      simp only [Prog.serve, KeyChain.siding, KeyChain.publicSide, Prog.pure_eq, Prog.bind_ret_left, *, if_true, if_false]
      simp only [Prog.map_eq, Prog.via, Prog.bind, Prog.serve, sides, KeyChain.siding]
      congr!
    rfl
  · rfl
theorem alone_eq : aloneAt party F₀ A v = fun x => Prod.fst <$> (declaringAt party F₀ A v x).serve (within (τ := τ) doubled) () := by
  funext x
  rw [aloneAt, declaringAt]
  rw [serve_map, serve_serve_pair, upward, serve_via, Functor.map_map, Functor.map_map,
    ← serve_abs (·, ()) (h := passing party F₀ v), Functor.map_map]
  rintro (x | y | ⟨s, a, u, c⟩) U
  · rcases x with _ | _ | _ | _ <;> rfl
  · simp only [Prog.serve, passing, within, dealer, via_map, public_via', serve_map, KeyChain.public_serve, Functor.map_map]
    simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
  · simp only [passing, within, dealer, Prog.serve]
    split_ifs <;> rfl
attribute [local irreducible] readGame in
theorem no_stray (hR : Readers) (hF : EngineWire.Forgets) :
    (readGame (board Q T L n) C (logged ((board Q T L n).unanswered 4)) (declaringAt party F₀ A v)).Calls stray 0 := by
  refine (Prog.Calls.or (read_fits hF (declaringAt party F₀ A v) fun w => ?_) ((hR τ _ _ _ _ _ _ _ _ _ C _).2 _)).of_le (by rintro ((_ | _) | _) <;> simp [stray])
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
end
section
/-- A mark that spares cuts, and that a move keeps when it is lifted. -/
theorem alone_calls {o o' m} (h : ∀ x, (up x).Calls o' (o x).toNat) (hc : ∀ p, o' (.oracle (.inr (.inl (.inl p)))) = false)
    (hA : ∀ w, (A w).Calls (Sum.elim o fun _ => false) m) (w) : (aloneAt party F₀ A v w).Calls (Sum.elim o' fun _ => false) m := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (hA w) _).mono (one_mul m).le)
  rw [one_mul]
  rcases y with y | y | ⟨s, a, u, c⟩
  · exact ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y)).mono (one_mul _).le).map
  · exact (public_calls ..).map
  · refine .ite (Prog.Calls.map (.ite ⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩ trivial)) trivial
    exact (congrArg Bool.toNat (hc _)).le
theorem lower_calls {c : Asked Q T → Bool} {d : Move (heard Q T L n).onBoard → Bool}
    (h1 : ∀ z, (c (.inl (.base (.inl (.oracle z))))).toNat ≤ (d (.oracle (.inl z))).toNat)
    (h2 : ∀ i k x, (c (.inl (.base (.inl (.step i k x))))).toNat ≤ (d (.step i k x)).toNat)
    (h3 : ∀ e y, (c (.inl (.base (.inl (.ideal e (.inr y)))))).toNat ≤ (d (.ideal e (.inr y))).toNat)
    (h4 : ∀ e y, ¬ isBase Q T.engine y → (c y).toNat ≤ (d (.ideal e (.inl (.engine y)))).toNat) {k}
    (hB : ∀ i, (Apart.simulator (τ := τ) 2 (aloneAt party F₀ A v) i).Calls d k) (i) :
    (lowerAt party F₀ A v i).Calls (Sum.elim c fun _ => false) k := by
  refine ((Prog.Calls.serve (k := 1) (fun x w => ?_) (hB _) _).mono (one_mul k).le).map
  rw [one_mul]
  rcases x with (z | (p | z) | z) | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨h1 z, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h2 .., fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨h4 _ _ h, fun _ => trivial⟩]
    · trivial
  · exact ⟨h3 .., fun _ => trivial⟩
variable (hS : Apart.SameCalls)
include hS
/-- Moves in the engine that `a` marks reach the network as often. -/
theorem lower_wants {a : Want Q T.engine → Bool} {k}
    (hA : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false a) fun _ => false) k)
    {c : Asked Q T → Bool} (hb : ∀ x, c (.inl (.base x)) = false) (hc : ∀ y, (c y).toNat ≤ (a (.engine y)).toNat) (i) :
    (lowerAt party F₀ A v i).Calls (Sum.elim c fun _ => false) k :=
  lower_calls (fun _ => by rw [hb]; rfl) (fun _ _ _ => by rw [hb]; rfl) (fun _ _ => by rw [hb]; rfl) (fun _ y _ => hc y)
    ((hS τ _ _ _ rounds (heard Q T L n) T.suite (aloneAt party F₀ A v) 2 k).1 (fun _ => false) false a (alone_calls (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA)) i
variable {k s m w p d : ℕ} (hA : Bounded A k s m w p d)
include hA
omit hS in
theorem alone_steps (x) : (aloneAt party F₀ A v x).Calls (Sum.elim OneKey.isStep fun _ => false) s :=
  alone_calls (o := OneKey.isStep) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
    (fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id) x
theorem lower_messages (i) : (lowerAt party F₀ A v i).Calls
    (Sum.elim (fun y : Asked Q T => y matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) fun _ => false) m :=
  lower_wants hS hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lowerAt party F₀ A v i).Calls (Sum.elim (fun y => isWhole (.engine y)) fun _ => false) w :=
  lower_wants hS hA.whole (fun _ => rfl) (fun _ => le_rfl) i
theorem asking : Quiet (aloneAt party F₀ A v) ∧ Apart.Budget (aloneAt party F₀ A v) s (2 ^ 180) 2 ∧ EngineWire.Apart.Asks (lowerAt party F₀ A v) m (w + p) :=
  ⟨alone_calls (o := fun _ => false) (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
      (fun _ => rfl) fun x => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id,
    ⟨fun w => (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id, fun x => (alone_calls (o := (· matches .ideal _ (.inr (.G ..)))) (o' := (· matches .ideal _ (.inr (.G ..))))
        (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
        (fun w => (hA.hashes w).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id) x).of_le fun y => by
          rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
      fun i k x c z => by
        rw [heard_step]
        exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
          (JoinedWhole.acts_joined i k x c z)⟩,
    fun i => (lower_messages hS hA i).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
    fun i => ((lower_whole hS hA i).or (lower_wants hS (c := fun y => isSmall (.engine y)) hA.parts (fun _ => rfl) (fun _ => le_rfl) i)).of_le
      fun y => by rcases y with ((_ | _ | _ | _ | _ | (_ | _ | _) | _) | _) | _ <;> exact id, hA.caps.2⟩
attribute [local irreducible] Law.Calls compileParts plainlyAt in
theorem compiled (hM : EngineWire.Apart.SameMoves) (i) :
    Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim Move.isOracle fun _ => false) false) (compileParts L (plainlyAt party F₀ A v) i) k ∧
    Law.Calls (netMark (F := (rest Q Z C R).face) (Sum.elim (!Move.isOracle ·) fun _ => true) true) (compileParts L (plainlyAt party F₀ A v) i) (5 * s + 2 * m) := by
  have down {o : Asked Q T → Bool} {k} (ho : ∀ c r h h' s t, o (.inl (.reply c r h s t)) = o (.inl (.reply c r h' s t)))
      (h : ∀ i, (lowerAt party F₀ A v i).Calls (Sum.elim o fun _ => false) k) (i) : (plainlyAt party F₀ A v i).Calls o k := by
    unfold plainlyAt; exact hM _ _ _ _ T.wider _ o k ho h i
  have h1 : ∀ i, (lowerAt party F₀ A v i).Calls (Sum.elim JoinedWhole.isOracle fun _ => false) k :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite (aloneAt party F₀ A v) 2 k).1 Sum.isLeft false (fun _ => false) (alone_calls (fun x => by
        rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA.oracles))
  let b : (rest Q Z C R).face.Q → Bool := Sum.elim (!Move.isOracle ·) fun _ => true
  let o : Asked Q T → Bool | .inl (.base x) => b x | _ => false
  have h2 : ∀ i, (lowerAt party F₀ A v i).Calls (Sum.elim o fun _ => false) (5 * s) :=
    lower_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ => le_rfl)
      (fun _ y h => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> first | exact absurd rfl h | exact le_rfl)
      ((hS τ _ _ _ rounds (heard Q T L n) T.suite (aloneAt party F₀ A v) 2 s).2 fun w =>
        (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id)
  have ms := down (fun _ _ _ _ _ _ => rfl) (lower_messages (party := party) (F₀ := F₀) (v := v) hS hA)
  refine ⟨one_mul k ▸ calls_compileParts L (k := 1) (fun x => by
      rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> exact le_rfl) (fun i => (down (fun _ _ _ _ _ _ => rfl) h1 i).law) i,
    law_or (o₁ := netMark b false) (o₂ := netMark (fun _ => false) true) (fun x => by cases x <;> first | exact .inl | exact .inr) ?_ ?_⟩
  · exact one_mul (5 * s) ▸ calls_compileParts L (k := 1) (o := o) (fun x => by cases x <;> first | exact (one_mul _).ge | exact le_rfl)
      (fun i => (down (fun _ _ _ _ _ _ => rfl) h2 i).law) i
  · exact calls_compileParts L (k := 2) (fun x => by cases x <;> first | exact le_rfl | exact one_le_two | exact Nat.zero_le _)
      (fun i => (ms i).law) i
end
attribute [local irreducible] game compileParts judgedAt readGame Channels.Apart.game Apart.simulator
  EngineWire.Named.game EngineWire.Apart.guarded Env.Pr aloneAt declaringAt in
theorem ideal_le (hS : Apart.SameCalls) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : OnBoard) (hE : EngineWire.Apart.Compiles)
    {k s m w p d} (b : Active.Bounded A k s m w p d) (ok : Z.Ok C) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart (judgedAt party F₀ (game ((board Q T L n).unanswered 4) A) v))) ≤
      (Engine.Shared.game (naming L (Z.setup C R)) (rules n) (after Q Z C R)).chance (compileParts L (plainlyAt party F₀ A v)) +
        (EngineWire.guesses T.engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256) := by
  obtain ⟨quiet, bud, asks⟩ := asking (party := party) (F₀ := F₀) (v := v) hS b
  have d := split_le _ (no_stray party F₀ A v hR hF)
  rw [← alone_eq, ← judged_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watched Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE _ _ (rest Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok n) JoinedReal.blind asks
  have u : guesses (τ := τ) T.suite s (2 ^ 180) 2 ≤ 1 / 2 ^ 149 :=
    figure τ rounds T.suite _ _ _ (card_octets 32) (card_octets 64) (card_octets 64) le_rfl (Nat.le_of_ble_eq_true rfl) b.caps.1 le_rfl
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {P P₁ P₂ P₃ N u u' s m g t : ℝ} (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (u₁ : u ≤ u') : P ≤ N + (g + u' + (s + 256 * m) / t) := by
    rw [add_div]; linarith
  rw [← t]
  exact sum d e f g u
end MoulinUnaided.Active.Drawn
