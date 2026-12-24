import MoulinUnaided.Refused.Keyed.First.Statement
import MoulinUnaided.Refused.Keyed.Proof.Top
/-! # The steps of `KeysFirst` at the wider caps, behind the screen -/
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinUnaided.Active.Drawn.Wide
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
variable (hS : Apart.SameCalls) {k s m w p : ℕ} (hA : Level.Wide A k s m w p)
include hA
theorem alone_steps (x) : (aloneAt party F₀ A v x).Calls (Sum.elim OneKey.isStep fun _ => false) s :=
  alone_calls (o := OneKey.isStep) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
    (fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id) x
include hS
theorem lower_messages (i) : (lowerAt party F₀ A v i).Calls
    (Sum.elim (fun y : Asked Q T => y matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) fun _ => false) m :=
  lower_wants hS hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lowerAt party F₀ A v i).Calls (Sum.elim (fun y => isWhole (.engine y)) fun _ => false) w :=
  lower_wants hS hA.whole (fun _ => rfl) (fun _ => le_rfl) i
theorem asking : Quiet (aloneAt party F₀ A v) ∧ Apart.Budget (aloneAt party F₀ A v) s (2 ^ 190) 2 ∧ EngineWire.Apart.Asks (lowerAt party F₀ A v) m (w + p) :=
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
theorem ideal_le (hS : Apart.SameCalls) (hR : Readers) (hF : EngineWire.Forgets) (hW : Apart.Realizes) (hB : OnBoardBorn) (hE : EngineWire.Apart.Compiles)
    {k s m w p} (b : Level.Wide A k s m w p) (ok : Z.Ok C) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart (judgedAt party F₀ (game ((board Q T L n).bearing.unanswered 4) A) v))) ≤
      (Engine.Shared.game (naming L (Z.setup C R)) (rules n) (MoulinUnaided.Joined.Refused.after Q Z C R)).chance (compileParts L (plainlyAt party F₀ A v)) +
        (EngineWire.guesses T.engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + 1 / 2 ^ 129) := by
  obtain ⟨quiet, bud, asks⟩ := asking (party := party) (F₀ := F₀) (v := v) hS b
  have d := split_leBorn _ (no_strayBorn party F₀ A v hR hF)
  rw [← alone_eq, ← judged_eq] at d
  have e := hW τ _ _ _ _ _ _ (board Q T L n) (env _) C (watchedBorn Q T L n) _ _ _ _ bud
  have f := (hB Q Z C R T L n _ (env _) quiet).trans_eq (env_timely (T := T) _)
  have g := hE.ending (rest Q Z C R) (Joined.Refused.last Q Z C R) (draw Q Z C R) (rules n) T.engine T.wider L _ _ _ (setup_ok ok) (rules_ok n) JoinedReal.blind asks
  have u := Level.guessed (T := T) b.caps.1
  have t : (Fintype.card (Octets 32) : ℝ) = 2 ^ 256 := by rw [card_octets]; norm_num
  have sum {P P₁ P₂ P₃ N u u' x s m g t : ℝ} (d : P ≤ P₁) (e : P₁ ≤ P₂ + u + s / t)
    (f : P₂ ≤ P₃) (g₁ : P₃ ≤ N + g + 256 * m / t) (u₁ : u ≤ u' + x) : P ≤ N + (g + u' + (s + 256 * m) / t + x) := by
    rw [add_div]; linarith
  rw [← t]
  exact sum d e f g u
open OneKey (keyFor seat) in
attribute [local irreducible] readGame in
theorem rises (hF : EngineWire.Forgets) {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {K₀ X : Type} {κ : Capsule K₀}
    {σ : Slots} (A : Player Q T L n κ σ X (Forgery τ)) : Written.Rising (π := plan T) (game ((board Q T L n).bearing.unanswered 4) A) := by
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
end MoulinUnaided.Active.Drawn.Wide

namespace MoulinUnaided.KeysFirst.Keyed
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open Active (plan Plain Hashes card_octets large_faults Player)
open OneKey (Tools Stream tiny AtCaps collision_eq)
open EngineWire (Limits naming compileParts)
open EngineWire.Join
open JoinedWhole (translate_calls)
open IdealSigner (Oracle)
open scoped ENNReal
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {K₀ X X' : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {T : Publics κ σ → Tools (Z.setup C R)} {party : Fin σ.U → Fin Z.n} {tag : Publics κ σ → X → X'}
  {F₀ : K₀ → Half κ σ (KeyChain.Context (plans T).all κ σ X') → Octets 32} {Ψ : Storing T} {A : ∀ e, Player Q (T e) L n κ σ X (Forgery τ)} {x₀ : (plans T).all.H}
theorem unvoided_eq {O K Y Z Z' X : Type} {RO : O → Type} {P : Plans (Publics κ σ)} (tag : Publics κ σ → Z → Z') [Inhabited Y] [AddCommGroup K] (party : Fin σ.U → P.Id)
    (F₀ : K₀ → Half κ σ (KeyChain.Context P.all κ σ Z') → K) (F : K → X ⊕ P.Lab → Y × K) (hashed : ∀ e, P.H e → X) (D : ∀ e, Crossed.Reader (P.at e) κ σ O RO Z K Y)
    (l : ∀ e, Leaves (¬ ·.2.2) ((D e).serve (Crossed.gate (π := P.at e) party) (fun _ => none, False))) :
    unvoided tag party F₀ F hashed D = real tag party F₀ F hashed D := by
  have e (e) : Prod.fst <$> (D e).serve (Crossed.gate (π := P.at e) party) (fun _ => none, False) = Crossed.gated (π := P.at e) party (D e) :=
    Active.Keyed.map_congr (EngineWire.Apart.leaves_mono (l e) fun r h => propext ⟨fun x => ⟨x, h⟩, And.left⟩)
  unfold unvoided real
  simp only [e]; rfl
attribute [local irreducible] Active.game unvoided real Env.Pr in
theorem forgery_eq : forgery party tag F₀ Ψ A = Refused.forgery party tag F₀ Ψ fun e => Active.Keyed.screened party (A e) :=
  congrArg _ (unvoided_eq (P := plans T) tag party F₀ Ψ.prf _ _ fun e => Active.Keyed.never_lost _ (fun a _ => Active.Keyed.goal_calls _ a _) (A e))
attribute [local irreducible] Active.game collisions Crossed.terms Crossed.faults compileParts plainlyAt judgedAt toTwo Env.Pr joint in
theorem toScheme {k s m w p : ℕ} (b : ∀ e, Active.Level.Wide (A e) k s m w p) (ok : Z.Ok C) (inj : Injective party) (tg : ∀ e, Injective (tag e)) : Refused.forgery party tag F₀ Ψ A ≤
    Refused.total party tag F₀ Ψ A x₀ s m (w + p) (MoulinUnaided.Refused.forgery Q C (reduce party tag F₀ A)) + 1 / 2 ^ 129 := by
  have hK := keys_first_streams; have hS := apart_same_calls; have hR := named_readers; have hF := engine_forgets; have hW := apart_realizes
  have hB := Active.onBoardBorn Joined.noName apart_same_calls
  have hE := engine_apart_compiles; have hG := engine_gives; have hT := joined_translatesBorn
  have a := hK _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (Refused.games A) (.random Oracle.law) inj tg x₀
  have c := clash_leBorn (party := party) (tag := tag) (F₀ := F₀) (A := A) (x₀ := x₀)
  have e := mixed_le (.random Oracle.law) (Engine.Shared.game (naming L (Z.setup C R)) (rules n) (MoulinUnaided.Joined.Refused.after Q Z C R)) (drawAll (κ := κ) (σ := σ))
    (c := EngineWire.guesses (T x₀.1).engine m (w + p) + 1 / 2 ^ 149 + (s + 256 * m) / 2 ^ 256 + 1 / 2 ^ 129) (by unfold EngineWire.guesses; positivity)
    fun v : Drawn κ σ => Active.Drawn.Wide.ideal_le (party := party) (F₀ := fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (v := v) hS hR hF hW hB hE (b v.keys) ok
  have h := net_leBorn (L := L) (n := n) hG hT ok (mixed party tag F₀ A)
  have sum {r P c c' k₁ k₂ N Y g u t x : ℝ} (a : r ≤ P + c + k₁ + k₂) (c₁ : c ≤ c') (e : P ≤ N + (g + u + t + x)) (h : N ≤ Y) :
    r ≤ Y + g + u + t + c' + (k₁ + k₂) + x := by linarith
  exact sum a c e h
attribute [local irreducible] Active.game Law.Calls compileParts plainlyAt joint in
theorem counted {k s m w p : ℕ} (b : ∀ e, Active.Level.Wide (A e) k s m w p) : (∀ i, Law.Calls Move.isOracle (reduce party tag F₀ A i) k) ∧ Sends Move.isOracle (reduce party tag F₀ A) (5 * s + 2 * m) := by
  have hS := apart_same_calls; have hM := engine_apart_moves
  have c (v : Drawn κ σ) := Active.Drawn.Wide.compiled (party := party) (F₀ := fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (v := v) hS (b v.keys) hM
  have draw {o} {k} {i} (h : ∀ v : Drawn κ σ, Law.Calls o (compileParts L (plainlyAt party (T := T v.keys)
      (fun k y => F₀ k (carry (P := plans T) tag v.keys y)) (A v.keys) v) i) k) : Law.Calls o (mixed party tag F₀ A i) k := by
    show Law.Calls o (.draw _ _) k
    unfold Law.Calls
    exact fun v _ => h v
  exact ⟨fun i => translate_calls (t := false) (fun _ _ _ => rfl) (fun i => draw fun v => (c v i).1) i,
    fun i => translate_calls (c := (!Move.isOracle ·)) (t := true) (fun _ _ _ => rfl) (fun i => draw fun v => (c v i).2) i⟩
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions keyTerms mixed in
set_option exponentiation.threshold 600 in
theorem figure_keys {k s m w p : ℕ} (b : ∀ e, Active.Level.Wide (A e) k s m w p) (x : ℝ) (ok : Z.Ok C) (inj : Injective party) (tg : ∀ e, Injective (tag e)) (caps : AtCaps Q Z L n 0 m w 0) (h7 : k ≤ 2 ^ 190) (hp : p ≤ 2 ^ 200)
    (kt : Refused.keyTerms party tag F₀ Ψ A ≤ x + 1 / 2 ^ 79) : let D := reduction Q C (reduce party tag F₀ A)
      let rest := x + Refused.lattices party tag F₀ A + Refused.collisions party tag F₀ A x₀ + 1 / 2 ^ 68
      Refused.forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
      Refused.forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) := by
  have hC := composesBorn Moulin.IdealSigner.secure_classical; have hs := real_numbers
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _, _⟩ := caps
  have hs' := (b x₀.1).caps.1
  obtain ⟨c, c'⟩ := counted (party := party) (tag := tag) (F₀ := F₀) b
  have h := MoulinUnaided.Active.scheme_leBorn (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := toScheme (F₀ := F₀) (Ψ := Ψ) (x₀ := x₀) b ok inj tg
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 190 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 191 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 191 * 2 ^ 191 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 78 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, -⟩ := hs _ (T x₀.1).engine L n m 0 _ h6 h5 (card_octets 32) h8 (Nat.zero_le _) x1
  have pt := Active.Level.parted (T x₀.1).engine h8 h9 hp
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.Refused.forgery Q C (reduce party tag F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.Refused.forgery Q C (reduce party tag F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      Refused.forgery party tag F₀ Ψ A ≤ x + Refused.lattices party tag F₀ A + Refused.collisions party tag F₀ A x₀ + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (add_le_add_left (total_monoBorn (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith)) _)
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79 + 1 / 2 ^ 129 + 1 / 2 ^ 107) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 + 1 / 2 ^ 129 + 1 / 2 ^ 107 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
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
theorem figure : Figure := by
  have hP := written_priced; have hF := crossed_numbers; have hJ := keys_first_counts; have hT := keys_first_tasks
  intro Q Z C R L n K₀ Dg κ σ _ _ _ T hash number t₀ party G Ψ A₀ k s m w p x₀ y₀ ε ε' A φ tag F₀ E V h N b₀ ok inj good num caps hk hp hf hγ e0 e1 rnd D tasks Holds
  have b (e) : Active.Level.Wide (A e) k s m w p := (Active.Keyed.counts _ _ _ _ _ _ _ _ _ _ _ _ party (A₀ e) k s m w p).2 (b₀ e)
  have j := hJ _ _ _ _ _ _ _ _ κ σ (plans T) tag party F₀ Ψ.prf (fun e => Active.flat (T e)) (Refused.games A) E
  have pr := hP _ _ _ _ _ _ (plans T).all φ κ σ party G Ψ.prf h V E y₀
    ⟨fun t => num t.2, fun _ _ a b => Prod.ext (Prod.mk.inj a).1 (Prod.ext (Prod.mk.inj a).2 b), inj, good⟩
    (j.2.2 fun e => Active.Drawn.Wide.rises engine_forgets (A e)) ε ε' rnd
  have tk : Written.clash φ party G Ψ.prf h V E y₀ ≤ tasks := (hT _ _ _ _ Stream _ _ _ κ σ (plans T) hash Prod.fst number _ t₀ party G).2 Ψ.prf h (Refused.games A) E y₀ |>.1
  have fig (x) (kt) := figure_keys (party := party) (tag := tag) (F₀ := F₀) (Ψ := Ψ) (x₀ := x₀) b x ok inj (fun _ ⟨_, _⟩ ⟨_, _⟩ q => by cases q; rfl) caps hk hp kt
  simp only [Holds, forgery_eq]
  refine ⟨fun hn a => fig _ ?_, fun t laid ht u a => fig _ ?_⟩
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
end MoulinUnaided.KeysFirst.Keyed
