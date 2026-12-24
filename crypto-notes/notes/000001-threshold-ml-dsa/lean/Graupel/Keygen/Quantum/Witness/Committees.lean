import Graupel.Keygen.Quantum.Witness.CommitteesSides
import Graupel.Keygen.Quantum.Witness.Claim
import Graupel.Keygen.Quantum.Proof.Committees.Top
import Graupel.Witness.IdealKeygen.Premise
/-! # Witnesses and controls for many committees -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Committees.Witness
open Classical Common Common.Threshold Common.Channels Links MoulinUnaided _root_.Quantum
open Program.Quantum (Counts)
open Program.Quantum.Witness (one superposed mass_superposed)
variable (c c' : Committee) (f : Forgery types)

abbrev Pair := Attacker Strings _ (Two Links.Public.Ans (all [c, c']).R) (Forgery types)
/-- One slot calls G for a toss of the first committee on one input and G for matrices of the second on the other, and it adds one
bit of the answer. One message to the second committee follows. -/
def peek : Pair c c' := ⟨one, superposed, fun _ =>
  .layer {0} (fun | true => .ask (.inr (.inl (.inl (.inl (.G (.toss ((⟨.make 0⟩, fun _ => .inr 0), .one) 0)))))) fun v : c.J.engine.plan.V => .ret (if v = default then 0 else 1)
                  | false => .ask (.inr (.inr (.inl (.inl (.inl (.G (.crs 0))))))) fun u : EngineWire.Matrices => .ret (if u = 0 then 0 else 1))
    (.ask (.inr (.inr (.inl (.inl (.inl (.begin 0 fun _ => .inr 0)))))) fun _ => .ret f)⟩
/-- A message to a party of the second committee in a layer. -/
def sends : Pair c c' := ⟨one, superposed, fun _ =>
  .layer {0} (fun _ => .ask (.inr (.inr (.inl (.inl (.inl (.begin 0 fun _ => .inr 0)))))) fun _ => .ret 0) (.ret f)⟩
/-- A system that writes down a marked call. -/
@[reducible] def noting : System Unit :=
  ⟨Unit, Bool, Empty, fun _ => Unit, Nothing, fun _ => pure (), fun _ => true, fun _ => pure false, fun _ _ _ => pure ((), true), fun _ s => pure s⟩
/-- **The counts can be met with calls of G of two committees in superposition**, and not with no quantum call. As controls, a message in
superposition keeps no caps, and a system that writes down a marked call does not meet the premise of Played. The adversary is not shown to win. -/
def Counted : Prop := (∀ c c' f, (Counts (peek c c' f) (all [c, c']).marks 1 1 0 1 ∧ ∀ d h, ¬ (peek c c' f).Caps (all [c, c']).marks 1 0 d h) ∧
  ∀ q d h, ¬ (sends c c' f).Caps (all [c, c']).marks 1 q d h) ∧ ∀ w, ¬ noting.Suits w
theorem counted : Counted := by
  have x : Strings := (⟨0, 0, 0, 0, 0, 0, 0⟩, 0)
  refine ⟨fun _ _ f => ⟨⟨⟨⟨mass_superposed, fun _ => ⟨fun | true | false => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl,
    fun _ => trivial⟩⟩, fun _ => Prog.Calls.law (Prog.Calls.bind_le (a := 0) (b := 1) (Prog.Calls.map (Prog.Calls.mono
      (Prog.Calls.each (a := 0) fun i => by dsimp only; split <;> exact ⟨le_rfl, fun _ => trivial⟩) (Nat.mul_zero _).le))
        (fun _ => ⟨le_rfl, fun _ => trivial⟩) le_rfl)⟩, fun _ _ u => Nat.not_succ_le_zero 0 (u.2 x).2.1⟩,
    fun _ _ _ u => Bool.false_ne_true ((u.2 x).1 true).1⟩, fun w u => ?_⟩
  obtain ⟨f, -, e⟩ := (u x).1 () false rfl
  cases f <;> cases e
/-- The same, and the shadow of this adversary also meets the premise of Holds with two classical calls in place of the quantum one. -/
def Met : Prop := Counted ∧ ∀ c c' f, Acts (all [c, c']).marks 0 0 2 (peek c c' f).shadow
theorem met : Met := ⟨counted, fun c c' f => Acts.of_calls fun x => calls_shadow (((counted.1 c c' f).1.1.1).2 x) _⟩
/-- **The game of two committees can be won wherever the game of one can**: at either place of the list, and also after any program B' has
run in the other committee. -/
def Won : Prop := ∀ (c c' : Committee) (B : letI := c.add; Game.Adversary c.J c.loads c.F c.Q c.κ c.σ), c.N ≤ 128 →
  (letI := c.add; 0 < Game.forgery c.L c.n c.party c.G c.Φ B) → (∃ A, 0 < (all [c, c']).chance A) ∧ (∃ A, 0 < (all [c', c]).chance A) ∧
  ∀ B' : letI := c'.add; Game.Adversary c'.J c'.loads c'.F c'.Q c'.κ c'.σ,
    0 < (all [c, c']).chance (inTurn (S := system c) (S' := all [c']) (unseat c B) (toLeft (S := system c') (S' := all []) (unseat c' B')))
theorem won : Won := fun c c' B l w =>
  have one := w.trans_eq (chance_unseat c l B).symm
  ⟨⟨_, one.trans_le (le_left (S := system c) (S' := all [c']) _)⟩,
    ⟨_, (one.trans_le (le_left (S := system c) (S' := all []) _)).trans_le (le_right (S := system c') (S' := all [c]) _)⟩,
    fun _ => one.trans_le (le_inTurn (S := system c) (S' := all [c']) _ _)⟩
/-- **The relay of Claim.Witness.Reached wins beside any other committee**, with honest parties alone and no test on loading. -/
def Reached : Prop := ∀ T N R (J : Links.Joint (Program.setup T N ∅ R)) (E : Evaluator) (F : Primitives E) Q n msg, Program.Sized T N ∅ → 0 < Q →
  N ≤ n → 23 * N ≤ R → ∃ own, let J := { J with own }; ∃ Φ : Rooted J.late,
  ∀ (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Graupel.Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N) G
    (a : Fin N → Fin N → Fin σ.n), Control.Laid party a → Function.Injective party → σ.n * κ.failure < 1 → ∀ c' : Committee,
    let c : Committee := ⟨T, N, ∅, R, J, fun _ => True, E, F, Q, ⟨0, 0⟩, n, K₀, κ, σ, party, G, Φ⟩
    0 < (all [c', c]).chance (toRight (S := system c') (S' := all [c]) (toLeft (S := system c) (S' := all [])
      (unseat c (Control.handing (κ := κ) J F Q a (Control.eachPasses J F Q msg)))))
theorem reached : Reached := fun T N R J E F Q n msg s q l r =>
  let ⟨own, Φ, h⟩ := Claim.Witness.reached T N R J E F Q n msg s q l r
  ⟨own, Φ, fun K₀ κ σ _ _ _ party G a u v w c' =>
    let c : Committee := ⟨T, N, ∅, R, _, fun _ => True, E, F, Q, ⟨0, 0⟩, n, K₀, κ, σ, party, G, Φ⟩
    (((h K₀ κ σ party G a u v w).trans_eq (chance_unseat c s.2.2.1 _).symm).trans_le (le_left (S := system c) (S' := all []) _)).trans_le
      (le_right (S := system c') (S' := all [c]) _)⟩
/-- **A committee meets Ok and can be won** beside any other committee. The moves of the winner are not counted. -/
def OkWon : Prop := ∃ E : Evaluator, ∀ (_ : Primitives E) (R : ℕ), 46 ≤ R → ∃ c : Committee, c.Ok (2 ^ (-131 : ℝ)) R ∧
  ∀ c', ∃ A, 0 < (all [c', c]).chance A
theorem okWon : OkWon := by
  obtain ⟨E, -, -, -, blind, correct⟩ := IdealKeygen.Control.metBlind
  obtain ⟨J₀, κ, σ, party, a, laid, inj, fails, -⟩ := Control.meets
  have card : Nat.card Moulin.Engine.Piece = Nat.card Digest := by
    rw [Nat.card_zmod, Nat.card_fun, Nat.card_fin, Nat.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
    unfold Moulin.Engine.pieces; rfl
  refine ⟨E, fun F R r => ?_⟩
  let J : Links.Joint (Program.setup 2 2 ∅ R) := ⟨Moulin.Engine.Piece, .refl _, (Finite.card_eq.1 card).some, 0, fun _ _ => (default, 0), 0, 0, 0⟩
  have s : Program.Sized 2 2 ∅ := ⟨le_rfl, le_rfl, by norm_num, by simp⟩
  obtain ⟨own, Φ, h⟩ := reached 2 2 R J E F 1 2 [] s one_pos le_rfl r
  exact ⟨_, ⟨s, inj, blind, correct, le_rfl⟩, fun c' => ⟨_, h Graupel.Key κ σ party 0 a laid inj fails c'⟩⟩
/-- The setting of Claim.Witness.Sizes for the committee c. Zeros in Witness.Still meets it. -/
def ZeroAt (c : Committee) (B : (system c).Adversary) : Prop := letI := c.add; letI := c.fin; letI := c.ne
  c.n ≤ 128 ∧ ∃ e : c.Q = 1, Claim.Witness.Zero c.L c.n (e ▸ Claim.left c.party c.G (seat c B))
/-- In this setting the sum of Holds, less the terms on keys, is at most 2 ^ (-123) for each committee. -/
def Sized : Prop := ∀ (l : List Committee) (A : (all l).Adversary) (q d h M : ℕ), (∀ c p l' (e : l = p ++ c :: l'), ZeroAt c (reach p (e ▸ A))) →
  d * q ≤ 2 ^ 119 → q ≤ 2 ^ 99 → d ≤ 2 ^ 64 → h + 17920 * M ≤ 2 ^ 90 → M ≤ 2 ^ 64 →
  sum (fun c B => letI := c.add; letI := c.fin; letI := c.ne
    bound c Ideal.plain (2 ^ (-130.9 : ℝ)) q d (h + 8960 * M) M B - Game.keyTerms c.L c.n c.party c.G c.Φ (seat c B) M) l A ≤ l.length * (1 / 2 ^ 123)
theorem sized : Sized := fun l A q d h M z a b u v m => by
  refine sum_le _ _ l A fun c p l' e => ?_
  have w := z c p l' e
  generalize reach p (e ▸ A) = B at w ⊢
  obtain ⟨T, N, C, R, J, loads, E, F, Q, L, n, K₀, κ, σ, party, G, Φ⟩ := c
  obtain ⟨few, e1, zero⟩ := w
  have e2 : Q = 1 := e1
  subst e2
  exact (sub_le_iff_le_add'.2 (add_assoc ..).le).trans
    ((Claim.Witness.sizes T N C R J loads E F L n _ (h + 8960 * M) M zero).1 q d few a b u (by omega) m)
end Graupel.Keygen.Quantum.Committees.Witness
