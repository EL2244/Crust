import Gyre.Standard.Statement
import Gyre.Reshare.Main
import Gyre.Band.Reshare.Main
import Gyre.Band.Reshare.Strong.Main
import Gyre.Online.Released.Main
import Gyre.Band.Main
import Common.LowBits.Main
import Fips204.Main
import Fips204.Proof.Fixed.Top
/-! # From bytes to the games, and from the games to the standard -/
noncomputable section
namespace Gyre.Standard
open Common Classical Gyre.Reshare Fips204 Fips204.Derived
open Finset hiding image
open Gyre.Engine (Setup Coins Suite gyre)
open Gyre.Band.Engine (band)
open Fips204.Fixed (plain IdealForger toReal chance advantage runsOut accepted)
open scoped BigOperators
set_option maxRecDepth 10000
variable {X : Xof} {b : Bound} {p : Setup}

theorem pk_facts (rho : Rho) (t : Vec 6 Fq) : let pk := (pkOf false ((rho, matrixOf X.G b rho), t)).1
    pk.length = 1952 ∧ (pkDecode ml65 pk).1 = List.ofFn rho ∧
      ∀ A, expandA ml65 X b (List.ofFn rho) = some A → toPK pk A = PK.of (rho, matrixOf X.G b rho) t := by
  have trip := Fips204.pk_trip (p := ml65) (List.ofFn rho) (ofVec fun i => ((high t i).val : ℤ)) List.length_ofFn fun i j => by
    simp only [ofVec, Fin.getElem_fin, Vector.getElem_ofFn]
    have := (high t (finProdFinEquiv (i, j))).isLt
    constructor <;> omega
  simp only [pkOf]
  generalize e : pkEncode ml65 (List.ofFn rho) (ofVec fun i => ((high t i).val : ℤ)) = pk at trip
  refine ⟨trip.1, by rw [trip.2], fun A hA => ?_⟩
  rw [expand_G] at hA
  have hr : (fun i : Fin 32 => pk.getD i 0) = rho := funext fun i => by
    rw [← e, pkEncode, List.getD_append _ _ _ _ (by rw [List.length_ofFn]; exact i.isLt),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
  simp only [toPK, PK.of, hr, trip.2, toVec_ofVec, Int.toNat_natCast, matrixOf, hA, Option.map_some, Option.getD_some]
  congr 1; funext i; exact Fin.ext (Nat.mod_eq_of_lt (high _ i).isLt)
/-- What the standard's verifier accepts, the games' verifier accepts decoded. -/
theorem sound (hb : b.ball ≤ 256) (rho : Rho) (t : Vec 6 Fq) {m s : Bytes}
    (w : verifyInternal ml65 X b (pkOf false ((rho, matrixOf X.G b rho), t)).1 m s = some true) :
    accepted X (.of (rho, matrixOf X.G b rho) t) m (decodeSig s) ∧ encodeSig (decodeSig s) = s := by
  obtain ⟨len, seed, key⟩ := pk_facts (X := X) (b := b) rho t
  generalize (pkOf false ((rho, matrixOf X.G b rho), t)).1 = pk at w len seed key
  have w1 := w
  rw [verifyInternal, verifyMu_eq] at w1
  split_ifs at w1 with l
  · cases w1
  have l : s.length = 3309 := not_not.1 (not_or.1 l).2
  rcases d : sigDecode ml65 s with ⟨ct, z, _ | hint⟩
  · rw [show (sigDecode ml65 s).2.2 = none by rw [d]] at w1; cases w1
  rw [show (sigDecode ml65 s).2.2 = some hint by rw [d], Option.elim_some] at w1
  obtain ⟨A, hA, w1⟩ := Option.bind_eq_some_iff.1 w1
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 w1
  obtain ⟨d', c'⟩ := encode_decode l d
  rw [agrees X b pk m s A hb len hA (by rw [hc]; rfl), key A (seed ▸ hA)] at w
  simp only [fixed_accepts, pure_eq_true] at w
  obtain ⟨-, _, _, _, e', w⟩ := w
  rw [d] at e'; cases e'
  rw [d']; exact ⟨w, c'⟩
theorem bothWays : Agrees := fun p X b name m hb => by
  refine ⟨fun sig w => ⟨(Fixed.accepts_eq _ m _).trans (congrArg pure (eq_true (sound hb _ _ w).1)), (sound hb _ _ w).2⟩, fun σ w hA hc => ?_⟩
  have w : accepted X _ m σ := of_eq_true (Prog.ret.inj w)
  have v := Fixed.accepted_valid w
  obtain ⟨l, e⟩ := decode_of_valid v
  obtain ⟨len, seed, key⟩ := pk_facts (X := X) (b := b) name.key.1 name.key.2
  obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
  refine ⟨?_, decode_encode v⟩
  rw [publicKey, agrees X b _ m _ A hb len (by rw [seed]; exact hA) (by rw [e]; exact hc), key A hA]
  simp only [fixed_accepts, pure_eq_true]
  refine ⟨l, _, _, _, e, ?_⟩
  rw [← (encode_decode l e).1, decode_encode v]
  exact w

/-- The run that both games share. -/
def run (Γ : Suite) (𝒜 : Attacker p) : (plain X b).Prog (Coins p × (Name p × Bytes × Bytes) × State p × Unit) := do
  let ω ← sample (unif (Coins p))
  (ω, ·) <$> aside Ask.law
    (𝒜.serve (answer Γ X.out (matrixOf X.G b) (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
/-- The game with the verifier of the games. -/
def mid (X : Xof) (b : Bound) (Γ : Suite) (excuse : Excuse p) (NG N : ℕ) (𝒜 : Adversary p) : (plain X b).Prog Prop := do
  let ω ← sample (unif (Coins p))
  let ((name, m, σ), s, _) ← aside Ask.law
    (𝒜.serve (answer Γ X.out (matrixOf X.G b) (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure ((← accepts (plain X b).hash 55 (.of (name.key.1, matrixOf X.G b name.key.1) name.key.2) m σ) ∧
    (∃ i, (s.stored i name).isSome) ∧ name.Fit ∧ s.Protects name.root ∧ ¬ excuse ω s name.root m σ ∧
    s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N)
theorem onBytes (hb : b.ball ≤ 256) (Γ : Suite) (excuse : Excuse p) (NG N : ℕ) (𝒜 : Attacker p) :
    (plain X b).Pr (game X b Γ excuse NG N 𝒜) ≤ (plain X b).Pr (mid X b Γ excuse NG N (decoded 𝒜)) := by
  let rest (r : Coins p × (Name p × Bytes × Bytes) × State p × Unit) : Prop :=
    (∃ i, (r.2.2.1.stored i r.2.1.1).isSome) ∧ r.2.1.1.Fit ∧ r.2.2.1.Protects r.2.1.1.root ∧
      ¬ excuse r.1 r.2.2.1 r.2.1.1.root r.2.1.2.1 (decodeSig r.2.1.2.2) ∧ r.2.2.1.born.length ≤ NG ∧
      (r.2.2.1.first.map (·.2.2)).sum ≤ N
  have e1 : game X b Γ excuse NG N 𝒜 = (fun r => verifyInternal ml65 X b (publicKey X b r.2.1.1) r.2.1.2.1 r.2.1.2.2 = some true ∧
      rest r) <$> run (X := X) (b := b) Γ 𝒜 := by
    simp only [game, run, _root_.map_bind, Functor.map_map]
    refine bind_congr fun ω => ?_
    rw [← bind_pure_comp]
  have e2 : mid X b Γ excuse NG N (decoded 𝒜) = (fun r => accepted X (.of (r.2.1.1.key.1, matrixOf X.G b r.2.1.1.key.1)
      r.2.1.1.key.2) r.2.1.2.1 (decodeSig r.2.1.2.2) ∧ rest r) <$> run (X := X) (b := b) Γ 𝒜 := by
    simp only [mid, run, decoded, aside, serve_map, _root_.map_bind, Functor.map_map, bind_map_left]
    refine bind_congr fun ω => ?_
    rw [← bind_pure_comp]
    rfl
  rw [e1, e2]
  exact Env.pr_mono_map _ _ fun r _ w => ⟨(sound hb _ _ w.1).1, w.2⟩
theorem bounded {𝒜 : Attacker p} {qG a : ℕ} (h : Bounded 𝒜 qG a) : Reshare.Bounded (decoded 𝒜) qG a :=
  ⟨Prog.Calls.map h.1, Prog.Calls.map h.2⟩

/-- From the game that shows t on uniform draws to the standard. -/
theorem toStandard (hb : b.ball ≤ 256) (pre : Bytes) (S : LowBits.Solver) (n N : ℕ) (strong : Bool) (B : IdealForger)
    (hB : ∀ k, (B k).Calls Sum.isRight N) :
    Fixed.ideal X b strong true B ≤ forging X b pre S n strong B N ∧ Requests X b pre S n B N := by
  have h1 := LowBits.Main.forTypicalKeys X.out (matrixOf X.G b) Stock.key b.tries pre S n B fun s hs => Stock.key_short hs
  have h2 := Fips204.Main.fixedForward X b strong false (N + n) _ hb (LowBits.Main.asks (plain X b) pre S n B N hB)
  refine ⟨?_, h2.2⟩
  have key {u v l c a r m o : ℝ} (h : u ≤ v + l) (h' : v ≤ c - a + r + m + o) : u ≤ c + (-a + r + m + o) + l := by linarith
  cases strong
  · exact key h1.1 h2.1
  · exact key h1.2 h2.1
end Gyre.Standard
