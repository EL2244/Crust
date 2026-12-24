import Seed.Proof.SessionSeededSim
import Seed.Witness.SessionSigned
/-! # Expanded seeds: a read seed opens its values, a seed that can be guessed shows a key, and the term is small -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Witness.Seeded
open Classical Finset Common Seed.Session Seed.Session.Frame Seed.Session.Real
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Sd Cn EK DK Ct VK : Type} {k : ℕ} {Y α : Type}
  [Fintype VK] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds VK Sd Cn EK Ct) K G Col k} {Dg : Type}
  {Ss SK O Rn Sg Gs Lg : Type} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K]
  [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd]
  [Nonempty Sd] [Fintype Cn] [Nonempty Cn] [Fintype Ss] [Nonempty Ss] [Fintype Gs] [Nonempty Gs] [Fintype Lg]
  [Nonempty Lg] (sig : Option (Pr ⊕ P) → Sig Ss VK SK (Msg w Dg O) Rn Sg) (real : Bool) (kem : Kem Sd Cn EK DK Ct K)

def askX (x : XCall w Dg O Rn Sg Gs Lg) : XAdversary w Dg Y Ss O Rn Sg Gs Lg (x.Reply Y Ss) := call x
theorem sure (𝒜 : XAdversary w Dg Y Ss O Rn Sg Gs Lg Prop)
    (h : ∀ d, Tree.val (xAnswer sig real kem d) (fun a _ => if a then 1 else 0) 𝒜 [] = 1) :
    xPlay sig real kem 𝒜 (fun a _ _ _ => a) = 1 := by
  rw [xPlay, Tree.chance_list (xAnswer sig real kem), Tree.prob_toReal]
  exact (Tree.mean_congr fun d => (congrArg _ (h d)).trans ENNReal.toReal_one).trans (Tree.mean_const 1)

/-- Corrupts the party of π, reads π's seed, and compares what the first oracle gives with π's signing seed. -/
def reader (π : Pr) : XAdversary w Dg Y Ss O Rn Sg Gs Lg Prop := do
  let before : Option Gs ← askX (.processSeed π)
  let _ ← askX (.signed (.kem (.game (.corrupt (p.party (w.attempt π) (w.point π))))))
  let g : Option Gs ← askX (.processSeed π)
  let y : Sd × Ss ← askX (.pre (w.attempt π) (w.point π) (g.getD (choice inferInstance)))
  let s : Option Ss ← askX (.signed (.signSeed (.inl π)))
  pure (before = none ∧ g.isSome ∧ s = some y.2)
/-- A process's seed is hidden before its party is corrupted and shown after, and it then gives the signing seed. -/
theorem seed_opens (π : Pr) :
    xPlay sig real kem (reader (Y := Y) (Gs := Gs) (Lg := Lg) π) (fun a _ _ _ => a) = 1 := by
  refine sure sig real kem _ fun d => if_pos ?_
  have ex : π ∈ exAfter sig kem (expand d) [(.signed (.kem (.game (.corrupt (p.party (w.attempt π) (w.point π))))) :
      XCall w Dg O Rn Sg Gs Lg)] := by
    change π ∈ (if KCall.Bare (w := w) (Dg := Dg) (.game (.corrupt _)) then _ else _ : State _ Dg).book.exposed
    erw [if_neg id]
    change π ∈ (Book.step Safe _ _).exposed
    rw [Book.step, if_pos ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩]
    exact mem_union_right _ (Uq.mem_filter'.2 ⟨mem_compl.2 (notMem_empty _), rfl⟩)
  have e : ∀ xs, xAnswer (Y := Y) sig real kem d xs (.processSeed π) =
      if π ∈ exAfter sig kem (expand d) xs then some (d.2.1 π) else none := fun _ => rfl
  have g : xAnswer (Y := Y) sig real kem d [.signed (.kem (.game (.corrupt (p.party (w.attempt π) (w.point π))))),
      .processSeed π] (.processSeed π) = some (d.2.1 π) := if_pos ex
  refine ⟨(e _).trans (if_neg (notMem_empty _)), ?_, Eq.trans (if_pos ex) ?_⟩
  · exact (congrArg Option.isSome g).trans rfl
  · exact congrArg (fun o : Option Gs => some (d.2.2.2.pre _ _ (o.getD _)).2) g.symm

/-- An event that is sure in the game with drawn secrets is sure with expanded ones. -/
theorem lift_sure (𝒜 : SAdversary w Dg Y Ss O Rn Sg α) (E) (h : sPlay sig real kem 𝒜 E = 1) :
    xPlay (Gs := Gs) (Lg := Lg) sig real kem (𝒜.via fun x => askX (.signed x)) E = 1 := by
  have h := (Tree.chance_list (sAnswer sig real kem) 𝒜 fun a y xs =>
    E a _ (y.1.2.to _) (sState sig kem y xs)).symm.trans h
  rw [Tree.prob_toReal, Tree.mean, div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero), ← card_univ,
    ← mul_one (#univ : ℝ), ← nsmul_eq_mul, ← sum_const, sum_eq_sum_iff_of_le fun y _ =>
      (ENNReal.toReal_mono ENNReal.one_ne_top (Tree.val_le_one ..)).trans_eq ENNReal.toReal_one] at h
  rw [xPlay, Tree.chance_list (xAnswer sig real kem), Tree.prob_toReal]
  refine (Tree.mean_congr fun d => Eq.trans (congrArg _ ?_) (h (expand d) (mem_univ _))).trans (Tree.mean_const 1)
  exact Tree.val_via _ _ (fun xs t => t.filterMap XCall.signed? = xs) (fun xs t x e => ⟨.signed x :: t,
    congrArg (x :: ·) e, e ▸ Tree.Yields.call (rep := xAnswer sig real kem d) (.signed x) t⟩) _ _
    (fun a xs t e => by subst e; rfl) 𝒜 [] [] rfl

/-- Calls the first oracle at π's address and compares the key of the seed that it gets with π's key. -/
def guesser (π : Pr) (u : Gs) : XAdversary w Dg Y Ss O Rn Sg Gs Lg Prop := do
  let y : Sd × Ss ← askX (.pre (w.attempt π) (w.point π) u)
  let vk : VK ← askX (.signed (.verifyKey (.inl π)))
  pure (((sig (some (.inl π))).keygen y.2).1 = vk)
/-- If seeds have one value, one call gives a seed of an honest process's signing key, and nobody is corrupt. -/
theorem needs_hidden_seed (π : Pr) :
    xPlay sig real kem (guesser (Y := Y) (Lg := Lg) sig π ()) (fun a _ _ _ => a) = 1 :=
  sure sig real kem _ fun _ => if_pos rfl

/-- Guess is small for seeds of 32 bytes, secrets of 64, 2^39 processes, 2^20 parties, 2^10 restarts and 2^64 calls. -/
theorem guess_small (h1 : Fintype.card Gs = 2 ^ 256) (h2 : Fintype.card Lg = 2 ^ 512) (h3 : Fintype.card Pr ≤ 2 ^ 39)
    (h4 : Fintype.card P ≤ 2 ^ 20) : guess P Pr Gs Lg (2 ^ 10) (2 ^ 64) ≤ 1 / 2 ^ 181 := by
  have a : (Fintype.card Pr : ℝ) ≤ 2 ^ 39 := by exact_mod_cast h3
  have b : (Fintype.card P : ℝ) ≤ 2 ^ 20 := by exact_mod_cast h4
  rw [guess, h1, h2, show 2 ^ 512 = 2 ^ 256 * 2 ^ 256 from pow_add 2 256 256]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc _ ≤ (2 ^ 64 + 2 ^ 39 : ℝ) * 2 ^ 10 / 2 ^ 256 + (2 ^ 64 + 2 ^ 20) * 2 ^ 20 / (2 ^ 256 * 2 ^ 256) :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl a) (by positivity))
          (by positivity)) (div_le_div_of_nonneg_right (mul_le_mul (add_le_add le_rfl b) b (Nat.cast_nonneg _)
            (by positivity)) (by positivity))
    _ ≤ _ := by norm_num
end Seed.Witness.Seeded

namespace Seed.Witness.Session
open Seed.Session Seed.Session.Real
variable {U V Gs Lg : Type} [Fintype U] [Fintype V] [Nonempty V] [Fintype Gs] [Nonempty Gs] [Fintype Lg] [Nonempty Lg]
  (row : U → V) (keyed : V → Prop) (u : U)
/-- Four parties, or three with one missing, run the session on expanded seeds to a final table, a vote and an answered
test, on every draw. -/
theorem seeded_runs {n : ℕ} (h3 : 3 ≤ n) (h4 : n ≤ 4) (real : Bool) :
    xPlay (Gs := Gs) (Lg := Lg) (fun _ => plainSig _) real (plainKem Key) ((signedPlayer (VK := Unit) (Sd := Unit)
      (Cn := Key) (EK := Unit) (Ct := Key) Key (four row keyed) Digest Unit Unit procOf none () () (pts n) 1 u 0).via
        fun x => Seeded.askX (.signed x)) (fun b _ _ σ => b = true ∧ ∃ t, (t, true) ∈ σ.fixed) = 1 :=
  Seeded.lift_sure _ real _ _ _ (signed_runs row keyed u h3 h4 real)
end Seed.Witness.Session
