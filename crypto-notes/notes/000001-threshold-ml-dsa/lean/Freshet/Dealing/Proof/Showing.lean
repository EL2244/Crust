import Freshet.Dealing.Proof.ShowingStep
import Freshet.Dealing.Proof.ShowingCount
/-! # Leaves and their showing do not help a forger

The coins of all dealers and the values of `G_draw` are drawn first in both games, and the salts of all leaves in the game
with leaves. Then the two runs are matched move by move (`run_le`), and end with the same tests on the same state. -/
noncomputable section
namespace Freshet.Dealing.Showing
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting}

/-- The reduction's first notes. -/
def Notes.start (G : Setting) : Notes G := ⟨fun _ _ => none, fun _ => none, fun _ => none, fun _ => none⟩
/-- The identity keys. -/
def keys (G : Setting) : O G (Party G → G.Γ.PK × G.Γ.SK) := each G.N fun _ => G.Γ.keygen.via fun x => Dealing.read (.h x)
theorem game_eq (𝒜 : Adversary G) (E : Ending G → Prop) : E <$> game 𝒜 = sample (unif (Rho × Mat)) >>= fun a =>
    up (keys G) >>= fun k => (𝒜 (a, fun i => (k i).1)).serve (host a fun i => (k i).2) .empty >>= fun r =>
      up (passes a (fun i => (k i).1) r.1) >>= fun ok => pure (E ⟨a, fun i => (k i).1, r.1, ok, r.2⟩) := by
  simp only [game, keys, _root_.map_bind, map_pure]
theorem base_eq (𝒜 : Dealing.Adversary G) (E : Ending G → Prop) :
    E <$> Dealing.game 𝒜 = sample (unif (Rho × Mat)) >>= fun a => keys G >>= fun k =>
      ((𝒜 (a, fun i => (k i).1)).serve (Dealing.host a) .empty).via (below fun i => (k i).2) >>= fun r =>
        passes a (fun i => (k i).1) r.1 >>= fun ok => pure (E ⟨a, fun i => (k i).1, r.1, ok, r.2⟩) := by
  simp only [Dealing.game, play, keys, _root_.map_bind, map_pure]
/-- From a full table of the first game's oracles. -/
theorem full_le (hG : G.Valid) (𝒜 : Adversary G) (E : Ending G → Prop) {q : ℕ} (hq : ∀ i, (𝒜 i).Calls Move.isHash q)
    {φ : Fix G} {T : BTab G} (hT : φ.Full T) : val Point.law (E <$> game 𝒜) (tab T (fun _ => none) fun _ => none) ≤
      val Dealing.Point.law (E <$> Dealing.game (toBase 𝒜)) T + q * (2 ^ 256)⁻¹ := by
  have e : val Point.law (E <$> game 𝒜) (tab T (fun _ => none) fun _ => none) =
      Phi φ.sh T (Notes.start G) (E <$> game 𝒜) := by
    rw [val_salts _ _ _ univ _ fun _ _ => mem_univ _]
    refine across_congr fun σ _ => congrArg (fun lf => val Point.law (E <$> game 𝒜) (tab T _ lf)) (funext fun z => ?_)
    exact (ite_self _).symm
  rw [e, game_eq, base_eq, Phi_sample, val_sample, ← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [Phi_up, val_seq, ← mean_add_const]
  refine mean_mono _ fun k hk => ?_
  rw [val_seq, via_serve, mean_lawWith_serve, toBase, mean_lawWith_map]
  refine run_le hG _ _ (fun y n s T _ => le_of_eq ?_) _ q _ _ _ (hq _)
    ⟨hT.keeps _ k hk, Inv.empty, funext fun κ => funext fun i => (Fix.held_neg fun c => c.2).symm, fun p r _ h => ?_⟩
  · rw [Phi_up, val_seq]
    exact congrArg _ (funext fun r => (Phi_pure _).trans (val_pure ..).symm)
  · cases h
/-- The points of the dealers' coins and of `G_draw`. -/
def firstPts (G : Setting) : Set (Dealing.Point G) :=
  Set.range (fun x : Fin G.U × Party G => .coins x.1 x.2) ∪ Set.range fun x : Label G × Op => .draw x.1 x.2
/-- **Any event on the ending** is at most `q/2^256` more likely in the game with leaves than under the reduction. -/
theorem chance_le (hG : G.Valid) (𝒜 : Adversary G) (E : Ending G → Prop) {q : ℕ} (hq : ∀ i, (𝒜 i).Calls Move.isHash q) :
    chance 𝒜 E ≤ Dealing.chance (toBase 𝒜) E + q / 2 ^ 256 := by
  have := le_of_filled Dealing.Point.law
    (A := fun T => val Point.law (E <$> game 𝒜) (tab T (fun _ => none) fun _ => none))
    (B := val Dealing.Point.law (E <$> Dealing.game (toBase 𝒜))) (e := q * (2 ^ 256)⁻¹)
    (fun T z h => by
      rw [val_early Point.law (z := .base z) (T := tab T (fun _ => none) fun _ => none) h]
      exact congrArg _ (funext fun v => by rw [tab_base]))
    (fun T z h => val_early _ h _) (F := firstPts G) ((Set.finite_range _).union (Set.finite_range _))
    (fun T hT => by
      choose c hc using fun κ i => Option.ne_none_iff_exists'.1 (hT (.coins κ i) (.inl ⟨(κ, i), rfl⟩))
      choose d hd using fun e σ => Option.ne_none_iff_exists'.1 (hT (.draw e σ) (.inr ⟨(e, σ), rfl⟩))
      exact full_le hG 𝒜 E hq (φ := ⟨c, d⟩) ⟨hc, hd⟩) fun _ => none
  have e : (fun _ => none : RTab G) = tab (fun _ => none) (fun _ => none) fun _ => none := funext fun z => by cases z <;> rfl
  rw [chance, Dealing.chance, lazy_true, lazy_true, e]
  refine (toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top (val_le_one ..)) (by finiteness) this).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    div_eq_mul_inv]

/-- Leaves and their showing do not help. -/
theorem reduces : Reduces := fun _ hG 𝒜 _ _ hh hm => ⟨fun E => chance_le hG 𝒜 E hh, calls_hash 𝒜 hh, calls_other 𝒜 hm⟩
/-- The forgery theorem with leaves and their showing follows from the one without them. -/
theorem unforgeable_of (h : Dealing.Unforgeable) : Unforgeable := fun G w hG hw W eS μ e δ hW he hI hδ o₀ 𝒜 qh qm hh hm => by
  obtain ⟨h1, h2, h3⟩ := reduces G hG.1 𝒜 qh qm hh hm
  exact (h1 _).trans (add_le_add (h G w hG hw W eS μ e δ hW he hI hδ o₀ (toBase 𝒜) qh qm h2 h3) le_rfl)
theorem unforgeableLate_of (h : Dealing.UnforgeableLate) : UnforgeableLate :=
  fun G w hG hw W eS μ e δ hW he hI hδ 𝒜 qh qm hh hm => by
    obtain ⟨h1, h2, h3⟩ := reduces G hG.1 𝒜 qh qm hh hm
    exact (h1 _).trans (add_le_add (h G w hG hw W eS μ e δ hW he hI hδ (toBase 𝒜) qh qm h2 h3) le_rfl)
end Freshet.Dealing.Showing
