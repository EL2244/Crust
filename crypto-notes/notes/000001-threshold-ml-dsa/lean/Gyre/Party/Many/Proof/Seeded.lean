import Gyre.Party.Many.Proof.LinksDefs
import Gyre.Party.Many.Proof.Seats
import Gyre.Party.Bridge.Proof.Seeded
import Gyre.Records.Proof.SplitApart
/-! # The seeds of the service, from the seeds of the game with drawn secrets -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Classical Finset
open scoped BigOperators ENNReal
open Gyre.Engine (Setup)
open Gyre.Keyed (Key)
open Gyre.Records (Seeds Tag)
open Gyre.Party.Bridge (half take_ofFn mean_half mean_keygens mean_kemgens fixed_each_sample)
variable {p : Setup} (κ : Fixed) {K : ℕ}

/-- Identity keys from the first 32 bytes of each identity seed, and link keys from the link seeds. The links are set apart. -/
def seedsOf (ids : Fin p.N → Seed) (kem : Fin K → Seed) (u : Tag p.T → Fin K → Key) : Seeds p.N (primitives p κ K) :=
  ⟨fun i => κ.keygen ((List.ofFn (ids i)).take 32), fun a => (κ.kemKey (List.ofFn (kem a)), List.ofFn (kem a)), fun _ _ => (([] : Bytes), 0), u⟩
theorem mean_linkgens (m n : ℕ) (ek : Fin n → (prims κ).kem.EK) (G : (Fin m → Fin n → (prims κ).kem.CT × Key) → ℝ≥0∞) :
    mean (fixed (fun _ => ()) (each m fun _ => each n fun l => (prims κ).kem.encaps (ek l) : Prog Empty Gyre.Keyed.Nil _)) G =
      mean (unif (Fin m → Fin n → Key)) fun c => G fun i l => (prims κ).wrap (ek l) (c i l) := by
  let w : Fin n → Key → Bytes × Key := fun l k => (prims κ).wrap (ek l) k
  show mean (fixed (fun _ => ()) (each m fun _ => each n fun l => (w l <$> sample (unif Key) : Prog Empty Gyre.Keyed.Nil (Bytes × Key)))) G = _
  have inner : (fun _ : Fin m => (each n fun l => (w l <$> sample (unif Key) : Prog Empty Gyre.Keyed.Nil (Bytes × Key)))) =
      fun _ => (fun v (l : Fin n) => w l (v l)) <$> each n fun _ => (sample (unif Key) : Prog Empty Gyre.Keyed.Nil Key) :=
    funext fun _ => each_map (fun _ => sample (unif Key)) w
  rw [inner, each_map (fun _ => each n fun _ => (sample (unif Key) : Prog Empty Gyre.Keyed.Nil Key)) fun _ v l => w l (v l),
    Common.LowBits.fixed_map, Common.LowBits.fixed_each]
  simp only [fixed_each_sample, ← unif_pi]
  exact mean_map _ _ _
/-- The seeds of the service are those that the game with drawn secrets gives it, with links under uniform coins. -/
theorem seeded (F : Seeds p.N (primitives p κ K) → ℝ≥0∞) : mean (Env.closed.law (Gyre.Records.seeds (primitives p κ K))) F =
    mean (unif (Fin p.N → Seed)) fun ids => mean (unif (Fin K → Seed)) fun kem => mean (unif (Tag p.T → Fin K → Key)) fun u =>
      mean (unif (Tag p.T → Fin K → Key)) fun k => F (linked (seedsOf κ ids kem u) k) := by
  rw [Env.closed, Env.law_fixed]
  simp only [Gyre.Records.seeds, Common.LowBits.fixed_bind, Common.LowBits.fixed_pure, Common.LowBits.fixed_sample]
  rw [mean_bind]
  refine (mean_keygens κ _ _).trans ?_
  rw [← mean_half]
  refine congrArg _ (funext fun ids => ?_)
  rw [mean_bind]
  refine (mean_kemgens κ _ _).trans (congrArg _ (funext fun kem => ?_))
  rw [mean_bind, mean_comm]
  refine (mean_linkgens κ _ _ _ _).trans (congrArg _ (funext fun k => ?_))
  rw [mean_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [mean_pure]
  simp only [seedsOf, linked, take_ofFn]
  rfl
/-- Two honest parties have one identity key with a chance of at most `alike`. -/
theorem alike_le : mean (unif (Fin p.N → Seed)) (fun ids => Common.ind (¬ Apart (π := primitives p κ K) (publics κ ids))) ≤ .ofReal (alike p κ) := by
  have c : ENNReal.ofReal (alike p κ) = p.N ^ 2 *
      mean (Keyed.dist (prims κ).sig.keygen) fun a => mean (Keyed.dist (prims κ).sig.keygen) fun b => Common.ind (a.1 = b.1) := by
    rw [alike, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, Keyed.pr_closed,
      ENNReal.ofReal_toReal (mean_ne_top _ ind_le_one)]
    simp only [Keyed.dist_bind, mean_bind, Keyed.dist_pure, mean_pure]
  rw [c]
  refine le_trans ?_ (Records.mean_each_clash _ Prod.fst)
  rw [← Keyed.dist_each]
  refine le_of_le_of_eq ?_ (mean_keygens κ p.N _).symm
  rw [← mean_half]
  refine mean_mono _ fun ids _ => ind_mono fun h inj => h fun j _ l _ e => inj ?_
  simp only [publics, identity, take_ofFn] at e
  exact e
end Gyre.Party.Many
