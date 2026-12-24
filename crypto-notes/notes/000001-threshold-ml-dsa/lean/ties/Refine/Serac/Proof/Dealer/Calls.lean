import Refine.Serac.Statement.Dealer
import Refine.Serac.Proof.Keys
import Refine.Serac.Proof.Tests
import Refine.NunatakCores.Proof.Import
import Refine.NunatakCores.Proof.Keys.Record
import Refine.NunatakCores.Proof.View
import Refine.SeedEngine.Proof.Prime
import Refine.SeedEngine.Proof.Gr
import Refine.SeedEngine.Proof.PadsPrimes
/-! # The calls that the dealer makes -/
noncomputable section
namespace Refine.Serac.Proof.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.key (Group Share)
open serac.profile (Profile Kind)
open Refine.NunatakCores (deg byPlace slotF coefficients elementsF valueAt drawnK)
open Refine.NunatakCores.Proof.Points Refine.NunatakCores.Proof.Keys
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed Gives used matrixOf read SignedPoly)

theorem p_prime : seed_engine.prime.P ⦃ r => r.val = wideP ⦄ :=
  primeP_spec
theorem p_reduce (x : U128) (h : x.val < 2 ^ 110) : seed_engine.prime.reduce x ⦃ r => IsP r (x.val : Fp) ⦄ :=
  reduceP x h
theorem p_add {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : seed_engine.prime.add a b ⦃ r => IsP r (x + y) ⦄ :=
  addP a b ha hb
theorem p_mul {x y} (a b : U64) (ha : IsP a x) (hb : IsP b y) : seed_engine.prime.mul a b ⦃ r => IsP r (x * y) ⦄ :=
  mulP a b ha hb
theorem p_draw {t i x j} (st : mldsa.keccak.Stream) (h : Gives st t i) (e : belowWide t i = some (x, j)) :
    seed_engine.prime.draw st ⦃ r st' => r.val = x ∧ Gives st' t j ⦄ :=
  (drawsP_holds st t i h).1 x j e
theorem g_mask (n : Usize) (h : n.val < 64) : seed_engine.gr.mask n ⦃ r => r.val = 2 ^ n.val - 1 ⦄ :=
  inG_holds.1 n h
theorem g_lift {e m} (he : IsSmall e m) (a : U8) (h : a.val < 2 ^ m) : seed_engine.gr.lift a ⦃ r => IsG m r fun n => inG m n a.val ⦄ :=
  (inG_holds.2.2.2 e m he).2.1 a h
theorem g_sub (a b : Array U64 8#usize) : seed_engine.gr.sub a b ⦃ r => ∀ m ≤ 8, ∀ n ≤ 64, elG m n r = elG m n a - elG m n b ⦄ :=
  spec_mono (inG_holds.2.2.1 a b) fun _ h => h.2
theorem g_scaled {e m} (he : IsSmall e m) (count : ℕ) (out x : Slice U64) (a : Array U64 8#usize) (n : Usize) (hx : x.val.length = m * count)
    (hn : n.val ≤ 64) (ho : out.val.length = m * count) : seed_engine.gr.add_scaled e out x a n ⦃ r => r.val.length = m * count ∧
    ∀ w ≤ n.val, ∀ i < count, laneG m w count r.val i = laneG m w count out.val i + elG m w a * laneG m w count x.val i ⦄ :=
  (scaledG_holds e m he count out x a hx).1 n hn ho
theorem g_cut (v : Slice U64) (n : Usize) (h : n.val < 64) : seed_engine.lifts.cut v n ⦃ r => nats r.val = (nats v.val).map (· % 2 ^ n.val) ⦄ :=
  lifts_holds.1 v n h

/-- Five functions are those of the import of nunatak-cores. -/
theorem share_q_eq : dealer.share_q = nunatak_cores.import.share_residues := rfl
theorem draw_f_eq : dealer.draw_f = nunatak_cores.import.draw_f := rfl
theorem draw_k_eq : dealer.draw_k = nunatak_cores.import.draw_k := rfl
theorem polys_eq : dealer.polys = nunatak_cores.import.polys := rfl
theorem elements_eq : dealer.elements = nunatak_cores.import.elements := rfl

end Refine.Serac.Proof.Dealer
