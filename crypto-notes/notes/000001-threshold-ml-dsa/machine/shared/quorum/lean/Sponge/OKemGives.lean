import Sponge.OKemFacts
import Oracle.Under
import Oracle.Subst
import Kem.Math
/-! ML-KEM over the oracles: values under a function, and numbers of queries. -/
namespace Threshold.Kem.Ora
open Skel KemO
open Standards.Fips203 (k η₁ η₂)
attribute [local instance] kem
variable (O : Lang.Oracle)
attribute [local irreducible] Threshold.hash On.decrypt OnLists.nats

theorem gives_each {α β : Type} {f : α → Orc β} (g : α → Id β) (h : ∀ a, Gives O (f a) (g a)) (l : List α) : Gives O (l.mapM f) (l.mapM g) := by
  rw [KemArrays.mapM_id]
  induction l with
  | nil => exact rfl
  | cons a l ih => rw [Orc.mapM_cons']; exact (h a).bind (ih.map _)
theorem H_gives (x : Bytes) : Gives O (oracles.H x) ((hashes O).H x) := Lang.hash_gives O _ _ _
theorem G_gives (x : Bytes) : Gives O (oracles.G x) ((hashes O).G x) := Lang.hash_gives O _ _ _
theorem noise_gives (η s N) : Gives O (On.noise oracles η s N) (On.noise (hashes O) η s N) := (Lang.hash_gives O _ _ _).bind rfl
theorem noises_gives (η s N) : Gives O (On.noises oracles η s N) (On.noises (hashes O) η s N) :=
  (gives_each O _ (noise_gives O η s) _).bind rfl
theorem sample_gives (x) : Gives O (On.sampleNTT oracles x) (On.sampleNTT (hashes O) x) := (Lang.hash_gives O _ _ _).bind rfl
theorem matrix_gives (ρ) : Gives O (On.matrix oracles ρ) (On.matrix (hashes O) ρ) := (gives_each O _ (fun _ => sample_gives O _) _).bind rfl
theorem noise_budget (s N) : (On.noise oracles 2 s N).Budget (fun _ => 1) 2 := Orc.budget_map (Orc.budget_hash ..) _
theorem noises_budget (s N) : (On.noises oracles 2 s N).Budget (fun _ => 1) (2 * k) :=
  Orc.budget_map ((Orc.budget_mapM (noise_budget s) _).mono (by simp)) _
theorem matrix_budget (ρ) : (On.matrix oracles ρ).Budget (fun _ => 1) (14 * (k * k)) :=
  Orc.budget_map ((Orc.budget_mapM (k := 14) (fun _ => Orc.budget_map (Orc.budget_hash ..) _) _).mono (by simp)) _
theorem H_budget (x : Bytes) : (oracles.H x).Budget (fun _ => 1) 1 := Orc.budget_hash ..
theorem G_budget (x : Bytes) : (oracles.G x).Budget (fun _ => 1) 1 := Orc.budget_hash ..
attribute [local irreducible] On.matrix On.noises On.noise

theorem keyGen_gives (seed : Bytes) : Gives O (KemO.keyGen seed) (keyGen O seed) :=
  (G_gives O _).bind ((matrix_gives O _).bind ((noises_gives O ..).bind ((noises_gives O ..).bind ((H_gives O _).bind rfl))))
theorem encrypt_gives (ek m r : Bytes) : Gives O (On.encrypt oracles ek m r) (On.encrypt (hashes O) ek m r) :=
  (matrix_gives O _).bind ((noises_gives O ..).bind ((noises_gives O ..).bind ((noise_gives O ..).bind rfl)))
theorem encrypt_budget (ek m r : Bytes) : (On.encrypt oracles ek m r).Budget (fun _ => 1) 242 :=
  have h : (On.encrypt oracles ek m r).Budget (fun _ => 1) (_ + (_ + (_ + (_ + 0)))) :=
    budget_bind (matrix_budget _) fun _ => budget_bind (noises_budget ..) fun _ => budget_bind (noises_budget ..) fun _ =>
      budget_bind (noise_budget ..) fun _ => by exact trivial
  h.mono (by decide)
attribute [local irreducible] On.encrypt
theorem encaps_gives (ek m : Bytes) : Gives O (KemO.encaps ek m) (encaps O ek m) :=
  (H_gives O _).bind ((G_gives O _).bind ((encrypt_gives O _ _ _).bind rfl))
theorem decaps_gives (dk c : Bytes) : Gives O (KemO.decaps dk c) (decaps O dk c) :=
  (G_gives O _).bind ((Lang.hash_gives O _ _ _).bind ((encrypt_gives O _ _ _).bind rfl))
theorem keyGen_budget (seed : Bytes) : (KemO.keyGen seed).Budget (fun _ => 1) 250 :=
  have h : (KemO.keyGen seed).Budget (fun _ => 1) (_ + (_ + (_ + (_ + (_ + 0))))) :=
    budget_bind (G_budget _) fun _ => budget_bind (matrix_budget _) fun _ => budget_bind (noises_budget ..) fun _ =>
      budget_bind (noises_budget ..) fun _ => budget_bind (H_budget _) fun _ => by exact trivial
  h.mono (by decide)
theorem encaps_budget (ek m : Bytes) : (KemO.encaps ek m).Budget (fun _ => 1) 250 :=
  have h : (KemO.encaps ek m).Budget (fun _ => 1) (_ + (_ + (_ + 0))) :=
    budget_bind (H_budget _) fun _ => budget_bind (G_budget _) fun _ => budget_bind (encrypt_budget ..) fun _ => by exact trivial
  h.mono (by decide)
theorem decaps_budget (dk c : Bytes) : (KemO.decaps dk c).Budget (fun _ => 1) 244 :=
  have h : (KemO.decaps dk c).Budget (fun _ => 1) (_ + (_ + (_ + 0))) :=
    budget_bind (G_budget _) fun _ => budget_bind (Orc.budget_hash ..) fun _ => budget_bind (encrypt_budget ..) fun _ => by exact trivial
  h.mono (by decide)
end Threshold.Kem.Ora
