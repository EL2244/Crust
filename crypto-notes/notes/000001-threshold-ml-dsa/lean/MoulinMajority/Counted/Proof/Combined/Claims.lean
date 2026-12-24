import MoulinMajority.Counted.Combined
import MoulinMajority.Counted.Proof.Coordinator.Claims
open Common Common.Hop MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery MoulinMajority.ManyKeys MoulinMajority.OnBytes MoulinMajority.Reduction
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinMajority.Counted.Combined
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority
open Common (Layer Gains Nothing Sends)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.OnBytes (Play Aim front Fine)
open MoulinMajority.Counted (Caps Given)
open MoulinMajority.Counted.Cheaters (Prices searching Family under_of)
variable {G : Setup} (z : ℕ → Search G)

def reading : Layer (Party G → Bytes) (Reply (G := G)) OnBytes.Aim (Party G → Bytes) (Play.Reply (G := G)) OnBytes.Aim :=
  ⟨Unit, Empty, Nothing, (·.elim), fun i => pure (i, ()), fun x s => (·, s) <$> (x.read z).via fun y => call (Sum.inl y), fun a _ => pure a⟩
theorem reading_run (A : Adversary G) : (reading z).run A = combined z A := by
  funext i
  refine Eq.trans (congrArg (aside _) ?_) (Linking.Mch.aside_via _ _)
  change Prog.bind ((A i).serve _ ()) _ = _
  unfold combined
  induction A i with
  | ret => rfl
  | draw l f ih => exact congrArg _ (funext ih)
  | ask x f ih =>
    refine (Law.bind_assoc ..).trans ((Law.map_bind _ _ _).trans (Eq.trans ?_ (Hop.via_bind ..).symm))
    exact congrArg _ (funext ih)
theorem profile : (reading z).Profile Call.isOra Play.isOra id := by
  rintro (x | w | a) s h
  · refine ⟨(Call.read z (.inl x)).via fun y => call (Sum.inl y), rfl, fun n => ?_⟩
    cases x <;> first | exact ⟨rfl, le_rfl, fun _ => trivial⟩ | simp [Call.isOra, Forgery.Call.isOra, Forgery.Call.kind] at h
  all_goals cases h
variable {z} {A : Adversary G} {M : ℕ}
theorem gains {v : Gains} (s : Common.Sends Call.isOra A M) (h : v.Bounds Call.isOra A) : v.Bounds Play.isOra (combined z A) := by
  have o := (tools.owns _ _ _ _ _ _ _ _ (reading z) Call.isOra (onBelow Play.isOra) A M s).1 (fun _ => True) 0
    ⟨fun _ => trivial, by
      rintro (x | w | a) _ h _
      · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | simp [Call.isOra, Forgery.Call.isOra, Forgery.Call.kind] at h
      all_goals exact ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  have := (tools.passes _ _ _ _ _ _ _ _ (reading z) _ _ _ (profile z)).1 ⟨()⟩ A v 0 (by simpa using o) h
  rw [reading_run] at this
  cases v
  simpa [Gains.under] using this
theorem sends (s : Common.Sends Call.isOra A M) : Common.Sends Play.isOra (combined z A) M :=
  reading_run z A ▸ (tools.passes _ _ _ _ _ _ _ _ (reading z) _ _ _ (profile z)).2.1 A M <|
    (tools.owns _ _ _ _ _ _ _ _ (reading z) Call.isOra _ A M s).2.1 (fun _ m => m) M
    ⟨fun _ => le_rfl, by
      rintro (x | w | a) _ m h
      · cases x <;> first | exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩ | simp [Call.isOra, Forgery.Call.isOra, Forgery.Call.kind] at h
      all_goals exact ⟨Nat.le_add_left 1 m, fun _ => le_rfl⟩, fun _ _ _ => trivial⟩

open MoulinMajority.Reduction in
def inner (z : ℕ → Search G) (k : Kit G) (n κ : ℕ) (A : Adversary G) : Reduction.Inner :=
  (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) fun i => (·.2.1.2) <$> front k n (combined z A) i)))
variable (c : ℕ → ℕ → ℕ)
def Kem : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∀ level, ∃ M, ∀ (z : ℕ → Search G) (y : Cheaters.Prices) (A : Adversary G),
  let E' := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
  Brief x A → Fast x y E' (c 0) A M (Hosts k → Bytes) (ManyKeys.Ask.Reply (ι := Hosts k)) Bool false ∧
    advantage k ((safe k false).run ((probed k level).run (front k n (combined z A)))) ≤
      ManyKeys.cca k.K (Hosts k) k.m (runs E' A M _ _ _)
def Key : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∀ κ < G.maxKeys, ∃ M, ∀ (z : ℕ → Search G) (y : Cheaters.Prices) (A : Adversary G),
  let E' := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
  Brief x A → Fast x y E' (c 1) A M (Mat × Vec 6 Fq) Nothing Bool false ∧ Chain.mlwe ((toMLWE G.caps).run (inner z k n κ A)) ≤
    Chain.mlwe (runs E' A M _ _ _) + 4 * x.ε * spent x y (c 1) G
def Sis : Prop := Given fun G k x E => OnBytes.Caps k x.M → ∀ n < 2 ^ 256,
  ∀ κ < G.maxKeys, ∃ M, ∀ (z : ℕ → Search G) (y : Cheaters.Prices) (A : Adversary G),
  let E' := { searching z (E y.toPrices) y.ψ with toll := toll y.toPrices }
  Brief x A → Fast x y E' (c 2) A M (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Solution true ∧
    Shared.Gauss.selfTarget ((toSelfTarget G.caps).run (inner z k n κ A)) ≤
      Shared.Gauss.selfTarget (runs E' A M _ _ _) + 4 * x.ε * spent x y (c 2) G

theorem claims_of (kem : Kem c) (key : Key c) (sis : Sis c) : Claims c := by
  intro G k D x ok e s cap home t len caps n hn
  choose K hK using kem G k D x ok e s cap home t len caps n hn
  have : Nonempty _root_.Cost.Reduction := ⟨K 0⟩
  choose! M hM using key G k D x ok e s cap home t len caps n hn
  choose! S hS using sis G k D x ok e s cap home t len caps n hn
  refine ⟨⟨K, M, S⟩, fun z y A hA => ⟨fun l => (hK l z y A hA).1, fun κ h => ⟨(hM κ h z y A hA).1, (hS κ h z y A hA).1⟩, fun level => ?_⟩⟩
  have pass {q d h : ℕ} (u : OnBytes.BoundAt k level n (combined z A) q d h) :
      BoundAt z k x y { searching z (Counted.library k D y.toPrices) y.ψ with toll := toll y.toPrices } n c ⟨K, M, S⟩ A level q d h := fun Y Z hZ hY =>
    u Y Z ((hK level z y A hA).2.trans hZ) fun κ h => (add_le_add (hM κ h z y A hA).2 (hS κ h z y A hA).2).trans
      (le_trans (le_of_eq (by ring)) (hY κ h))
  refine ⟨fun Q q d h cq eq hq hd hh => pass (Cheaters.under_of ok caps level n (gains hA.1 (eq ▸ Mix.claim _ _ _ _ _ Q q d h cq)) (sends hA.1)
      (fine_mixed (s := 0) hq hd hh (Nat.zero_le _)) fun s t l => ?_),
    fun h hh cq => pass (Cheaters.under_of ok caps level n (gains hA.1 ((tools.meets _ _ _ _ _).1 A h cq)) (sends hA.1)
      (fine_counted (s := 0) hh (Nat.zero_le _)) fun s t l => ?_)⟩
  · rw [mixed_under, mixed_under, add_assoc]; exact fine_mixed hq hd hh l
  · rw [counted_under, counted_under, add_assoc]; exact fine_counted hh l
end MoulinMajority.Counted.Combined
