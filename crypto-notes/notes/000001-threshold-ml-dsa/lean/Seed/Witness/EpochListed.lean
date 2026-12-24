import Seed.Witness.EpochPrinted
import Seed.Proof.EpochPrinted
/-! # The claim on the specification's list has a world, and its clause on roots names the keys -/
noncomputable section
namespace Seed.Witness.Printed
open Classical Seed.Keys Seed.Witness.Session Seed.EpochReal Seed.EpochReal.World
open Seed.Phase (KeyV printed Laid)
variable (v : World) {N f T n c : ℕ} {U V : Type} [Fintype U] [Fintype V] (row : U → V) (key : Fin n ↪ V) (H H')

/-- The world of Seed.Witness.EpochPrinted has the form that the claim asks, and it meets the premises. -/
theorem listed_fits (h : Sizes N f T n c) {γ : ℝ} (hγ : Seed.Session.Real.Spread v.kem γ) :
    let w := world v N f T n c row key H H'
    numbered (v := w) (keysCore v N f T n) key H' = w ∧ Laid (printed n w.f) w.keys.kem (keysCore v N f T n) ∧
    (numbered (v := w) (keysCore v N f T n) key H').Ok N (N.choose (f + 2))
      (max (N.choose (f + 2)) ((N + 1).choose (2 * f + 2))) c (1 / 3329 ^ 21) (1 / 3329 ^ 36) (1 / 3329 ^ 36) γ ∧
    Nonempty (Phase.Real.Code (keysCore v N f T n) Digest) :=
  let a := printed_fits v row key h H H' hγ
  ⟨rfl, a.2.2.1, a.1, a.2.1⟩
/-- There the root is the list of leaves. A root lists the keys exactly if the place of each view holds its true key and
offset, or nothing if the values give it no key. -/
theorem listed_leaf (a : KeyV (Fin n) → Zp) (τ : Fin n × Fin 205 → Zp) (t : Roots n) :
    let w := world v N f T n c row key H H'
    Lists (v := w) (keysCore v N f T n) a τ t ↔
      ∀ u, t u = (trueEntry (v := w) a τ u).map fun z => (z.1.1, z.1.2, z.2) := by
  intro w
  have l : Laid (printed n w.f) w.keys.kem (keysCore v N f T n) := laid v
  refine (lists_iff (v := w) l a τ t).trans (funext_iff.trans (forall_congr' fun u => Eq.congr_right ?_))
  obtain ⟨g1, g2⟩ := Phase.Keyish.gives (w := (⟨keysCore v N f T n, ∅, 0, ∅⟩ : Phase.Game ..)) l.keyish a τ u
  rw [trueEntry]
  cases hs : secret (Phase.valsOf a u).1 with
  | none => exact if_neg fun c => by simpa [hs] using g1.1 c
  | some x =>
    have k := g1.2 (by rw [hs]; rfl)
    have e := (l.holds (Phase.printed_reads n f) _ (fun l => a ((keysCore v N f T n).base.digit l)) (a, τ) u k).trans
      (g2 x hs)
    refine (if_pos k).trans ?_
    exact congrArg (fun z : Phase.KeyEntry => some (rho (Phase.valsOf a u).2, z)) e

variable (N f T n) in
/-- The phase of that world with a list that is always zero. -/
def blank : Phase.KeyCore (Phase.Real.kinds Zp v.Bs v.EK v.Ct f) v.K (Fin (n * 8268 + 36) → Zp) (Phase.KeyCols n f)
    (Fin (n * 8268 + 1)) (Roots n) (Fin n) 36 f :=
  { keysCore v N f T n with
    base := { (keysCore v N f T n).base with lin := fun _ _ => 0, const := fun _ _ => 0 }
    solve := fun _ ω _ => (fun x => x.2.elim 0 fun l => ω (x.1, l), 0)
    cover := fun _ _ => 0 }
/-- Control: this list meets the general premises on list, solver and cover, and on some values and tails the root that
the general clause calls true does not list the keys. -/
theorem blank_unlisted (u : Fin n) : let w := world v N f T n c row key H H'; let b := blank v N f T n
    Phase.Keyish (Phase.printedSquares n f) v.keys.kem b ∧ Phase.Solves b ∧ ∃ a τ,
      let y := (⟨b, ∅, 0, ∅⟩ : Phase.Game ..).squaresOf a; let ω l := a (b.base.digit l)
      ¬ Lists (v := w) b a τ (b.base.root y ω (b.base.lin y ω (a, τ) + b.base.const y ω)) := by
  refine ⟨⟨rfl, rfl, fun _ _ _ _ _ => rfl⟩, ⟨fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ _ _ => ⟨fun _ => rfl, rfl⟩⟩, 1, ?_⟩
  by_contra z
  have e τ := (listed_leaf v row key H H' 1 τ _).1 (not_not.1 (not_exists.1 z τ)) u
  have e' := (e 0).symm.trans (e 1)
  have hk : Setup.HasKey ((Phase.valsOf (U := Fin n) 1 u).1 * (Phase.valsOf (U := Fin n) 1 u).1) := by
    simp [Setup.HasKey, Phase.valsOf]
  rw [trueEntry, trueEntry, secret_pos hk] at e'
  exact zero_ne_one (sub_right_injective (congrFun (congrArg (·.2.2) (Option.some.inj e')) 0))
end Seed.Witness.Printed
