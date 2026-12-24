import MoulinTables.Main
import MoulinTables.Witness.Engine.DigestedWon
import MoulinTables.Witness.Engine.Unfolded
import MoulinTables.Witness.Engine.Rehashed

/-! # One instance meets the premises of the topmost bound and of its figures, in three rounds -/
noncomputable section
namespace MoulinTables.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Opened.Witness
open _root_.MoulinTables.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (large)
variable {p : Profile} {F : Frame p}

/-- Under each pair of sets the deployment has a build on a KEM and one on a dealer at the sizes of the specification. With any three hashes of the set-up and any KEM or dealer in place of theirs,
some layers and digests meet the premises of `DeployedOnDigests`, and at the caps of `TopNumbers` the bound holds with its figure. -/
def Topmost (D : F.Deployment) (d : Chains) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  ∀ kem, ∃ V₀ : Build (F.setting C C'), onKem V₀.O = kem ∧ AsSpecified V₀ ∧ ∀ h₁ h₂ h₃ O, let V := rebuilt V₀ h₁ h₂ h₃ O
    ∃ (L : Layers V) (G : Digests L) (b : ℕ), V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ b ∧ L.Near (drawn 17 d) (1 / 2 ^ 300) ∧
    ∀ (N : ℕ) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ) (a : ℝ),
      N ≤ 2 ^ 65 → (∀ w, G.Calls (P w) c q r) → c.h ≤ 2 ^ 128 → c.raw ≤ 2 ^ 128 → c.fn ≤ 2 ^ 128 → c.h' ≤ 2 ^ 127 → c.moves ≤ 2 ^ 127 → q ≤ 2 ^ 127 →
      r ≤ 2 ^ 127 → c.steps ≤ 2 ^ 99 → c.items ≤ 2 ^ 100 → let m := F.relayed c + r
      let A := Wire.moving (roundings 17) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
      V.chance X.profile (G.play N P) < V.terms X.profile (G.play N P) c.d c.e + 1.002 * bits 94 +
        factors p.N * (2 ^ (0.19 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 544 * m) (33 * m)) (bits a))

set_option exponentiation.threshold 600 in
theorem Built.topmost {D : F.Deployment} (B : Built D (2 ^ 17)) {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs 17 d) (n : p.N ≤ 25) (z : Sized F)
    (fam : #F.family ≤ 2 ^ 16) : Topmost D d := by
  refine ⟨B.1, fun C C' sub kem => ?_⟩
  obtain ⟨ok, V₀, L₀, ⟨G₀⟩, k, as, vok, s₁, s₂, s₃, near⟩ := B.digests fit C C' sub kem
  refine ⟨V₀, k, as, fun h₁ h₂ h₃ O => ?_⟩
  intro V
  let L : Layers V := { L₀ with }
  let G : Digests L := { G₀ with }
  have vok := any_hashes h₁ h₂ h₃ vok O
  refine ⟨L, G, _, vok, near, fun N P c q r a hN calls c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ => ?_⟩
  have one := Main.deployedOnDigests _ F D _ (bits 256) d N ok fit dev hN C C' sub V L G (1 / 2 ^ 300) P _ c q r a vok near calls
  have two := (Main.topNumbers _ F C C' (D.rules C C') V L ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * 2 ^ 17) N c q r (bits 256) (1 / 2 ^ 300)
    (B.2 C C' sub).1 le_rfl n (z.most.trans_le (by norm_num)) z.hash.1 as.fresh as.key z.hash.2 fam rfl rfl le_rfl le_rfl (as.first.trans_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) s₁ s₂ s₃ (by norm_num) hN c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉).2
  have join {x t e₁ e₂ e₃ f u v w : ℝ} (h : x ≤ t + e₁ + e₂ + e₃ + f * (u + v)) (k : e₁ + e₂ + e₃ + f * u < w) : x < t + w + f * v := by linarith [mul_add f u v]
  exact join one two

/-- **One instance meets all premises together.** On the row 17 of 25 beside 8, at the widths of chains that fit and with batches of up to 128, this holds for a deployment on one slot, for one on nine
slots whose checks fold, and for one on nine slots with no fold and the ring modulo `2^17` for the batches with no kit. The terms of the set-up and the end term get no figure here (`Below` gives one
for a dealer and blank outputs). Streams and pads are read as numbers modulo the count of values, the builds are chosen for each pair of sets, and on slots the frame names over `2^48` bundles. -/
theorem one_instance : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    (∀ κ ∈ [1, 9], ∃ F : Frame p, Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D d) := by
  obtain ⟨d, fit, dev, n, h⟩ := row_as_specified (2 ^ 17) le_rfl
  refine ⟨d, fit, fun κ hκ => ?_⟩
  obtain ⟨F, -, z, sl, fam, D, B, -⟩ := h κ hκ
  exact ⟨F, sl, z.most, D, B.topmost fit dev n.le z fam⟩
@[inherit_doc one_instance] theorem one_instance_unfolded : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs 17 d }
    ∃ F : Frame p, Fintype.card F.R.Slot = 9 ∧ F.most = 128 ∧ F.small.size = 16 ∧ ∃ D : F.Deployment, Topmost D d ∧
      ∀ o, (∀ c, (D.plan o).blocks c = []) ∧ ((D.plan o).small ↔ o.kits = 0) := by
  obtain ⟨d, fit, F, -, z, s, sl, fam, D, B, h⟩ := nine_unfolded (2 ^ 17) le_rfl
  exact ⟨d, fit, F, sl, z.most, s, D, B.topmost fit rfl le_rfl z fam, fun o => ⟨(h o).1, (h o).2.1⟩⟩

/-- **For the forger with no bound on its work, a dealer adds no term of a solver.** -/
theorem thief_terms {C : Finset p.Party} {C' : Sets p.Party p.f} (X : F.Rules C C') (V : Build (F.setting C C')) (L : Layers V) (G : Digests L) (N : ℕ) (D)
    (h : V.O = .dealer D) (d e : ℕ) : V.terms X.profile (G.play N fun _ => digestThief G) d e = Specified.dealtCost D d e :=
  no_solver_term V _ (digest_always G N) D h d e

end MoulinTables.Run.Witness
