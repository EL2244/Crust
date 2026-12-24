import MoulinTables.Main
import MoulinTables.Witness.Two.Engine.DigestedWon
import MoulinTables.Witness.Engine.Rehashed

/-! # One instance meets the premises of the topmost bound and of its figures, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Opened.Witness
open _root_.MoulinTables.Two.Run.Frame
open MoulinCores (bits)
open MoulinTables.Witness (chains_serve)
open MoulinTables.Two.Witness (large middle rows_ok)
variable {p : Profile} {F : Frame p}

/-- Among `3f + 1` preparers a plan in bounds stays in bounds with no fold. -/
theorem unfold_plan (L : F.Plan) (o : F.Order) (h : L.Ok o) (big : 3 * p.f + 1 ≤ #p.preparers) : ({ L with blocks := fun _ => [] } : F.Plan).Ok o :=
  ⟨h.panels, h.rows, fun _ => ⟨by simp, by simp⟩, fun c s => by simp [big], h.groups, h.bundles, h.fair⟩
theorem unfolded_built {κ : ℕ} (h : Site p κ) (Φ : Finset (Finset p.Party)) (r : p.row ≠ .three) {n} (hn : 2 ^ 17 ≤ n) (N : p.f + 2 ≤ p.N ∧ p.N ≤ 25)
    (spare : (frame h Φ (counted r)).Spare) (few : #Φ ≤ 2 ^ 16 ∧ ∀ B ∈ Φ, 2 ≤ #B) (big : 3 * p.f + 1 ≤ #p.preparers) :
    ∃ F : Frame p, Capped F ∧ Sized F (κ + 1) ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o, (∀ c, (D.plan o).blocks c = []) ∧
      ∀ x, ((D.plan o).bundle x).isSome ↔ o.Has x.index ∧ x.ring ≠ some true := by
  obtain ⟨room, z, fo, c, -, ring⟩ := base h Φ r n
  let g := counted r
  let F := paged h Φ r n
  let m := Fintype.card (Tag F) + F.depth + 1
  let G := repack F (packer h Φ g 13 5900) m
  have room' : Roomy G := ⟨room.pairs, room.levels⟩
  obtain ⟨e⟩ := exists_pairs room'
  have z' : Sized G (κ + 1) := ⟨z.most, z.hash, z.fields, z.strings, z.text, z.slots⟩
  obtain ⟨D, a, b, φ, k⟩ := built (F := G) hn (.refl _) N z' ⟨c.1.1, c.2.1.1, c.2.2.1⟩ ((card_spots G).trans ((Nat.le_add_right ..).trans (Sizes.sizes G rfl c).1)) le_rfl
    (Nat.succ_le_succ h.sizes.2.2) (Fintype.card_fin _).le (Fintype.card_fin _).le (by rintro (_ | _ | _); exacts [ring none, ring (some false), ring (some true)])
    few.2 (plan := fun o => { plan e (bundles o) with blocks := fun _ => [] }) fun read => ⟨h.ok, rings_ok h, ⟨fo.1, fo.2, fo.3, fo.4, fo.5, fo.6, fo.7, fo.8⟩, h.one,
      fun o _ => unfold_plan _ o (plan_ok (F := G) h.many room' e _ o (bundles_ok spare)) big, z'.large⟩
  exact ⟨G, c, z', few.1, D, a, fun o => ⟨fun _ => by rw [k], fun x => by
    rw [b o]; exact all_packed (F := F) g.ok.1.1 g.ok.2.1.1 g.ok.2.2.layered.1 g.ok.2.2.layered.2 (by omega) (by omega) x⟩⟩
/-- **The premises hold on nine slots with no fold.** On the row 17 of 25 beside 8, at the widths of chains that fit, a deployment with builds exists with counted circuits, each place in use packed but
the residues modulo `P`, and no check that folds. Batches hold up to 128, the frame names over `2^48` bundles, and no batch is run. -/
theorem nine_unfolded (n : ℕ) (hn : 2 ^ 17 ≤ n) : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs large.row.n d }
    ∃ F : Frame p, Capped F ∧ Sized F 9 ∧ #F.family ≤ 2 ^ 16 ∧ ∃ D : F.Deployment, Built D n ∧ ∀ o, (∀ c, (D.plan o).blocks c = []) ∧
      ∀ x, ((D.plan o).bundle x).isSome ↔ o.Has x.index ∧ x.ring ≠ some true := by
  obtain ⟨d, fit, ok⟩ := chains_serve.2 large rows_ok.1
  have h := site_large _ ok le_rfl
  exact ⟨d, fit, unfolded_built h _ nofun hn ⟨(by decide : 8 + 2 ≤ 25), le_rfl⟩ (spare_large h _) covers_few (by change 3 * 8 + 1 ≤ #large.preparers; decide +kernel)⟩

/-- Under each pair of sets the deployment has a build on a KEM and one on a dealer at the sizes of the specification. With any three hashes of the set-up and any KEM or dealer in place of theirs,
some layers and digests meet the premises of `DeployedOnDigests`, and at the caps of `TopNumbers` the bound holds with the figure `w`. -/
def Topmost (D : F.Deployment) (d : Chains) (w : ℝ) : Prop := D.Ok (2 ^ 256) (bits 256) ∧ ∀ C C', C ⊆ C'.1 → let X := D.rules C C'
  ∀ kem, ∃ V₀ : Build (F.setting C C'), onKem V₀.O = kem ∧ AsSpecified V₀ ∧ ∀ h₁ h₂ h₃ O, let V := rebuilt V₀ h₁ h₂ h₃ O
    ∃ (L : Layers V) (G : Digests L) (b : ℕ), V.Ok X.profile ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ b ∧ L.Near (drawn p.row.n d) (1 / 2 ^ 300) ∧
    ∀ (N : ℕ) (P : KeyShown → G.Player (Bytes × Sig)) (c : Tally) (q r : ℕ) (a : ℝ),
      N ≤ 2 ^ 65 → (∀ w, G.Calls (P w) c q r) → c.h ≤ 2 ^ 128 → c.raw ≤ 2 ^ 128 → c.fn ≤ 2 ^ 128 → c.h' ≤ 2 ^ 127 → c.moves ≤ 2 ^ 127 → q ≤ 2 ^ 127 →
      r ≤ 2 ^ 127 → c.steps ≤ 2 ^ 99 → c.items ≤ 2 ^ 100 → let m := F.relayed c + r
      let A := Wire.moving (roundings p.row.n) (feigning fun w => translate X (carried X (L.unpadded (G.undigested (P w)))))
      V.chance X.profile (G.play N P) < V.terms X.profile (G.play N P) c.d c.e + w +
        factors p.N * (2 ^ (0.21 + a / 256) * max (endTerm C C'.1 N (Wire.translate C C'.1 N A) (c.h + 1088 * m) (49 * m)) (bits a))

set_option exponentiation.threshold 600 in
theorem Built.topmost {D : F.Deployment} (B : Built D (2 ^ 17)) {d : Chains} (fit : ChainsFit d) (dev : p.dev = devs p.row.n d) (n : p.N ≤ 25) {κ} (z : Sized F κ)
    (fam : #F.family ≤ 2 ^ 16) {w : ℝ} (hw : w = 1.002 * bits 94 ∨ p.row = .two ∧ w = 1.003 * bits 117) : Topmost D d w := by
  refine ⟨B.1, fun C C' sub kem => ?_⟩
  obtain ⟨ok, V₀, L₀, ⟨G₀⟩, k, as, vok, s₁, s₂, s₃, near⟩ := B.digests fit C C' sub kem
  refine ⟨V₀, k, as, fun h₁ h₂ h₃ O => ?_⟩
  intro V
  let L : Layers V := { L₀ with }
  let G : Digests L := { G₀ with }
  have vok := any_hashes h₁ h₂ h₃ vok O
  refine ⟨L, G, _, vok, near, fun N P c q r a hN calls c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ => ?_⟩
  have one := Main.deployedOnDigestsTwo _ F D _ (bits 256) d N ok fit dev hN C C' sub V L G (1 / 2 ^ 300) P _ c q r a vok near calls
  have two := Main.topNumbersTwo _ F C C' (D.rules C C') V L ⟨2 ^ 256, 0, 1, 4, 1 / 2 ^ 300, 1 / 2 ^ 300⟩ (4 * 2 ^ 17) N c q r (bits 256) (1 / 2 ^ 300)
    (B.2 C C' sub).1 le_rfl n z.most.le z.hash.1 as.fresh as.key z.hash.2 fam rfl rfl le_rfl le_rfl (as.first.trans_le (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) s₁ s₂ s₃ (by norm_num) hN c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
  have join {x t e₁ e₂ e₃ f u v w : ℝ} (h : x ≤ t + e₁ + e₂ + e₃ + f * (u + v)) (k : e₁ + e₂ + e₃ + f * u < w) : x < t + w + f * v := by linarith [mul_add f u v]
  rcases hw with rfl | ⟨e, rfl⟩
  exacts [join one two.2, join one (two.1 (.inl e))]

/-- **One instance meets all premises together.** At the widths of chains that fit and with batches of up to 128, this holds on one slot and on slots whose checks fold, for 17 of 25 beside 8 on row 2
and for 7 of 10 beside 3 on row 2s. It also holds for 17 of 25 on nine slots with no fold. The terms of the set-up and the end term get no figure here (`Below` gives one for a dealer and blank outputs). Streams and pads
are read as numbers modulo the count of values, the builds are chosen for each pair of sets, and on slots the frame names over `2^48` bundles. -/
theorem one_instance : ∀ x ∈ [(large, 9, 1.003 * bits 117), (middle, 4, 1.002 * bits 94)], ∃ d : Chains, ChainsFit d ∧
    let p : Profile := { x.1 with dev := devs x.1.row.n d }
    ∀ κ ∈ [1, x.2.1], ∃ F : Frame p, Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D d x.2.2 := by
  obtain ⟨d, fit, -, -, ⟨F, -, z, fam, D, B, -⟩, F', -, z', fam', D', B', -⟩ := rows_as_specified (n := 2 ^ 17) le_rfl (large, 9) (by simp)
  obtain ⟨e, fit', -, -, ⟨G, -, y, gam, E, A, -⟩, G', -, y', gam', E', A', -⟩ := rows_as_specified (n := 2 ^ 17) le_rfl (middle, 4) (by simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨d, fit, ⟨F, z.slots.1, z.most, D, B.topmost fit rfl le_rfl z fam (.inr ⟨rfl, rfl⟩)⟩, F', z'.slots.1, z'.most, D', B'.topmost fit rfl le_rfl z' fam' (.inr ⟨rfl, rfl⟩)⟩,
    e, fit', ⟨G, y.slots.1, y.most, E, A.topmost fit' rfl (by decide : 10 ≤ 25) y gam (.inl rfl)⟩,
    G', y'.slots.1, y'.most, E', A'.topmost fit' rfl (by decide : 10 ≤ 25) y' gam' (.inl rfl)⟩
@[inherit_doc one_instance] theorem one_instance_unfolded : ∃ d : Chains, ChainsFit d ∧ let p : Profile := { large with dev := devs large.row.n d }
    ∃ F : Frame p, Fintype.card F.R.Slot = 9 ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D d (1.003 * bits 117) ∧ ∀ o c, (D.plan o).blocks c = [] := by
  obtain ⟨d, fit, F, -, z, fam, D, B, h⟩ := nine_unfolded (2 ^ 17) le_rfl
  exact ⟨d, fit, F, z.slots.1, z.most, D, B.topmost fit rfl le_rfl z fam (.inr ⟨rfl, rfl⟩), fun o => (h o).1⟩

end MoulinTables.Two.Run.Witness
