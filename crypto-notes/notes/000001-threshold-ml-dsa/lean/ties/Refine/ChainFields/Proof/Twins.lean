import Seed.Proof.SessionKem
/-! # Two recorded runs with one digest are a collision that the game on digests pays for -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.ChainFields
open Classical Finset Common Seed Seed.Session Seed.Session.Frame Seed.Session.Real

/-- Two runs that have a record bear one digest. -/
def Twins {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Dg Y : Type} {A : Kinds} {k : ℕ}
    {w : Frame p Pr A K G Col k} (z : Real.Draws w Dg Y) (σ : Real.State w Dg) : Prop :=
  ∃ r r' D D', r ≠ r' ∧ z.hash (.run r) = z.hash (.run r') ∧ σ.record r = some D ∧ σ.record r' = some D'

variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col Dg Y L Sd Cn EK DK Ct : Type} {k : ℕ}
  [Fintype L] [Fintype EK] [Fintype Ct] {w : Frame p Pr (kinds L Sd Cn EK Ct) K G Col k} [Fintype Pr] [Fintype F]
  [Fintype S] [Fintype U] [Fintype V] [Fintype P] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y]
  [Nonempty Y] [Fintype Col] [Fintype Dg] [Nonempty Dg] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {N B : ℕ} {ε η γ : ℝ} {real : Bool}

theorem twins_digests (hw : w.Ok N B ε η) (h1 : 2 * N < Fintype.card F) (h2 : Fintype.card Dg ≤ Fintype.card (Point p w.τ))
    (h3 : Fintype.card Dg ≤ Fintype.card (Col → F)) (𝒜 : Prog (Real.Call w Dg) (Real.Call.Reply Y) Unit) {q r : ℕ}
    (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls IsRound r) :
    Real.play Safe real 𝒜 (fun _ z σ => Twins z σ) ≤ collide Dg N q r := by
  obtain ⟨c⟩ := exists_code (Dg := Dg) hw h1 h2 h3
  have k := ((Frame.claim (Y := Y) w N B ε η hw).1 (bared Safe) real (sim c 𝒜) q q
    (sim_calls hq fun _ _ _ _ _ _ => rfl) (sim_calls hq fun _ _ _ _ _ _ => rfl)).1
  refine (play_le hw 𝒜 hq hr _ (fun _ _ σ => Frame.TwoRecords σ) fun _ _ z' _ L _ σ _ _ sc mt _ _ h => ?_).trans
    (by rw [k, zero_add])
  obtain ⟨a, b, D, D', ne, e, ha, hb⟩ := h
  have known : ∀ a D, Option.map (dgRec c z'.hash a.1) (σ.record a) = some D → In.run a ∈ L := fun a D h => by
    obtain ⟨E, hE, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨π, rfl, hπ, -⟩ := sc.inv.record a E hE
    exact ((sc.mem π).run (by omega)).1
  exact absurd (sc.run_inj (known a D (mt.record a ▸ ha)) (known b D' (mt.record b ▸ hb)) e) ne

theorem twins_kem {kem : Kem Sd Cn EK DK Ct K} (hw : w.Ok N B ε η) (hγ : Spread kem γ) (h1 : 2 * N < Fintype.card F)
    (h2 : Fintype.card Dg ≤ Fintype.card (Point p w.τ)) (h3 : Fintype.card Dg ≤ Fintype.card (Col → F))
    (𝒜 : Prog (KCall w Dg) (KCall.Reply Y) Unit) {q c : ℕ} (hq : 𝒜.Calls (fun _ => true) q) (hc : 𝒜.Calls isRound c) :
    kPlay real kem 𝒜 (fun _ _ z σ => Twins z σ) ≤ collide Dg N q c + added real kem N q c γ 𝒜 := by
  have z₀ : Real.Draws w Dg Y := Classical.choice inferInstance
  have a := (abs_le.1 (close_refusing (real := real) (fun s => (hw.setup.2.1 s).2.1) hγ 𝒜 q c hq hc
    (fun _ _ z σ => Twins z σ) fun _ _ _ _ => Iff.rfl)).2
  refine (sub_le_iff_le_add'.1 a).trans (add_le_add ((Tree.mean_mono fun x => ?_).trans_eq (Tree.mean_const _)) le_rfl)
  split_ifs with e
  · exact (fibre_eq z₀ 𝒜 _).trans_le (twins_digests (ok_mended hw e) h1 h2 h3 _
      (lift_calls kem real x z₀ (fun _ => rfl) 𝒜 q hq []) (lift_calls kem real x z₀ (fun u => by cases u <;> rfl) 𝒜 c hc []))
  · unfold collide
    positivity

end Refine.ChainFields
