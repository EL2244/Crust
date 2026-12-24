import SeedEngine.Witness.ProgramAtSize
import SeedEngine.Witness.ProgramFewRings
import SeedEngine.Statement.Pages

/-! # Coins read by program, late places and rings by program at the sizes in use -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Setting Sizes

/-- The program with other ways to read coins and expansions. -/
def reread {G : Setting} (P : G.Program) (c : ℕ → G.Coins × G.Tail → G.Coins) (e : Bool → G.Expansion × G.Tail → G.Expansion) :
    G.Program := { P with coins := c, expand := e }

theorem reread_run {G : Setting} [G.Chosen] (P : G.Program) (c e h x named r) :
    (reread P c e).run h x named r = P.run h x named r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext p
    rw [Proof.Plain.run_succ, Proof.Plain.run_succ, ih]
    rfl

/-- **Each fair way to read keeps all rules.** -/
theorem good_reread {G : Setting} [G.Chosen] {P : G.Program} {M : G.Matching} {X : G.Profile} (h : P.Good M X) (c e)
    (hf : (reread P c e).Fair) : (reread P c e).Good M X :=
  { h with
    shape := { h.shape with fair := hf }
    cancels := fun a b x named r => by
      rw [reread_run, reread_run]
      exact h.cancels a b x named r }

theorem shift_fair {C T : Type} [Fintype C] [Nonempty C] [Fintype T] [Nonempty T] [AddGroup C] (a : C) :
    (unif (C × T)).map (fun x => x.1 + a) = unif C := by
  have : (unif (C × T)).map Prod.fst = unif C := ext_mean fun _ => by simp [mean_unif_prod]
  rw [show (fun x : C × T => x.1 + a) = (Equiv.addRight a) ∘ Prod.fst from rfl, ← PMF.map_comp, this, unif_map_equiv]

theorem shifted_fair {G : Setting} (P : G.Program) (a : ℕ → G.Coins) (b : Bool → G.Expansion) :
    (reread P (fun r x => x.1 + a r) fun i x => x.1 + b i).Fair := ⟨fun r => shift_fair (a r), fun i => shift_fair (b i)⟩

/-- **A program with a link and shifted coins** meets the premises of `AtSize`. -/
theorem shifted_close (Z : Sizes) (a : ℕ → (Exact.G Z).Coins) (b : Bool → (Exact.G Z).Expansion) :
    let P := reread (Exact.program Z) (fun r x => x.1 + a r) fun i x => x.1 + b i
    P.Linked ∧ Close (profile (n := Exact.names Z.N) (Exact.parseTo Z P) Z.N) := by
  intro P
  obtain ⟨ok, M, hM⟩ := Exact.exact_ok Z
  refine ⟨⟨0, mem_univ _⟩, close_of_rings (Z.few.trans (by norm_num))
    ⟨fun _ => M (Exact.program Z), profile_ok _ _ _ hM.two fun x y hy => ?_⟩⟩
  cases hy
  have g := good_reread (hM.good x _ rfl).1 (fun r x => x.1 + a r) (fun i x => x.1 + b i) (shifted_fair _ a b)
  exact ⟨good_relaid (order := P.order) (pair := P.pair) (scale := P.scale) (blocks := P.blocks) g rfl rfl (.inl rfl) g.separates,
    (hM.good x _ rfl).2⟩

/-- **Late loose places and rings by program** meet them too. -/
theorem late_close (Z : Sizes) : Close (Late.X Z) := close_of_rings (Nat.succ_le_succ Z.few) (Late.late_ok Z).2

/-- **A link tests the ring of each modulus whose sums some dealer runs,** also of one with no tie. The name means these moduli only. Verdict
may leave out the ring of a modulus that nobody runs. -/
theorem all_moduli {G : Setting} [G.Chosen] (X : G.Profile) (P : G.Program) (h : P.Shape X) (hl : P.Linked) (m : G.Mod)
    (hm : (P.dealing m).Nonempty) : Ring3.odd m ∈ X.rings P := by
  unfold Profile.rings
  cases e : P.rings with
  | none => exact (h.link hl).2.2.2 ⟨m, hm⟩
  | some R => exact (h.rings R e).2.2 _ (.inr (.inr ⟨hl, .inr ⟨m, rfl, hm⟩⟩))

/-- **The layer for pages inverts the map from pages to answers,** if this map is one to one. -/
theorem layer_inverts (G : Setting) (Y : G.Paging) (inj : Injective Y.read) (τ : Y.Draws) (i) (w : Fin Y.count → Y.Page) :
    (τ.2.2 i).1 (Y.read w) = w := inj ((τ.2.2 i).2 w)

end SeedEngine.Witness
