import Glaze.Game.Quantum.Proof.Sessions.Lifts
import Glaze.Game.Witness.Fits
/-! # The premises are met with a typed query in superposition, and the translator is needed -/
noncomputable section
namespace Glaze.Game.Quantum.Witness.Sessions
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical _root_.Quantum
/-- One slot over two inputs, with answers in the group of 64 bytes. -/
abbrev regs : Regs := { X := Fin 2, V := Dig, W := Unit, K := 1 }
/-- A forger that has party `i` approve a message, queries the commitments to pads at two seeds in equal superposition, and outputs a fixed
signature on another message. -/
def querying (Γ : Setting) (i : Party Γ.ρ) : Forger Γ :=
  ⟨regs, fun z => if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0, fun x =>
    .ask (.step i 0 (.inl (.sign ⟨holding x.1.1, Finset.univ, [0], default⟩))) fun _ =>
    .layer {0} (fun b => .ask (.oracle (.inr (.padCommit 0 i 0 fun _ => b.castLE (by decide)))) .ret)
      (.ret ⟨holding x.1.1, [], ⟨[], 0, fun _ => false⟩⟩)⟩
/-- Both seeds have a nonzero amplitude. The forger makes one query and one step, and meets the premise on gains. Its shadow does not meet the
count of one call that the classical claims ask for. -/
def Queries : Prop := ∀ (Γ : Setting) i (n : Numbers), 1 ≤ n.qM → (∀ x, (querying Γ i).start (x, 0, ()) ≠ 0) ∧
  Counts n (querying Γ i) 1 1 0 ∧ Gained n (sharp 1 1 0) (querying Γ i).shadow ∧ (n.q = 1 → ¬ Counted n (querying Γ i).shadow)
/-- All premises of the claims on forgery hold together on each row, with `T - 1` corrupt parties and this forger. -/
def AllMet : Prop := ∀ ρ ∈ rows, ∃ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ) (i : Party Γ.ρ),
  Γ.ρ = ρ ∧ Γ.Fits n ∧ i ∉ U.1 ∧ Gained n (sharp 1 1 0) (querying Γ i).shadow
/-- A control. The translator answers each oracle call by at most two calls of `H` or of its tables, with no draw and no change of state. The
simulator of sessions does not, whatever calls below are allowed: it draws at a new typed call and writes its table. -/
def Needed : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ),
  Law.Pointwise Move.isOracle (· matches .inl (.oracle (.inl _)) | .inr _) 2 (translating U.1) ∧
  ∀ Z j Qa Qs k o K a c, ¬ Law.Pointwise Move.isOracle a c (simulating U Z j Qa Qs k o K)

theorem queries : Queries := by
  intro Γ i n hn
  have c : Counts n (querying Γ i) 1 1 0 := by
    refine ⟨⟨?_, fun _ => ⟨le_rfl, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩⟩, fun _ => ⟨hn, fun _ => ?_⟩⟩
    · show ∑ z : regs.Basis, ‖if z.2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1
      have (x : Fin 1 → Fin 2) : ∑ y : (Fin 1 → Dig) × Unit, ‖if (x, y).2 = (0, ()) then (((√2)⁻¹ : ℝ) : ℂ) else 0‖ ^ 2 = 1 / 2 := by
        rw [Finset.sum_eq_single (0, ()) (fun z _ h => by simp [h]) (by simp)]; simp
      rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => this x]; simp
    · exact Law.calls_mono (calls_bind_add (a := 0) (b := 0) (Law.calls_mono (calls_every (j := 0) fun _ => ⟨le_rfl, fun _ => trivial⟩)
        (by simp)) fun _ => trivial) (Nat.zero_le _)
  refine ⟨fun x => ?_, c, (Quantum.Sessions.met Γ n).1 _ 1 1 0 c, fun e h => ?_⟩
  · have r : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by simp
    simp only [querying]
    exact fun e => r ((if_pos (Eq.refl _)).symm.trans e)
  · have one := (h ((((0, 0), 0), 0), fun _ => none)).1.2 none
    have two (m : ℕ) (e : m = 2) (f : Fin m → B32) (k) : ¬ Law.Calls (Q := Move (scheme Γ)) (R := Move.Reply) (α := Forgery (types Γ))
        Move.isOracle (each m (fun b => Prog.ask (.oracle (.inr (.padCommit 0 i 0 (f b)))) Prog.ret) >>= k) 1 := by
      subst e; exact fun c => absurd (c.2 0).1 (by simp [Move.isOracle])
    simp only [Attacker.shadow, Tree.shadow, _root_.Quantum.every, bind_map_left, e] at one
    exact two _ (Fintype.card_fin 2) _ _ one
theorem allMet : AllMet := fun ρ h => by
  obtain ⟨n, -, fit⟩ := Game.Witness.fits_met ρ h (fun _ => True) Game.Witness.still (.spec ρ.T ρ.dev₂)
  obtain ⟨-, hT, -⟩ := Sess.row_hidden h
  have hN := (rows_sizes _ h).2.1
  obtain ⟨U, hU⟩ := Finset.powersetCard_nonempty (n := ρ.T - 1) (s := (Finset.univ : Finset (Party ρ))).2
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  replace hU := (Finset.mem_powersetCard.1 hU).2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := U) (t := Finset.univ)
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨_, { n with qM := 1 }, ⟨U, hU⟩, i, rfl, ⟨fit.row, fit.dealer, fit.chances, fit.covers, fit.order⟩, hi,
    (queries ⟨ρ, _, _, _, _⟩ i { n with qM := 1 } le_rfl).2.2.1⟩
theorem needed : Needed := by
  refine fun Γ U => ⟨fun x s hx => ?_, fun Z j Qa Qs k o K a c h => ?_⟩
  · obtain ⟨f, e, w⟩ := Quantum.Sessions.Paid.profile_translator U.1 Unit x s hx
    refine ⟨f, ?_, e⟩
    refine (congrArg (Law.Plain · f 2) (funext fun y => ?_)).mp (Hop.Pass.weigh_plain (w 1))
    rcases y with ((_ | _) | _ | _ | _) | _ <;> rfl
  · obtain ⟨f, u, e⟩ := h (.oracle (.inr (.mask 0 0 0))) (⟨(k, 0), []⟩, fun _ => {}, {}) rfl
    cases f
    · cases e
    · exact u
    · cases e
end Glaze.Game.Quantum.Witness.Sessions
