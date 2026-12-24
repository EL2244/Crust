import CompiledStatements
import MerkleStatements
/-! A toy argument that meets the hypotheses of the main theorem and of the fill lemma. -/
open Finset QuantumRewinding
noncomputable section
namespace KilianRewinding
open Classical

/-- One string of four bits; the verifier reads the position that the challenge names. -/
def spotIOP : IOP where
  X := Unit
  Ch := Fin 4
  Sym := Bool
  r := 1
  t := 1
  N := 4
  ℓ _ := 4
  ver _ ρ := .ask 0 (ρ 0) .leaf
  r1 := le_rfl
  t1 := le_rfl
  len _ := ⟨by norm_num, le_rfl⟩
  reads x ρ f i p a := by
    rcases a with ⟨rfl, -⟩ | a
    exacts [⟨Nat.one_pos, p.2⟩, a.elim]
  card x ρ f i := card_le_one.2 fun p a q b => by
    rcases (mem_filter.1 a).2 with ⟨-, rfl⟩ | a
    · rcases (mem_filter.1 b).2 with ⟨-, rfl⟩ | b
      exacts [rfl, b.elim]
    · exact a.elim

/-- Its compilation under the hash xor, with a tree of depth 2 and the prover that commits to four ones. -/
def spotArg : Arg ℂ := IOP.compile (I := spotIOP) (fun a : Bool × Bool => xor a.1 a.2) Prod.fst
  (IOP.committer (I := spotIOP) (fun a => xor a.1 a.2) (fun a => (a, a)) () fun _ _ _ => true)

theorem spot_hyp : spotArg.Hyp := IOP.compile_hyp _ _ _

theorem spot_unitaries : Nonempty spotArg.Unitaries :=
  Arg.unitaries_ex (A := spotArg) (((), false, fun _ _ => ((0 : Fin 4), fun _ => (false, false))) : spotIOP.Msg Bool)

theorem spot_acc : spotIOP.acc () (fun _ _ _ => true) = 1 := by
  unfold IOP.acc IOP.prob
  refine (congrArg (fun s : Finset _ => (s.card : ℝ) / _) (@filter_true_of_mem _ _ (_) _ fun _ _ => rfl)).trans ?_
  show (Fintype.card (Fin 1 → Fin 4) : ℝ) / (Fintype.card (Fin 4) : ℝ) ^ 1 = 1
  simp

theorem spot_real : 1 ≤ spotArg.real (fun _ => True) 1 :=
  spot_acc.ge.trans ((merkle_completeness spotIOP Prod.fst _ (fun a => (a, a)) (fun _ => rfl) () _ fun _ _ _ _ => rfl).trans_eq
    (congrArg (Arg.real _ · 1) (funext fun _ => eq_true rfl)))

theorem spot_size : spotArg.r = 1 ∧ spotArg.t = 1 ∧ spotArg.k = 3 ∧ ∀ i, (spotArg.pl i).card = 4 :=
  ⟨rfl, by rfl, by decide, IOP.compile_card _ _ _⟩

theorem spot_binds : spotArg.Binds :=
  IOP.committer_binds (I := spotIOP) _ Prod.fst (fun a => (a, a)) (fun _ => rfl) () fun _ _ _ _ => rfl

/-- The hypotheses of main_form hold together, for one key, ζ = 1/4 and Clp = 0: the prover is always accepted, and for
counted programs and valid games no game has a difference, the collision finder fails, and P' is accepted with
probability at least 3/4. -/
theorem main_form_instance : spotArg.Hyp ∧
    (spotArg.r = 1 ∧ spotArg.t = 1 ∧ spotArg.k = 3 ∧ ∀ i, (spotArg.pl i).card = 4) ∧ Nonempty spotArg.Unitaries ∧
    1 ≤ spotArg.real (fun _ => True) 1 ∧
    ∃ J C n, J = ⌈Real.logb (5 / 4) (2 * (1 : ℕ) * (1 : ℕ) / (1 / 4))⌉₊ ∧
      (∀ U : spotArg.Unitaries, PRuns U.gates (1 + 5120 * J ^ 2) (fun u => u.pre (1 / 4) J C n 1) ∧
        ∀ j < J, ∀ l, GRuns U.gates (6720 * J ^ 2) fun u => u.game (1 / 4) J C n 0 j l) ∧
      (∀ j l, Game.Valid spotArg.h (Arg.cgame spot_hyp (1 / 4) J C n 0 j l) ∧
        Game.diff (Arg.cgame spot_hyp (1 / 4) J C n 0 j l) 1 = 0) ∧
      (Arg.pre spot_hyp (1 / 4) J C n 1).pr Arg.coll 1 = 0 ∧ 3 / 4 ≤ (Arg.pre spot_hyp (1 / 4) J C n 1).pr Arg.iop 1 := by
  refine ⟨spot_hyp, spot_size, spot_unitaries, spot_real, ?_⟩
  generalize hJ : ⌈Real.logb (5 / 4) (2 * (1 : ℕ) * (1 : ℕ) / (1 / 4))⌉₊ = J
  obtain ⟨C, n, par, u, -, v, k⟩ := main_core (k := 3) (r := 1) (t := 1) (ℓ := fun _ => 4) (fun _ : Unit => 1)
    (fun _ => zero_le_one) (by simp) _ (fun _ => spot_hyp) le_rfl le_rfl (fun _ _ => by norm_num) (fun _ => spot_size)
    (ζ := 1 / 4) (by norm_num) (by norm_num) hJ.symm
  have g := fun j l => spot_binds.game spot_hyp (par ()) (i := 0) Nat.one_pos j l 1
  have d : (Arg.pre spot_hyp (1 / 4) J C n 1).pr Arg.coll 1 = 0 := spot_binds.coll spot_hyp (par ()) 1
  have k := k 1 norm_one 0 le_rfl (fun i hi j _ l _ => by
    obtain rfl : i = 0 := by omega
    rw [univ_unique, sum_singleton, g, mul_zero]) fun _ _ => True
  simp only [univ_unique, sum_singleton, one_mul, mul_zero, sub_zero, d] at k
  refine ⟨J, C, n, rfl, fun U => ⟨(u () U).1.more ?_, fun j hj l => ((u () U).2 0 Nat.one_pos j hj l).more ?_⟩,
    fun j l => ⟨v () 0 Nat.one_pos j l, g j l⟩, d,
    le_trans (by linarith [spot_real]) (k.trans (Prog.pr_mono _ (fun _ e => e.1.1) 1))⟩
  all_goals exact Nat.floor_le_of_le (le_of_eq (by simp; ring))

/-- The setting of the fill lemma holds for the Fill of that argument after every first message, its games have
advantage 0, and after some first message the supply holds accepted transcripts. -/
theorem fill_instance : ∃ J C n, (∀ s, (Arg.fin spot_hyp (1 / 4) J C n 0 s).GOk (fun _ => spotArg.h) 3) ∧
    (∀ j l, Game.adv ((Arg.pre spot_hyp (1 / 4) J C n 0).bind fun s => (Arg.fin spot_hyp (1 / 4) J C n 0 s).ggame j l) 1 = 0) ∧
    ∃ s, (Arg.fin spot_hyp (1 / 4) J C n 0 s).S.s.Nonempty := by
  obtain ⟨C, n, par, -⟩ := main_core (k := 3) (r := 1) (t := 1) (ℓ := fun _ => 4) (fun _ : Unit => 1) (fun _ => zero_le_one)
    (by simp) _ (fun _ => spot_hyp) le_rfl le_rfl (fun _ _ => by norm_num) (fun _ => spot_size)
    (ζ := 1 / 4) (by norm_num) (by norm_num) rfl
  refine ⟨_, C, n, fun s => ?_, fun j l => abs_eq_zero.2
    (((Arg.cgame_spec spot_hyp (par ()) Nat.one_pos j l).2 1).symm.trans
      (spot_binds.game spot_hyp (par ()) Nat.one_pos j l 1)), ?_⟩
  · simpa only [spot_size.2.2.1] using Arg.fin_ok spot_hyp (par ()) Nat.one_pos s
  obtain ⟨m, ω, a⟩ : ∃ m ω, Arg.acc (A := spotArg) m ω := by
    by_contra c
    exact absurd (spot_real.trans_eq (sum_eq_zero fun m _ => sum_eq_zero fun ω _ => if_neg fun e => c ⟨m, ω, e.2⟩)) (by norm_num)
  have k : ∀ (A : Arg ℂ) (h : A.Hyp) ζ J C n m ω, Arg.acc (A := A) m ω → ∃ s, (Arg.fin h ζ J C n 0 s).S.s.Nonempty :=
    fun A _ _ _ _ _ m ω a => ⟨(m, fun _ _ => none, ω), ω, show ω ∈ Arg.cov 0 _ from mem_filter.2 ⟨mem_univ _, nofun, a, nofun⟩⟩
  exact k _ _ _ _ _ _ m ω a

end KilianRewinding
#print axioms KilianRewinding.main_form_instance
#print axioms KilianRewinding.fill_instance
