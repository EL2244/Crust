import Aggregate.RandomSet.Proof.Games
import Aggregate.RandomSet.Statement.Instances
import Aggregate.Proof.Module
import Aggregate.Proof.Family
import Aggregate.Proof.Quantum
import Digest.Main
/-! The bounds for a random set. -/
noncomputable section
namespace Aggregate.RandomSet.Proof
open Classical Common Function Form Finset Aggregate.Proof
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
  (M : F.Machine U) (addr : Γ.PK → Place) (coin : PMF Bool)

theorem twoLayer [Inhabited Γ.Sig] : TwoLayer M addr coin := by
  intro W hc h0 h1
  let A := onTables M (fun _ => unif D.Table) fun k T s r =>
    ind ((∃ u e, r.Forges (pub k) u e) ∧ F.proof.rel (F.stmt T s r.sub) r.wit)
  have a1 : advantage M ≤ unextracted M + A.toReal := by
    rw [advantage_eq, unextracted, failure_eq]
    refine toReal_le_add (ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _))
      (ne_top (onTables_le_one _ _ fun _ _ _ _ => ind_le_one _)) ?_
    rw [← onTables_add]
    exact onTables_mono _ _ fun k T s r => (Common.ind_mono fun ⟨u, e, hf⟩ => (Classical.em _).symm.imp
      (fun h => ⟨hf.1, h⟩) fun h => ⟨⟨u, e, hf⟩, h⟩).trans (ind_or_le _ _)
  have hf : (coin false).toReal = 1 - rate coin := by
    rw [eq_sub_iff_add_eq', ← ENNReal.toReal_add (coin.apply_ne_top _) (coin.apply_ne_top _), coin_sum, ENNReal.toReal_one]
  have a2 := ENNReal.toReal_mono (ne_top (overSets_le addr coin fun _ _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
    wp_le_one _ fun _ => ind_le_one _)) (forged_le M addr coin hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, hf] at a2
  have a3 := hop M addr coin
  have a4 := real_le (hit_le M addr coin) (overSets_le addr coin fun _ _ => planted_le ..)
    fun _ => overSets_le addr coin fun _ _ => planted_le ..
  have a5 := player_wins M addr coin
  have a6 := sum_le_sum (s := univ) fun u _ => (ENNReal.toReal_mono (ENNReal.mul_ne_top (coin.apply_ne_top _)
    (ne_top (overSets_le addr coin fun _ _ => planted_le ..))) (decodes_le M addr coin hc.1 u)).trans
    (ENNReal.toReal_mul.le.trans (mul_le_mul_of_nonneg_left (forger_wins M addr coin u) h0.le))
  rw [← mul_sum] at a6
  have hq : 0 < rate coin * (1 - rate coin) ^ (min W U - 1) := mul_pos h0 (pow_pos (sub_pos.2 h1) _)
  have : A.toReal ≤ loss (rate coin) W U * (D.gap (tester M addr coin) + inner (player M addr coin) +
      rate coin * ∑ u, Γ.euf .closed (forger M addr coin u)) := by
    rw [loss, one_div, ← div_eq_inv_mul, le_div_iff₀' hq]
    exact a2.trans (by unfold plain at a3; linarith)
  linarith

theorem counts [Inhabited Γ.Sig] : Counts M addr coin := by
  refine fun n => ⟨fun h u pk => ?_, fun h z K T s => ?_⟩
  · unfold forger
    simp only [Aggregate.bind_eq, sample_bind]
    refine calls_mono (calls_bind (b := n + 0) (calls_inside _ _) fun made P z s => calls_bind (b := 0)
      (play_calls h (fun i m => ?_) fun _ _ => trivial) fun _ => trivial) (by omega)
    split_ifs
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact calls_mono (calls_inside _ _) (Nat.zero_le _)
  · exact calls_bind (b := 0) (play_calls h (fun _ _ => calls_inside _ _) fun _ => ⟨le_rfl, fun _ => trivial⟩)
      fun _ => trivial

theorem contains : Contains F := fun Z => by
  simp only [Form.inner, inner, Form.Player.wins, Player.wins, chance_eq, Aggregate.bind_eq, map_eq, pure_eq, wp_bind, wp_ret,
    shifts, toList_singleton, List.map_singleton, List.prod_singleton, Alone, mem_singleton, Candidate.Passes]
  congr 2; funext a; congr 1; funext z; congr 1; funext s; congr 1; funext r
  exact congrArg _ (propext (exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h => ⟨h, fun _ _ e => e.trans h.symm⟩, (·.1)⟩))

theorem coversFaithful : CoversFaithful F addr := fun _ hf hp => ⟨hp, fun h y hy => ⟨(hf h y hy).1, (hf h y hy).2.1⟩⟩

/-! ## Meaning -/
variable (Z : Player F)
/-- The mean of an event over the player's run. It may read the world. -/
def atEnd (E : Finset Place → D.Trapdoor × D.Table → F.Salt → Option F.Candidate × List (F.List' × F.Salt) → Prop) : ℝ≥0∞ :=
  wp Z.names fun a => mean D.world fun z => mean (unif F.Salt) fun s => wp ((Z.plays a.2 z.1 (shifts D a.1 z.2) s).serve
    (fun l lists => (fun s => (s, (l, s) :: lists)) <$> sample (unif F.Salt)) []) fun r => ind (E a.1 z s r)
theorem wins_eq (win) : Z.wins win = (atEnd Z fun P z s r =>
    ∃ y ∈ r.1, win P ⟨F.place y.sub y.pair, z.1, shifts D P z.2, s, r.2⟩ y).toReal := by
  simp only [Player.wins, chance_eq, atEnd, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, mean]
theorem atEnd_ne_top (E) : atEnd Z E ≠ ⊤ := ne_top (wp_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ =>
  wp_le_one _ fun _ => ind_le_one _)
theorem atEnd_le {E E₁ E₂} (h : ∀ P z s r, z ∈ D.world.support → E P z s r → E₁ P z s r ∨ E₂ P z s r) :
    (atEnd Z E).toReal ≤ (atEnd Z E₁).toReal + (atEnd Z E₂).toReal := by
  refine toReal_le_add (atEnd_ne_top _ _) (atEnd_ne_top _ _) ?_
  simp only [atEnd, ← wp_add, ← mean_add]
  exact wp_mono _ fun _ => mean_mono _ fun z hz => mean_mono _ fun _ _ => wp_mono _ fun _ =>
    (Common.ind_mono (h _ z _ _ hz)).trans (ind_or_le _ _)
theorem atEnd_wide (narrow) : (atEnd Z fun _ z _ _ => ¬ narrow z.1 z.2).toReal = D.wide narrow := by
  simp only [atEnd, wp_const, mean_const, wide_eq]; rfl

theorem meaning : Meaning F := by
  refine fun Z narrow hl hb => ⟨fun L hf => ?_, fun hf => ?_⟩
  · simp only [inner, wins_eq, ← atEnd_wide Z narrow]
    refine (atEnd_le Z fun P z s r hz ⟨y, hy, h1, h2, h3⟩ => ?_).trans (add_le_add_right ((atEnd_le Z
      fun _ _ _ _ _ h => h).trans (add_le_add_right (atEnd_le Z fun _ _ _ _ _ h => h) _)) _)
    by_cases hn : narrow z.1 z.2
    swap
    · exact .inl hn
    obtain ⟨a, b, c, d | d | d⟩ := hf _ y h1
    · refine .inr (.inl ⟨y, hy, h1, d, fun ⟨X, hX, hV⟩ => h3 ?_⟩)
      have := hV _ a
      rwa [c, ← binds hl hb hz hn a b h2.1 h2.2 hX] at this
    · exact .inr (.inr (.inl ⟨y, hy, h1, d⟩))
    · exact .inr (.inr (.inr ⟨y, hy, h1, d⟩))
  · have := atEnd_le Z (E₂ := fun _ _ _ _ => False) (E₁ := fun _ z _ _ => ¬ narrow z.1 z.2) (E := fun P z s r => ∃ y ∈ r.1,
        y.Passes ⟨F.place y.sub y.pair, z.1, shifts D P z.2, s, r.2⟩ ∧ Alone P y.sub y.pair ∧ ¬ Valid Γ y.pair.1 y.pair.2
          (decoded z.1 (shifts D P z.2) y.sub y.wit y.pair)) fun P z s r hz ⟨y, _, ⟨h1, h2, h3⟩, h4, h5⟩ => .inl fun hn => by
      obtain ⟨a, b, X, hX, hV⟩ := hf _ _ _ _ _ _ h1 h2 h3
      exact h5 (by rwa [← binds hl hb hz hn a b h4.1 h4.2 hX] at hV)
    rw [atEnd_wide] at this
    simpa [inner, wins_eq, atEnd, ind, wp_const] using this
end Aggregate.RandomSet.Proof

namespace Aggregate.RandomSet.Proof
open Classical Common Function Form Finset Fips204
variable (Addr : Type) [Fintype Addr] (p : Digest.Family.Params)
theorem locals : Locals Addr p := by
  refine ⟨⟨⟨fun α => addTo (Digest.shift α 0 α), fun α (T : Addr → Digest.Stream) =>
      ⟨(shift_apply α α T).trans (if_pos rfl), fun β e => (shift_apply α β T).trans (if_neg e)⟩⟩,
      fun (T T' : Addr → Digest.Stream) s h d => ?_⟩,
    ⟨fun _ (G : Digest.Family.KeyMatrix p) => G + Matrix.fromRows 0 (p.Λ • 1),
      fun α (T : Addr → Digest.Family.KeyMatrix p) => ⟨show T α + Pi.single (M := fun _ => Digest.Family.KeyMatrix p) α _ α = _ by
        rw [Pi.single_eq_same]; rfl, fun β e => show T β + Pi.single (M := fun _ => Digest.Family.KeyMatrix p) α _ β = _ by
        rw [Pi.single_eq_of_ne e, add_zero]⟩⟩,
    fun (T T' : Addr → Digest.Family.KeyMatrix p) s h (d : Digest.Family.Value p) => ?_⟩
  · have hm : ∀ β ∈ s, matrices T β = matrices T' β := fun β hβ => congrArg (fun x => (Digest.matrixOf x).getD 0) (h β hβ)
    refine ⟨fun X ⟨h1, h2, τ, h3⟩ => ⟨fun β hβ => h β hβ ▸ h1 β hβ, h2, τ, fun t g hu => ?_⟩,
      fun K => congrArg (Digest.decode K · d) (sum_congr rfl hm)⟩
    rw [← sum_congr rfl fun β hβ => congrArg (· * Digest.red (X β)) (hm β hβ)]
    exact h3 t g hu
  · refine ⟨fun (X : Addr → Digest.Family.Digits p) ⟨h1, h2⟩ => ⟨h1, ?_⟩,
      fun K => congrArg (Digest.Family.decode p K · d) (sum_congr rfl h)⟩
    rw [← sum_congr rfl fun β hβ => congrArg (fun G : Digest.Family.KeyMatrix p => G * Digest.Family.red p (X β)) (h β hβ)]
    exact h2

theorem loss_nonneg {ϱ : ℝ} (h0 : 0 < ϱ) (h1 : ϱ < 1) (W U : ℕ) : 0 ≤ loss ϱ W U :=
  one_div_nonneg.2 (mul_pos h0 (pow_pos (sub_pos.2 h1) _)).le
variable (X : Xof) (b : Bound) (U W n : ℕ) (ε : ℕ → ℝ) (addr : Bytes → Addr) (coin : PMF Bool)
theorem moduleBound : ModuleBound Addr X b U W n ε addr coin := fun _ A hc he hA h0 h1 =>
  (twoLayer A.machine addr coin W hc h0 h1).trans (add_le_add_left (add_le_add (Aggregate.Proof.extraction A n ε he hA)
    (mul_le_mul_of_nonneg_left (add_le_add_left (moduleHides_proof _) _) (loss_nonneg h0 h1 W U))) _)
theorem familyBound : FamilyBound Addr p X b U W n ε addr coin := fun _ A hc he hA h0 h1 =>
  (twoLayer A.machine addr coin W hc h0 h1).trans (add_le_add_left (add_le_add (Aggregate.Proof.extraction A n ε he hA)
    (mul_le_mul_of_nonneg_left (add_le_add_left (Aggregate.Proof.familyHides (Digest.Main.familyHides p) _) _)
      (loss_nonneg h0 h1 W U))) _)
theorem quantumBound {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} (F : Form Γ D)
    [Fintype F.proof.In] [AddCommGroup F.proof.Out] (U : ℕ) (V : Type) [Fintype V] (K : ℕ) : QuantumBound F U V K := by
  intro A ext ε q d n addr coin W hc hE hA h0 h1 M
  rw [Quantum.recorded_claim A ext q d n hA]
  exact (twoLayer M addr coin W hc h0 h1).trans
    (add_le_add_left (add_le_add_left (Quantum.extraction_claim A ext ε q d n hE hA) _) _)
end Aggregate.RandomSet.Proof
