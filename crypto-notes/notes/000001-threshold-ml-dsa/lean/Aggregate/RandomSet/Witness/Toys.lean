import Aggregate.RandomSet.Main
import Aggregate.Witness.Games
/-! Controls: the bound is met with equality through each of its three scaled terms, the power of `1 - ϱ` is needed, and
the game on sets has its meaning only if the pair's place is alone. -/
noncomputable section
namespace Aggregate.RandomSet.Witness
open Classical Common Form Finset Aggregate.RandomSet.Proof
open Aggregate.Witness (plain toy bit form machine mean_table mean_world adv_eq)
open scoped ENNReal

/-- The right side of the bound, with `W` as given. -/
def bound {Γ : Scheme} [Inhabited Γ.Sig] {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}
    (M : F.Machine U) (addr : Γ.PK → Place) (coin : PMF Bool) (W : ℕ) : ℝ :=
  unextracted M + loss (rate coin) W U * (D.gap (tester M addr coin) + inner (player M addr coin)) +
    loss (rate coin) W U * rate coin * ∑ u, Γ.euf .closed (forger M addr coin u)

/-! ## One key -/
/-- The toy schemes of `Aggregate.Witness.Games` meet the premise at `W = 1`. The advantage is positive and equals the
bound. It comes from the test on tables, from the forger and from the inner game in turn. -/
def Tight (coin : PMF Bool) : Prop := 0 < rate coin → (∀ v w rel ok, Covers (form v w rel ok) (fun _ => ()) 1) ∧
  (let M := machine (v := False) (w := pure false) (rel := (· = true)) (· = true) []
   advantage M = 1 / 2 ∧ bound M (fun _ => ()) coin 1 = 1 / 2) ∧
  (let M := machine (v := True) (w := unif Bool) (rel := fun _ => True) (fun _ => True) []
   advantage M = 1 ∧ bound M (fun _ => ()) coin 1 = 1) ∧
  let M := machine (v := False) (w := unif Bool) (rel := fun _ => True) (fun _ => True) []
  advantage M = 1 ∧ bound M (fun _ => ()) coin 1 = 1

section
variable {v : Prop} {w : PMF Bool} {rel : Bool → Prop} (ok : Bool → Prop) (coin : PMF Bool)
theorem shifts_bit (P : Finset Unit) : shifts (bit w) P = 1 := by simp [shifts]
theorem mean_one (c : ℝ≥0∞) (A : Prop) : ∑' P, thin coin [()] P * (c * ind (() ∈ P ∧ A)) = coin true * (c * ind A) := by
  have := mean_mem coin (List.mem_singleton_self ()) fun _ => c * Common.ind A
  simp only [mean_const] at this
  refine Eq.trans (tsum_congr fun P => ?_) this
  exact congrArg _ ((congrArg _ (ind_and _ _)).trans (mul_left_comm ..))
theorem bound_eq (h : 0 < rate coin) : bound (machine (v := v) (w := w) (rel := rel) ok []) (fun _ => ()) coin 1 =
    (2⁻¹ * (ind (ok true ∧ ¬ rel true) + ind (ok false ∧ ¬ rel false))).toReal +
    (|(∑' b, w b * ind (ok b ∧ rel b)).toReal - (2⁻¹ * (ind (ok true ∧ rel true) + ind (ok false ∧ rel false))).toReal| +
      (∑' b, w b * ind (ok b ∧ rel b ∧ ¬ v)).toReal) + (ind v).toReal := by
  have swap : ∀ {α : Type} (μ : PMF α) (A : α → Prop), ∑' P, thin coin [()] P * ∑' a, μ a * ind (() ∈ P ∧ A a) =
      coin true * ∑' a, μ a * ind (A a) := fun μ A => by
    simp only [← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]; exact tsum_congr fun a => mean_one coin _ _
  have one : ∀ A : Prop, ∑' P, thin coin [()] P * ind (() ∈ P ∧ A) = coin true * ind A := fun A => by
    simpa using mean_one coin 1 A
  have e1 := congrArg (·.1) (Aggregate.Witness.terms_eq (v := v) (w := w) (rel := rel) ok)
  have e2 : (bit w).gap (tester (machine (v := v) (w := w) (rel := rel) ok []) (fun _ => ()) coin) = rate coin *
      |(∑' b, w b * ind (ok b ∧ rel b)).toReal - (2⁻¹ * (ind (ok true ∧ rel true) + ind (ok false ∧ rel false))).toReal| := by
    simp only [DigestScheme.gap, chance_eq, tester, play, machine, Adversary.machine, List.foldr, Aggregate.bind_eq, pure_eq,
      ret_bind, serve_ret, wp_ret, sample_bind, wp_draw, wp_bind, mean_world, shifts_bit,
      ← mean_table fun b => ind (ok b ∧ rel b)]
    simp [target, Run.Forges, Alone, picks, List.finRange, SProd.sprod, List.product, wp_const, and_comm (b := () ∈ _),
      and_assoc, one, mul_left_comm _ (coin true), ENNReal.tsum_mul_left, ← mul_sub, abs_mul, -tsum_fintype]
  have e3 : (toy v).euf .closed (forger (machine (v := v) (w := w) (rel := rel) ok []) (fun _ => ()) coin 0) =
      (ind v).toReal := by
    have : ∀ B, (toy v).euf .closed B = chance _ := fun _ => rfl
    simp only [this, chance_eq, forger, play, machine, Adversary.machine, List.foldr, Aggregate.bind_eq, pure_eq, ret_bind,
      serve_ret, wp_ret, sample_bind, wp_draw, wp_bind, serve_bind, serve_inside, inside_closed, serve_draw]
    simp only [List.map_nil, List.not_mem_nil, not_false_eq_true, and_true, wp_const, ENNReal.tsum_mul_right,
      PMF.tsum_coe, one_mul]
  have e4 : inner (player (machine (v := v) (w := w) (rel := rel) ok []) (fun _ => ()) coin) =
      rate coin * (∑' b, w b * ind (ok b ∧ rel b ∧ ¬ v)).toReal := by
    simp only [inner, Player.wins, chance_eq, player, play, machine, Adversary.machine, List.foldr, Aggregate.bind_eq, pure_eq,
      ret_bind, serve_ret, wp_ret, wp_bind, mean_world, sample_bind, wp_draw, shifts_bit]
    simp [target, Run.Forges, Alone, picks, List.finRange, SProd.sprod, List.product, wp_const, Candidate.Passes, Valid, Leaves,
      and_comm (b := () ∈ _), and_assoc, and_left_comm (b := () ∈ _), swap, -tsum_fintype]
  have e5 : loss (rate coin) 1 1 * rate coin = 1 := by simp [loss, h.ne']
  rw [bound, Fin.sum_univ_one, e2, e3, e4, ← mul_add, ← mul_assoc, e5, one_mul, one_mul]
  exact congrArg (· + _ + _) e1
end
theorem tight (coin : PMF Bool) : Tight coin := fun h => by
  have two : (2⁻¹ * (1 + 1) : ENNReal) = 1 := by rw [one_add_one_eq_two, ENNReal.inv_mul_cancel] <;> simp
  refine ⟨fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ _ => ⟨mem_singleton_self _, le_rfl⟩⟩, ?_, ?_, ?_⟩
  all_goals
    simp only [adv_eq, bound_eq _ coin h, Aggregate.Witness.mean_bit]
    simp [ind, two, (show (pure false : PMF Bool) = .pure false from rfl)]

/-! ## Two keys under one digest -/
/-- Keys are uniform bits and their own addresses, nothing verifies, and each digest sums both places. -/
abbrev bits : Scheme := ⟨Bool, Unit, Unit, (·, ()) <$> sample (unif Bool), fun _ _ => pure (some ()), fun _ _ _ => pure False⟩
@[inherit_doc bits] abbrev blank : DigestScheme Bool :=
  ⟨Unit, Unit, Unit, Unit, 2, fun _ _ _ _ => True, pure ((), fun _ => ()), fun _ => 1, fun _ _ _ _ => ()⟩
@[inherit_doc bits] abbrev both : Form bits blank :=
  ⟨Unit, Bool, Empty, Unit, plain fun _ (_ : Unit) => True, fun _ => False, fun _ _ _ => True, fun _ _ _ => (),
    fun o => [(o, [])], fun _ e => e.1, fun _ _ => univ, fun _ _ _ => (), fun _ _ _ => ()⟩
/-- The machine names the first key. -/
abbrev first : both.Machine 2 := fun pk _ _ => pure (pk 0, True, ())
/-- The premise holds at `W = 2`, and the bound fails at `W = 1`, where the loss is `1 / ϱ`. -/
def Shared : Prop := Covers both id 2 ∧ advantage first = 1 ∧ bound first id (unif Bool) 1 ≤ 3 / 4
theorem shared : Shared := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ _ => ⟨mem_univ _, le_rfl⟩⟩, ?_, ?_⟩
  · simp [advantage_eq, onTables, play, Run.Forges, ind, wp_const]
  · have e1 : unextracted first = 0 := by simp [unextracted, failure_eq, onTables, ind, wp_const]
    have e2 := Aggregate.Proof.gap_zero blank (fun _ => ()) (fun _ => rfl) (tester first id (unif Bool))
    have e3 : ∀ u, bits.euf .closed (forger first id (unif Bool) u) = 0 := fun u => by
      have : ∀ B, bits.euf .closed B = chance _ := fun _ => rfl
      simp [this, chance_eq, ind, wp_const]
    have alone : ∀ a b : Bool, mean (thin (unif Bool) [a, b]) (fun P => Common.ind (a ∈ P ∧ ∀ β ∈ univ, β ∈ P → β = a)) ≤
        2⁻¹ * if a = b then 1 else 2⁻¹ := fun a b => by
      rw [alone_eq _ List.mem_cons_self, unif_apply, unif_apply, Fintype.card_bool, Nat.cast_ofNat]
      refine mul_le_mul_right ?_ _
      split_ifs with h
      · exact pow_le_one₀ zero_le (by simp)
      · exact pow_le_of_le_one zero_le (by simp) (card_ne_zero.2 ⟨b, by simp [Ne.symm h]⟩)
    have e4 : inner (player first id (unif Bool)) ≤ 3 / 8 := by
      rw [inner, Proof.wins_eq]
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_trans (b := wp (each 2 fun _ => bits.keygen) fun k =>
        2⁻¹ * if (k 0).1 = (k 1).1 then 1 else 2⁻¹) ?_ ?_)
      · simp only [Proof.atEnd, player, play, Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw, serve_ret, ret_bind]
        refine wp_mono _ fun k => le_trans (mean_mono _ fun P _ => mean_le _ fun z _ => mean_le _ fun s _ =>
          Common.ind_mono fun ⟨y, hy, h1, h2, _⟩ => ?_) (alone _ _)
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hy
        have : x.2 = ((k 0).1, []) := List.mem_singleton.1 h1.2.2
        simpa [Alone, this] using h2
      · rw [← ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (wp_le_one _ fun k =>
          mul_le_one' (by simp) (by split_ifs <;> simp))) ENNReal.ofReal_ne_top]
        simp [each]
        simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
        norm_num
    rw [bound, e1, e2]
    simp only [e3, loss, rate, unif_apply]
    norm_num
    linarith

/-! ## Two planted places under one digest -/
/-- The digest is the inner product of the table and the digits, and the one valid signature is 1. -/
abbrev ones : Scheme := ⟨Bool, Unit, ZMod 5, pure (true, ()), fun _ _ => pure none, fun _ _ s => pure (s = 1)⟩
@[inherit_doc ones] abbrev summed : DigestScheme Bool :=
  ⟨ZMod 5, ZMod 5, ZMod 5, Unit, 2, fun T s d X => d = ∑ α ∈ s, T α * X α, pure ((), 0),
    fun α => Equiv.addRight (Pi.single α 1), fun _ _ _ d => d⟩
@[inherit_doc ones] abbrev honest : Form ones summed :=
  ⟨(Bool → ZMod 5) × ZMod 5, ZMod 5, Empty, Unit, plain fun x (_ : Unit) => x.2 = ∑ α, x.1 α * 1, fun _ => False,
    fun _ _ _ => True, fun T _ o => (T, o), fun _ => [(true, [])], fun _ e => e.1, fun _ _ => univ, fun o _ _ => o,
    fun _ _ X => X⟩
/-- The premises of `Meaning` hold, so no player wins. If the game asked only that the pair's place is planted, a player
that names both places would always win. -/
def NotAlone : Prop := (Local summed ∧ summed.Binds ⊤ ∧ honest.Faithful) ∧ (∀ Z : Player honest, inner Z ≤ 0) ∧
  ∃ Z : Player honest, Z.wins (fun P h y => y.Passes h ∧ honest.place y.sub y.pair ∈ P ∧
    ¬ Valid ones y.pair.1 y.pair.2 (decoded h.trapdoor h.table y.sub y.wit y.pair)) = 1
theorem notAlone : NotAlone := by
  have hσ : ∀ α T, summed.shift α T α = T α + 1 ∧ ∀ β ≠ α, summed.shift α T β = T β := fun α T =>
    ⟨by simp, fun β e => by simp [e]⟩
  have h1 : Local summed := ⟨⟨fun _ x => x + 1, hσ⟩, fun T T' s h d =>
    ⟨fun X hX => hX.trans (sum_congr rfl fun β hβ => by rw [h β hβ]), fun _ => rfl⟩⟩
  have h2 : summed.Binds ⊤ := fun K T α s d X hz _ hα _ hX => by
    obtain rfl : T = 0 := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hz)
    refine hX.trans ((sum_eq_single_of_mem α hα fun β _ e => ?_).trans ?_) <;> simp [*]
  have h3 : honest.Faithful := fun T _ _ o w e _ h _ => ⟨mem_univ _, le_rfl, fun _ => 1, h, rfl⟩
  refine ⟨⟨h1, h2, h3⟩, fun Z => ((meaning Z ⊤ h1 h2).2 h3).trans (wide_top).le,
    ⟨Unit, pure (univ, ()), fun _ _ _ _ => pure (some ⟨2, (), true, []⟩)⟩, ?_⟩
  have : ∀ β, shifts summed univ 0 β = 1 := fun β => by
    rw [shifts, shifts_apply (D := summed) (σ := fun _ x => x + 1) hσ (nodup_toList _)]; simp
  have two : ¬ (2 : ZMod 5) = 1 := by decide
  simp [Proof.wins_eq, Proof.atEnd, Candidate.Passes, Valid, Leaves, decoded, this, two, ind, -Fintype.univ_bool]

/-! ## The game on sets can be easier -/
section
variable (N : ℕ) [NeZero N]
/-- The relation is weak at the one place that the salt names, and each digest sums one place. -/
abbrev keys : Scheme := ⟨Fin N, Unit, Unit, (·, ()) <$> sample (unif (Fin N)), fun _ _ => pure (some ()), fun _ _ _ => pure False⟩
@[inherit_doc keys] abbrev lone : DigestScheme (Fin N) :=
  ⟨Unit, Unit, Unit, Unit, 1, fun _ _ _ _ => True, pure ((), fun _ => ()), fun _ => 1, fun _ _ _ _ => ()⟩
@[inherit_doc keys] abbrev weak : Form (keys N) (lone N) :=
  ⟨Fin N × Fin N, Fin N, Empty, Fin N, plain fun x (_ : Unit) => x.2 = x.1, fun _ => False, fun _ _ _ => True,
    fun _ s o => (s, o), fun o => [(o, [])], fun _ e => e.1, fun _ e => {e.1}, fun _ _ _ => (), fun _ _ _ => ()⟩
/-- Each player of the inner game wins with chance at most `1 / N`, and a player that names all places always wins. -/
def Easier : Prop := (Covers (weak N) id 1 ∧ Local (lone N)) ∧ (∀ Z, Form.inner (F := weak N) Z ≤ 1 / N) ∧
  ∃ Z : Player (weak N), inner Z = 1
theorem easier : Easier N := by
  refine ⟨⟨⟨fun _ _ => rfl, fun _ _ _ => ⟨mem_singleton_self _, le_rfl⟩⟩,
    ⟨fun _ x => x, fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩, fun _ _ _ _ _ => ⟨fun _ h => h, fun _ => rfl⟩⟩, fun Z => ?_,
    ⟨Unit, pure (univ, ()), fun _ _ _ s => pure (some ⟨s, (), s, []⟩)⟩, ?_⟩
  · rw [Form.inner, Form.Player.wins, chance_eq]
    simp only [Aggregate.bind_eq, pure_eq, wp_bind, wp_ret, sample_bind, wp_draw]
    refine (ENNReal.toReal_mono (b := (N : ℝ≥0∞)⁻¹) (by simp [NeZero.ne]) ((wp_mono _ fun a => mean_le _ fun z _ =>
      le_trans (mean_mono _ fun s _ => (wp_mono _ fun r => ind_mono fun ⟨y, _, h1, h2, _⟩ => ?_).trans (wp_const _ _).le)
        ((mean_ind_eq (unif (Fin N)) a.1).le.trans (by simp))).trans (wp_const Z.names _).le)).trans (by simp)
    have e1 : y.sub = s := h1.2.1
    have e2 : y.pair = (y.sub, []) := List.mem_singleton.1 h1.2.2
    have e3 : y.pair.1 = a.1 := h2
    rw [← e1, ← e3, e2]
  · simp [inner, Proof.wins_eq, Proof.atEnd, Candidate.Passes, Alone, Valid, Leaves, ind]
end

/-! ## Real parameters -/
/-- One proof that shows the module digest meets the premise at `W = 4096`, and no player wins its game on sets. So by
`ModuleBound` its Module-LWE term is paid `loss` times in place of `U` times. -/
def Shown : Prop := ∀ (Addr : Type) [Fintype Addr] X b (addr : Bytes → Addr) S, Covers (shownForm X b addr S) addr 4096 ∧
  ((∀ x w, S.rel x w → ∃ digits, Signed X b x digits) → ∀ Z : Player (shownForm X b addr S), inner Z ≤ 0)
theorem shown : Shown := fun Addr _ X b addr S =>
  ⟨⟨fun _ _ => rfl, fun _ _ h => ⟨List.mem_toFinset.2 (List.mem_map_of_mem h.2.2),
      (List.toFinset_card_le _).trans ((List.length_map _).trans_le h.1.1)⟩⟩,
    fun h Z => ((meaning Z ⊤ (locals Addr Digest.Family.module).1 (moduleBinds Addr)).2
      (shownForm_faithful X b addr S h)).trans wide_top.le⟩
end Aggregate.RandomSet.Witness
