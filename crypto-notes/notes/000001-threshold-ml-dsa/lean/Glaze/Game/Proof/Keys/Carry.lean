import Glaze.Game.Statement.AllKeys
import Glaze.Game.Proof.Parts.Join
/-! # The joined bounds in the game on keys -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical Function JointTest OnEngine
open Finset hiding image
open MoulinUnaided.EngineWire (Suite Wider)
variable {Γ : Setting}

theorem total_mono {P : Above Γ} {M : Model P.scheme} {C R} {Φ : Suite (setup Γ C R)} {Ψ : Wider Φ} {Ξ : Widest Ψ} {pair r} {T : Early M Φ}
    {A : Attacker M Φ} {m q} {x y : ℝ} (h : x ≤ y) : total Ξ pair r T A m q x ≤ total Ξ pair r T A m q y := by
  have f : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  unfold total
  dsimp only
  gcongr
theorem total_split {P : Above Γ} {M : Model P.scheme} {C R} {Φ : Suite (setup Γ C R)} {Ψ : Wider Φ} (Ξ : Widest Ψ) (pair r) (T : Early M Φ)
    (A : Attacker M Φ) (m q : ℕ) (x : ℝ) : total Ξ pair r T A m q x = engineAdvantages Ξ pair r T A m q +
      (128 * (MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C R)).cover.card / 2 ^ 294 + Moulin.Engine.soundnessError r +
        MoulinUnaided.EngineWire.guesses Φ m q + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ) + x)) := by
  unfold engineAdvantages total; dsimp only; ring
/-- The reduction of a form costs its loss, and the form keeps its keys, for a dealer whose rate lies below the named one. -/
def Form.Good {D : Draws Γ.ρ Γ.R} (F : Form D) : Prop := ∀ C (n : Numbers) Qr x, Γ.ρ ∈ rows → Γ.Δ.Sound x → x ≤ n.R → #C < Γ.ρ.T →
  (∀ B : Adversary F.P.scheme _, Moves n.q n.qM B →
    OnEngine.advantage (F.M n Qr) C B ≤ F.loss n + D.advantage C n Qr (F.direct C B) ∧ D.Counted n (F.direct C B)) ∧
  Even F.P F.pair ∧ ∀ h, Spread F.P h (n.R * h / 2 ^ 1000 + seedLoss n F.d Γ.ρ.N) ∧ ∀ R,
    Hides F.P (F.M n Qr) C R F.pair n.q h (Γ.ρ.N ^ 2 * (n.q + h + Γ.ρ.N ^ 2) / 2 ^ 256 + seedLoss n F.d Γ.ρ.N)
theorem Spread.mono {P : Above Γ} {h} {x y : ℝ} (s : Spread P h x) (l : x ≤ y) : Spread P h y := fun S c => (s S c).trans l
theorem Hides.mono {P : Above Γ} {M : Model P.scheme} {C R pair k h} {x y : ℝ} (s : Hides P M C R pair k h x) (l : x ≤ y) :
    Hides P M C R pair k h y := fun B c => (s B c).trans l
attribute [local irreducible] Law.Calls All.unseeded Streams.unseeded Streams.unstreamed Even Spread Hides in
theorem good (hK : Kept) (P : Routine Γ.ρ Γ.R) (d) : Both P d Form.Good := fun oneKey => ⟨fun C n Qr x row sound le few => by
  have one := Witness.one_le_rate sound
  have l := seedLoss_rate n one le d Γ.ρ.N
  have k := (hK Γ P d { n with R := x } row sound oneKey).1
  refine ⟨fun B c => ?_, k.1, fun h => ⟨(k.2 h).1.mono (add_le_add (by gcongr) l), fun R => ((k.2 h).2 C R Qr few).mono (add_le_add le_rfl l)⟩⟩
  have s := All.seeds Γ P.draws oneKey d C { n with R := x } Qr B row sound few c
  exact ⟨s.1.trans ((add_comm ..).trans_le (add_le_add l le_rfl)), s.2⟩,
  fun N fair C n Qr x row sound le few => by
  have one := Witness.one_le_rate sound
  have l := seedLoss_rate n one le d Γ.ρ.N
  have k := (hK Γ P d { n with R := x } row sound oneKey).2 N fair
  refine ⟨fun B c => ?_, k.1, fun h => ⟨(k.2 h).1.mono (add_le_add (by gcongr) l), fun R => ((k.2 h).2 C R Qr few).mono (add_le_add le_rfl l)⟩⟩
  have s := Streams.seeds { n with R := x } Qr B row sound few c
  have f := Streams.Main.fresh Γ P N C n Qr _ fair s.2
  refine ⟨s.1.trans ?_, f.2⟩
  exact (add_le_add f.1 l).trans_eq (by rw [add_assoc, add_comm, add_comm _ (seedLoss ..)]; rfl)⟩
theorem Both.mono {P : Routine Γ.ρ Γ.R} {d} {c c' : Form P.draws → Prop} (h : Both P d c) (i : ∀ F : Form P.draws, c F → c' F) :
    Both P d c' := fun oneKey => ⟨i _ (h oneKey).1, fun N a => i _ ((h oneKey).2 N a)⟩
attribute [local irreducible] reduce total forgery Law.Calls Draws.recast hardness Even Spread Hides
/-- From the game on keys down to direct draws and an ideal dealer. -/
theorem down (hT : ToCoins) {D : Draws Γ.ρ Γ.R} {F : Form D} (g : F.Good) {C R n Qr} {Φ : Suite (setup Γ C R)} {Ψ : Wider Φ} {Ξ : Widest Ψ} {r}
    {T : Early (F.M n Qr) Φ} {A : Attacker (F.M n Qr) Φ} {m q h x} (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound x) (le : x ≤ n.R) (few : #C < Γ.ρ.T)
    (hA : Counts T A m q h n.q n.qM) : D.Counted n (F.direct C (reduce Ξ F.pair r T A)) ∧
    ∀ y, D.advantage C n Qr (F.direct C (reduce Ξ F.pair r T A)) ≤ y →
      forgery Ξ F.pair r T A ≤ total Ξ F.pair r T A m q (F.loss n + y) + keyLoss n F.d Γ.ρ.N r m q h := by
  obtain ⟨a, e, k⟩ := g C n Qr x row sound le few
  have t := hT Γ _ _ C R Φ Ψ Ξ F.pair r T A m q h _ _ _ _ row few hA e (k h).1 ((k (2 * h + Γ.ρ.N ^ 2)).2 R)
  have s := a _ t.2
  refine ⟨s.2, fun y p => t.1.trans ?_⟩
  have := total_mono (Ξ := Ξ) (pair := F.pair) (r := r) (T := T) (A := A) (m := m) (q := q) (s.1.trans (add_le_add_right p _))
  unfold keyLoss
  push_cast
  linarith
variable (hT : ToCoins) (hK : Kept)
include hT hK
theorem around : Around := fun Γ P e d n row sound e0 e1 meets => (good hK P d).mono fun F g C R Qr Φ Ψ Ξ r T A m q h hA few => by
  have s := down hT (Ξ := Ξ) (r := r) g row sound le_rfl few hA
  have a := Fixed.Main.sampled Γ P e C n Qr _ row sound e0 e1 meets s.1
  exact ⟨a.2, fun x p => s.2 _ (a.1.trans (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg p))⟩
theorem secure : Secure := fun Γ P e d n sp e0 e1 meets cap => (good hK P d).mono fun F g C R Qr Φ Ψ Ξ r T A m q h hA U j sub => by
  have s := down hT (Ξ := Ξ) (r := r) g sp.row sp.dealer le_rfl (Hybrid.few_of sp.row sub) hA
  have a := Fixed.Main.sampled Γ P e C n Qr _ sp.row sp.dealer e0 e1 meets s.1
  exact ⟨s.2 _ (a.1.trans (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg (Whole.printed Γ C n Qr U j _ sp sub a.2 cap))),
    (Whole.unforgeable Γ C n Qr U j _ sp sub a.2).2⟩
theorem closedAll : ClosedAll := fun ρ h L Qa Qs q qM a s cap P d meets => (good hK P d).mono fun F g C R Qr Φ Ψ Ξ r T A m q' h' hA U j sub => by
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have t := down hT (Ξ := Ξ) (r := r) g h sp.dealer le (Hybrid.few_of h sub) hA
  have b := Fixed.Main.sampled _ P _ C { Numbers.proved Qa Qs q qM with R := x } Qr _ h sp.dealer (by positivity)
    (finer.trans (by norm_num)) meets t.1
  exact ⟨t.2 _ (b.1.trans (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg ((Whole.printed _ C _ Qr U j _ sp sub b.2 cap).trans
    (inPrint_rate (.proved Qa Qs q qM) le Qr _)))), fun o k => Law.calls_mono ((Whole.unforgeable _ C _ Qr U j _ sp sub b.2).2 o k) OnParts.forger_calls⟩
theorem closedPrinted : ClosedPrinted := fun ρ h L Qa Qs q qM a s cap P meets =>
    (good hK P 256).mono fun F g C R Qr Φ Ψ Ξ r T A m q' h' hA U j sub => by
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have t := down hT (Ξ := Ξ) (r := r) g h sp.dealer le (Hybrid.few_of h sub) hA
  have b := Fixed.Main.sampled _ P _ C { Numbers.proved Qa Qs q qM with R := x } Qr _ h sp.dealer (by positivity) (by norm_num) meets t.1
  refine ⟨t.2 _ (((Fixed.Main.sampledPrinted _ P C).1 meets _ Qr U j _ sp sub t.1 cap).trans (add_le_add_right ?_ _)),
    fun o k => Law.calls_mono ((Whole.unforgeable _ C _ Qr U j _ sp sub b.2).2 o k) OnParts.forger_calls⟩
  rw [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast (2 ^ 272), ← inv_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
theorem closedCode : ClosedCode := fun reciprocal root start ρ h L Qa Qs q qM a s cap d =>
  closedAll hT hK ρ h L Qa Qs q qM a s cap _ d (Fixed.Main.codeMeets ρ h reciprocal root start)
omit hT hK
set_option exponentiation.threshold 2000 in
/-- The price of the new steps at the caps. -/
theorem keyLoss_le {Qa Qs k qM N r m q h : ℕ} (tot : (Numbers.proved Qa Qs k qM).total ≤ 2 ^ 128) (hN : N ≤ 20) (hr : r ≤ 2 ^ 64) (hm : m ≤ 2 ^ 72)
    (hq : q ≤ 2 ^ 180) (hh : h ≤ 2 ^ 128) : keyLoss (.proved Qa Qs k qM) 256 N r m q h ≤ 2⁻¹ ^ 117 := by
  have k' : (k : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (show k ≤ (Numbers.proved Qa Qs k qM).total by
    simp only [Numbers.proved, Numbers.total]; omega).trans tot
  have N' : (N : ℝ) ≤ 20 := by exact_mod_cast hN
  have N'' : (2 : ℝ) ^ (N + 2) ≤ 2 ^ 22 := pow_le_pow_right₀ one_le_two (by omega)
  have r' : (r : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hr
  have m' : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hm
  have q' : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
  have h' : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
  have c : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 200 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have a : nameLoss r m q h ≤ (2 ^ 64) ^ 2 / 2 ^ 257 + (4 * 2 ^ 72 * (2 * 2 ^ 128 + 2 ^ 72) + 2 * (2 ^ 180 + 520 * 2 ^ 72) ^ 2) / 2 ^ 512 + 1 / 2 ^ 200 := by
    unfold nameLoss
    generalize (1 : ℝ) / 2 ^ 93000 = z at c
    gcongr
  have s : seedLoss (.proved Qa Qs k qM) 256 N ≤ 1.55 * (2 ^ 128 + 256 * 2 ^ 22) / 2 ^ 256 + (1 / 2) ^ 256 := by
    simp only [seedLoss, Numbers.proved]
    push_cast
    gcongr <;> norm_num
  have p : (N : ℝ) ^ 2 * (k + 2 * h + 2 * N ^ 2) / 2 ^ 256 ≤ 20 ^ 2 * (2 ^ 128 + 2 * 2 ^ 128 + 2 * 20 ^ 2) / 2 ^ 256 := by gcongr
  have e : (1.55 : ℝ) * h / 2 ^ 1000 + 2 * h / 2 ^ 512 ≤ 1.55 * 2 ^ 128 / 2 ^ 1000 + 2 * 2 ^ 128 / 2 ^ 512 := by gcongr
  refine (add_le_add (add_le_add (add_le_add a e) p) (mul_le_mul_of_nonneg_left s zero_le_two)).trans ?_
  norm_num
set_option exponentiation.threshold 600 in
attribute [local irreducible] engineAdvantages keyLoss solver in
theorem numbers {D : Draws Γ.ρ Γ.R} {F : Form D} {Qa Qs q qM : ℕ} {g δ : ℝ} (row : Γ.ρ ∈ rows) (a : Qa ≤ 2 ^ 72) (deals : F.d = 256)
    (loss : F.loss (.proved Qa Qs q qM) = seedLoss (.proved Qa Qs q qM) 256 Γ.ρ.N + g)
    (hg : (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 128 → 0 ≤ g ∧ 1.0003 * g ≤ δ)
    (h : let n := Numbers.proved Qa Qs q qM; n.total ≤ 2 ^ 180 → F.Bound n (n.total + 2 ^ 22 * n.Qa) fun _ Qr x => 2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
      1.053 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
      2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)) :
    F.InNumbers (.proved Qa Qs q qM) (2⁻¹ ^ 63 + 2⁻¹ ^ 117 + δ) := by
  intro C R Qr Φ Ψ Ξ r T A m q' h' U j hA sub tot hQr hr hm hq hh tag
  obtain ⟨main, calls⟩ := h (tot.trans (by norm_num)) C R Qr Φ Ψ Ξ r T A m q' h' hA U j sub
  refine ⟨?_, fun o k => Law.calls_mono (calls o k) (Nat.add_le_add tot ((Nat.mul_le_mul_left _ a).trans (by norm_num)))⟩
  have N20 := (by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 20) _ row
  have fig := All.Main.smallTerms _ Φ (.proved Qa Qs q qM) Qr r m q' Γ.ρ.N N20 tot a hQr hr hm hq tag
    (by simp only [Numbers.proved]; norm_num) (by simp only [Numbers.proved]; norm_num)
  have keys := keyLoss_le tot N20 hr hm hq hh
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have f0 : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  have guess := (mul_le_mul_of_nonneg_right f (hg tot).1).trans (hg tot).2
  dsimp only at main
  rw [total_split, loss, deals] at main
  generalize hardness U _ = H at main ⊢
  have tot' : ((Numbers.proved Qa Qs q qM).total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  have a' : ((Numbers.proved Qa Qs q qM).Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have inner : H + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ H + 2⁻¹ ^ 199 := by
    have u : ((Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 : ℝ) ≤ 2 ^ 72 / 2 ^ 272 := div_le_div_of_nonneg_right a' (pow_pos two_pos _).le
    have v : (((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_pos two_pos _).le) (add_le_add tot' le_rfl) 2) (pow_pos two_pos _).le
    have w : (2 ^ 72 / 2 ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ 2⁻¹ ^ 199 := by norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left (max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner) (show (0 : ℝ) ≤ 2 ^ (0.56 : ℝ) * 1.55 by positivity)
  have m0 : (0 : ℝ) ≤ 2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (H + 2⁻¹ ^ 199) := mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have m2 := (mul_le_mul_of_nonneg_left m1 f0).trans (mul_le_mul_of_nonneg_right f m0)
  simp only [mul_add] at main fig m2 ⊢
  linarith
include hT hK
set_option exponentiation.threshold 600 in
theorem inNumbers : InNumbers := fun reciprocal root start ρ h L Qa Qs q qM a s oneKey => by
  have p cap := closedPrinted hT hK ρ h L Qa Qs q qM a s cap _ (meetsMono (by positivity) finer (Fixed.Main.codeMeets ρ h reciprocal root start)) oneKey
  refine ⟨add_zero (2⁻¹ ^ 63 + 2⁻¹ ^ 117 : ℝ) ▸ numbers h a rfl (add_zero _).symm (fun _ => ⟨le_rfl, (mul_zero _).le⟩) fun cap => (p cap).1,
    numbers h a rfl rfl (fun tot => ?_) fun cap => (p cap).2 _ (Streams.Main.triesFair _ _ fun _ _ _ _ _ _ => ⟨_, rfl⟩)⟩
  have : q + qM ≤ 2 ^ 128 := le_trans (by simp only [Numbers.proved, Numbers.total]; omega) tot
  have : (q + qM : ℝ) ≤ 2 ^ 128 := by exact_mod_cast this
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (by norm_num)).trans (by norm_num)⟩

end Glaze.Game.OnKeys
