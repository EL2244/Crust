import Ml87.Glaze.Game.Proof.Parts.Engine
import Ml87.Glaze.Game.Proof.Parts.Game
import Ml87.Glaze.Game.Proof.Parts.Direct
import Ml87.Glaze.Game.Proof.Parts.Twists
import Ml87.Glaze.Game.Proof.InNumbers
-- A copy of `Glaze.Game.Proof.Parts.Join` at the constants of ML-DSA-87.
/-! # The bounds on parts -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical Function JointTest OnEngine
open Finset hiding image
open MoulinUnaided.Joined (via_calls)
variable {Γ : Setting} {ω : Cut Γ.R.Word}

theorem wire : ToCoins := toCoins OnEngine.Main.wireToIdealCoins
theorem moves_whole {P : Above Γ} {κ : (z : P.O) → Cut (P.RO z)} {early} {A : Adversary (P.parted κ early).scheme (Forgery (types Γ))} {k l ok}
    (h : Moves k l A) : Moves (P := P) k l (readWhole (early := early) κ ok A) := fun x => by
  refine ⟨via_calls ?_ (h x).1, via_calls ?_ (h x).2⟩ <;> rintro (_ | _ | _ | _) <;> (try dsimp only; split) <;>
    first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial
theorem counted_same {D : Draws Γ.Δ Γ.R} {n} {A A' : Adversary D.scheme (Forgery (types Γ))} (e : ∀ x, (A x).Same (A' x)) (h : D.Counted n A') :
    D.Counted n A := fun x => ⟨calls_same (replies (glaze Γ).ν) (e x) (h x).1, calls_same (replies (glaze Γ).ν) (e x) (h x).2⟩
/-- The reduction of a form costs its loss, for a dealer whose rate lies below the named one. -/
def Form.Good {D : Draws Γ.Δ Γ.R} (F : Form ω D) : Prop := ω.Fair Γ.R.law ∧ ∀ C (n : Numbers) Qr x (B : Adversary F.P.scheme _), Γ.ρ ∈ rows → Γ.Δ.Sound x → x ≤ n.R →
  #C < Γ.ρ.T → Moves n.q n.qM B →
  OnEngine.advantage (F.M n Qr) C B ≤ F.loss n + D.advantage C n Qr (wholeTwists (F.direct C B)) ∧ D.Counted n (wholeTwists (F.direct C B))
attribute [local irreducible] Law.Calls All.unseeded All.unseededParts Streams.unseeded Streams.unstreamed Streams.unstreamedParts readWhole wholeTwists in
theorem good (P : Routine Γ.Δ Γ.R) (d) : Both P d Form.Good := fun ω oneKey hω => ⟨⟨hω, fun C n Qr x B row sound le few c => by
  have s := All.seeds Γ P.draws oneKey d C { n with R := x } Qr _ row sound few (moves_whole (ok := fun _ => True) c)
  refine ⟨(sameGame _ _ _ _ _ _ (fun _ _ => none) _ (All.model P.draws oneKey d n Qr) C 0 B (all_fair hω _ oneKey d) (fun _ _ _ _ _ _ h => nomatch h)).trans_le (s.1.trans ((add_comm ..).trans_le
    (add_le_add (seedLoss_rate n (Witness.one_le_rate sound) le _ _) (adv_same _ _ _ _ (all_same hω C B)).ge))), counted_same (all_same hω C B) s.2⟩⟩,
  fun N τ fair cut => ⟨hω, fun C n Qr x B row sound le few c => by
  have s := Streams.seeds { n with R := x } Qr _ row sound few (moves_whole (ok := Streams.Capped) c)
  have f := Streams.Main.fresh Γ P N C n Qr _ fair s.2
  have e x := streams_same (oneKey := oneKey) (d := d) hω C B x cut
  refine ⟨(sameGame _ _ _ _ _ _ _ _ (Streams.seededModel N oneKey d n Qr) C 0 B (streams_fair hω cut oneKey d) (checked_early N oneKey d)).trans_le (s.1.trans ?_),
    counted_same e f.2⟩
  have := add_le_add (f.1.trans_eq (congrArg (· + _) (adv_same _ _ _ _ e).symm)) (seedLoss_rate n (Witness.one_le_rate sound) le d Γ.ρ.N)
  exact this.trans_eq (by rw [add_assoc, add_comm, add_comm _ (seedLoss ..)]; rfl)⟩⟩
theorem Both.mono {P : Routine Γ.Δ Γ.R} {d} {c c' : ∀ {ω}, Form ω P.draws → Prop} (h : Both P d c) (i : ∀ {ω} (F : Form ω P.draws), c F → c' F) :
    Both P d c' := fun ω oneKey f => ⟨i _ (h ω oneKey f).1, fun N τ a b => i _ ((h ω oneKey f).2 N τ a b)⟩
/-- The forger with twists by parts has the advantages and the calls of the forger with whole twists. -/
theorem solver_eq {D : Draws Γ.Δ Γ.R} (h : ω.Fair Γ.R.law) (C n Qr U j) (B : Spinner ω D.scheme (Forgery (types Γ))) :
    hardness U (solverParts C n Qr U j B) = hardness U (solver C n Qr U j (D.recast (wholeTwists B))) ∧ ∀ k,
      (∀ o x, Law.Calls (fun _ => true) (solver C n Qr U j (D.recast (wholeTwists B)) o x) k) →
      ∀ o x, Law.Calls (fun _ => true) (solverParts C n Qr U j B o x) k :=
  have e o x : Prog.Same _ _ := solverAlike Γ ω D C n Qr U j B o x h
  ⟨hardness_same U e, fun _ c o x => calls_same (fun _ => ⟨0⟩) (e o x) (c o x)⟩
attribute [local irreducible] reduce total forgery Law.Calls Draws.recast hardness wholeTwists solverParts
/-- From real messages down to direct draws and an ideal dealer. -/
theorem down {D : Draws Γ.Δ Γ.R} {F : Form ω D} (g : F.Good) {C R n Qr} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} {r} {A : Attacker (F.M n Qr) Φ} {m q x}
    (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (sound : Γ.Δ.Sound x) (le : x ≤ n.R) (few : #C < Γ.ρ.T) (hB : MoulinUnaided.EngineWire.Asks A m q) (hA : Counted A n.q n.qM) :
    D.Counted n (wholeTwists (F.direct C (reduce r A))) ∧
    ∀ y, D.advantage C n Qr (wholeTwists (F.direct C (reduce r A))) ≤ y → forgery r A ≤ total r A m q (F.loss n + y) :=
  have t := wire Γ _ _ C R Φ r A m q row sized few hB
  have s := g.2 C n Qr x _ row sound le few (t.2 _ _ hA)
  ⟨s.2, fun _ h => t.1.trans (total_mono (s.1.trans (add_le_add_right h _)))⟩
theorem around : Around := fun Γ P e d n row sized sound e0 e1 meets => (good P d).mono fun F g C R Qr Φ r A m q hB _ hA few => by
  have s := down (r := r) g row sized sound le_rfl few hB hA
  have a := Fixed.Main.sampled Γ P e C n Qr _ row sized sound e0 e1 meets s.1
  exact ⟨a.2, fun x p => s.2 _ (a.1.trans (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg p))⟩
theorem secure : Secure := fun Γ P e d n sp e0 e1 meets cap => (good P d).mono fun F g C R Qr Φ r A m q hB _ hA U j sub => by
  have s := down (r := r) g sp.row sp.sized sp.dealer le_rfl (Hybrid.few_of sp.row sub) hB hA
  have a := Fixed.Main.sampled Γ P e C n Qr _ sp.row sp.sized sp.dealer e0 e1 meets s.1
  have k := solver_eq g.1 C n Qr U j (F.direct C (reduce r A))
  rw [k.1]
  exact ⟨s.2 _ (a.1.trans (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg (Whole.printed Γ C n Qr U j _ sp sub a.2 cap))),
    k.2 _ (Whole.unforgeable Γ C n Qr U j _ sp sub a.2).2⟩
theorem forger_calls {Qa Qs q qM : ℕ} : let n := Numbers.proved Qa Qs q qM
    n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa ≤ n.total + 2 ^ 22 * n.Qa := by
  simp only [Numbers.proved, Numbers.total, Numbers.extracted, Numbers.realized, Numbers.calls]; omega
theorem closedAll : ClosedAll := fun ρ h L Qa Qs q qM a s cap P d meets => (good P d).mono fun F g C R Qr Φ r A m q' hB _ hA U j sub => by
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have t := down (r := r) g h sp.sized sp.dealer le (Hybrid.few_of h sub) hB hA
  have e := solver_eq g.1 C (.proved Qa Qs q qM) Qr U j (F.direct C (reduce r A))
  rw [e.1]
  have b := Fixed.Main.sampled _ P _ C { Numbers.proved Qa Qs q qM with R := x } Qr _ h sp.sized sp.dealer (by positivity)
    (finer.trans (by norm_num)) meets t.1
  refine ⟨t.2 _ (b.1.trans (Fixed.redrawn_mono _ _ _ ENNReal.toReal_nonneg ((Whole.printed _ C _ Qr U j _ sp sub b.2 cap).trans
    (inPrint_rate (.proved Qa Qs q qM) le Qr _)))), e.2 _ fun o k => Law.calls_mono ((Whole.unforgeable _ C _ Qr U j _ sp sub b.2).2 o k) forger_calls⟩
theorem closedPrinted : ClosedPrinted := fun ρ h L Qa Qs q qM a s cap P meets => (good P 256).mono fun F g C R Qr Φ r A m q' hB _ hA U j sub => by
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have t := down (r := r) g h sp.sized sp.dealer le (Hybrid.few_of h sub) hB hA
  have e := solver_eq g.1 C (.proved Qa Qs q qM) Qr U j (F.direct C (reduce r A))
  rw [e.1]
  have b := Fixed.Main.sampled _ P _ C { Numbers.proved Qa Qs q qM with R := x } Qr _ h sp.sized sp.dealer (by positivity) (by norm_num) meets t.1
  refine ⟨t.2 _ (((Fixed.Main.sampledPrinted _ P C).1 meets _ Qr U j _ sp sub t.1 cap).trans (add_le_add_right ?_ _)),
    e.2 _ fun o k => Law.calls_mono ((Whole.unforgeable _ C _ Qr U j _ sp sub b.2).2 o k) forger_calls⟩
  rw [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast (2 ^ 272), ← inv_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
theorem closedCode : ClosedCode := fun reciprocal root start ρ h L Qa Qs q qM a s cap d =>
  closedAll ρ h L Qa Qs q qM a s cap _ d (Streams.code_meets (familySizes.2.1 ρ h L) start)
theorem total_split {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} (r : ℕ)
    (A : Attacker M Φ) (m q : ℕ) (x : ℝ) : total r A m q x = engineAdvantages r A m q +
      (128 * (MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C R)).cover.card / 2 ^ 294 + Moulin.Engine.soundnessError r +
        MoulinUnaided.EngineWire.guesses Φ m q + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ) + x)) := by
  unfold total engineAdvantages; dsimp only; ring
set_option exponentiation.threshold 600 in
attribute [local irreducible] engineAdvantages solver in
theorem numbers {D : Draws Γ.Δ Γ.R} {F : Form ω D} {Qa Qs q qM : ℕ} {g δ : ℝ} (row : Γ.ρ ∈ rows) (a : Qa ≤ 2 ^ 72)
    (loss : F.loss (.proved Qa Qs q qM) = seedLoss (.proved Qa Qs q qM) 256 Γ.ρ.N + g)
    (hg : (Numbers.proved Qa Qs q qM).total ≤ 2 ^ 128 → 0 ≤ g ∧ 1.0003 * g ≤ δ)
    (h : let n := Numbers.proved Qa Qs q qM; n.total ≤ 2 ^ 180 → F.Bound n (n.total + 2 ^ 22 * n.Qa) fun _ Qr x => 2⁻¹ ^ 290 + n.Qa / 2 ^ 204 +
      1.072 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
      2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)) :
    F.InNumbers (.proved Qa Qs q qM) (2⁻¹ ^ 63 + δ) := by
  intro C R Qr Φ r A m q' hB hW hA U j sub tot hQr hr hm hq tag
  obtain ⟨main, calls⟩ := h (tot.trans (by norm_num)) C R Qr Φ r A m q' hB hW hA U j sub
  refine ⟨?_, fun o k => Law.calls_mono (calls o k) (Nat.add_le_add tot ((Nat.mul_le_mul_left _ a).trans (by norm_num)))⟩
  have fig := All.Main.smallTerms _ Φ (.proved Qa Qs q qM) Qr r m q' Γ.ρ.N ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ row) tot a hQr hr hm hq tag
    (by simp only [Numbers.proved]; norm_num) (by simp only [Numbers.proved]; norm_num)
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have f0 : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  have guess := (mul_le_mul_of_nonneg_right f (hg tot).1).trans (hg tot).2
  rw [total_split, loss] at main
  generalize hardness U _ = H at main ⊢
  have tot' : ((Numbers.proved Qa Qs q qM).total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  have a' : ((Numbers.proved Qa Qs q qM).Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have inner : H + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ H + 2⁻¹ ^ 199 := by
    have u : ((Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 : ℝ) ≤ 2 ^ 72 / 2 ^ 272 := div_le_div_of_nonneg_right a' (pow_pos two_pos _).le
    have v : (((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_pos two_pos _).le) (add_le_add tot' le_rfl) 2) (pow_pos two_pos _).le
    have w : (2 ^ 72 / 2 ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ 2⁻¹ ^ 199 := by norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left (max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner) (show (0 : ℝ) ≤ 2 ^ (0.53 : ℝ) * 1.1 by positivity)
  have m0 : (0 : ℝ) ≤ 2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (H + 2⁻¹ ^ 199) := mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have m2 := (mul_le_mul_of_nonneg_left m1 f0).trans (mul_le_mul_of_nonneg_right f m0)
  simp only [mul_add] at main fig m2 ⊢
  linarith
set_option exponentiation.threshold 600 in
theorem inNumbers : InNumbers := fun reciprocal root start ρ h L Qa Qs q qM a s oneKey => by
  have p cap := closedPrinted ρ h L Qa Qs q qM a s cap _ (codeMeets h L start) vectors oneKey vectors_fair
  refine ⟨add_zero (2⁻¹ ^ 63 : ℝ) ▸ numbers h a (add_zero _).symm (fun _ => ⟨le_rfl, (mul_zero _).le⟩) fun cap => (p cap).1,
    numbers h a rfl (fun tot => ?_) fun cap => (p cap).2 _ _ (Streams.Main.triesFair _ _ fun _ _ _ _ _ _ _ => ⟨_, rfl⟩) (Streams.tries_product _).fair⟩
  have : q + qM ≤ 2 ^ 128 := le_trans (by simp only [Numbers.proved, Numbers.total]; omega) tot
  have : (q + qM : ℝ) ≤ 2 ^ 128 := by exact_mod_cast this
  exact ⟨by positivity, (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity)) (by norm_num)).trans (by norm_num)⟩

end Glaze.Game.OnParts
