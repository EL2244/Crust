import MaskShift.ExactCheck
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
/-! The row lemma for any root (the proximity gap as a premise), and the main bound for the family mixA with code rows. -/
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace MaskShift
open Law
variable {F Ξ N Y I J V Mg S C St A Vw Pf O : Type} [Field F] [Fintype F] [Fintype Ξ] [Nonempty Ξ] [Fintype N] [DecidableEq N] [AddCommGroup Y] [Module F Y]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V] [Fintype V] [Fintype Y] [DecidableEq Y]
  [Fintype Mg] [Fintype S] [Fintype St] [Fintype A] (P : Sess F (I → V) (J → V) (I → J → F) (I → Y) (J → Y) Mg S C St A Vw (N → Ξ × Module.Dual F V × Pf) O)
theorem run_le (c) (h : St → (J → V) → ℝ) {ν} (b : ∀ σ, P.ρ.E (h σ) ≤ ν) : (P.run c).E (fun ω => h ω.2.1 ω.2.2.1.1.1) ≤ ν := by
  simp only [Sess.run, E_bind, E_map, E_const]
  exact E_le _ fun _ => E_le _ fun σ => by cases c <;> simpa [Sess.step3, ideal] using b σ
/-- any root: W the extracted rows; if has, then W = Gamma tau off at most d' rows; if not, the gap bounds the chance of a near combination -/
structure RowsAny (L : Law (N → Ξ)) (W : St → Ξ → Module.Dual F V) (τ : St → V →ₗ[F] Y) (Γ : Ξ → Module.Dual F Y) (ver : Vw → Ξ × Module.Dual F V × Pf → Prop) (d' : ℕ) (gap : ℝ) : Prop where
  fam : P.ρ = unif _ ∧ P.Lm = mixA F I ∧ ∀ μ R, P.Λ μ R = mixA F I R μ
  tab : ∀ σ, P.tab σ = (τ σ).compLeft I ∧ P.tab' σ = (τ σ).compLeft J
  near : ∀ σ, P.has σ → {ξ | W σ ξ ≠ (Γ ξ).comp (τ σ)}.ncard ≤ d'
  far : ∀ σ, P.ρ.Pr (fun r => ¬ P.has σ ∧ ∃ R : J → Y, {ξ | ¬ ∀ j, Γ ξ (R j) = W σ ξ (r j)}.ncard < d') ≤ gap
  acc : ∀ w t a b, P.acc w t a b = true ↔ ∀ k, ver w (t k) ∧ (∀ i, Γ (t k).1 (a.2 i) = (t k).2.1 (a.1 i)) ∧ ∀ j, Γ (t k).1 (b.2 j) = (t k).2.1 (b.1 j)
  pred : ∀ σ v z, P.pred σ v z = true ↔ P.has σ ∧ z.2.1 = P.tab' σ v.1 ∧ ∀ k, ver (P.vw σ) (P.tr z.2.2 k) ∧ W σ (P.tr z.2.2 k).1 = (Γ (P.tr z.2.2 k).1).comp (τ σ)
  coin : ∀ σ v, Fresh (P.a2 σ v) (fun z => (z.1, z.2.1)) (fun z k => (P.tr z.2.2 k).1) L
  out : ∀ σ, P.has σ → ∀ f ∈ (P.need σ).G0, P.out σ (P.tab σ ((P.need σ).f0 + f)) = P.want σ
/-- Any root, given the proximity gap -/
theorem RowsAny.exact {L W τ Γ ver d d' gap κ} (h : RowsAny P L W τ Γ ver d' gap) (sp : Spread L) (D : Dist Γ d) (dd : 2 * d' ≤ d) (dl : d' ≤ Fintype.card Ξ)
    (col : ∀ c, (P.run c).Pr (fun ω => ∃ k, ver (P.vw ω.2.1) (P.tr ω.2.2.2.2.2 k) ∧ (P.tr ω.2.2.2.2.2 k).2.1 ≠ W ω.2.1 (P.tr ω.2.2.2.2.2 k).1) ≤ κ) :
    P.Exact (gap + (1 - d' / Fintype.card Ξ) ^ Fintype.card N + (Fintype.card F : ℝ)⁻¹ ^ Fintype.card J + κ) := by
  refine ⟨fun c => ?_, fun σ v z p => ⟨((h.pred ..).1 p).1, ((h.pred ..).1 p).2.1⟩, fun σ _ r μ => by rw [(h.tab σ).1, (h.tab σ).2, h.fam.2.1, h.fam.2.2, commA], h.out⟩
  have a1 : (P.run c).Pr _ ≤ _ := run_le P c _ h.far
  have a2 := (fresh_run P h.coin c fun x σ v b => {ξ | ¬ ∀ i, Γ ξ (Sum.elim (b.1 + P.dec x.2.1 (P.y σ)) b.2 i) = W σ ξ (Sum.elim (x.2.2 + v.1.2) v.1.1 i)}).le (sp _ dl)
  have a3 : (P.run c).Pr _ ≤ _ := (fresh_run P h.coin c (fun _ σ v _ => (σ, v.1.1)) fun b ξ => ind ((∃ k, W b.1 (ξ k) - (Γ (ξ k)).comp (τ b.1) ≠ 0) ∧
      ∀ k j, (W b.1 (ξ k) - (Γ (ξ k)).comp (τ b.1)) (b.2 j) = 0)).trans_le (run_le P c (fun σ r => L.E fun ξ => ind ((∃ k, W σ (ξ k) - (Γ (ξ k)).comp (τ σ) ≠ 0) ∧
      ∀ k j, (W σ (ξ k) - (Γ (ξ k)).comp (τ σ)) (r j) = 0)) (ν := (Fintype.card F : ℝ)⁻¹ ^ Fintype.card J) fun σ => by
    rw [E_comm, h.fam.1]
    exact E_le _ fun ξ => Pr_imp (by positivity) fun ⟨k, n⟩ => (Pr_mono _ fun _ g => g k).trans ((Pr_pi _).trans_le (pow_le_pow_left₀ (Pr_nn ..) (Pr_dual n) _)))
  refine (Pr_cup _ fun ω e => ?_).trans (add_le_add ((Pr_cup _ fun _ h => h).trans (add_le_add ((Pr_cup _ fun _ h => h).trans (add_le_add a1 a2)) a3)) (col c))
  refine (Classical.em _).symm.imp_left fun g => ?_
  push Not at g
  simp only [Sess.pass, Sess.good, h.acc, h.pred, (h.tab _).1, (h.tab _).2, funext_iff, LinearMap.compLeft_apply, Function.comp] at e
  have ps : _ := by_contra fun n => e ⟨fun w => (n w).elim, fun w k => by
    rw [g k (w.2.2.2 k).1, (w.2.2.2 k).2]; exact ⟨(w.2.2.2 k).1, fun i => congrArg _ (w.1 i), fun i => congrArg _ (w.2.2.1 i)⟩⟩
  have ng := fun w => e ⟨fun _ => w, fun _ => ps⟩
  have t := fun k => g k (ps k).1 ▸ (ps k).2
  by_contra u
  obtain ⟨u, u3⟩ := not_or.1 u; obtain ⟨u1, u2⟩ := not_or.1 u
  have lt := not_le.1 fun l => u2 ⟨l, fun k n => n (Sum.forall.2 (t k))⟩
  have hs : P.has ω.2.1 := by_contra fun n => u1 ⟨n, ω.2.2.2.2.1, lt.trans_le' (Set.ncard_le_ncard (by exact fun ξ m a => m fun j => a (.inr j)))⟩
  have tr : ∀ i, Sum.elim (P.R ω) ω.2.2.2.2.1 i = τ ω.2.1 (Sum.elim (Sess.rb ω) ω.2.2.1.1.1 i) := fun i => by_contra fun n => by
    obtain ⟨s, a, b⟩ := D _ (sub_ne_zero.2 n)
    refine absurd (add_lt_add_of_lt_of_le lt (h.near _ hs)) (not_lt.2 (le_trans ?_ (Set.ncard_union_le ..)))
    refine le_trans (by rw [Set.ncard_coe_finset]; omega) (Set.ncard_le_ncard (s := s) fun ξ m => by_contra fun y => b ξ m ?_)
    obtain ⟨y1, y2⟩ := not_or.1 y
    rw [map_sub, sub_eq_zero]; exact (not_not.1 y1 i).trans (by rw [not_not.1 y2]; rfl)
  refine ng ⟨fun i => tr (.inl i), hs, fun j => tr (.inr j), fun k => ⟨(ps k).1, by_contra fun n => u3 ⟨⟨k, sub_ne_zero.2 n⟩, fun k j => ?_⟩⟩⟩
  exact sub_eq_zero.2 (((t k).2 j).symm.trans (congrArg _ (tr (.inr j))))
/-- session_safe for the family mixA: only hiding and exactness are left -/
theorem advA {ε ν} (f : P.ρ = unif _ ∧ P.Lm = mixA F I) (x : P.Exact ν) (H1 : ∀ c, Hides P.gen ε (P.late.dOne c)) (H2 : Hides P.gen ε P.late.dTwo) :
    P.Adv ≤ 2 * ε + √((Fintype.card F : ℝ)⁻¹ ^ Fintype.card J + 8 * ε) + 2 * ν :=
  Sess.adv1 x (by positivity) (fun σ => f.1 ▸ f.2 ▸ mask (by positivity) (biasA _)) H2 H1
/-- Any server against the check. It acts before the shift (a1), after it (reply), after the client has drawn the places (opn) and after the verdict (a3). -/
structure Server (F I J V Y Ξ N Mg C St A0 A Pf O : Type) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y] [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype Y] [Fintype St] [Fintype A0] [Fintype A] where
  a1 : Mg → Law St
  y : St → C
  need : St → Need F (I → V)
  out : St → (I → Y) → O
  fits : ∀ σ (τ : V →ₗ[F] Y), ∀ f ∈ (need σ).G0, out σ (τ.compLeft I ((need σ).f0 + f)) = out σ (τ.compLeft I (need σ).f0)
  reply : St → (J → V) × (I → V) → Law ((I → Y) × (J → Y) × A0)
  opn : A0 → (N → Ξ) → Law A
  row : A → N → Module.Dual F V × Pf
  a3 : A → Option O → Law Bool
namespace Server
variable {A0 : Type} [Fintype A0] (X : Server F I J V Y Ξ N Mg C St A0 A Pf O) (gen : Law (Mg × S × (I → V))) (dec : S → C → I → Y) (L : Law (N → Ξ))
  (Γ : Ξ → Module.Dual F Y) (ver : St → Ξ × Module.Dual F V × Pf → Prop)
open Classical in
/-- The session of the client of Lemma 3 with this server. The client draws the places itself, from L. The path test ver and the advice W, has and tau
are read from the server's state before the shift, so the root may depend on everything that gen makes public. -/
def sess (W : St → Ξ → Module.Dual F V) (has : St → Prop) (τ : St → V →ₗ[F] Y) :
    Sess F (I → V) (J → V) (I → J → F) (I → Y) (J → Y) Mg S C St ((N → Ξ) × A) St (N → Ξ × Module.Dual F V × Pf) O where
  gen := gen
  dec := dec
  ρ := unif _
  Lm := mixA F I
  Λ μ R := mixA F I R μ
  acc σ t a b := ∀ k, ver σ (t k) ∧ (∀ i, Γ (t k).1 (a.2 i) = (t k).2.1 (a.1 i)) ∧ ∀ j, Γ (t k).1 (b.2 j) = (t k).2.1 (b.1 j)
  a1 := X.a1
  vw σ := σ
  y := X.y
  need := X.need
  out := X.out
  a2 σ v := (X.reply σ v).bind fun z => L.bind fun ξ => (X.opn z.2.2 ξ).map fun a => (z.1, z.2.1, ξ, a)
  tr a k := (a.1 k, X.row a.2 k)
  a3 a := X.a3 a.2
  has := has
  tab σ := (τ σ).compLeft I
  tab' σ := (τ σ).compLeft J
  pred σ v z := has σ ∧ z.2.1 = (τ σ).compLeft J v.1 ∧ ∀ k, ver σ (z.2.2.1 k, X.row z.2.2.2 k) ∧ W σ (z.2.2.1 k) = (Γ (z.2.2.1 k)).comp (τ σ)
/-- the chance that an opened column passes its path and is not the column W of the advice -/
def col (W : St → Ξ → Module.Dual F V) (has : St → Prop) (τ : St → V →ₗ[F] Y) (c : Bool) : ℝ :=
  ((X.sess gen dec L Γ ver W has τ).run c).Pr fun ω => ∃ k, ver ω.2.1 (ω.2.2.2.2.2.1 k, X.row ω.2.2.2.2.2.2 k) ∧ (X.row ω.2.2.2.2.2.2 k).1 ≠ W ω.2.1 (ω.2.2.2.2.2.1 k)
/-- the session under a true root of the table tau -/
abbrev trueRoot (τ : St → V →ₗ[F] Y) := X.sess gen dec L Γ ver (fun σ ξ => (Γ ξ).comp (τ σ)) (fun _ => True) τ
theorem rows (τ : St → V →ₗ[F] Y) : Rows (X.trueRoot gen dec L Γ ver τ) L τ Γ ver :=
  ⟨⟨rfl, fun _ _ => rfl⟩, fun _ => ⟨trivial, rfl, rfl⟩, fun _ _ _ _ => by simp [sess], fun _ _ _ => by simp [sess], fun _ _ h => by simp [sess], fun σ => X.fits σ (τ σ)⟩
/-- the columns W agree with the code of some table outside at most d' places -/
def Near (W : Ξ → Module.Dual F V) (d' : ℕ) : Prop := ∃ τ : V →ₗ[F] Y, {ξ | W ξ ≠ (Γ ξ).comp τ}.ncard ≤ d'
open Classical in
/-- a table near the columns W, if there is one -/
def decoded (W : Ξ → Module.Dual F V) (d' : ℕ) : V →ₗ[F] Y := if h : Near Γ W d' then h.choose else 0
/-- the session under a root of any columns W: the advice decodes them, if it can -/
abbrev anyRoot (W : St → Ξ → Module.Dual F V) (d' : ℕ) := X.sess gen dec L Γ ver W (fun σ => Near Γ (W σ) d') fun σ => decoded Γ (W σ) d'
variable (J) in
/-- the proximity gap for W: if no table is near, a uniform combination is seldom near a codeword -/
def Gap (W : Ξ → Module.Dual F V) (d' : ℕ) (gap : ℝ) : Prop :=
  (unif (J → V)).Pr (fun r => ¬ Near Γ W d' ∧ ∃ R : J → Y, {ξ | ¬ ∀ j, Γ ξ (R j) = W ξ (r j)}.ncard < d') ≤ gap
theorem rowsAny {W d' gap} (g : ∀ σ, Gap J Γ (W σ) d' gap) : RowsAny (X.anyRoot gen dec L Γ ver W d') L W (fun σ => decoded Γ (W σ) d') Γ ver d' gap :=
  ⟨⟨rfl, rfl, fun _ _ => rfl⟩, fun _ => ⟨rfl, rfl⟩, fun σ h => by rw [decoded, dif_pos (show Near Γ (W σ) d' from h)]; exact Exists.choose_spec (show Near Γ (W σ) d' from h), g,
    fun _ _ _ _ => by simp [sess], fun _ _ _ => by simp [sess], fun _ _ h => by simp [sess], fun σ _ => X.fits σ _⟩
/-- Lemma 3 for a true root, against any server -/
theorem exact_true {τ d κ} (sp : Spread L) (D : Dist Γ d) (dl : d ≤ Fintype.card Ξ) (h : ∀ c, X.col gen dec L Γ ver (fun σ ξ => (Γ ξ).comp (τ σ)) (fun _ => True) τ c ≤ κ) :
    (X.trueRoot gen dec L Γ ver τ).Exact ((1 - d / Fintype.card Ξ) ^ Fintype.card N + κ) := (X.rows gen dec L Γ ver τ).exact _ sp D dl h
/-- Lemma 3 for any root, against any server -/
theorem exact_any {W d d' gap κ} (sp : Spread L) (D : Dist Γ d) (dd : 2 * d' ≤ d) (dl : d' ≤ Fintype.card Ξ) (g : ∀ σ, Gap J Γ (W σ) d' gap)
    (h : ∀ c, X.col gen dec L Γ ver W (fun σ => Near Γ (W σ) d') (fun σ => decoded Γ (W σ) d') c ≤ κ) :
    (X.anyRoot gen dec L Γ ver W d').Exact (gap + (1 - d' / Fintype.card Ξ) ^ Fintype.card N + (Fintype.card F : ℝ)⁻¹ ^ Fintype.card J + κ) :=
  (X.rowsAny gen dec L Γ ver g).exact _ sp D dd dl h
/-- Theorem 1 with Lemma 3: privacy and correctness of one session from exactness, at either kind of root -/
theorem safe {W has τ ε ν} (x : (X.sess gen dec L Γ ver W has τ).Exact ν) : let P := X.sess gen dec L Γ ver W has τ
    ((∀ c, Hides gen ε (P.late.dOne c)) → Hides gen ε P.late.dTwo → P.Adv ≤ 2 * ε + √((Fintype.card F : ℝ)⁻¹ ^ Fintype.card J + 8 * ε) + 2 * ν) ∧
    (P.run true).Pr (fun ω => P.pass ω = true ∧ ¬ (has ω.2.1 ∧ P.got ω = P.want ω.2.1)) ≤ ν :=
  ⟨advA _ ⟨rfl, rfl⟩ x, Sess.true_or_abort x⟩
end Server
section Parameters
instance : Fact (Nat.Prime 61441) := ⟨by norm_num⟩
/-- a box that hides perfectly: nothing is uploaded, the secret is the mask, and dec may be any function of it -/
def idealBox (G : Type) [Fintype G] [Nonempty G] : Law (Unit × G × G) := (unif G).map fun r => ((), r, r)
/-- the same box with public parameters, drawn from pp independently of the mask -/
def publicBox (pp : Law Mg) (G : Type) [Fintype G] [Nonempty G] : Law (Mg × G × G) := pp.bind fun m => (unif G).map fun r => (m, r, r)
theorem publicBox_hides (pp : Law Mg) {G : Type} [Fintype G] [Nonempty G] (A : Mg → G → Law Bool) : Hides (publicBox pp G) 0 A := by simp [Hides, publicBox]
variable {V : Type} [AddCommGroup V] [Module (ZMod 61441) V] [Fintype V] {A0 : Type} [Fintype A0]
open Polynomial
/-- rows of 28,672 symbols, and the Reed-Solomon code on the 61,440 nonzero points -/
abbrev Row := degreeLT (ZMod 61441) 28672
def code (ξ : (ZMod 61441)ˣ) : Module.Dual (ZMod 61441) Row := (leval (ξ : ZMod 61441)).comp (degreeLT (ZMod 61441) 28672).subtype
theorem code_dist : Fintype.card (ZMod 61441)ˣ = 61440 ∧ Dist code 32769 := by
  have n : Fintype.card (ZMod 61441)ˣ = 61440 := by rw [Fintype.card_units, ZMod.card]
  have D := dist_rs (F := ZMod 61441) (Ξ := (ZMod 61441)ˣ) ⟨Units.val, Units.val_injective⟩ 28672
  rw [n] at D; exact ⟨n, D⟩
instance : Nonempty (Fin 92 ↪ (ZMod 61441)ˣ) := Function.Embedding.nonempty_of_card_le (by rw [code_dist.1]; simp)
/-- 92 places: independent ones, or distinct ones as the prototype draws them -/
def places : Bool → Law (Fin 92 → (ZMod 61441)ˣ)
  | false => unif _
  | true => distinct _ _
theorem places_spread : ∀ b, Spread (places b)
  | false => miss
  | true => miss_distinct
variable (pp : Law Mg) (b : Bool)
open Classical in
/-- The prototype's 1,024 MiB read under a true root: p = 61,441, J = 5, 92 columns. Any server, table, need, decryption and path test; an ideal box. -/
theorem at_parameters (X : Server (ZMod 61441) I (Fin 5) V Row (ZMod 61441)ˣ (Fin 92) Mg C St A0 A Pf O) (dec ver τ) {κ}
    (h : ∀ c, X.col (publicBox pp _) dec (places b) code ver (fun σ ξ => (code ξ).comp (τ σ)) (fun _ => True) τ c ≤ κ) :
    (X.trueRoot (publicBox pp _) dec (places b) code ver τ).Adv ≤ 1 / 2 ^ 39 + 2 * κ := by
  have a := (X.safe _ _ _ _ _ (ε := 0) (X.exact_true _ _ _ _ _ (places_spread b) code_dist.2 (by rw [code_dist.1]; omega) h)).1 (fun _ => publicBox_hides _ _) (publicBox_hides _ _)
  rw [code_dist.1, ZMod.card, Fintype.card_fin, Fintype.card_fin] at a
  have b : √(((61441 : ℕ) : ℝ)⁻¹ ^ 5 + 8 * 0) ≤ 3 / 2 ^ 41 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have c : (1 - ((32769 : ℕ) : ℝ) / ((61440 : ℕ) : ℝ)) ^ 92 ≤ 1 / 2 ^ 92 := by rw [← one_pow 92, ← div_pow]; gcongr <;> norm_num
  have d : (1 : ℝ) / 2 ^ 92 ≤ 1 / 2 ^ 42 := by norm_num
  linarith
open Classical in
/-- With a path test that accepts only the true column there is no collision term, so the hypothesis can be met. -/
theorem at_parameters_ideal (X : Server (ZMod 61441) I (Fin 5) V Row (ZMod 61441)ˣ (Fin 92) Mg C St A0 A Pf O) (dec) (τ : St → V →ₗ[ZMod 61441] Row) :
    (X.trueRoot (publicBox pp _) dec (places b) code (fun σ t => t.2.1 = (code t.1).comp (τ σ)) τ).Adv ≤ 1 / 2 ^ 39 :=
  (at_parameters pp b X dec _ τ (κ := 0) fun _ => E_le _ fun _ => (ind_neg fun ⟨_, a, b⟩ => b a).le).trans_eq (by ring)
open Classical in
/-- The same read under a root of any columns W, decoded to 16,384 errors, given the proximity gap 61,440 / p^J. -/
theorem at_parameters_any (X : Server (ZMod 61441) I (Fin 5) V Row (ZMod 61441)ˣ (Fin 92) Mg C St A0 A Pf O) (dec ver W) {κ}
    (g : ∀ σ, Server.Gap (Fin 5) code (W σ) 16384 (61440 / 61441 ^ 5))
    (h : ∀ c, X.col (publicBox pp _) dec (places b) code ver W (fun σ => Server.Near code (W σ) 16384) (fun σ => Server.decoded code (W σ) 16384) c ≤ κ) :
    (X.anyRoot (publicBox pp _) dec (places b) code ver W 16384).Adv ≤ 3 / 2 ^ 40 + 2 * κ := by
  have a := (X.safe _ _ _ _ _ (ε := 0) (X.exact_any _ _ _ _ _ (places_spread b) code_dist.2 (by omega) (by rw [code_dist.1]; omega) g h)).1 (fun _ => publicBox_hides _ _) (publicBox_hides _ _)
  rw [code_dist.1, ZMod.card, Fintype.card_fin, Fintype.card_fin] at a
  have b : √(((61441 : ℕ) : ℝ)⁻¹ ^ 5 + 8 * 0) ≤ 3 / 2 ^ 41 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have c : (61440 / 61441 ^ 5 : ℝ) + (1 - ((16384 : ℕ) : ℝ) / ((61440 : ℕ) : ℝ)) ^ 92 + ((61441 : ℕ) : ℝ)⁻¹ ^ 5 ≤ 1 / 2 ^ 41 := by norm_num
  linarith
open Classical in
/-- The honest server for the query f, with a table that depends on the public parameters. The box decrypts the function of the mask that the server names. -/
def honest (τ : Mg → V →ₗ[ZMod 61441] Row) (f : I → V) :
    Server (ZMod 61441) I (Fin 5) V Row (ZMod 61441)ˣ (Fin 92) Mg ((I → V) → I → Row) Mg Mg (Mg × (Fin 92 → (ZMod 61441)ˣ)) Unit (I → Row) :=
  ⟨.pure, fun m => (τ m).compLeft I, fun _ => ⟨f, ⊥⟩, fun _ => id, fun _ _ g m => by rw [(Submodule.mem_bot _).1 m, add_zero],
    fun m v => .pure ((τ m).compLeft I v.2, (τ m).compLeft _ v.1, m), fun m ξ => .pure (m, ξ), fun a k => ((code (a.2 k)).comp (τ a.1), ()), fun _ o => .pure o.isSome⟩
open Classical in
/-- The client never refuses it. -/
theorem honest_passes (τ : Mg → V →ₗ[ZMod 61441] Row) (f : I → V) (c) :
    ((honest τ f).trueRoot (publicBox pp _) (fun s y => y s) (places b) code (fun m t => t.2.1 = (code t.1).comp (τ m)) τ).abort c = 0 := by
  simp only [Sess.abort, Pr, Sess.run, E_bind, E_map]
  simp [Server.sess, honest, publicBox, Sess.pass, Sess.R, Sess.rb, add_comm, ind]
end Parameters
end MaskShift
#print axioms MaskShift.Server.exact_true
#print axioms MaskShift.Server.exact_any
#print axioms MaskShift.Server.safe
#print axioms MaskShift.at_parameters
#print axioms MaskShift.at_parameters_ideal
#print axioms MaskShift.at_parameters_any
#print axioms MaskShift.honest_passes
