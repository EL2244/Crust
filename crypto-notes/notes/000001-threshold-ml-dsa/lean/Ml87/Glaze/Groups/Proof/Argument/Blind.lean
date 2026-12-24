import Ml87.Glaze.Centred.Game.Proof.Argument.Run
import Ml87.Glaze.Groups.Proof.Argument.BlindColumns
-- A copy of `Ml87.Glaze.Joined.Proof.Argument.Blind` for keys on small groups.
/-! # The secrets of a block, and zero knowledge of one proof -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (mean_bijective given_holds far_zero fixed_seq)
namespace Blinding
variable {Γ : Setting} {κ : Kind}

/-! ## Closed leaves -/
theorem shift_keep (P) (A δ) (φ : Sealed κ → ℝ≥0∞) : mean (sealing P) (fun z => φ (shift A δ z)) = mean (sealing P) φ := by
  rw [mean_sealing, mean_sealing]
  let d : Cols κ := fun g r => if g = 0 then δ r * A.eval 1 else 0
  have off (c : Cols κ) (g) (h : g ≠ 0) : (c + d) g = c g := shift_col A δ ⟨c, 0, 0⟩ h
  refine Eq.trans (mean_congr _ fun c _ => ?_) (given_keep (τ := (· + d)) (mean_unif_equiv (Equiv.addRight d))
    (fun c => ⟨fair_blind fun g h => (off c g h).symm, fair_blind (off c)⟩) _)
  exact mean_unif_equiv (Equiv.addRight _) fun m => mean (Common.unif _) fun t => φ ⟨c + d, m, t⟩
/-- Take an event that each shift keeps if it leaves the points `e` and the positions `G` alone. Given the event, a leaf outside `G` takes a given value with a small chance. -/
theorem closed_rare (P) {E : Sealed κ → Prop} {e : Fin 5 → Score} (inj : Injective e) (ne : ∀ i, e i ≠ 0) {G : Finset (Fin 16384)} (hG : #G ≤ 21)
    (hE : ∀ A δ z, Thin κ A → (∀ p ∈ G, A.eval (pointAt p) = 0) → (∀ i, ∑ r, e i ^ r.val * δ r = 0) → E z → E (shift A δ z)) {p} (hp : p ∉ G) (γ t v) :
    mean (given (sealing P) E) (fun z => ind ((remask z γ t).at p = v)) ≤ 2⁻¹ ^ 700 := by
  obtain ⟨A, thin, zero, one⟩ := thin_exists κ hG hp
  choose δ null low using tall_kernel inj ne
  refine (rare_of_keep (fun h => shift A (δ h)) (fun h => given_keep (shift_keep P A _) fun z => ⟨fun c => ?_, hE A _ z thin zero (null h)⟩) fun z h h' c c' => ?_).trans ?_
  · rw [← shift_back A (δ h) z]
    exact hE A _ _ thin zero (fun i => by simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, null h i, neg_zero]) c
  · funext r
    have : ((shift A (δ h) z).at p).1 0 (r.castLE (by norm_num)) = ((shift A (δ h') z).at p).1 0 (r.castLE (by norm_num)) :=
      (congrArg (fun x : Cellar κ => x.1 0 (r.castLE (by norm_num))) (c.trans c'.symm) :)
    simpa only [shift_at thin, if_true, one, mul_one, low, add_right_inj] using this
  · rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_score, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
    exact_mod_cast (by decide +kernel : 2 ^ 700 ≤ prime ^ 17)
theorem given_true {α : Type} (p : PMF α) : given p (fun _ => True) = p := ext_mean fun φ => by
  have := mul_mean_given p (fun _ => True) φ
  rw [← mean_ind, ind_true, mean_const, one_mul] at this
  exact this.trans (mean_congr p fun _ _ => if_pos trivial)

/-! ## One proof under fixed oracles -/
/-- The counter at which the work ends. -/
def counter {W : ℕ} {β : Type} (ask : ℕ → Fin (W + 1) × β) : ℕ → ℕ → ℕ
  | 0, n => n
  | tries + 1, n => if (ask n).1 = 0 then n else counter ask tries (n + 1)
variable (g : (z : Ora₃ Γ) → z.Ans)
theorem fixed_grind {W : ℕ} {α β : Type} {ask : ℕ → Code₃ Γ (Fin (W + 1) × β)} (a : ℕ → Fin (W + 1) × β) (h : ∀ n, fixed g (ask n) = .pure (a n)) (tries n)
    (k : ℕ × β → Code₃ Γ α) : fixed g (grind ask tries n >>= k) = fixed g (k (counter a tries n, (a (counter a tries n)).2)) := by
  induction tries generalizing n with
  | zero => rw [grind, fixed_seq, Glaze.Game.Argument.fixed_map, h, PMF.pure_map, PMF.pure_bind]; rfl
  | succ tries ih =>
    rw [grind, bind_assoc, fixed_seq, h, PMF.pure_bind, counter]
    split_ifs
    exacts [rfl, ih _]
theorem fixed_ask {α : Type} (z : Ora₃ Γ) (k : z.Ans → Code₃ Γ α) : fixed g (ora₃ z >>= k) = fixed g (k (g z)) := rfl
variable (t : Start Γ κ) (tree : HashTree Seed)
/-- The counter of the points, the points, the counter of the positions and the positions. -/
def first (q : Quotients) : ℕ := counter (fun n => g (.points κ t q n)) (2 ^ 24) 0
def pointsOf (q : Quotients) : Fin 5 → Score := (g (.points κ t q (first g t q))).2
def second (q : Quotients) (v : Values κ) : ℕ := counter (fun n => g (.finish κ t q (first g t q) v n)) (2 ^ 24) 0
def placesOf (q : Quotients) (v : Values κ) : Finset (Fin 16384) := (g (.finish κ t q (first g t q) v (second g t q v))).2
/-- The proof with the quotients `q`, the values `v` and the entries `a`. -/
def ending (q : Quotients) (v : Values κ) (a : Fin 16384 → Top κ) : Proof κ :=
  ⟨t.root, t.test, q, first g t q, v, second g t q v, fun p => if p ∈ placesOf g t q v then some (a p, tree.path 14 p) else none⟩
theorem ending_congr (q v) {a a' : Fin 16384 → Top κ} (h : ∀ p ∈ placesOf g t q v, a p = a' p) : ending g t tree q v a = ending g t tree q v a' :=
  congrArg (Proof.mk _ _ _ _ _ _) (funext fun p => by split_ifs with c; exacts [by rw [h p c], rfl])
/-- The values of the honest prover at the points `e`, and its proof. -/
def valuesAt (e : Fin 5 → Score) (z : Sealed κ) : Values κ := (fun i c => (poly (z.col c)).eval (e i), fun i k u => ∑ r, e i ^ r.val * z.more u k r)
def proofOf (z : Sealed κ) : Proof κ :=
  let q := quotients Γ t.said (g (.mix κ t)) z.col
  ending g t tree q (valuesAt (pointsOf g t q) z) fun p k r => (z.at p).1 k (r.castLE (by norm_num))
theorem grind_points {α : Type} (q) (k : ℕ × (Fin 5 → Score) → Code₃ Γ α) :
    fixed g (grind (fun n => ora₃ (.points κ t q n)) (2 ^ 24) 0 >>= k) = fixed g (k (first g t q, pointsOf g t q)) := fixed_grind g _ (fun _ => rfl) ..
theorem grind_places {α : Type} (q v) (k : ℕ × Finset (Fin 16384) → Code₃ Γ α) :
    fixed g (grind (fun n => ora₃ (.finish κ t q (first g t q) v n)) (2 ^ 24) 0 >>= k) = fixed g (k (second g t q v, placesOf g t q v)) := fixed_grind g _ (fun _ => rfl) ..
theorem fixed_prove (z : Sealed κ) (f : Front κ) (b : Name Γ) (s) : fixed g (z.prove f b s) = .pure (proofOf g ⟨b, f.tree.top, f.test, s⟩ f.tree z) := by
  rw [Sealed.prove, fixed_ask, grind_points]
  exact grind_places ..
theorem mean_draw {α β : Type} (l : PMF α) (k : α → Code₃ Γ β) (φ : β → ℝ≥0∞) : mean (fixed g (sample l >>= k)) φ = mean l fun a => mean (fixed g (k a)) φ := mean_bind ..
theorem mean_bare (f : Front κ) (b : Name Γ) (s) (φ : Proof κ → ℝ≥0∞) : let t : Start Γ κ := ⟨b, f.tree.top, f.test, s⟩
    mean (fixed g (bare f b s)) φ = mean (Common.unif Quotients) fun q => mean (Common.unif (Fin 5 → Fin κ.cols → Score)) fun u =>
      mean (Common.unif (Fin 5 → Fin κ.layers → Fin 21 → Score)) fun v₂ => mean (Common.unif (Fin 16384 → Top κ)) fun a =>
        φ (ending g t f.tree q (fun i => solved Γ s (g (.mix κ t)) q (pointsOf g t q i) (u i), v₂) a) := by
  intro t
  rw [bare, fixed_ask, mean_draw]
  refine mean_congr _ fun q _ => ?_
  rw [grind_points]
  dsimp only
  rw [mean_draw, mean_unif_prod]
  refine mean_congr _ fun u _ => mean_congr _ fun v₂ _ => ?_
  rw [grind_places]
  dsimp only
  rw [mean_draw]
  exact mean_congr _ fun a _ => mean_pure ..
/-- A shift that leaves the points and positions of a proof alone keeps the proof. -/
theorem proofOf_shift {A δ} (z : Sealed κ) (thin : Thin κ A) (zero : ∀ p ∈ placesOf g t (proofOf g t tree z).q (proofOf g t tree z).v, A.eval (pointAt p) = 0)
    (null : ∀ i, ∑ r, pointsOf g t (proofOf g t tree z).q i ^ r.val * δ r = 0) : proofOf g t tree (shift A δ z) = proofOf g t tree z := by
  have ne {c : Fin κ.cols} (hc : 0 < c.val) : c ≠ 0 := fun e => by simp [e] at hc
  have hq : quotients Γ t.said (g (.mix κ t)) (shift A δ z).col = quotients Γ t.said (g (.mix κ t)) z.col := funext fun j => by
    rw [quotients, quotients, maskOf_congr (v' := fun c => poly (z.col c)) X j fun c hc => congrArg poly (shift_col A δ z (ne (by rw [maskCol_val j hc]; omega)))]
    simp only [fun r => shift_col A δ z (ne (c := rowCol r) (by rw [rowCol_val]; omega))]
  have hv {e : Fin 5 → Score} (null : ∀ i, ∑ r, e i ^ r.val * δ r = 0) : valuesAt e (shift A δ z) = valuesAt e z := by
    have gone (i) (c : Prop) [Decidable c] (x : Score) : ∑ r, e i ^ r.val * (if c then δ r * x else 0) = 0 := by
      split_ifs
      · simp only [← mul_assoc, ← sum_mul, null i, zero_mul]
      · simp only [mul_zero, sum_const_zero]
    refine Prod.ext (funext fun i => funext fun c => ?_) (funext fun i => funext fun k => funext fun u => ?_) <;>
      simp only [valuesAt, shift, poly_eval, Pi.add_apply, mul_add, sum_add_distrib, gone, add_zero]
  rw [proofOf, hq, hv (e := pointsOf g t (quotients Γ t.said (g (.mix κ t)) z.col)) null]
  exact ending_congr _ _ _ _ _ fun p hp => funext fun k => funext fun r => by rw [shift_at thin, zero p hp, mul_zero, ite_self, add_zero]
variable (hg : ∀ z, g z ∈ z.law.support)
include hg
theorem points_apart (q n) : Injective (g (.points κ t q n)).2 ∧ ∀ i, 2 ^ 20 ≤ ((g (.points κ t q n)).2 i).val :=
  given_holds (P := fun e : Fin 256 × (Fin 5 → Score) => Injective e.2 ∧ ∀ i, 2 ^ 20 ≤ (e.2 i).val) ⟨(0, fun i => ((2 ^ 20 + i.val : ℕ) : Score)), by decide⟩ (hg (.points κ t q n))
theorem places_card (q v) : #(placesOf g t q v) ≤ 21 := (finish_card (hg (.finish κ t q _ v _))).le
/-- The honest proof has the distribution of the simulated one. -/
theorem proof_law (f : Front κ) (b : Name Γ) (s) {w} (solves : Solves Γ s (w + offset s)) :
    (sealing (· = w)).map (proofOf g ⟨b, f.tree.top, f.test, s⟩ f.tree) = fixed g (bare f b s) := ext_mean fun φ => by
  rw [mean_bare, mean_map, mean_sealing]
  set t : Start Γ κ := ⟨b, f.tree.top, f.test, s⟩
  refine Eq.trans (mean_congr _ fun col _ => ?_) (columns (g (.mix κ t)) solves (pointsOf g t) (fun q => points_apart g t hg q _) fun q v₁ =>
    mean (Common.unif _) fun v₂ => mean (Common.unif _) fun a => φ (ending g t f.tree q (v₁, v₂) a))
  generalize hq : quotients Γ s (g (.mix κ t)) col = q
  have apart := points_apart g t hg q (first g t q)
  have := mean_bijective (split_more apart.1 (fun i => far_zero (apart.2 i)) 21 κ.layers) fun y =>
    φ (ending g t f.tree q (fun i c => (poly (col c)).eval (pointsOf g t q i), y.1) (topsOf col y.2))
  rw [mean_unif_prod] at this
  refine Eq.trans (mean_congr _ fun more _ => ?_) (this.trans (mean_congr _ fun v₂ _ => mean_tops col (places_card g t hg q _)
    (fun a => φ (ending g t f.tree q (fun i c => (poly (col c)).eval (pointsOf g t q i), v₂) a)) fun a a' h => congrArg φ (ending_congr g t f.tree _ _ h)))
  subst hq
  refine Eq.trans (mean_congr _ fun _ _ => ?_) (mean_const ..)
  rfl
end Blinding
open Blinding

theorem seals : Seals := fun κ P h => by
  refine ⟨ext_mean fun φ => ?_, fun z hz => ?_, fun γ => ⟨ext_mean fun φ => ?_, fun t p v => ?_⟩⟩
  · rw [mean_bind, mean_sealing, mean_fair h]
    refine mean_congr _ fun w _ => ?_
    rw [mean_sealing, mean_fair (P := (· = w)) ⟨w, rfl⟩]
    exact ((mean_congr _ fun w' hw => by rw [given_holds (P := (· = w)) ⟨w, rfl⟩ hw]).trans (mean_const ..)).symm
  · by_contra bad
    have := (mean_ind_eq_zero (sealing P) fun z => ¬ Fair P z.col).1 (by
      rw [mean_sealing]
      simp only [mean_const]
      exact (mean_ind_eq_zero ..).2 fun c hc => not_not.2 (given_holds (fair_exists h) hc)) z hz
    exact this bad
  · simp only [mean_map, mean_bind]
    exact test_first P γ fun z t => φ (z, t)
  · have := closed_rare P (E := fun _ => True) (node_inj 5 (by norm_num)) (by decide) (G := ∅) (by simp) (fun _ _ _ _ _ _ _ => trivial) (notMem_empty p) γ t v
    rwa [given_true] at this

theorem blind : Blind := fun Γ κ g b f s w hg solves => by
  set t : Start Γ κ := ⟨b, f.tree.top, f.test, s⟩
  set γ := g (.degree κ b f.tree.top)
  refine ⟨fun π => (given (sealing (· = w)) (proofOf g t f.tree · = π)).map (remask · γ f.test), ?_, ?_⟩
  · refine ext_mean fun φ => ?_
    have := congrArg (mean · fun x => φ (x.1, remask x.2 γ f.test)) (map_given (sealing (· = w)) (proofOf g t f.tree))
    simp only [← proof_law g hg f b s solves, sealedBy, fixed_prove, mean_bind, mean_map, mean_pure] at this ⊢
    exact this
  rw [← proof_law g hg f b s solves]
  rintro _ h
  obtain ⟨z₀, h₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have apart := points_apart g t hg (proofOf g t f.tree z₀).q (proofOf g t f.tree z₀).n
  have ne (i) := far_zero (apart.2 i)
  refine ⟨fun z hz p y shown => ?_, fun p closed v => ?_⟩
  · obtain ⟨z, hz', rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    have same := given_passes (test := (proofOf g t f.tree · = proofOf g t f.tree z₀)) (event_ne_zero_iff.2 ⟨z₀, rfl, h₀⟩) hz'
    rw [← same] at shown apart ne ⊢
    obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 shown
    exact (leafValues_true z γ f.test apart.1 ne p).symm
  · rw [mean_map]
    refine closed_rare _ apart.1 ne (places_card g t hg (proofOf g t f.tree z₀).q (proofOf g t f.tree z₀).v) (fun A δ z thin zero null same => ?_)
      (fun hp => Option.some_ne_none _ ((if_pos hp).symm.trans closed)) ..
    rw [← same] at zero null ⊢
    exact proofOf_shift g t f.tree z thin zero null

end Glaze.Game.Joined.Argument
