import Aggregate.Flat3.Proof.OpenSound
import Aggregate.Inner.Proof.Opening.Main
import Aggregate.Registered.Statement.Opening
open Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Compressed

/-! # The registered form's opening is sound -/

noncomputable section
namespace Aggregate.Registered
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.WordReading
open Aggregate.Flat3 (Word' bind doomed_bind check_bind ground_bind pass_le chance_miss aff_rowsTerm' boundaries_sound)

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E]
attribute [local irreducible] chance
variable {S : Type} {R : S → Prop} {κ : ℚ}

theorem bind_assoc' {A B C : Type} (f : A → Prot B) (g : B → Prot C) :
    ∀ p : Prot A, (p.bind f).bind g = p.bind fun a => (f a).bind g
  | .done none => rfl
  | .done (some _) => rfl
  | .send M k => congrArg (Prot.send M) (funext fun m => bind_assoc' f g (k m))
  | .chal C μ k => congrArg (Prot.chal C μ) (funext fun c => bind_assoc' f g (k c))

omit [CharP E 2] in
/-- Only the last round draws the element beside its own. -/
theorem doomed_then (hκ : 0 ≤ κ) (low : ℕ) {k : (E × (ℕ → E)) × E → Prot S} : ∀ (m : ℕ) (h : E) (pt : ℕ → E) (x : E),
    Doomed (ENNReal.ofReal κ) R (Open.rounds low (m + 1) h pt x fun h pt x => k ((h, pt), x)) ↔
      Doomed (ENNReal.ofReal κ) R ((bindThen low m h pt).bind k)
  | 0, _, _, _ => Iff.rfl
  | m + 1, h, pt, _ => forall_congr' fun c => by
    show Pr (PMF.uniformOfFintype (E × E)) {d | ¬ Doomed _ R (Open.rounds low (m + 1) _ _ _ _)} ≤ _ ↔
      Pr (PMF.uniformOfFintype E) {y | ¬ Doomed _ R ((bindThen low m _ _).bind k)} ≤ _
    simp only [doomed_then hκ low m]
    rw [Pr_uniform_eq_chance, Pr_uniform_eq_chance, ← chance_fst (B := E) (A := E)]
    rfl

/-- What the column rounds leave. -/
def leftBy (t : Table) (ids : Finset ℕ) (pr pc : ℕ → E) (ch : E × E) (h : E) (pt : ℕ → E) : Word' E :=
  ⟨h, fun r => ringWeight (t.code.n + t.kappa) ch (Open.mix t.code.n pr fun b => pc (b - t.code.n)) (Open.mix t.code.n r pt),
    fun row => ∑ col ∈ ids, eqv t.kappa (drop t.code.n pt) col * row col, t.code⟩

/-- No table of the word's list meets its claim. -/
abbrev Lost (cm : ℕ → K) (A : Word' E) (word : ℕ → ℕ → E) : Prop :=
  Dead (Open.pts E cm) A.code 0 (fun x _ => A.fold (word x)) A.h A.w

theorem switched_doomed {cm : ℕ → K} (hcm : Cantor cm) (β : Module.Basis (Fin 64) (ZMod 2) K) (t : Table)
    (hc : Code.Ok { t.code with queries := 0 }) {ids : Finset ℕ} (hids : ids ⊆ range (2 ^ t.kappa)) (hk1 : 1 ≤ t.kappa)
    {f : Tab K} {word : ℕ → ℕ → E} (hw : ∀ x, ∀ j ∈ ids, word x j = algebraMap K E (f x j)) (pr pc : ℕ → E)
    (sl : Fin 64 → E) {k : Word' E × E → Prot S} {ε : ℚ} (hε : 0 ≤ ε)
    (h1 : ((2 ^ 32 + 2 ^ 31) * t.code.L : ℕ) / (Fintype.card E : ℚ) ≤ κ) (h2 : t.code.fold (Fintype.card E) + ε ≤ κ)
    (hsl : ∀ a ∈ Inner.listAt cm t.group ids f, sl ≠ slices β t.code.n t.kappa pr pc a)
    (hk : ∀ A : Word' E, A.code = t.code → AffOn (Set.Iio A.code.n) A.w → Lost cm A word →
      chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k (A, x))} ≤ ε) :
    Doomed (ENNReal.ofReal κ) R ((switched β t ids pr pc sl).bind k) := by
  have hκ : 0 ≤ κ := (add_nonneg (fold_nonneg _ _) hε).trans h2
  have hB := chance_family (Inner.listAt cm t.group ids f) (listAt_encard hcm t.group 0 t.code.mp hc ids f)
    (fun a => {ch : E × E | ringClaim β ch sl = ringClaim β ch (slices β t.code.n t.kappa pr pc a)})
    (p := (2 ^ 32 + 2 ^ 31 : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun a ha => ring_parts β (hsl a ha)
  refine doomed_draw_of _ (hB.trans (le_trans (le_of_eq ?_) h1)) fun ch hch => ?_
  · show (t.code.L : ℚ) * _ = _
    push_cast; ring
  have aw := aff_ringWeight (t.code.n + t.kappa) ch (Open.mix t.code.n pr fun b => pc (b - t.code.n))
  show Doomed _ _ ((Prot.bind _ _).bind k)
  rw [bind_assoc']
  refine (doomed_then hκ _ _ _ _ 0).1 ?_
  rw [Nat.sub_add_cancel hk1]
  refine (rounds_fold hcm hc aw hε h2 t.kappa (wordE E ids f) _ 0 ?_ fun h' pt' _ hD => ?_).2 hk1 0
  · intro T hT e
    obtain ⟨a, ha, rfl⟩ := inL_group hcm t.group 0 t.code.mp hc hids f T hT
    refine hch ⟨a, ha, ?_⟩
    have e' : Open.val (t.code.n + t.kappa) (fun r => ringWeight (t.code.n + t.kappa) ch
        (Open.mix t.code.n pr fun b => pc (b - t.code.n)) (Open.mix (t.code.n + t.kappa) r 0))
        (flat E t.code.n t.kappa a) = ringClaim β ch sl := e
    rw [val_mix aw, ← ringClaim_slices] at e'
    exact e'.symm
  · refine hk (leftBy t ids pr pc ch h' pt') rfl (aff_mix aw _ pt') fun T hT =>
      hD T (inL_congr (F := fun x _ => ∑ col ∈ ids, eqv t.kappa (drop t.code.n pt') col * word x col) (fun x j _ => ?_) hT)
    exact (sum_congr rfl fun col hcol => by rw [hw x col hcol]).trans (ext_wordE hids f x _).symm

theorem switched_free (β : Module.Basis (Fin 64) (ZMod 2) K) (t : Table) (ids : Finset ℕ) (hk1 : 1 ≤ t.kappa)
    (pr pc : ℕ → E) (sl : Fin 64 → E) {k : Word' E × E → Prot S} {ε : ℚ} (hε : 0 ≤ ε) (hκ : ε ≤ κ)
    (hk : ∀ A : Word' E, A.code = t.code → AffOn (Set.Iio A.code.n) A.w →
      chance {x | ¬ Doomed (ENNReal.ofReal κ) R (k (A, x))} ≤ ε) :
    Doomed (ENNReal.ofReal κ) R ((switched β t ids pr pc sl).bind k) := by
  refine Open.all_draw (hε.trans hκ) fun ch => ?_
  show Doomed _ _ ((Prot.bind _ _).bind k)
  rw [bind_assoc']
  refine (doomed_then (hε.trans hκ) _ _ _ _ 0).1 ?_
  rw [Nat.sub_add_cancel hk1]
  exact (rounds_free _ hε hκ (fun h' pt' => hk (leftBy t ids pr pc ch h' pt') rfl (aff_mix (aff_ringWeight _ ch _) _ pt')) t.kappa _ 0).2 hk1 0

/-! ## The join -/

theorem aff_pad (m n : ℕ) : AffOn (Set.Ico m n) fun r : ℕ → E => ∏ b ∈ Ico m n, (1 + r b) := by
  induction n with
  | zero => simpa using AffOn.const (Set.Ico m 0) (1 : E)
  | succ n ih =>
    by_cases h : m ≤ n
    · simp only [prod_Ico_succ_top h]
      refine (ih.mul ((AffOn.const {n} 1).add (AffOn.coord n)) (by simp)).mono fun b hb => ?_
      simp only [Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff] at hb ⊢; omega
    · simpa [Ico_eq_empty_of_le (show n + 1 ≤ m by omega)] using AffOn.const (Set.Ico m (n + 1)) (1 : E)

theorem aff_padded {m n : ℕ} (h : m ≤ n) {w : (ℕ → E) → E} (hw : AffOn (Set.Iio m) w) :
    AffOn (Set.Iio n) fun r => (∏ b ∈ Ico m n, (1 + r b)) * w r :=
  ((aff_pad m n).mul hw (Set.disjoint_left.2 fun b h1 h2 => by simp only [Set.mem_Ico, Set.mem_Iio] at h1 h2; omega)).mono
    fun b hb => by simp only [Set.mem_union, Set.mem_Ico, Set.mem_Iio] at hb ⊢; omega

theorem val_padded {m : ℕ} {w : (ℕ → E) → E} (hw : AffOn (Set.Iio m) w) (T : ℕ → E) : ∀ n, m ≤ n →
    Open.val n (fun r => (∏ b ∈ Ico m n, (1 + r b)) * w r) T = Open.val m w T := by
  refine Nat.le_induction (by simp) fun n hn ih => ?_
  have := val_join (aff_padded hn hw) (AffOn.const (Set.Iio n) 0) T
  rw [ih, show Open.val n (fun _ => (0 : E)) (fun u => T (u + 2 ^ n)) = 0 by simp [Open.val], add_zero] at this
  rw [← this]
  congr 1
  funext r
  rw [prod_Ico_succ_top hn]; ring

variable {cm : ℕ → K} {A G : Word' E} (hn : G.code.n ≤ A.code.n) (hA : AffOn (Set.Iio A.code.n) A.w)
  (hG : AffOn (Set.Iio G.code.n) G.w) (zj zd : E) (d : Places A.code G.code × E)
include hn hA hG

theorem aff_joined : AffOn (Set.Iio (A.code.n + 1)) (joinedWeight cm A G zj zd d) := by
  have a := hA.add ((aff_rowsTerm' cm A.code.n _ (fun q => d.1.1 q) d.2).const_mul (d.2 ^ G.code.queries))
  have b := aff_padded hn ((hG.const_mul zj).add (aff_rowsTerm' cm G.code.n _ (fun q => d.1.2 q) d.2))
  have sub : ({A.code.n} ∪ Set.Iio A.code.n : Set ℕ) ⊆ Set.Iio (A.code.n + 1) := fun b hb => by
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff] at hb ⊢; omega
  exact (((((AffOn.const {A.code.n} 1).add (AffOn.coord _)).mul a (by simp)).mono sub).add
    (((AffOn.coord _).mul b (by simp)).mono sub)).add (aff_oodTerm _ _ _)

/-- The gap of a table after the queries to both words. -/
theorem gap_joined (hcm : Cantor cm) (dA : A.code.n + A.code.rate ≤ 32) (dG : G.code.n + G.code.rate ≤ 32)
    (a g : ℕ → ℕ → E) (vd : E) (T : ℕ → E) :
    Open.val (A.code.n + 1) (joinedWeight cm A G zj zd d) T + (A.h + zj * G.h + d.2 * vd +
      (d.2 ^ G.code.queries * Flat3.rowsClaim _ A.fold (fun q => a (d.1.1 q)) d.2 +
        Flat3.rowsClaim _ G.fold (fun q => g (d.1.2 q)) d.2)) =
    (Open.val A.code.n A.w T + zj * Open.val G.code.n G.w (fun u => T (u + 2 ^ A.code.n)) + (A.h + zj * G.h)) +
      (d.2 ^ G.code.queries * ∑ i : Fin A.code.queries, d.2 ^ (A.code.queries + 1 - i) *
        (enc A.code.n T (Open.pts E cm (d.1.1 i)) + A.fold (a (d.1.1 i))) +
      ∑ i : Fin G.code.queries, d.2 ^ (G.code.queries + 1 - i) *
        (enc G.code.n (fun u => T (u + 2 ^ A.code.n)) (Open.pts E cm (d.1.2 i)) + G.fold (g (d.1.2 i)))) +
      d.2 * (Open.val (A.code.n + 1) (oodTerm (A.code.n + 1) zd 1) T + vd) := by
  have x := hA.add ((aff_rowsTerm' cm A.code.n _ (fun q => d.1.1 q) d.2).const_mul (d.2 ^ G.code.queries))
  have y := (hG.const_mul zj).add (aff_rowsTerm' cm G.code.n _ (fun q => d.1.2 q) d.2)
  have e1 := Flat3.gap_form hcm A.code _ dA 0 A.fold a 0 T d.1.1 d.2
  have e2 := Flat3.gap_form hcm G.code _ dG 0 G.fold g 0 (fun u => T (u + 2 ^ A.code.n)) d.1.2 d.2
  simp only [Pi.zero_apply, zero_add, show ∀ n (H : ℕ → E), Open.val n 0 H = 0 from fun _ _ => by simp [Open.val]] at e1 e2
  unfold joinedWeight
  rw [val_add, val_join x (aff_padded hn y), val_padded y _ _ hn, val_add, val_add, val_smul, val_smul, val_ood, ← e1, ← e2]
  ring

omit hA hG hn in
theorem agree_lt {c : Code} {y : ℕ → E} {T : ℕ → E} (h : ¬ InL (Open.pts E cm) c 0 (fun x _ => y x) (trunc c.n T)) :
    Set.ncard {x : Fin (2 ^ (c.n + c.rate)) | enc c.n T (Open.pts E cm x) = y x} < c.agree := by
  by_contra hn
  refine h ⟨fun u hu => if_neg (by simpa using hu), (not_lt.1 hn).trans (le_of_eq ?_)⟩
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, pow_zero, Nat.lt_one_iff, forall_eq, Nat.mul_zero, Nat.add_zero]
  exact Eq.congr_left (sum_congr rfl fun u hu => by simp only [trunc, if_pos (mem_range.1 hu)])

theorem joined_sound (hcm : Cantor cm) {i₀ i₁ j : ℕ} (h₀ : i₀ ≠ j) (h₁ : i₁ ≠ j) {g gs lv rest} {ws : ℕ → ℕ → ℕ → E}
    (dA : A.code.n + A.code.rate ≤ 32) (dG : G.code.n + G.code.rate ≤ 32) (hg : g ≤ 56) (hf1 : 1 ≤ lv.fold)
    (hf2 : lv.fold ≤ A.code.n + 1) (hc' : Code.Ok { lv.code (A.code.n + 1) with queries := 0 })
    (hzd : ((lv.code (A.code.n + 1)).L ^ 2 * 2 ^ A.code.n : ℕ) / (Fintype.card E : ℚ) ≤ κ)
    (hql : (max A.code.miss G.code.miss + ((lv.code (A.code.n + 1)).L * (A.code.queries + G.code.queries + 1) : ℕ) /
      (Fintype.card E : ℚ)) / 2 ^ g ≤ κ) (hfold : (lv.code (A.code.n + 1)).fold (Fintype.card E) ≤ κ)
    (hnext : Flat3.BoundariesOk (Fintype.card E) κ gs rest (lv.code (A.code.n + 1)))
    (hP : Pair cm ⟨A.h, A.w, fun x => A.fold (ws i₀ x), A.code⟩ ⟨G.h, G.w, fun x => G.fold (ws i₁ x), G.code⟩ zj) :
    Doomed (ENNReal.ofReal κ) (fun _ => True) ((joined cm i₀ i₁ j (g :: gs) (lv :: rest) A G zj).tree ws) := by
  have hκ : 0 ≤ κ := (fold_nonneg _ _).trans hfold
  set c' := lv.code (A.code.n + 1)
  intro m
  set ws' := Function.update ws j m.1
  have hn' : c'.n + lv.fold = A.code.n + 1 := by show A.code.n + 1 - lv.fold + lv.fold = _; omega
  have hL := inL_encard (E := E) hcm hc' lv.fold m.1
  set I := {T | InL (Open.pts E cm) c' lv.fold m.1 T}
  have h0 : ∀ T ∈ I, ∀ u, 2 ^ (A.code.n + 1) ≤ u → T u = 0 := fun T hT u hu => hT.1 u (by rwa [hn'])
  refine doomed_draw_of _ ((ood_parts (A.code.n + 1) _ (by omega) _ hL h0).trans hzd) fun zd hzd' vd => ?_
  show Doomed _ _ ((Iop.after (ground g _ ret) _).tree ws')
  rw [Local.tree_after, ground_bind]
  let e (T : ℕ → E) : E := Open.val (A.code.n + 1) (oodTerm (A.code.n + 1) zd 1) T + vd
  let g₀ (T : ℕ → E) : E :=
    Open.val A.code.n A.w T + zj * Open.val G.code.n G.w (fun u => T (u + 2 ^ A.code.n)) + (A.h + zj * G.h)
  let δ (T : ℕ → E) (x : Places A.code G.code) (q : ℕ) : E :=
    if h : q < A.code.queries then enc A.code.n T (Open.pts E cm (x.1 ⟨q, h⟩)) + A.fold (ws i₀ (x.1 ⟨q, h⟩))
    else if h : q - A.code.queries < G.code.queries then
      enc G.code.n (fun u => T (u + 2 ^ A.code.n)) (Open.pts E cm (x.2 ⟨_, h⟩)) + G.fold (ws i₁ (x.2 ⟨_, h⟩)) else 0
  set t := A.code.queries + G.code.queries
  have m0 : 0 ≤ max A.code.miss G.code.miss := le_trans (by unfold Code.miss; positivity) (le_max_left _ _)
  have hU : chance {x : Places A.code G.code | ∃ T ∈ I, e T = 0 ∧ g₀ T = 0 ∧ ∀ q < t, δ T x q = 0} ≤
      max A.code.miss G.code.miss := by
    by_cases hex : ∃ T ∈ I, e T = 0 ∧ g₀ T = 0
    swap
    · refine le_trans (chance_mono (B := ∅) ?_) (by rwa [chance_empty])
      exact fun x ⟨T, hT, a, b, _⟩ => hex ⟨T, hT, a, b⟩
    obtain ⟨T, hT, a, b⟩ := hex
    have one : ∀ T' ∈ I, e T' = 0 → T' = T := fun T' hT' a' => by_contra fun hne =>
      hzd' ⟨T', hT', T, hT, hne, (CharTwo.add_eq_zero.mp a').trans (CharTwo.add_eq_zero.mp a).symm⟩
    by_cases hI : InL (Open.pts E cm) A.code 0 (fun x _ => A.fold (ws i₀ x)) (trunc A.code.n T)
    · have := chance_miss G.code rfl _ (agree_lt fun h => hP _ _ hI h (by
        show Open.val _ _ _ + _ * Open.val _ _ _ = _
        rw [val_trunc, val_trunc]; exact CharTwo.add_eq_zero.mp b))
      refine le_trans (chance_mono ?_) ((chance_snd_le (fun _ => _) ((chance_nonneg _).trans this) fun _ => this).trans
        (le_max_right _ _))
      rintro x ⟨T', hT', a', -, h⟩ i
      obtain rfl := one T' hT' a'
      have := h (A.code.queries + i) (by omega)
      simp only [δ, dif_neg (Nat.le_add_right _ _).not_gt, Nat.add_sub_cancel_left, dif_pos i.2] at this
      exact CharTwo.add_eq_zero.mp this
    · refine le_trans (chance_mono ?_) (((chance_fst _).trans_le (chance_miss A.code rfl _ (agree_lt hI))).trans
        (le_max_left _ _))
      rintro x ⟨T', hT', a', -, h⟩ i
      obtain rfl := one T' hT' a'
      have := h i (by omega)
      simp only [δ, dif_pos i.2] at this
      exact CharTwo.add_eq_zero.mp this
  have hq := chance_pair _ (fun (x : Places A.code G.code) (gq : E) => ∃ T ∈ I,
      g₀ T + ∑ q ∈ range t, gq ^ (2 + t - 1 - q) * δ T x q + gq * e T = 0) hU
    (ε := (c'.L * (t + 1) : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun x hx => by
      refine (chance_family I hL _ (p := (t + 1 : ℕ) / (Fintype.card E : ℚ)) (by positivity) fun T hT =>
        chance_gq t _ _ _ ?_).trans (le_of_eq ?_)
      · by_contra hc
        push Not at hc
        exact hx ⟨T, hT, hc.2.1, hc.1, hc.2.2⟩
      · show (c'.L : ℚ) * _ = _
        push_cast; ring
  refine doomed_ground_of (by omega) _ hq (by rw [pass_le hg, mul_one_div]; exact hql) fun d hd => ?_
  show Doomed _ _ ((Iop.after (Flat3.bind _ _ _ 0) _).tree ws')
  rw [Local.tree_after]
  have haff := aff_joined (cm := cm) hn hA hG zj zd d
  refine doomed_bind hκ _ _ _ 0 0 ((rounds_fold hcm hc' haff le_rfl ((add_zero _).trans_le hfold) lv.fold m.1 _ 0 ?_
    fun h' pt' _ hD => chance_le_of_none le_rfl fun x => ?_).2 hf1 0)
  · intro T hT eq
    dsimp only at eq
    rw [hn', val_mix haff, show ws' i₀ = ws i₀ from Function.update_of_ne h₀ _ _,
      show ws' i₁ = ws i₁ from Function.update_of_ne h₁ _ _] at eq
    have := gap_joined hn hA hG zj zd d hcm dA dG (ws i₀) (ws i₁) vd T
    rw [eq, CharTwo.add_self_eq_zero] at this
    refine hd ⟨T, hT, Eq.trans ?_ this.symm⟩
    congr 2
    rw [sum_range_add, mul_sum, Finset.sum_range, Finset.sum_range]
    congr 1 <;> refine sum_congr rfl fun i _ => ?_
    · have := i.2
      simp only [δ, dif_pos i.2]
      rw [← mul_assoc, ← pow_add, show G.code.queries + (A.code.queries + 1 - i) = 2 + t - 1 - i by omega]
    · have := i.2
      simp only [δ, dif_neg (Nat.le_add_right _ _).not_gt, Nat.add_sub_cancel_left, dif_pos i.2]
      rw [show 2 + t - 1 - (A.code.queries + i) = G.code.queries + 1 - i by omega]
  · show Doomed _ _ ((Iop.after (check _ (ret ())) _).tree ws')
    rw [Local.tree_after, check_bind]
    refine doomed_check.2 fun _ => boundaries_sound hcm hκ gs rest j _ ws' hc' (aff_mix haff _ pt') hnext ?_
    rw [show ws' j = m.1 from Function.update_self ..]
    exact hD

omit hn hA hG

/-- Three claims among nine places, the others zero. -/
def padNine (cs : Fin 3 → Claim E) (t : Fin 9) : Claim E := if h : t.val < 3 then cs ⟨t, h⟩ else ⟨0, 0, 0, 0⟩
theorem align_nine (g : Inner.Group) (cs : Fin 3 → Claim E) (u : E) (pt : ℕ → E) : alignW g (padNine cs) u pt =
    ∑ t : Fin 3, u ^ t.val * eqPt g.logMsg (cs t).prow (drop (6 + g.kappa) pt) * Open.ext g.kappa (cs t).wcol (drop 6 pt) *
      Open.ext 6 (cs t).wbit pt := by
  simp [alignW, padNine, Fin.sum_univ_succ, Open.ext]
theorem val_nine (cs : Fin 3 → Claim E) (u : E) :
    ∑ t : Fin 9, u ^ t.val * (padNine cs t).val = ∑ t : Fin 3, u ^ t.val * (cs t).val := by
  simp [padNine, Fin.sum_univ_succ]

theorem open_sound : OpenSound := by
  intro K E _ _ _ _ _ _ β cm t₀ t₁ ids i₀ i₁ j levels pows κ f₀ f₁ c cs ws hcm hok hids h₀ h₁ w₀ w₁ hdead
  obtain _ | ⟨lv, rest⟩ := levels
  · exact hok.elim
  obtain _ | ⟨g, gs⟩ := pows
  · exact hok.elim
  obtain ⟨⟨k₀, k₁, c₀, c₁, hn⟩, ⟨r₀, r₁, fu, f1⟩, hg, hf1, hf2, hc', hzd, hql, hfold, hnext⟩ := hok
  have hκ : 0 ≤ κ := (fold_nonneg _ _).trans hfold
  have hL9 : (0 : ℚ) ≤ (9 * t₁.code.L : ℕ) / (Fintype.card E : ℚ) := by positivity
  have hε0 : (0 : ℚ) ≤ (t₀.code.L * t₁.code.L : ℕ) / (Fintype.card E : ℚ) := by positivity
  have hε : ∀ A G : Word' E, A.code = t₀.code → G.code = t₁.code → AffOn (Set.Iio A.code.n) A.w →
      AffOn (Set.Iio G.code.n) G.w → Lost cm A (ws i₀) ∨ Lost cm G (ws i₁) → chance {x | ¬ Doomed (ENNReal.ofReal κ)
        (fun _ => True) ((joined cm i₀ i₁ j (g :: gs) (lv :: rest) A G x).tree ws)} ≤
        (t₀.code.L * t₁.code.L : ℕ) / (Fintype.card E : ℚ) := fun A G eA eG hA hG hd => by
    rw [← eA] at c₀ hn hf2 hc' hzd hql hfold hnext ⊢
    rw [← eG] at c₁ hn hql ⊢
    exact le_trans (chance_mono fun x hx hp => hx (joined_sound hn hA hG x hcm h₀ h₁ c₀.2.2.2.2.2.1 c₁.2.2.2.2.2.1 hg hf1
      hf2 hc' hzd hql hfold hnext hp)) (chance_join hcm ⟨A.h, A.w, fun x => A.fold (ws i₀ x), { A.code with queries := 0 }⟩
        ⟨G.h, G.w, fun x => G.fold (ws i₁ x), { G.code with queries := 0 }⟩ c₀ c₁ hd)
  have hεκ := (le_add_of_nonneg_left (fold_nonneg _ _)).trans f1
  have h9 := (le_add_of_nonneg_left (fold_nonneg _ _)).trans fu
  have w₁' : ∀ x, ∀ k ∈ range (2 ^ t₁.kappa), ws i₁ x k = algebraMap K E (f₁ x k) := fun x k h => w₁ x k (mem_range.1 h)
  rw [openingOf, Local.tree_after]
  intro sl₀
  show Doomed _ _ (Prot.bind (check _ _) _)
  rw [check_bind, bind_assoc']
  refine doomed_check.2 fun hsl₀ => ?_
  by_cases hA : ∀ a ∈ Inner.listAt cm t₀.group ids f₀, ¬ c.Holds β t₀.group a
  · refine switched_doomed hcm β t₀ c₀ hids k₀ w₀ _ _ sl₀ hL9 r₀ fu
      (fun a ha e => hA a ha ((point_holds β t₀.group c a).mpr (e ▸ hsl₀))) fun A eA hAw hD =>
        chance_le_of_none hL9 fun u => ?_
    rw [bind_assoc']
    refine Doomed.bind (R := fun _ => False) (fun o _ sl₁ => ?_) (doomed_of_false _ _)
    show Doomed _ _ (Prot.bind (check _ _) _)
    rw [check_bind, Prot.map, bind_assoc']
    exact doomed_check.2 fun _ => switched_free β t₁ _ k₁ _ _ sl₁ hε0 hεκ fun G eG hGw => hε A G eA eG hAw hGw (.inl hD)
  · push Not at hA
    obtain ⟨a, ha, hca⟩ := hA
    have hL := listAt_encard hcm t₁.group 0 t₁.code.mp c₁ (range (2 ^ t₁.kappa)) f₁
    refine switched_free β t₀ ids k₀ _ _ sl₀ hL9 h9 fun A eA hAw => ?_
    have hu := chance_family _ hL (fun b => {u : E | ∑ t : Fin 9, u ^ (t : ℕ) * claimVal β t₁.group (padNine cs t) b =
        ∑ t : Fin 9, u ^ (t : ℕ) * (padNine cs t).val}) (p := (9 : ℕ) / (Fintype.card E : ℚ)) (by positivity)
      fun b hb => chance_batch _ _ fun e => hdead a ha b hb ⟨hca, fun t => by
        have := congrFun e ⟨t, by omega⟩
        simp only [padNine, dif_pos t.2] at this
        exact this⟩
    refine le_trans (chance_mono ?_) (hu.trans (le_of_eq ?_))
    swap
    · show (t₁.code.L : ℚ) * _ = _
      push_cast; ring
    intro u hnd
    by_contra hgood
    refine hnd ?_
    rw [bind_assoc']
    refine doomed_bind hκ 0 _ _ 0 0 (rounds_plain _ hL (aff_alignW t₁.group (padNine cs) u) ?_ _
      (fun b => bitsTab E β t₁.kappa b) _ _ _ (fun b hb e => hgood ⟨b, hb, ?_⟩) fun h pt _ _ hne sl₁ => ?_)
    · refine le_trans ?_ h9
      show (t₁.code.L : ℚ) * _ ≤ _
      rw [mul_div_assoc', div_le_div_iff_of_pos_right Qpos]
      push_cast
      have : (0 : ℚ) ≤ t₁.code.L := by positivity
      linarith
    · have v := val_align β t₁.group (padNine cs) u b
      exact (v.symm.trans (val_mix (aff_alignW t₁.group (padNine cs) u) 0 _).symm).trans (e.trans (val_nine cs u).symm)
    · show Doomed _ _ (Prot.bind (check _ _) _)
      rw [check_bind, Prot.map, bind_assoc']
      refine doomed_check.2 fun hsl₁ => switched_doomed hcm β t₁ c₁ Subset.rfl k₁ w₁' _ _ sl₁ hε0 r₁ f1
        (fun b hb e => hne b hb ?_) fun G eG hGw hD => hε A G eA eG hAw hGw (.inr hD)
      rw [align_nine]
      refine Eq.trans (congrArg _ (ext_bitsTab β t₁.group b pt)) ?_
      subst e
      exact hsl₁.symm

end Aggregate.Registered
