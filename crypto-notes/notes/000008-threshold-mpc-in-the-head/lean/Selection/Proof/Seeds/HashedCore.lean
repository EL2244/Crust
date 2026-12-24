import Selection.Proof.Seeds.HashedWeight
import Selection.Proof.Seeds.Oracle
import Selection.Proof.Sdith.Distinct
/-! The bound with hashed commitments, for any game whose challenges are hidden paths. -/
namespace Selection.Seeds.Hashed
open Faest Selection.Ratio Core
open Faest.Prog hiding pure bind
variable {O : Sig} {lam s b w nb : Nat} {labT : Labels lam s 2} {labΛ : Labels lam s nb} {Q A α β : Type}

def Salts (vs : List (Session lam s (w + nb))) : Prop := (vs.map (·.1)).Nodup

/-- The number of distinct inputs with the salt of a session and the name of one of its hidden leaves. -/
def aimed (vs : List (Session lam s (w + nb))) (M : List (Input lam s b)) : Nat :=
  (M.filter fun x => tag x ∈ allTags b vs).eraseDups.length

theorem nodup_allTags {vs : List (Session lam s (w + nb))} (hs : Salts vs)
    (h : ∀ v ∈ vs, (names b v.2.paths.leaves).Nodup) : (allTags b vs).Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    have ⟨h1, h2⟩ := List.nodup_cons.1 hs
    refine List.nodup_append.2 ⟨?_, ih h2 fun v hv => h v (.tail _ hv), fun x hx y hy e => h1 ?_⟩
    · exact List.pairwise_map.2 ((h v (.head _)).imp fun hne e => hne (Prod.mk.inj e).2)
    · obtain ⟨u, hu, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      exact List.mem_map.2 ⟨u, hu, (Prod.mk.inj e).1.symm⟩

theorem known_le {vs : List (Session lam s (w + nb))} (h : ∀ v ∈ vs, (names b v.2.paths.leaves).Nodup)
    (M : List (Input lam s b)) :
    (hiddenBoth b labT labΛ vs).expect (fun x => ind (Known x.2 M)) ≤
      ind (¬Salts vs) + 1 / 2 ^ lam * (ind (Salts vs) * aimed vs M) := by
  have h0 := inv_two_pow_nonneg lam
  by_cases hs : Salts vs
  · have hn := nodup_allTags hs h
    rw [ind_true hs, ind_false (not_not_intro hs), Rat.zero_add, Rat.one_mul, Rat.mul_comm, aimed]
    refine Rat.le_trans ?_ (lsum_le_length_mul fun x _ => Rat.le_trans (hiddenBoth_aims (labT := labT) (labΛ := labΛ) x vs) ?_)
    · rw [← expect_lsum]
      refine expect_mono_on (hiddenBoth_tags vs) fun x hx => ?_
      refine Rat.le_trans (ind_mono ?_) (Rat.le_trans (ind_exists_le _ fun y => ∃ g ∈ x.2, g.1 = y)
        (lsum_mono fun y _ => ind_exists_le ..))
      rintro (hk | ⟨g, hg, hm⟩)
      · refine absurd ?_ hk
        rw [← hx] at hn
        exact List.pairwise_map.2 ((List.pairwise_map.1 hn).imp fun hne e => hne (congrArg tag e))
      · refine ⟨g.1, List.mem_eraseDups.2 (List.mem_filter.2 ⟨hm, decide_eq_true ?_⟩), g, hg, rfl⟩
        exact hx ▸ List.mem_map_of_mem hg
    · have : ((allTags b vs).count (tag x) : Rat) ≤ 1 := by exact_mod_cast List.nodup_iff_count.1 hn _
      simpa using Rat.mul_le_mul_of_nonneg_left this h0
  · rw [ind_true hs, ind_false hs, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
    exact expect_le _ fun _ => ind_le_one _

theorem salts_le {ts : List Paths} {qp : Nat} (h : ts.length ≤ qp) :
    (drawAll (lam := lam) (s := s) (m := w + nb) ts).expect (fun vs => ind (¬Salts vs)) ≤ qp ^ 2 / 2 ^ s := by
  have h0 := inv_two_pow_nonneg s
  have := crowd_le (p := fun t => (bits s).bind fun salt => (fill (lam := lam) (m := w + nb) t).bind fun F => .pure (salt, F))
    (view := fun v => [v.1]) (n := 1) (is := ts) h0 (fun _ _ => all_of_forall (fun _ => Nat.le_refl 1) _)
    (fun t _ x => by
      simp only [expect_bind, expect_pure, expect_const, List.mem_singleton, expect_bits, avg_eq_bits]
      exact Rat.le_refl) 1
  refine Rat.le_trans (expect_mono _ fun vs => ind_mono fun hn => ?_) (Rat.le_trans this ?_)
  · refine Classical.byContradiction fun hc => hn (List.nodup_iff_count.2 fun x => Nat.le_of_not_lt fun hx => hc ⟨x, ?_⟩)
    rw [List.count, List.countP_map] at hx
    refine Nat.lt_of_lt_of_le hx (List.countP_mono_left fun v _ hv => ?_)
    simpa using (beq_iff_eq.1 hv).symm
  · have h1 := pow_mono (Rat.natCast_nonneg (a := ts.length)) (Rat.natCast_le_natCast.2 h) 2
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 h0
    have h3 := Rat.mul_nonneg h0 (Rat.pow_nonneg (n := 2) (Rat.natCast_nonneg (a := qp)))
    have e : ((factorial (1 + 1) : Nat) : Rat) = 2 := rfl
    simp only [term, e, Rat.div_def] at *
    push_cast; grind

variable (R : OracleIn O lam s b w) (T : Keyed O lam s 2) (Λ : Keyed O lam s (w + nb))

structure Shaped (real ideal : Q → Prog O A) (shape : Q → Paths) (read : BitVec s × Opening lam (w + nb) → A) : Prop where
  real : ∀ H E q g, (withFns (R.fns H E) (real q)).expect g =
    (withFns (R.fns H E) (treeReal T Λ (shape q))).expect fun a => g (read a)
  ideal : ∃ p : Q → P0 A, ∀ q, ideal q = coinsOnly (p q) ∧
    ∀ g, (p q).expect g = (treeIdeal (shape q)).expect fun a => g (read a)

abbrev Logs (α : Type) (lam s b : Nat) := (α × List (Call lam lam)) × List (Input lam s b)

/-- A run with both logs. -/
def run (f : (q : O.Q) → O.R q) (p : Prog O α) (L : List (Call lam lam)) (M : List (Input lam s b)) :
    P0 (Logs α lam s b) :=
  withFns f (seenFrom R (loggedFrom (R.cipher fun _ => .replicate w 0) p L) M)

theorem run_bind (f) (p : Prog O α) (k : α → Prog O β) (L M) :
    run R f (p.bind k) L M = (run R f p L M).bind fun r => run R f (k r.1.1) r.1.2 r.2 := by
  simp only [run, loggedFrom_bind, seenFrom_bind, withFns_bind]

theorem run_coins (f) (p : P0 α) (L M) : run R f (coinsOnly p) L M = p.bind fun a => .pure ((a, L), M) := by
  simp [run, loggedFrom_coinsOnly, seenFrom_bind, seenFrom_coinsOnly, seenFrom_pure]

theorem run_pure (f) (a : α) (L M) : run R f (.pure a) L M = .pure ((a, L), M) := rfl

theorem all_run (f) {P : α → Prop} {p : Prog O α} (h : All P p) (L M) : All (fun r => P r.1.1) (run R f p L M) :=
  Ratio.all_withFns _ ((h.simulate _ _).simulate _ _)

variable {R T Λ} {real ideal : Q → Prog O A} {shape : Q → Paths} {read : BitVec s × Opening lam (w + nb) → A}

theorem Shaped.ideal_all (h : Shaped R T Λ real ideal shape read) : ∃ p : List Q → P0 (List A), ∀ qs,
    mapList ideal qs = coinsOnly (p qs) ∧
      ∀ g, (p qs).expect g = (drawAll (qs.map shape)).expect fun vs => g ((shownOf vs).map read) := by
  obtain ⟨p, hp⟩ := h.ideal
  refine ⟨mapList p, fun qs => ⟨by rw [coinsOnly_mapList, funext fun q => (hp q).1], fun g => ?_⟩⟩
  rw [expect_drawAll _ fun as => g (as.map read)]
  induction qs generalizing g with
  | nil => rfl
  | cons q qs ih => simp only [mapList, List.map_cons, expect_bind, expect_pure, (hp q).2, ih]

theorem Shaped.real_all (h : Shaped R T Λ real ideal shape read) (H E qs) (g : List A → Rat) :
    (withFns (R.fns H E) (mapList real qs)).expect g =
      (mapList (fun t => withFns (R.fns H E) (treeReal T Λ t)) (qs.map shape)).expect fun as => g (as.map read) := by
  induction qs generalizing g with
  | nil => rfl
  | cons q qs ih => simp only [mapList, List.map_cons, withFns_bind, withFns_pure, expect_bind, expect_pure, h.real, ih]

variable (R shape read) in
/-- The mean over the ideal world of a function of the sessions, the output and the logs. -/
def world (f : (q : O.Q) → O.R q) (B : Adv O Q A)
    (G : List (Session lam s (w + nb)) → Logs Bool lam s b → Rat) : Rat :=
  (run R f B [] []).expect fun r => (drawAll (r.1.1.1.map shape)).expect fun vs =>
    (run R f (r.1.1.2 ((shownOf vs).map read)) r.1.2 r.2).expect (G vs)

theorem world_play (h : Shaped R T Λ real ideal shape read) (f) (B : Adv O Q A) (g) :
    (run R f (B.play ideal) [] []).expect g = world R shape read f B fun _ => g := by
  obtain ⟨p, hp⟩ := h.ideal_all
  simp only [Adv.play, bind_eq, run_bind, (hp _).1, run_coins, expect_bind, expect_pure, (hp _).2, world]

variable (b labT labΛ shape read) in
def named (B : Adv O Q A) : Prog O (Bool × Both lam s b w) :=
  B.bind fun r => (coinsOnly (drawAll (r.1.map shape))).bind fun vs => (r.2 ((shownOf vs).map read)).bind fun o =>
    (coinsOnly (hiddenBoth b labT labΛ vs)).bind fun x => .pure (o, x)

theorem world_named (f) (B : Adv O Q A) (g) :
    (run R f (named b labT labΛ shape read B) [] []).expect g = world R shape read f B fun vs a =>
      (hiddenBoth b labT labΛ vs).expect fun x => g (((a.1.1, x), a.1.2), a.2) := by
  simp only [named, run_bind, run_coins, run_pure, expect_bind, expect_pure, world]

theorem named_real (h : Shaped R T Λ real ideal shape read) (hΛ : R.Commits Λ labΛ) {B : Adv O Q A} (H)
    (hT : All (fun r => ∀ t ∈ r.1.map shape, t.inner ≠ [] → Encrypts (R.cipher H) T labT) B) (E) (g : Bool → Rat) :
    (withFns (R.fns H E) (named b labT labΛ shape read B)).expect (fun r => weightBoth H E r.2 * g r.1) =
      (withFns (R.fns H E) (B.play real)).expect g := by
  simp only [named, Adv.play, bind_eq, withFns_bind, withFns_coinsOnly, withFns_pure, expect_bind, expect_pure]
  refine expect_congr_on (Ratio.all_withFns _ hT) fun r hr => ?_
  rw [h.real_all, ← all_weight H E hΛ _ hr]
  simp only [expect_mul_right, expect_mul_left]

/-- No clash with the cipher and no known input. -/
noncomputable def clean (o : Bool) (r : Logs (Bool × Both lam s b w) lam s b) : Rat :=
  ind (¬Known r.1.1.2.2 r.2) * if clashes r.1.1.2.1 r.1.2 then 0 else ind (r.1.1.1 = o)

variable (R shape read) in
noncomputable def aim (B : Adv O Q A) (f : (q : O.Q) → O.R q) : Rat :=
  world R shape read f B fun vs a => ind (Salts vs) * aimed vs a.2

theorem named_ideal {lam' τ D ν₀ ν qp : Nat} (h₀ : 1 ≤ ν₀) (h₁ : 1 ≤ ν)
    {B : Adv O Q A} (hB : All (fun r => Good labT labΛ lam' τ D ν₀ qp (r.1.map shape) ∧
      ∀ t ∈ r.1.map shape, (names b t.leaves).Nodup) B) (f) (o : Bool) :
    world R shape read f B (fun _ a => ind (a.1.1 = o)) ≤
      (run R f (named b labT labΛ shape read B) [] []).expect (clean o) +
      (bound lam lam' τ D nb ν₀ ν qp (world R shape read f B fun _ a => a.1.2.eraseDups.length) +
        added lam s qp (aim R shape read B f)) := by
  let M : Rat := qp * τ * (2 * D + nb)
  let c : Rat := (((ν₀ + 1) * ν : Nat) + M / 2 ^ lam) / 2 ^ lam
  let rest : Rat := (qp * τ * (D + (nb * (nb - 1) / 2 : Nat)) + M * (ν₀ - 1) / 2) / 2 ^ lam + M ^ 2 / 2 ^ (lam + lam') +
    2 * M ^ (ν + 1) / (factorial (ν + 1) * 2 ^ (lam' * ν)) + qp ^ 2 / 2 ^ s
  have hb (x y : Rat) : bound lam lam' τ D nb ν₀ ν qp x + added lam s qp y = c * x + 1 / 2 ^ lam * y + rest := by
    simp only [bound, added, c, rest, M, Rat.div_def]; grind
  rw [hb, world_named, ← expect_const (run R f B [] []) rest]
  simp only [aim, world, ← expect_mul_left, ← expect_add]
  refine expect_mono_on (all_run R f hB [] []) fun r hr => ?_
  have hp := pairs_le hr.1 h₀
  have hc := crowded_le hr.1 h₁
  have hs := salts_le (lam := lam) (s := s) (w := w) (nb := nb) hr.1.length
  rw [← drawAll_strip (w := w)] at hp hc
  have : (drawAll (r.1.1.1.map shape)).expect (fun vs =>
        (run R f (r.1.1.2 ((shownOf vs).map read)) r.1.2 r.2).expect fun a => ind (a.1.1 = o)) ≤
      (drawAll (r.1.1.1.map shape)).expect fun vs =>
        (run R f (r.1.1.2 ((shownOf vs).map read)) r.1.2 r.2).expect fun a =>
          ((hiddenBoth b labT labΛ vs).expect fun x => clean o (((a.1.1, x), a.1.2), a.2)) +
            c * a.1.2.eraseDups.length + 1 / 2 ^ lam * (ind (Salts vs) * aimed vs a.2) +
            (((hiddenAll labT labΛ (stripAll vs)).expect fun H => ind (clashes H [] = true)) +
              ind (Crowded labT labΛ ν₀ ν (stripAll vs)) + ind (¬Salts vs)) := by
    refine expect_mono_on (drawAll_has_paths _) fun vs hv => expect_mono _ fun a => ?_
    have hv' : (stripAll vs).map (·.2.paths) = r.1.1.1.map shape := by
      have (F : Filled lam (w + nb)) : (strip F).paths = F.paths := by induction F <;> simp [strip, Filled.paths, *]
      simpa [stripAll, Function.comp_def, this] using hv
    have h1 := clash_all (ν₀ := ν₀) (ν := ν) _ (length_allLabels hr.1 hv') a.1.2
    have h3 := known_le (labT := labT) (labΛ := labΛ) (vs := vs) (fun v hm => hr.2 _ (hv ▸ List.mem_map_of_mem hm)) a.2
    have h2 : ind (a.1.1 = o) ≤ ((hiddenBoth b labT labΛ vs).expect fun x => clean o (((a.1.1, x), a.1.2), a.2)) +
        ((hiddenBoth b labT labΛ vs).expect fun x => ind (clashes x.1 a.1.2 = true)) +
        (hiddenBoth b labT labΛ vs).expect fun x => ind (Known x.2 a.2) := by
      rw [← expect_add, ← expect_add]
      refine le_expect_on (all_of_forall (fun _ => trivial) _) fun x _ => ?_
      have := ind_le_one (a.1.1 = o)
      have := ind_nonneg (a.1.1 = o)
      simp only [clean]
      by_cases hk : Known x.2 a.2 <;> by_cases hc : clashes x.1 a.1.2 = true <;>
        simp only [hk, hc, ind_true trivial, ind_false not_false, not_true, not_false_iff, ite_true, ite_false,
          Bool.false_eq_true] <;> grind
    rw [hiddenBoth_fst vs fun H => ind (clashes H a.1.2 = true)] at h2
    simp only [c, M]; grind
  refine Rat.le_trans this ?_
  simp only [expect_add, expect_const]
  simp only [rest, M, Crowded] at *
  grind

theorem mean_add (x y) : R.mean (fun f => x f + y f) = R.mean x + R.mean y := by
  simp only [OracleIn.mean, icm, expect_add]
theorem mean_mul (c x) : R.mean (fun f => c * x f) = c * R.mean x := by
  simp only [OracleIn.mean, icm, expect_mul_left]
theorem mean_const (c) : R.mean (fun _ => c) = c := by simp only [OracleIn.mean, icm, expect_const]
theorem mean_mono {x y} (h : ∀ f, x f ≤ y f) : R.mean x ≤ R.mean y := expect_mono _ fun _ => expect_mono _ fun _ => h _

theorem clean_le (h : Shaped R T Λ real ideal shape read) (hΛ : R.Commits Λ labΛ) {B : Adv O Q A}
    (hT : ∀ H, All (fun r => ∀ t ∈ r.1.map shape, t.inner ≠ [] → Encrypts (R.cipher H) T labT) B) (o) :
    R.mean (fun f => (run R f (named b labT labΛ shape read B) [] []).expect (clean o)) ≤
      R.mean fun f => (withFns f (B.play real)).expect fun x => ind (x = o) := by
  let p := named b labT labΛ shape read B
  have h1 (E) := freshOracle R E (loggedFrom (R.cipher fun _ => .replicate w 0) p []) (·.1.2.2)
    (fun r => if clashes r.1.2.1 r.2 then 0 else ind (r.1.1 = o)) fun r => by
      split; exact Rat.le_refl; exact ind_nonneg _
  have h2 (H) := freshCalls _ lam lam (R.cipher H) _ p (·.2.1) (fun r => weightO H r.2.2 * ind (r.1 = o)) fun r =>
    Rat.mul_nonneg (Rat.mul_nonneg (ind_nonneg _) (Rat.le_of_lt (two_pow_pos _))) (ind_nonneg _)
  unfold OracleIn.mean icm
  rw [expect_comm]
  refine Rat.le_trans (expect_mono _ h1) ?_
  rw [expect_comm]
  refine expect_mono _ fun H => Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (h2 H) (le_of_eq' ?_))
  · unfold icm
    congr 1; funext E
    congr 1; funext r
    dsimp only; split <;> simp
  · unfold icm
    congr 1; funext E
    refine Eq.trans ?_ (named_real h hΛ H (hT H) E fun x => ind (x = o))
    congr 1; funext r
    unfold weightBoth weight; split <;> rename_i hc
    · rw [ind_true hc, Rat.one_mul, Rat.mul_assoc]
    · rw [ind_false hc]; simp

theorem hashed_core (h : Shaped R T Λ real ideal shape read) (hΛ : R.Commits Λ labΛ) {lam' τ D ν₀ ν qp : Nat}
    (h₀ : 1 ≤ ν₀) (h₁ : 1 ≤ ν) {B : Adv O Q A}
    (hT : ∀ H, All (fun r => ∀ t ∈ r.1.map shape, t.inner ≠ [] → Encrypts (R.cipher H) T labT) B)
    (hB : All (fun r => Good labT labΛ lam' τ D ν₀ qp (r.1.map shape) ∧ ∀ t ∈ r.1.map shape, (names b t.leaves).Nodup) B)
    {q : Rat} (hq : R.mean (aim R shape read B) ≤ q) :
    Within (R.mean fun f => B.adv f real ideal)
      (bound lam lam' τ D nb ν₀ ν qp (R.cipherCalls (B.play ideal)) + added lam s qp q) := by
  have hb (x y : Rat) : bound lam lam' τ D nb ν₀ ν qp x + added lam s qp y =
      (bound lam lam' τ D nb ν₀ ν qp 1 - bound lam lam' τ D nb ν₀ ν qp 0) * x + 1 / 2 ^ lam * y +
        (bound lam lam' τ D nb ν₀ ν qp 0 + added lam s qp 0) := by
    simp only [bound, added, Rat.div_def]; grind
  have e1 (f) (o : Bool) : world R shape read f B (fun _ a => ind (a.1.1 = o)) =
      (withFns f (B.play ideal)).expect fun x => ind (x = o) := by
    rw [← world_play h, run, expect_seenFrom R f _ _ fun r : Bool × List (Call lam lam) => ind (r.1 = o),
      expect_loggedFrom _ f _ _ fun r => ind (r = o)]
  have e2 : R.mean (fun f => world R shape read f B fun _ a => a.1.2.eraseDups.length) = R.cipherCalls (B.play ideal) := by
    simp only [← world_play h, run, fun f p M => expect_seenFrom R f p M
      fun r : Bool × List (Call lam lam) => (r.2.eraseDups.length : Rat)]
    rfl
  have key (o : Bool) : R.mean (fun f => (withFns f (B.play ideal)).expect fun x => ind (x = o)) ≤
      R.mean (fun f => (withFns f (B.play real)).expect fun x => ind (x = o)) +
        (bound lam lam' τ D nb ν₀ ν qp (R.cipherCalls (B.play ideal)) + added lam s qp q) := by
    have h2 := mean_mono (R := R) fun f => hb .. ▸ named_ideal (R := R) (read := read) h₀ h₁ hB f o
    simp only [e1, mean_add, mean_mul, mean_const, e2] at h2
    have h3 := clean_le h hΛ hT o
    have h4 := Rat.mul_le_mul_of_nonneg_left hq (inv_two_pow_nonneg lam)
    rw [hb]; grind
  have h1 := key true
  have h2 := key false
  have h3 (x y : Rat) : x - y = x + -1 * y := by grind
  generalize bound lam lam' τ D nb ν₀ ν qp (R.cipherCalls (B.play ideal)) + added lam s qp q = x at *
  simp only [Within, Adv.adv, prob_eq, expect_false, h3, mean_add, mean_mul, mean_const] at h1 h2 ⊢
  grind

/-- All calls of the oracle may count. -/
theorem aim_le_all (h : Shaped R T Λ real ideal shape read) (B : Adv O Q A) :
    R.mean (aim R shape read B) ≤ R.oracleCalls (B.play ideal) := by
  refine mean_mono fun f => ?_
  rw [seen_eq, ← expect_both R (R.cipher fun _ => .replicate w 0) f _ [] [] fun r => r.2.eraseDups.length]
  refine Rat.le_trans ?_ (le_of_eq' (world_play h f B _).symm)
  refine expect_mono _ fun r => expect_mono _ fun vs => expect_mono _ fun a => ?_
  have h1 : (aimed vs a.2 : Rat) ≤ a.2.eraseDups.length := Rat.natCast_le_natCast.2
    (Sdith.length_eraseDups_le fun x hx => List.mem_eraseDups.2 (List.mem_filter.1 hx).1)
  have h2 := Rat.mul_le_mul_of_nonneg_right (ind_le_one (Salts vs)) (Rat.natCast_nonneg (a := aimed vs a.2))
  grind

end Selection.Seeds.Hashed
