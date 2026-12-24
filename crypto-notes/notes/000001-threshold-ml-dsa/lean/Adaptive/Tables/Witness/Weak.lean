import Adaptive.Tables.Witness.Examples
import Adaptive.Tables.Proof.WeakTop
/-! # Weak tests on a box with two encapsulations: premises that are met with no advantage, and a control -/
noncomputable section
namespace Adaptive.Tables.Witness
open Classical Common Quantum Quantum.Puncture Reset Box Function
open scoped ENNReal
variable {K : Type} [Fintype K] [Nonempty K]

/-- One receiver and two encapsulations, whose secrets are coins. A ciphertext shows its coin. -/
abbrev pair (K : Type) [Fintype K] [Nonempty K] : Box K :=
  { Sd := Unit, Cn := K, EK := Unit, DK := Unit, CT := K, B := Unit, E := Bool, X := Unit, Y := Bool, ν := 1
    gen := fun _ => ((), ()), enc := fun _ k => (k, k), dec := fun _ c => c, dest := fun _ => (), may := fun _ _ _ _ => True }
/-- An honest query under the first secret, then a query with the string that f takes from the public data. -/
def asker (f : (pair K).Public → K) : (pair K).Player None Prop := ⟨Wit.one 1, Wit.first 1, fun pub =>
  .ask (.hash (fun _ => .sent false) ()) fun y => .ask (.hash (fun _ => .str (f pub)) ()) fun y' => .ret (y = y')⟩
/-- A player that guesses a fixed string may hit either secret, and the secrets may clash. It meets the premises of both
parts with B = 2/|K|, and the families of the walk have no advantage. Nothing fails. -/
def Met (K : Type) [Fintype K] [Nonempty K] : Prop := ∀ k : K,
  (asker fun _ => k).Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 ∧ (pair K).fails = 0 ∧
  ∀ pt ∈ [symbols, State.entry], (∀ s J, 0 < s → Walks pt .closed (asker fun _ => k) s J 0) ∧
    AtCalls pt .closed (asker fun _ => k) (2 / Fintype.card K)
/-- The player that reads the first secret from its ciphertext is seen by the reduction that counts classical finds, which
accepts the true key for certain and a uniform key with chance at most 2/|K|. -/
def ReaderSeen (K : Type) [Fintype K] [Nonempty K] : Prop := ∀ pt ∈ [symbols, State.entry],
  waccepts pt .closed (asker (K := K) (·.2 false)) false true 1 true = 1 ∧
  waccepts pt .closed (asker (K := K) (·.2 false)) false true 1 false ≤ 2 / Fintype.card K
def WeakClaim : Prop := Met (Fin 1024) ∧ ReaderSeen (Fin 1024)

theorem asker_meets (f : (pair K).Public → K) : (asker f).Meets strings (Law.Plain (queried fun _ => true) · 1) 0 0 1 :=
  ⟨one, fun _ => ⟨by simp [strings], fun _ => ⟨by simp [strings], fun _ => trivial⟩⟩⟩
theorem val_asker (pt : (pair K).State → (Fin 1 → (pair K).Place) → Unit → (Fin 1 → Bool ⊕ K) × Unit) (cl : Bool) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (f : (pair K).Public → K) (i) (e : Bool) (s : (pair K).State) (hs : s.seen = ∅) (nt : ¬ s.Tangled) :
    Term.val (Env.closed : Env Empty None) (fun _ => unif (pair K).Y)
      ⟨(Weak.wreport (plain pt None) cl hiddenCall (exposes e) w ((asker f).tree i) s).shadow (asker f).start, Textbook.ind (wins e)⟩ =
      if cl ∧ s.key e = f i then 1 else 0 := by
  have at' (E : Env Empty None) (hE : Still (fun _ => true) E.answer) (g x) : Term.at E (V := fun _ => (pair K).Y)
      ⟨(Weak.wreport (plain pt None) cl hiddenCall (exposes e) w ((asker f).tree i) s).shadow (asker f).start, Textbook.ind (wins e)⟩ g x =
      if cl ∧ s.key e = f i then 1 else 0 := by
    refine (at_wreport (asker_meets f) hE (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) _ _ h0 h1 i s _ g x).trans ?_
    have n1 : ¬ hiddenCall (G := Empty) s (.hash (fun _ => .sent false) ()) := by simp [hiddenCall, State.Holds]
    have lv : Leaves (fun r => r.2 = s) (plain pt None (.hash (fun _ => .sent false) ()) s) := by
      simp only [host]; split_ifs; exacts [fun _ => rfl, rfl]
    simp only [asker, Weak.wreport]
    rw [if_neg n1, if_neg (by simp [exposes]), fm_after, ← psum_const (lawWith (tab E g) (plain pt None (.hash (fun _ => .sent false) ()) s) x)
      (if cl ∧ s.key e = f i then 1 else 0)]
    refine tsum_congr fun r => ?_
    by_cases hr : lawWith (tab E g) (plain pt None (.hash (fun _ => .sent false) ()) s) x r = 0
    · rw [hr, zero_mul, zero_mul]
    rw [of_leaves lv _ _ _ hr]
    congr 1
    have holds (e' : Bool) : s.Holds (G := Empty) e' (.hash (fun _ => .str (f i)) ()) ↔ s.key e' = f i :=
      ⟨fun ⟨_, _, u, _⟩ => (Place.str.inj u).symm, fun k => ⟨by simp [hs], 0, by rw [k], trivial⟩⟩
    by_cases k : hiddenCall (G := Empty) s (.hash (fun _ => .str (f i)) ())
    · rw [if_pos k, fm_ret, show Textbook.M (Wit.first 1) = 1 by rw [Textbook.M, one, ENNReal.ofReal_one], mul_one]
      cases cl
      · simp [Textbook.ind, wins]
      · rw [if_pos rfl, Textbook.ind]
        refine if_congr ⟨?_, fun u => .inr ⟨_, rfl, (holds e).2 u.2⟩⟩ rfl rfl
        rintro (u | ⟨c, rfl, u⟩)
        · exact (nt (.inl ⟨e, u⟩)).elim
        · exact ⟨rfl, (holds e).1 u⟩
    · rw [if_neg k, if_neg (by simp [exposes]), fm_after, if_neg fun u => k ⟨nt, e, (holds e).2 u.2⟩]
      simp [fm_ret, Textbook.ind, wins]
  have c (y : ℝ≥0∞) : Term.val (Env.closed : Env Empty None) (fun _ : (Fin 1 → Bool ⊕ K) × Unit => unif (pair K).Y)
      ⟨.ret (), fun _ => y⟩ = y := psum_const _ y
  have c' (E : Env Empty None) (g x) (y : ℝ≥0∞) : Term.at E (V := fun _ : (Fin 1 → Bool ⊕ K) × Unit => (pair K).Y)
      ⟨.ret (), fun _ => y⟩ g x = y := psum_const _ y
  rw [← c (if cl ∧ s.key e = f i then 1 else 0)]
  exact le_antisymm (val_congr still _ fun E hE g x => by rw [c']; exact (at' E hE g x).le)
    (val_congr still _ fun E hE g x => by rw [c']; exact (at' E hE g x).ge)
def overCoins (M : Box K) (φ : M.Coins → ℝ≥0∞) : ℝ≥0∞ := ∑' z, unif M.Coins z * φ z
/-- The chance that a reduction accepts. -/
theorem accepts_asker {pt} (hpt : pt ∈ [symbols, State.entry]) (cl : Bool) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (f : (pair K).Public → K) (e real : Bool) : ENNReal.ofReal (waccepts pt .closed (asker f) e cl w real) =
      overCoins (pair K) fun z => ∑' u, unif K u * if z.2 (!e) = (if real then z.2 e else u) then 1 else
        if z.2 false = z.2 true then 0 else if cl ∧ (if real then z.2 e else u) = f (start z).pub then 1 else 0 := by
  refine (waccepts_eq (asker_meets f) still (regular_of hpt) h0 h1 e real).trans
    (tsum_congr fun z => congrArg _ (tsum_congr fun u => congrArg _ ?_))
  have ne (e' : Bool) : e' ≠ e ↔ e' = !e := by cases e <;> cases e' <;> simp
  have ds : Distinct (start z).pub ↔ ¬ z.2 false = z.2 true :=
    ⟨fun h u => Bool.false_ne_true (h false true u), fun h a b u => by
      cases a <;> cases b; exacts [rfl, (h u).elim, (h u.symm).elim, rfl]⟩
  simp only [ne, exists_eq_left]
  change (if z.2 (!e) = (if real then z.2 e else u) then 1 else if Distinct (start z).pub then _ else 0) = _
  by_cases c₁ : z.2 (!e) = (if real then z.2 e else u)
  · rw [if_pos c₁, if_pos c₁]
  rw [if_neg c₁, if_neg c₁]
  by_cases c₂ : z.2 false = z.2 true
  · rw [if_neg fun h => ds.1 h c₂, if_pos c₂]
  rw [if_pos (ds.2 c₂), if_neg c₂]
  refine (val_asker pt cl h0 h1 f _ e _ rfl ?_).trans (if_congr (by simp [withKey, start, deal]) rfl rfl)
  rintro (⟨a, b, ab, v⟩ | v)
  · apply c₁
    have : (withKey (start z) e (if real then (start z).key e else u)).key (!e) =
        (withKey (start z) e (if real then (start z).key e else u)).key e := by
      cases e <;> cases a <;> cases b <;> first | exact (ab rfl).elim | exact v | exact v.symm
    simpa [withKey, start, deal] using this
  · exact v (ds.2 c₂)
theorem point_sum (k : K) : ∑' u, unif K u * (if k = u then 1 else 0) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [tsum_eq_single k fun u h => by simp [h.symm]]; simp [unif]
theorem over_const (M : Box K) (c : ℝ≥0∞) : overCoins M (fun _ => c) = c := psum_const _ c
theorem over_add (M : Box K) (φ ψ : M.Coins → ℝ≥0∞) : overCoins M (fun z => φ z + ψ z) = overCoins M φ + overCoins M ψ := wsum_add _ _ _
theorem over_le (M : Box K) {φ ψ : M.Coins → ℝ≥0∞} (h : ∀ z, φ z ≤ ψ z) : overCoins M φ ≤ overCoins M ψ := wsum_le fun z _ => h z
theorem over_plant (M : Box K) (e : M.E) (φ : M.Coins → ℝ≥0∞) : overCoins M φ = ∑' sd, unif M.Sd sd * overCoins M fun z =>
    ∑' cn, unif M.Cn cn * φ (update z.1 (M.dest e) sd, update z.2 e cn) :=
  (sum_plant e φ).symm.trans (tsum_congr fun _ => congrArg _ (wswap _ _ _))
theorem over_point (e : Bool) (g : K → K) :
    overCoins (pair K) (fun z => if g (z.2 (!e)) = z.2 e then 1 else 0) = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  rw [over_plant (pair K) e, ← psum_const (unif (pair K).Sd) (Fintype.card K : ℝ≥0∞)⁻¹]
  refine tsum_congr fun sd => congrArg _ ((congrArg (overCoins (pair K)) (funext fun z => ?_)).trans (over_const _ _))
  refine Eq.trans (tsum_congr fun cn => congrArg _ ?_) (point_sum (g (z.2 (!e))))
  cases e <;> simp
theorem real_of {x : ℝ} {m : ℕ} (h : ENNReal.ofReal x ≤ m * (Fintype.card K : ℝ≥0∞)⁻¹) : x ≤ m / Fintype.card K := by
  rw [inv_card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rwa [mul_one_div] at h
theorem two_le (f : (pair K).Public → K) (e : Bool) (z : (pair K).Coins) (x : K) (cl : Bool) :
    (if z.2 (!e) = x then (1 : ℝ≥0∞) else if z.2 false = z.2 true then 0 else if cl ∧ x = f (start z).pub then 1 else 0) ≤
      (if z.2 (!e) = x then 1 else 0) + if f (start z).pub = x then 1 else 0 := by
  by_cases a : z.2 (!e) = x
  · simp [a]
  by_cases b : f (start z).pub = x
  · rw [if_neg a, if_neg a, if_pos b, zero_add]; split_ifs <;> simp
  · rw [if_neg a, if_neg fun u : cl = true ∧ x = f (start z).pub => b u.2.symm, ite_self]; exact zero_le
theorem met' : Met K := fun k => by
  have m := asker_meets (K := K) fun _ => k
  have nn (pt e cl w real) : 0 ≤ waccepts pt .closed (asker fun _ : (pair K).Public => k) e cl w real := ENNReal.toReal_nonneg
  refine ⟨m, by simp [fails, Textbook.pr], fun pt hpt => ⟨fun s J hs => ?_, ?_⟩⟩
  · have at' (y : ℝ) (hy : 0 ≤ y) : ∑ e, wadvantage pt .closed (asker fun _ : (pair K).Public => k) e false (Real.tanh y) ≤ 0 := by
      refine Finset.sum_nonpos fun e _ => ?_
      have a (b) := accepts_asker hpt false (Weak.tanh_nonneg' hy) (Weak.tanh_lt_one' _).le (fun _ => k) e b
      rw [wtie _ _ _ _ _ _ _ _ _ _ _ m still, sub_nonpos, ← ENNReal.ofReal_le_ofReal_iff (nn ..), a, a]
      simp only [Bool.false_eq_true, false_and, if_false, if_true, ite_self, psum_const, point_sum, over_const]
      exact (over_point e id).le
    exact ⟨fun j _ => at' _ (by positivity), at' _ (by positivity)⟩
  · have one (e : Bool) : wadvantage pt .closed (asker fun _ : (pair K).Public => k) e true 1 ≤ 1 / Fintype.card K := by
      have a (b) := accepts_asker hpt true zero_le_one le_rfl (fun _ => k) e b
      have t : waccepts pt .closed (asker fun _ : (pair K).Public => k) e true 1 true ≤ (2 : ℕ) / Fintype.card K := real_of (by
        rw [a]
        refine (over_le _ fun z => wsum_le fun u _ => two_le (fun _ => k) e z _ true).trans (le_of_eq ?_)
        simp only [if_true, psum_const]
        rw [over_add, Nat.cast_two, two_mul]
        exact congrArg₂ (· + ·) (over_point e id) (over_point e fun _ => k))
      have f : 1 / (Fintype.card K : ℝ) ≤ waccepts pt .closed (asker fun _ : (pair K).Public => k) e true 1 false := by
        rw [← ENNReal.ofReal_le_ofReal_iff (nn ..), a, ← inv_card, ← over_const (pair K) (Fintype.card K : ℝ≥0∞)⁻¹]
        refine over_le _ fun z => (point_sum (z.2 (!e))).ge.trans (wsum_le fun u _ => ?_)
        simp only [Bool.false_eq_true, if_false]
        split_ifs <;> simp
      rw [wtie _ _ _ _ _ _ _ _ _ _ _ m still]
      push_cast at t
      linarith [show (2 : ℝ) / Fintype.card K = 1 / Fintype.card K + 1 / Fintype.card K by ring]
    unfold AtCalls
    rw [Fintype.sum_bool]
    linarith [one true, one false, show (2 : ℝ) / Fintype.card K = 1 / Fintype.card K + 1 / Fintype.card K by ring]
theorem needed : ReaderSeen K := fun pt hpt => by
  have a (b) := accepts_asker hpt true zero_le_one le_rfl (fun pub : (pair K).Public => pub.2 false) false b
  refine ⟨ENNReal.ofReal_eq_one.1 ((a true).trans ((congrArg (overCoins (pair K)) (funext fun z => ?_)).trans (over_const _ 1))), ?_⟩
  · simp only [if_true, psum_const]
    by_cases c : z.2 false = z.2 true
    · exact if_pos c.symm
    · rw [if_neg fun u => c u.symm, if_neg c]; exact if_pos ⟨trivial, rfl⟩
  · refine real_of (m := 2) ?_
    rw [a]
    refine (over_le _ fun z => wsum_le fun u _ => two_le (fun pub : (pair K).Public => pub.2 false) false z _ true).trans (le_of_eq ?_)
    simp only [Bool.false_eq_true, if_false, wsum_add, point_sum, over_const, Nat.cast_ofNat, two_mul]
theorem weakWitnesses : WeakClaim := ⟨met', needed⟩
end Adaptive.Tables.Witness
