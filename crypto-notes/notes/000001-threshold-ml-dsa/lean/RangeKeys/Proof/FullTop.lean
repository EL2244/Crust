import RangeKeys.Proof.FullRun
import RangeKeys.Proof.Top
import RangeKeys.Proof.Counts
import ShortLived.Proof.Rows
/-! # Counts of the two layers, and the claims on the full game -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Full
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {X : Dealing G} {Ev : Ending G → Prop} {Q Q' σ α β : Type} {R : Q → Type} {R' : Q' → Type} (E : Fin G.f ↪ Party G)

theorem spends_left {c : Q → Bool} {p : Prog Q R α} {k : ℕ} (h : p.Calls c k) (m : ℕ) :
    Law.Spends c p (m + k) fun _ n => m ≤ n := by
  induction p generalizing k with
  | ret a => exact Nat.le_add_right ..
  | draw l f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨h.1.trans (Nat.le_add_left ..), fun y => Nat.add_sub_assoc h.1 m ▸ ih y (h.2 y)⟩
theorem quiet {c : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} (h : p.Calls c 0) (h' : ∀ x, (f x).Calls c 0) :
    (p >>= f).Calls c 0 := .bind h h'
theorem calls_map' {c : Q → Bool} {p : Prog Q R α} {k : ℕ} (f : α → β) (h : Law.Calls c p k) : Law.Calls c (f <$> p) k :=
  calls_le (m := 0) h (fun _ => trivial) le_rfl
theorem calls_serve {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' (o x).toNat) {p : Prog Q R α} {k : ℕ} (hp : Law.Calls o p k) (s : σ) :
    Law.Calls o' (p.serve h s) k := by
  induction p generalizing k s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih => exact calls_le (hh x s).law (fun y => ih y.1 (hp.2 y.1) y.2) (Nat.add_sub_of_le hp.1).le

/-! ## The forger in the first game -/
def wrap (X : Dealing G) : Layer ((Rho × Mat) × Keys G) (Move.Reply (G := G) (X := X)) (Forgery G) ((Rho × Mat) × Keys G)
    (RangeKeys.Move.Reply (G := G)) (Forgery G) :=
  ⟨Notes G X, Own G X, Own.Ans, Own.law, fun i => pure (i, start X), plays E, fun f _ => pure f⟩
theorem toBase_eq (𝒜 : Adversary G X) : toBase E 𝒜 = (wrap E X).run 𝒜 := rfl
theorem own_calls (c : RangeKeys.Move G → Bool) (z : Own G X) : (own z).Calls (onBelow c) 0 := .call_zero rfl 0
theorem st_calls {c : Q → Bool} {n : ℕ} {f : Fin n → StateT σ (Prog Q R) α} (h : ∀ i u, (f i u).Calls c 0) (u : σ) :
    (each n f u).Calls c 0 := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih => 
    show Prog.Calls c (f 0 u >>= fun y => each n (fun i => f i.succ) y.2 >>= fun z => pure ((Fin.cons y.1 z.1 : Fin (n + 1) → α), z.2)) 0
    exact quiet (h 0 u) fun y => quiet (ih (fun i => h i.succ) y.2) fun _ => trivial
/-- A move makes the one call below that it names, or none. -/
theorem plays_calls (c : RangeKeys.Move G → Bool) (x : Move G X) (n : Notes G X) : (plays E x n).Calls (onBelow c)
    (match x with | .base y => (c y).toNat | .seeds κ l => (c (.ask κ l .spares)).toNat | _ => 0) := by
  cases x with
  | base y => exact .map (.call _)
  | draw e σ => refine .map ?_; cases (n.shown e).filter (·.1 = σ); exacts [own_calls .., trivial]
  | points κ i =>
    exact .ite (quiet (Count.quiet_each fun _ => own_calls ..) fun _ => quiet (own_calls ..) fun _ => trivial) trivial
  | seeds κ l =>
    refine .bind (b := 0) (.call _) fun v => ?_
    split
    · refine .map (st_calls (fun i => st_calls fun b u => ?_) _)
      split
      · unfold seedShare
        refine quiet ?_ fun _ => quiet (own_calls ..) fun _ => quiet (own_calls ..) fun _ => trivial
        cases u _; exacts [fun _ => trivial, trivial]
      · trivial
    · trivial
  | scores κ i φ =>
    simp only [plays]; split
    · exact .ite (quiet (Count.quiet_each fun _ => own_calls ..) fun _ => quiet (own_calls ..) fun _ _ => trivial) trivial
    · trivial
theorem wrap_profile : (wrap E X).Profile Move.isHash RangeKeys.Move.isHash (max · 1) := fun x n hx => by
  cases x with
  | base y =>
    refine ⟨move y, ?_, fun k => weigh_below hx (le_max_left ..)⟩
    cases y <;> first | rfl | cases hx
  | draw e σ =>
    refine ⟨_, rfl, fun k => ?_⟩
    show Weigh _ _ (((n.shown e).filter (·.1 = σ)).elim _ _) _
    cases (n.shown e).filter (·.1 = σ); exacts [weigh_side _ (le_max_right ..), trivial]
  | _ => cases hx
theorem wrap_own {𝒜 : Adversary G X} {n : ℕ} (h : Sends Move.isHash 𝒜 n) :
    (wrap E X).Own Move.isHash (onBelow RangeKeys.Move.isHash) 𝒜 0 ∧
      (wrap E X).Own Move.isHash (onBelow (!RangeKeys.Move.isHash ·)) 𝒜 n := by
  refine ⟨(Hop.owns _ _ _ _ _ _ _ _ (wrap E X) _ _ 𝒜 n h).2.1 (fun _ _ => 0) 0 ⟨fun _ => le_rfl, fun x s m hx => ?_, fun _ _ _ => trivial⟩,
    (Hop.owns _ _ _ _ _ _ _ _ (wrap E X) _ _ 𝒜 n h).2.1 (fun _ m => m) n ⟨fun _ => le_rfl, fun x s m _ => ?_, fun _ _ _ => trivial⟩⟩
  · refine spends_left (k := 0) ((plays_calls E _ x s).mono ?_) 0
    cases x <;> first | exact le_rfl | simpa [Move.isHash] using hx
  · refine spends_left ((plays_calls E _ x s).mono ?_) m
    cases x <;> first | exact Bool.toNat_le _ | exact zero_le_one
theorem toBase_asks {𝒜 : Adversary G X} {n m : ℕ} (h : Asks 𝒜 n m) : RangeKeys.Asks (toBase E 𝒜) n m :=
  ⟨(Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (wrap_profile E)).2.1 𝒜 n (wrap_own E h.1).2, fun i => by
    have a : Leaves (·.sigs.length ≤ m) (Prod.fst <$> (𝒜 i).serve (plays E) (start X)) :=
      RangeKeys.leaves_bind (leaves_serve (h.2 i) _ _) fun _ x => x
    exact RangeKeys.leaves_bind (leaves_serve a _ _) fun _ x => x⟩
theorem toBase_calls {𝒜 : Adversary G X} {k : ℕ} (h : ∀ i, Law.Calls Move.isHash (𝒜 i) k) (i) :
    Law.Calls RangeKeys.Move.isHash (toBase E 𝒜 i) k := by
  refine calls_map' _ (calls_serve (o := onBelow RangeKeys.Move.isHash) (fun y T => ?_)
    (calls_map' _ (calls_serve (fun x n => (plays_calls E _ x n).mono ?_) (h i) _)) _)
  · rcases y with x | z
    · exact .map (.call _)
    · simp only [keeps]; split; exacts [trivial, fun _ => trivial]
  · cases x <;> first | exact le_rfl | exact Nat.zero_le _

/-! ## The layer on the box -/
theorem seeded_quiet (y : Want G X) (h : ∀ e σ, y ≠ .draw e σ) : (seeded E y).Calls (onBelow (· matches .ask ..)) 0 := by
  have s (z : Side G X) : (side z).Calls (onBelow (· matches .ask ..)) 0 := .call_zero rfl 0
  have p (z : RangeKeys.Point G) : (seededPt (X := X) z).Calls (onBelow (· matches .ask ..)) 0 := by
    cases z
    exacts [s _, s _, quiet (.call_zero rfl 0) fun _ => quiet (s _) fun _ => trivial]
  cases y with
  | pt z => exact p z
  | draw e σ => exact absurd rfl (h e σ)
  | seedPts e => exact .map (s _)
  | maskPts κ i => exact .map (s _)
  | seedShare e l => exact quiet (.call_zero rfl 0) fun _ => quiet (s _) fun _ => trivial
  | score κ i φ =>
    exact quiet (Count.quiet_each fun _ => s _) fun _ => quiet (Count.quiet_each fun _ => p _) fun _ =>
      quiet (s _) fun _ _ => trivial
theorem quiet_of_only {p : Core G X α} (h : Only (fun y => ∀ e σ, y ≠ .draw e σ) p) :
    (p.via (seeded E)).Calls (onBelow (· matches .ask ..)) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask y k ih => exact .bind (b := 0) (seeded_quiet E y h.1) fun x => ih x (h.2 x)
theorem core_only (a sk) (x : Move G X) (s) (hx : ¬ x.isHash) : Only (fun y => ∀ e σ, y ≠ .draw e σ) (coreHost a sk x s) := by
  have c {y : Want G X} (h : ∀ e σ, y ≠ .draw e σ := by simp) : Only (fun y => ∀ e σ, y ≠ .draw e σ) (want y) := only_call h
  cases x with
  | base x => exact only_map _ (only_via (only_true _) fun _ _ => c)
  | draw e σ => exact absurd rfl hx
  | points κ i => simp only [coreHost]; split; exacts [only_seq (only_each fun _ => c) fun _ => only_seq c fun _ => trivial, trivial]
  | seeds κ l =>
    simp only [coreHost]; split
    · split; exacts [only_map _ (only_each fun _ => only_each fun _ => by split; exacts [c, trivial]), trivial]
    · trivial
  | scores κ i φ => simp only [coreHost]; split; exacts [only_map _ c, trivial]
theorem seeding_profile : (seeding E X Ev).Profile Move.isHash (· matches .ask ..) (max · 1) := fun x u hx => by
  cases x with
  | base y =>
    cases y with
    | hash x => exact ⟨side (.h x), rfl, fun k => weigh_side _ (le_max_right ..)⟩
    | commit e op => exact ⟨side (.g e op), rfl, fun k => weigh_side _ (le_max_right ..)⟩
    | _ => cases hx
  | draw e σ => exact ⟨box (.ask σ e), rfl, fun k => weigh_below rfl (le_max_left ..)⟩
  | _ => cases hx
theorem seeding_own {𝒜 : Adversary G X} {n : ℕ} (h : Sends Move.isHash 𝒜 n) :
    (seeding E X Ev).Own Move.isHash (onBelow (· matches .ask ..)) 𝒜 0 := by
  have s {γ : Type} (p : P γ) : (p.via fun x => side (G := G) (X := X) (.h x)).Calls (onBelow (· matches .ask ..)) 0 :=
    Count.via_quiet (g := fun x => side (.h x)) (fun _ => .call_zero rfl 0) p
  have f : ((seeding E X Ev).first ()).Calls (onBelow (· matches .ask ..)) 0 :=
    quiet (.sample _ 0) fun _ => quiet (Count.quiet_each fun _ => s _) fun _ => .pure _ 0
  exact (Hop.owns _ _ _ _ _ _ _ _ (seeding E X Ev) _ _ 𝒜 n h).2.1 (fun _ _ => 0) 0
    ⟨fun _ => spends_left (k := 0) f 0,
      fun x u _ hx => spends_left (k := 0) (.map (quiet_of_only E (core_only _ _ x _ hx))) 0, fun _ _ _ => (s _).law⟩

/-! ## The claims -/
variable {E} {w n m : ℕ}
theorem near (hG : G.Fit E w) (hX : X.Fit) {𝒜 : Adversary G X} {v : Gains} (hA : Asks 𝒜 n m) (hv : v.Bounds Move.isHash 𝒜) :
    √(chance 𝒜 Ev) ≤ √(RangeKeys.chance (toBase E 𝒜) Ev + v.hideE 1 0 (1 / q ^ 17) +
      (G.U * G.N * G.Λ) ^ 2 / (2 * q ^ 17)) + v.hideX 1 0 (1 / q ^ 17) := by
  have b := (Hop.passes _ _ _ _ _ _ _ _ _ _ _ _ (seeding_profile (Ev := Ev) E)).1 ⟨((0, 0), Classical.arbitrary _), .empty, ∅⟩ 𝒜 v 0
    (seeding_own E hA.1) hv
  have k := Hop.keys Op (Label G) (Label G) (fun _ => X.Bits × Op) Eq (drawLaw X) 1 ((seeding E X Ev).run 𝒜) (v.under (max · 1) 0)
    (fun x => card_le_one.2 fun a ha b hb => by simp only [mem_filter] at ha hb; exact ha.2.trans hb.2.symm)
    (by convert b using 2 with x; cases x <;> rfl)
  have a := late_le (E := E) (Ev := Ev) hX 𝒜
  simp only [Near, Gains.under, card_op, Nat.cast_one, max_self, mul_zero, add_zero, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul] at k
  refine (Real.sqrt_le_sqrt (chance_early hG 𝒜)).trans (k.trans (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl))
  rw [← mul_assoc]
  linarith
theorem le_lift (hG : G.Fit E w) (hX : X.Fit) {𝒜 : Adversary G X} {v : Rules} (hA : Asks 𝒜 n m) (hv : v.Bounds Move.isHash 𝒜) {y : ℝ}
    (h : RangeKeys.chance (toBase E 𝒜) Ev ≤ y) : chance 𝒜 Ev ≤ lift G v y := by
  rw [← Real.sq_sqrt (show 0 ≤ chance 𝒜 Ev from ENNReal.toReal_nonneg)]
  refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ((near (Ev := Ev) hG hX hA hv.1).trans ?_) 2
  gcongr
theorem toBase_bounds {𝒜 : Adversary G X} {v : Rules} (hA : Asks 𝒜 n m) (hv : v.Bounds Move.isHash 𝒜) :
    (v.under (max · 1) 0).Bounds RangeKeys.Move.isHash (toBase E 𝒜) :=
  rulesPass _ _ _ _ _ _ _ _ _ _ _ _ (wrap_profile E) ⟨start X⟩ 𝒜 v 0 (wrap_own E hA.1).1 hv
theorem reduces : Reduces := fun _ _ E _ hG hX _ _ _ _ hA hv => ⟨le_lift hG hX hA hv le_rfl, toBase_asks E hA, toBase_bounds hA hv⟩
theorem unforgeable_of (base : RangeKeys.Unforgeable) : Unforgeable := fun G _ E w hG hX W eS μ fit 𝒜 n m v hA hv =>
  le_lift hG hX hA hv ((base G E w hG W eS μ fit _ n m _ (toBase_asks E hA) (toBase_bounds hA hv)).trans (le_of_eq (by
    simp only [bound, Setting.lift, Rules.under, Gains.under, mul_zero, add_zero, max_self, show max 2 1 = 2 from rfl])))
theorem quantumly_of (base : RangeKeys.Unforgeable) : Quantumly := fun G X E w hG hX W eS μ fit 𝒜 k d h n m hc hA =>
  unforgeable_of base G X E w hG hX W eS μ fit _ n m _ hA ((rulesMeet _ _ _ _ _).2 𝒜 k d h hc)
theorem classical_step (hG : G.Fit E w) (hX : X.Fit) {𝒜 : Adversary G X} {k : ℕ} (hA : Asks 𝒜 n m) (hk : ∀ i, Law.Calls Move.isHash (𝒜 i) k) :
    chance 𝒜 Ev ≤ RangeKeys.chance (toBase E 𝒜) Ev + (k + (G.U * G.N * G.Λ) ^ 2) / q ^ 17 := by
  have b := near (Ev := Ev) hG hX hA ((Hop.meets _ _ _ _ _).1 𝒜 k hk)
  have s0 : 0 ≤ RangeKeys.chance (toBase E 𝒜) Ev := ENNReal.toReal_nonneg
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  simp only [Gains.counted, add_zero, Nat.cast_one, one_mul, Nat.cast_zero] at b
  rw [Real.sqrt_le_sqrt_iff (by positivity)] at b
  have t : (k : ℝ) * (1 / (q : ℝ) ^ 17) + (G.U * G.N * G.Λ) ^ 2 / (2 * (q : ℝ) ^ 17) ≤ (k + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 := by
    rw [mul_one_div, ← div_div, ← add_div]; refine div_le_div_of_nonneg_right ?_ q0.le
    nlinarith [sq_nonneg ((G.U : ℝ) * G.N * G.Λ)]
  linarith
theorem classically_of (base : RangeKeys.Classically) : Classically := fun G X E w hG hX W eS μ fit 𝒜 k n m hA hk => by
  intro c
  have a := classical_step (Ev := Ending.Forged) hG hX hA hk
  have b := base G E w hG W eS μ fit _ k n m (toBase_asks E hA) (toBase_calls E hk)
  have q0 : (0 : ℝ) < (q : ℝ) ^ 17 := by norm_num [q]
  have t : ((k : ℝ) + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 ≤ (c + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 := by
    refine div_le_div_of_nonneg_right ?_ q0.le
    simp only [c]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) (G.extra w n m)]
  simp only at b
  rw [mul_div_assoc]
  linarith
theorem atRows_of (base : RangeKeys.AtRows) : AtRows := fun G X E w hG hX row hr hU hΛ 𝒜 k n m hA hk hc => by
  have a := classical_step (Ev := Ending.Forged) hG hX hA hk
  have b := base G E w hG row hr hU hΛ _ k n m (toBase_asks E hA) (toBase_calls E hk) hc
  have c0 : (k : ℝ) ≤ 2 ^ 130 := by exact_mod_cast (by omega : k ≤ 2 ^ 130)
  have c3 : (G.U : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have c4 : (G.N : ℝ) ≤ 128 := by exact_mod_cast hG.size.2
  have c5 : (G.Λ : ℝ) ≤ 2 ^ 13 := by exact_mod_cast hΛ
  have t2 : ((k : ℝ) + (G.U * G.N * G.Λ) ^ 2) / (q : ℝ) ^ 17 ≤ (2 ^ 130 + (2 ^ 40 * 128 * 2 ^ 13) ^ 2) / (q : ℝ) ^ 17 := by gcongr
  have t4 : ((2 : ℝ) ^ 128 + (2 ^ 40 * 128 * 2 ^ 13) ^ 2) / (q : ℝ) ^ 17 + 1 / 2 ^ 250 ≤ 1 / 2 ^ 249 := by norm_num [q]
  linarith
end RangeKeys.Full
