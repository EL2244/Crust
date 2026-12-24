import Common.Ladder.Statement.Stock
import Common.Ladder.Proof.Verify
import Common.Tools.Law
/-! # The table of the random oracle under the simulator's written points

`view` is the hash as the forger sees it. A value is `Smooth` if it changes little when the view changes at one point,
summed over all points: a run with `n` calls of the hash reads `n` points at most. -/
noncomputable section
namespace Common.Ladder.Sim
open Classical Finset Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)}

variable (ν) in
/-- The state of the random oracles. -/
abbrev Tab := (World.romWith ν).env.σ
variable (ν) in
/-- The mean of `φ` over a run from the table `G`. -/
def run (p : (World.romWith ν).Prog α) (G : Tab ν) (φ : α → Tab ν → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (World.romWith ν).env.answer p G) fun r => φ r.1 r.2
def cell (G : Tab ν) (x : Bytes) : Option Out := G (.inl x)
def side (G : Tab ν) (z : Z) : Option (V z) := G (.inr z)
/-- The table with the value `v` at `x`. -/
def store {Q : Type} {R : Q → Type} (G : (x : Q) → Option (R x)) (x : Q) (v : R x) : (x : Q) → Option (R x) := update G x (some v)
theorem store_self {Q : Type} {R : Q → Type} (G : (x : Q) → Option (R x)) (x v) : store G x v x = some v := update_self ..
theorem store_ne {Q : Type} {R : Q → Type} (G : (x : Q) → Option (R x)) {x y} (e : y ≠ x) (v) : store G x v y = G y :=
  update_of_ne e ..
theorem store_comm {Q : Type} {R : Q → Type} (G : (x : Q) → Option (R x)) {x y} (e : x ≠ y) (v w) :
    store (store G x v) y w = store (store G y w) x v := update_comm e ..
def put (G : Tab ν) (x : Bytes) (o : Out) : Tab ν := store (R := Two (fun _ => Out) V) G (.inl x) o
def putSide (G : Tab ν) (z : Z) (v : V z) : Tab ν := store (R := Two (fun _ => Out) V) G (.inr z) v
variable (ν) in
/-- A call of another oracle. -/
def callSide (z : Z) : (World.romWith ν).Prog (V z) := call (R := Two (fun _ => Out) V) (.inr z)
theorem cell_put (G : Tab ν) (x o) : cell (put G x o) = update (cell G) x (some o) := funext fun y => by
  by_cases e : y = x
  · subst e; rw [update_self]; exact store_self (R := Two (fun _ => Out) V) G (.inl y) o
  · rw [update_of_ne e]; exact store_ne (R := Two (fun _ => Out) V) G (x := .inl x) (y := .inl y) (fun c => e (Sum.inl.inj c)) o
theorem side_put (G : Tab ν) (x o) : side (put G x o) = side G := funext fun z =>
  store_ne (R := Two (fun _ => Out) V) G (x := .inl x) (y := .inr z) Sum.inr_ne_inl o
theorem cell_putSide (G : Tab ν) (z v) : cell (putSide G z v) = cell G := funext fun y =>
  store_ne (R := Two (fun _ => Out) V) G (x := .inr z) (y := .inl y) Sum.inl_ne_inr v
theorem side_putSide (G : Tab ν) (z v) : side (putSide G z v) = update (side G) z (some v) := funext fun y => by
  by_cases e : y = z
  · subst e; rw [update_self]; exact store_self (R := Two (fun _ => Out) V) G (.inr y) v
  · rw [update_of_ne e]; exact store_ne (R := Two (fun _ => Out) V) G (x := .inr z) (y := .inr y) (fun c => e (Sum.inr.inj c)) v
theorem put_comm (G : Tab ν) {x y : Bytes} (e : x ≠ y) (o o') : put (put G x o) y o' = put (put G y o') x o :=
  store_comm (R := Two (fun _ => Out) V) G (x := .inl x) (y := .inl y) (fun c => e (Sum.inl.inj c)) o o'
theorem mean_random {Q : Type} {R : Q → Type} (μ : (x : Q) → PMF (R x)) (x : Q) (G : (x : Q) → Option (R x))
    (φ : R x → ((x : Q) → Option (R x)) → ℝ≥0∞) : mean (lawWith (Env.random μ).answer (call x) G) (fun r => φ r.1 r.2) =
      (G x).elim (mean (μ x) fun v => φ v (store G x v)) fun v => φ v G := by
  refine Eq.trans (congrArg (mean · _) (lawWith_call _ _ _)) ?_
  show mean (match G x with | some v => PMF.pure (v, G) | none => (μ x).map fun v => (v, store G x v)) _ = _
  cases G x
  · exact mean_map _ _ _
  · exact mean_pure _ _

section Run
variable {G : Tab ν} {φ φ' : α → Tab ν → ℝ≥0∞}
theorem run_pure (a : α) : run ν (pure a) G φ = φ a G := mean_pure _ _
theorem run_bind (p : (World.romWith ν).Prog β) (f : β → (World.romWith ν).Prog α) :
    run ν (p >>= f) G φ = run ν p G fun b G' => run ν (f b) G' φ := mean_lawWith_seq _ _ _ _ _
theorem run_map (f : β → α) (p : (World.romWith ν).Prog β) : run ν (f <$> p) G φ = run ν p G fun b G' => φ (f b) G' :=
  mean_lawWith_map _ _ _ _ _
theorem run_sample (p : PMF α) : run ν (sample p) G φ = mean p fun a => φ a G := mean_lawWith_sample _ _ _ _
theorem run_mono (p : (World.romWith ν).Prog α)
    (h : ∀ r ∈ (lawWith (World.romWith ν).env.answer p G).support, φ r.1 r.2 ≤ φ' r.1 r.2) : run ν p G φ ≤ run ν p G φ' :=
  mean_mono _ h
theorem run_le (p : (World.romWith ν).Prog α) {c : ℝ≥0∞} (h : ∀ a G, φ a G ≤ c) : run ν p G φ ≤ c := mean_le _ fun _ _ => h _ _
theorem run_add (p : (World.romWith ν).Prog α) : run ν p G (fun a G => φ a G + φ' a G) = run ν p G φ + run ν p G φ' :=
  mean_add _ _ _
theorem run_add_const (p : (World.romWith ν).Prog α) (c : ℝ≥0∞) : run ν p G (fun a G => φ a G + c) = run ν p G φ + c :=
  mean_add_const _ _ _
theorem run_hash {φ : Out → Tab ν → ℝ≥0∞} (x : Bytes) : run ν ((World.romWith ν).hash x) G φ =
    (cell G x).elim (mean (unif Out) fun o => φ o (put G x o)) fun o => φ o G :=
  mean_random (R := Two (fun _ => Out) V) _ (.inl x) G φ
theorem run_side {z : Z} {φ : V z → Tab ν → ℝ≥0∞} : run ν (callSide ν z) G φ =
    (side G z).elim (mean (ν z) fun v => φ v (putSide G z v)) fun v => φ v G :=
  mean_random (R := Two (fun _ => Out) V) _ (.inr z) G φ
theorem mem_hash {x : Bytes} {r : Out × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer ((World.romWith ν).hash x) G).support) :
    (cell G x = some r.1 ∧ r.2 = G) ∨ (cell G x = none ∧ r.2 = put G x r.1) :=
  random_answer _ (lawWith_call (World.romWith ν).env.answer (Sum.inl x) G ▸ hr)
/-- A value in the table stays. -/
theorem cell_keeps (p : (World.romWith ν).Prog α) {x o} (h : cell G x = some o) {r : α × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer p G).support) : cell r.2 x = some o := random_keeps _ p h hr
theorem cell_hash {x : Bytes} {r : Out × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer ((World.romWith ν).hash x) G).support) :
    cell r.2 x = some r.1 ∧ ∀ o, cell G x = some o → r.1 = o := random_call _ hr
end Run

/-! ## The view, and values that are smooth in it -/
/-- The hash as the forger sees it. -/
def view (T : Written) (G : Tab ν) (x : Bytes) : Option Out := (T.lookup x).elim (cell G x) fun e => some e.1
theorem view_nil (G : Tab ν) : view [] G = cell G := rfl
theorem view_cons (T : Written) (G : Tab ν) (x e) : view ((x, e) :: T) G = update (view T G) x (some e.1) := funext fun y => by
  by_cases c : y = x
  · subst c; simp [view]
  · simp [view, List.lookup_cons, c, beq_false_of_ne c]
theorem view_put {T : Written} {G : Tab ν} {x} (h : view T G x = none) (o) :
    view T (put G x o) = update (view T G) x (some o) := funext fun y => by
  by_cases c : y = x
  · subst c
    cases e : T.lookup y with
    | none => simp [view, e, cell_put]
    | some v => simp [view, e] at h
  · simp [view, cell_put, c]
theorem overlay_of_none {T : Written} {x} (h : T.lookup x = none) : overlay ν T x = (World.romWith ν).hash x := by
  rw [overlay, h]; rfl
theorem run_overlay {T : Written} {G : Tab ν} {φ : Out → Tab ν → ℝ≥0∞} (x : Bytes) : run ν (overlay ν T x) G φ =
    (view T G x).elim (mean (unif Out) fun o => φ o (put G x o)) fun o => φ o G := by
  cases e : T.lookup x with
  | none => rw [overlay_of_none e, run_hash, view, e]; rfl
  | some v => rw [overlay, view, e]; exact run_pure _
/-- The two states show the same values, except perhaps at the point `x`. -/
def Agree (x : Option Bytes) (T : Written) (G : Tab ν) (T' : Written) (G' : Tab ν) : Prop :=
  (∀ y, some y ≠ x → view T G y = view T' G' y) ∧ side G = side G'
/-- `ψ` is at most 1, depends on the view alone, and moves by `τ x` when the view changes at `x`, where `τ` sums to `n`. -/
def Smooth (n : ℕ) (ψ : Written → Tab ν → ℝ≥0∞) : Prop := (∀ T G, ψ T G ≤ 1) ∧ ∀ T G, ∃ τ : Option Bytes → ℝ≥0∞,
  τ none = 0 ∧ ∑' x, τ (some x) ≤ n ∧ ∀ x T' G', Agree x T G T' G' → ψ T' G' ≤ ψ T G + τ x
namespace Smooth
variable {n m : ℕ}
theorem const {c : ℝ≥0∞} (hc : c ≤ 1) : Smooth (ν := ν) n fun _ _ => c :=
  ⟨fun _ _ => hc, fun _ _ => ⟨0, rfl, by simp, fun _ _ _ _ => le_self_add⟩⟩
theorem mono {ψ : Written → Tab ν → ℝ≥0∞} (h : Smooth n ψ) (e : n ≤ m) : Smooth m ψ :=
  ⟨h.1, fun T G => let ⟨τ, a, b, c⟩ := h.2 T G; ⟨τ, a, b.trans (by exact_mod_cast e), c⟩⟩
theorem avg_of (p : PMF β) {ψ : β → Written → Tab ν → ℝ≥0∞} (s : β → Written × Tab ν) (h : ∀ b, Smooth n (ψ b)) :
    ∃ τ : Option Bytes → ℝ≥0∞, τ none = 0 ∧ ∑' x, τ (some x) ≤ n ∧ ∀ x (s' : β → Written × Tab ν),
      (∀ b, Agree x (s b).1 (s b).2 (s' b).1 (s' b).2) →
      mean p (fun b => ψ b (s' b).1 (s' b).2) ≤ mean p (fun b => ψ b (s b).1 (s b).2) + τ x := by
  choose τ a b c using fun b => (h b).2 (s b).1 (s b).2
  refine ⟨fun x => mean p fun b => τ b x, by simp [a], ?_, fun x s' e => ?_⟩
  · calc _ = mean p fun b => ∑' x, τ b (some x) := by
          unfold mean; rw [ENNReal.tsum_comm]; simp only [ENNReal.tsum_mul_left]
      _ ≤ _ := mean_le _ fun v _ => b v
  · rw [← mean_add]; exact mean_mono _ fun v _ => c v x _ _ (e v)
theorem avg (p : PMF β) {ψ : β → Written → Tab ν → ℝ≥0∞} (h : ∀ b, Smooth n (ψ b)) :
    Smooth n fun T G => mean p fun b => ψ b T G := by
  refine ⟨fun T G => mean_le _ fun b _ => (h b).1 _ _, fun T G => ?_⟩
  obtain ⟨τ, a, b, c⟩ := avg_of p (fun _ => (T, G)) h
  exact ⟨τ, a, b, fun x T' G' e => c x (fun _ => (T', G')) fun _ => e⟩
theorem write {ψ : Written → Tab ν → ℝ≥0∞} (h : Smooth n ψ) (x e) : Smooth n fun T G => ψ ((x, e) :: T) G := by
  refine ⟨fun _ _ => h.1 _ _, fun T G => ?_⟩
  obtain ⟨τ, a, b, c⟩ := h.2 ((x, e) :: T) G
  refine ⟨τ, a, b, fun y T' G' g => c y _ _ ⟨fun w hw => ?_, g.2⟩⟩
  simp only [view_cons, update_apply, g.1 w hw]
theorem read {ψ : Out → Written → Tab ν → ℝ≥0∞} (h : ∀ o, Smooth n (ψ o)) (y : Bytes) :
    Smooth (n + 1) fun T G => run ν (overlay ν T y) G fun o G' => ψ o T G' := by
  have one T G : run ν (overlay ν T y) G (fun o G' => ψ o T G') ≤ 1 := run_le _ fun o _ => (h o).1 _ _
  refine ⟨one, fun T G => ?_⟩
  have key : ∃ τ : Option Bytes → ℝ≥0∞, τ none = 0 ∧ ∑' x, τ (some x) ≤ n ∧ ∀ x T' G', x ≠ some y → Agree x T G T' G' →
      run ν (overlay ν T' y) G' (fun o G' => ψ o T' G') ≤ run ν (overlay ν T y) G (fun o G' => ψ o T G') + τ x := by
    cases e : view T G y with
    | some o =>
      obtain ⟨τ, a, b, c⟩ := (h o).2 T G
      refine ⟨τ, a, b, fun x T' G' hx g => ?_⟩
      rw [run_overlay, run_overlay, ← g.1 y hx.symm, e]; exact c x _ _ g
    | none =>
      obtain ⟨τ, a, b, c⟩ := avg_of (unif Out) (fun o => (T, put G y o)) h
      refine ⟨τ, a, b, fun x T' G' hx g => ?_⟩
      have e' : view T' G' y = none := (g.1 y hx.symm).symm.trans e
      rw [run_overlay, run_overlay, e', e]
      refine c x (fun o => (T', put G' y o)) fun o => ⟨fun w hw => ?_, by rw [side_put, side_put, g.2]⟩
      simp only [view_put e, view_put e', update_apply, g.1 w hw]
  obtain ⟨τ, a, b, c⟩ := key
  refine ⟨fun x => τ x + if x = some y then 1 else 0, by simp [a], ?_, fun x T' G' g => ?_⟩
  · have : ∑' x : Bytes, (if some x = some y then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [tsum_eq_single y (by simp +contextual), if_pos rfl]
    rw [ENNReal.tsum_add, this]; push_cast; gcongr
  · by_cases hx : x = some y
    · exact (one _ _).trans (by simp only [hx, if_true]; exact le_add_left le_add_self)
    · simpa only [hx, if_false, add_zero] using c x T' G' hx g
theorem readSide {z : Z} {ψ : V z → Written → Tab ν → ℝ≥0∞} (h : ∀ v, Smooth n (ψ v)) :
    Smooth n fun T G => run ν (callSide ν z) G fun v G' => ψ v T G' := by
  refine ⟨fun _ _ => run_le _ fun o _ => (h o).1 _ _, fun T G => ?_⟩
  cases e : side G z with
  | some v =>
    obtain ⟨τ, a, b, c⟩ := (h v).2 T G
    refine ⟨τ, a, b, fun x T' G' g => ?_⟩
    dsimp only
    rw [run_side, run_side, ← g.2, e]; exact c x _ _ g
  | none =>
    obtain ⟨τ, a, b, c⟩ := avg_of (ν z) (fun v => (T, putSide G z v)) h
    refine ⟨τ, a, b, fun x T' G' g => ?_⟩
    dsimp only
    rw [run_side, run_side, ← g.2, e]
    refine c x (fun v => (T', putSide G' z v)) fun v => ⟨fun w hw => ?_, by rw [side_putSide, side_putSide, g.2]⟩
    simpa only [view, cell_putSide] using g.1 w hw
theorem digest {ψ : Bytes → Written → Tab ν → ℝ≥0∞} (h : ∀ mu, Smooth n (ψ mu)) (k : PK) (m : Bytes) :
    Smooth (n + 2) fun T G => run ν (digest (overlay ν T) k m) G fun mu G' => ψ mu T G' := by
  simp only [digest_eq, run_bind, run_pure]
  exact read (fun tr => read (fun o => h _) _) _
/-- A written point may move into the table. -/
theorem into {ψ : Written → Tab ν → ℝ≥0∞} (h : Smooth n ψ) (G x e) : ψ [] (put G x e.1) ≤ ψ [(x, e)] G := by
  obtain ⟨τ, a, -, c⟩ := h.2 [(x, e)] G
  simpa only [a, add_zero] using c none [] (put G x e.1) ⟨fun y _ => by rw [view_cons, view_nil, view_nil, cell_put],
    (side_put ..).symm⟩
/-- A write at a point that no draw makes likely changes the mean little. -/
theorem rare {ψ : Written → Tab ν → ℝ≥0∞} (h : Smooth n ψ) (G : Tab ν) (p : PMF β) (pt : β → Bytes) {ε : ℝ≥0∞}
    (hp : ∀ x, mean p (fun b => ind (pt b = x)) ≤ ε) (w : β → ℝ≥0∞) (hw : ∀ b, w b ≤ 1) (o : Out) :
    mean p (fun b => w b * ψ [] (put G (pt b) o)) ≤ mean p (fun b => w b * ψ [] G) + n * ε := by
  obtain ⟨τ, -, b, c⟩ := h.2 [] G
  have hτ : mean p (fun b => τ (some (pt b))) ≤ n * ε := by
    calc _ = mean p fun b => ∑' x, τ (some x) * ind (pt b = x) := mean_congr _ fun b _ => by
          rw [tsum_eq_single (pt b) fun x hx => by rw [ind_neg (Ne.symm hx), mul_zero], ind_pos rfl, mul_one]
      _ = ∑' x, τ (some x) * mean p fun b => ind (pt b = x) := by
          simp only [← mean_mul]; unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ ≤ ∑' x, τ (some x) * ε := ENNReal.tsum_le_tsum fun x => by gcongr; exact hp x
      _ ≤ _ := by rw [ENNReal.tsum_mul_right]; gcongr
  refine le_trans ?_ (add_le_add_right hτ _)
  rw [← mean_add]
  refine mean_mono _ fun v _ => ?_
  have := c (some (pt v)) [] (put G (pt v) o) ⟨fun y hy => by
    rw [view_nil, view_nil, cell_put, update_of_ne fun e => hy (by rw [e])], (side_put ..).symm⟩
  calc w v * ψ [] (put G (pt v) o) ≤ w v * (ψ [] G + τ (some (pt v))) := by gcongr
    _ ≤ _ := by rw [mul_add]; gcongr; exact mul_le_of_le_one_left' (hw v)
end Smooth

/-! ## The size of the table, and collisions -/
/-- At most `h` points of the hash have a value. -/
def Small (h : ℕ) (G : Tab ν) : Prop := {x | cell G x ≠ none}.encard ≤ h
theorem Small.mono {h h' : ℕ} {G : Tab ν} (a : Small h G) (e : h ≤ h') : Small h' G := a.trans (by exact_mod_cast e)
theorem Small.put {h : ℕ} {G : Tab ν} (a : Small h G) (x o) : Small (h + 1) (put G x o) := by
  refine (Set.encard_le_encard (t := insert x {y | cell G y ≠ none}) fun y hy => ?_).trans
    ((Set.encard_insert_le _ _).trans (by push_cast; gcongr; exact a))
  by_cases e : y = x
  · exact .inl e
  · exact .inr (by simpa only [Set.mem_ofPred_eq, cell_put, update_of_ne e] using hy)
theorem mem_side {G : Tab ν} {z : Z} {r : V z × Tab ν} (hr : r ∈ ((World.romWith ν).env.answer (.inr z) G).support) :
    cell r.2 = cell G := by
  rcases random_answer _ hr with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
  exact cell_putSide G z r.1
theorem Small.run {p : (World.romWith ν).Prog α} {n h : ℕ} {G : Tab ν} (hp : p.Calls Sum.isLeft n) (a : Small h G)
    {r : α × Tab ν} (hr : r ∈ (lawWith (World.romWith ν).env.answer p G).support) : Small (h + n) r.2 := by
  induction p generalizing n h G with
  | ret b => rw [mem_pure.1 hr]; exact a.mono (by omega)
  | draw p k ih => obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) a hb
  | ask x k ih =>
    obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain x | z := x
    · have h1 : 1 ≤ n := hp.1
      have : Small (h + 1) y.2 := by
        rcases random_answer _ hy with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
        · exact a.mono (by omega)
        · exact a.put x y.1
      exact (ih y.1 (hp.2 y.1) this hb).mono (by show h + 1 + (n - 1) ≤ _; omega)
    · exact ih y.1 (hp.2 y.1) (by rw [Small, mem_side hy]; exact a) hb
/-- Two points share the first 64 bytes of their values, or those of `H(pk)` begin `pk`. -/
def Bad (pk : Bytes) (G : Tab ν) : Prop := ∃ x o, cell G x = some o ∧
  ((∃ x' o', x' ≠ x ∧ cell G x' = some o' ∧ take 64 o = take 64 o') ∨ (x = pk ∧ take 64 o = pk.take 64))
theorem Bad.keeps {pk : Bytes} {G : Tab ν} (b : Bad pk G) (p : (World.romWith ν).Prog α) {r : α × Tab ν}
    (hr : r ∈ (lawWith (World.romWith ν).env.answer p G).support) : Bad pk r.2 := by
  obtain ⟨x, o, e, c⟩ := b
  exact ⟨x, o, cell_keeps p e hr, c.imp_left fun ⟨x', o', a, b, c⟩ => ⟨x', o', a, cell_keeps p b hr, c⟩⟩
theorem bad_put (pk : Bytes) {h : ℕ} {G : Tab ν} (a : Small h G) (x : Bytes) :
    mean (unif Out) (fun o => ind (Bad pk (put G x o))) ≤ ind (Bad pk G) + (h + 1 : ℕ) / 2 ^ 512 := by
  let S : Set Bytes := insert (pk.take 64) ((fun y => ((cell G y).map (take 64)).getD []) '' {y | cell G y ≠ none})
  have hS : S.encard ≤ (h + 1 : ℕ) := (Set.encard_insert_le _ _).trans (by
    push_cast; gcongr; exact (Set.encard_image_le _ _).trans a)
  have mem {y o' o} (e : cell G y = some o') (c : take 64 o = take 64 o') : take 64 o ∈ S :=
    .inr ⟨y, by simp [e], by simp [e, c]⟩
  refine le_trans (mean_mono _ (g' := fun o => ind (Bad pk G) + ind (take 64 o ∈ S)) fun o _ =>
    (ind_mono ?_).trans (ind_or_le _ _)) ?_
  · rintro ⟨y, v, e, c⟩
    simp only [cell_put] at e c
    by_cases hy : y = x
    · subst hy
      rw [update_self] at e; obtain rfl := Option.some.inj e
      rcases c with ⟨x', o', ne, e', c⟩ | ⟨-, c⟩
      · rw [update_of_ne ne] at e'; exact .inr (mem e' c)
      · exact .inr (.inl c)
    · rw [update_of_ne hy] at e
      rcases c with ⟨x', o', ne, e', c⟩ | c
      · by_cases hx : x' = x
        · subst hx; rw [update_self] at e'; obtain rfl := Option.some.inj e'; exact .inr (mem e c.symm)
        · rw [update_of_ne hx] at e'; exact .inl ⟨y, v, e, .inl ⟨x', o', ne, e', c⟩⟩
      · exact .inl ⟨y, v, e, .inr c⟩
  · rw [mean_add, mean_const]; gcongr; exact mean_take_set 64 (by omega) S _ hS
theorem bad_le (pk : Bytes) {p : (World.romWith ν).Prog α} {n h : ℕ} {G : Tab ν} (hp : p.Calls Sum.isLeft n) (a : Small h G) :
    run ν p G (fun _ G' => ind (Bad pk G')) ≤ ind (Bad pk G) + (n * (h + n) : ℕ) / 2 ^ 512 := by
  induction p generalizing n h G with
  | ret b => exact (run_pure b).le.trans le_self_add
  | draw p k ih => exact (mean_lawWith_sample_seq _ _ p k G).le.trans (mean_le _ fun b _ => ih b (hp b) a)
  | ask x k ih =>
    obtain x | z := x
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hp.1; omega⟩
      refine (run_bind ((World.romWith ν).hash x) k).le.trans ?_
      rw [run_hash]
      cases e : cell G x with
      | some o => exact (ih o (n := n) (hp.2 o) a).trans (by gcongr <;> omega)
      | none =>
        refine (mean_mono _ fun o _ => ih o (n := n) (hp.2 o) (a.put x o)).trans ?_
        refine (mean_add_const (unif Out) _ _).le.trans ((add_le_add_left (bad_put pk a x) _).trans ?_)
        rw [add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
        gcongr
        nlinarith
    · refine (mean_lawWith_call_seq _ _ _ k G).le.trans (mean_le _ fun r hr => ?_)
      have := ih r.1 (n := n) (hp.2 r.1) (h := h) (G := r.2) (by rw [Small, mem_side hr]; exact a)
      rwa [show Bad pk r.2 = Bad pk G by simp only [Bad, mem_side hr]] at this
end Common.Ladder.Sim
