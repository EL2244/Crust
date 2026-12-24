import Ml87.ShortLived.Proof.VeiledDefer
import Ml87.ShortLived.Proof.SealedTop
-- A copy of `ShortLived.Proof.VeiledTop` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The bound of the box of hidden openings -/
noncomputable section
namespace ShortLived.Veiled
open Common Common.Hop Classical Function Sealed
open scoped ENNReal
variable {H St Sd D W : Type} {Pd : St → Type}
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] [∀ x, AddCommGroup (Pd x)] (m : ℕ)
variable (B : Caller (Call.Reply (H := H) (Sd := Sd) (D := D) (W := W) (Pd := Pd)))

/-- The player on openings that the box's caller gives. -/
def player : Caller (Below Sd D Pd) := (plain Kept.empty (keptHost m) Kept.verdict).run B
theorem kept_eq (late : Bool) : (kept H Sd D W Pd m late).chance B = (lazy (V := Shown.Ans Sd (Pair D Pd)) (fun _ => unif _)
    ((fun r => r.1 = true) <$> (player m B ()).serve (Shown.world (fun _ => unif _) m late) Shown.Box.empty) (fun _ => none) True).toReal := by
  refine (chance_plain _ _ _ _ _ _ (fun b _ => pure b) B).symm.trans ((chance_on ..).trans (congrArg _ ?_))
  rw [← mean_ind_true, lazy_map, mean_map, ← Shown.mean_ind_bool]
  exact (congrArg (fun p => mean (lazy _ p _) _) (Law.map_eq Prod.fst _).symm).trans (by rw [lazy_map, mean_map]; rfl)
theorem kept_le_early : (kept H Sd D W Pd m false).chance B ≤ Shown.chance (fun x => unif (Pair D Pd x)) m false (player m B ()) := by
  rw [kept_eq, Shown.chance]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_true, lazy_map, lazy_map, mean_map, mean_map]
  exact mean_mono _ fun r _ => ind_mono .inl
theorem late_eq_kept : Shown.chance (fun x => unif (Pair D Pd x)) m true (player m B ()) = (kept H Sd D W Pd m true).chance B := by
  rw [kept_eq, Shown.chance]; simp
variable {B} {N n : ℕ} {v : Gains}
/-- A layer with no oracles of its own makes at most `w` marked calls for a counted message and none for another. -/
theorem own_counted {Q Q' α α' σ : Type} {R : Q → Type} {R' : Q' → Type} (s₀ : σ) (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (l : α → σ → α') {o cnt : Q → Bool} {c : Q' → Bool} {A : Unit → Prog Q R α} {w : ℕ} (calls : Law.Calls cnt (A ()) N)
    (e : ∀ x s, ¬ o x → Law.Calls c (h x s) (w * (cnt x).toNat)) (le : w * N ≤ n) :
    (plain s₀ h l).Own o (onBelow c) A n := fun _ =>
  Pass.mine_mono (mine_counted (L := plain s₀ h l) (fun _ => 0) (d := 0) (fun x s hx =>
    (spends_of (calls_up (e x s hx)) (leaves_true _)).imp fun _ _ _ => Nat.zero_le _) (fun _ _ => trivial) calls) (by simpa using le)
/-- A host that makes one marked call at most for each counted call. -/
theorem calls_serve {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {cnt : Q → Bool} {c : Q' → Bool} (e : ∀ x s, Law.Calls c (h x s) (cnt x).toNat) {p : Prog Q R α} (s : σ)
    (calls : Law.Calls cnt p N) : Law.Calls c (p.serve h s) N := by
  induction p generalizing s N with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b s (calls b hb)
  | ask x k ih => exact calls_le (p := h x s) (e x s) (fun r => ih r.1 r.2 (calls.2 r.1)) (by have := calls.1; omega)
omit [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [∀ x, Fintype (Pd x)] in
theorem player_resists (cnt : Law.Calls Call.counts (B ()) N) (hn : N ≤ n) (hv : v.Bounds Call.isAsk B) {μ : ℝ} (pos : 0 ≤ μ) :
    Hide.Resists (player m B ()) μ (v.hideX 1 n μ) (v.hideE 1 n μ) := by
  have pro : (plain (Kept.empty : Kept H D W Pd) (keptHost (Sd := Sd) m) Kept.verdict).Profile Call.isAsk (· matches .ask _) id := by
    intro c s hc
    cases c with
    | ask x n => exact ⟨call (Sum.inl (Hide.Call.ask (x, n))), rfl, fun k => weigh_below rfl le_rfl⟩
    | _ => cases hc
  have calls (o : Hide.Call (Shown.Msg St) (St × Sd) → Bool) (w : ℕ) (send : ∀ y, o (.send y) = false)
      (look : ∀ y, (o (.look y)).toNat ≤ w) (c : Call H Sd D W Pd) (s : Kept H D W Pd) (hc : ¬ c.isAsk) :
      Law.Calls o (keptHost m c s) (w * c.counts.toNat) := by
    rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
    · exact absurd rfl hc
    · exact ⟨by simpa [Call.counts] using look _, fun _ => trivial⟩
    · trivial
    · simp only [keptHost]; split_ifs
      · exact ⟨by simp [send], fun | some _ => fun _ _ => trivial | none => trivial⟩
      · trivial
    · simp only [keptHost]; rcases s.num k with _ | j
      · trivial
      · dsimp only; rcases s.made j with _ | ⟨x, d, pad, w⟩
        · trivial
        · exact ⟨by simp [send], fun | some _ => trivial | none => trivial⟩
  have a := (passes _ _ _ _ _ _ _ _ _ _ _ _ pro).1 ⟨Kept.empty⟩ B v 0
    (own_counted _ _ _ (w := 0) cnt (calls _ 0 (fun _ => rfl) fun _ => le_rfl) (by simp)) hv
  have b : Law.Calls (· matches .look _) (player m B ()) n := by
    rw [player, run_plain]
    refine Law.calls_map.2 (Law.calls_mono (calls_serve (fun c s => ?_) _ cnt) hn)
    by_cases hc : c.isAsk
    · cases c with
      | ask x n => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => cases hc
    · simpa using calls _ 1 (fun _ => rfl) (fun _ => le_rfl) c s hc
  have := hides _ _ _ _ (player m B) (v.under id 0) n μ pos
    (Eq.mpr (congrArg ((v.under id 0).Bounds · (player m B)) (funext fun y => by cases y <;> rfl)) a)
    (calls_fewer (fun y e => by cases y <;> simp_all) b)
  simpa [Gains.under] using this
theorem lateOn_via {Z : Type} {V : Z → Type} (g : (p : St × Sd) → Prog Z V (D × Pd p.1)) (J : Set H) (z : Bool)
    (c : Call H Sd D W Pd) (s : Late H Sd D W Pd) : (lateOn call J z c s).via g = lateOn g J z c s := by
  have read (p : St × Sd) : ((s.cells p).elim (call p) pure : Prog _ (fun p => D × Pd p.1) _).via g = (s.cells p).elim (g p) pure := by
    cases s.cells p
    · exact bind_ret _
    · rfl
  rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
  · simp only [lateOn, via_map, read]
  · simp only [lateOn, via_map, read]
  · rfl
  · simp only [lateOn]; split_ifs <;> rfl
  · simp only [lateOn]; rcases s.made k with _ | ⟨x, d, body, p, f⟩ <;> rfl
theorem whole_le_late {M : ℕ} (pos : 0 < M) (le : M ≤ Fintype.card D) (cnt : Law.Calls Call.counts (B ()) N) (hn : N ≤ n)
    (hv : v.Bounds Call.isAsk B) :
    (whole H Sd D W Pd true).chance B ≤ (late Sd D W Pd (∅ : Set H)).chance B + v.factor 1 n M := by
  let L := plain (R' := fun p : St × Sd => D × Pd p.1) (Late.empty : Late H Sd D W Pd) (lateOn call ∅ true) Late.verdict
  have pro : L.Profile Call.isAsk (fun _ => true) id := by
    intro c s hc
    cases c with
    | ask x n =>
      refine ⟨up ((Late.cells s (x, n)).elim (call (x, n)) pure), via_map .., fun k => ?_⟩
      cases Late.cells s (x, n)
      · exact weigh_below rfl le_rfl
      · trivial
    | _ => cases hc
  have own : L.Own Call.isAsk (onBelow fun _ => true) B n := by
    refine own_counted _ _ _ (w := 1) cnt (fun c s hc => ?_) (by omega)
    rcases c with ⟨x, n⟩ | ⟨x, n⟩ | ⟨x, d⟩ | ⟨k, x, p, f⟩ | k
    · exact absurd rfl hc
    · simp only [lateOn]; cases s.cells (x, n)
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · trivial
    · simp only [lateOn]; split_ifs
      · trivial
      · exact fun _ _ => trivial
      · exact fun _ _ _ _ => trivial
    · simp only [lateOn]; rcases s.made k with _ | ⟨x, d, body, p, f⟩
      · trivial
      · exact fun _ _ _ _ => trivial
  have := factors _ _ D Pd Prod.fst (L.run B) _ M false pos le
    ((passes _ _ _ _ _ _ _ _ _ _ _ _ pro).1 ⟨Late.empty⟩ B v n own hv)
  have a : (factoring D Pd Prod.fst false).chance (L.run B) = (whole H Sd D W Pd true).chance B := by
    refine (chance_route _ _ _ _ call B).trans ?_
    simp only [lateOn_via]; rfl
  have b : (factoring D Pd Prod.fst true).chance (L.run B) = (late Sd D W Pd (∅ : Set H)).chance B := by
    refine (chance_route _ _ _ _ (SmallRange.factored Prod.fst) B).trans ?_
    simp only [lateOn_via, late_eq]
    congr 2
    funext z; cases z <;> rfl
  simpa [a, b, Gains.under] using this

theorem veiling : Veiling := by
  intro H St Sd D W Pd _ _ _ _ _ _ _ M N n B v pos le cnt hn hv m μ root
  obtain ⟨Z, V, C, out, ok, hid, early, late⟩ :=
    Shown.carry St Sd (Pair D Pd) (fun _ => unif _) (Fintype.card H) (player (Fintype.card H) B ())
  have near := player_resists (Fintype.card H) cnt (n := n) (by omega) hv (μ := μ) (by positivity) Z V C out ok hid
  have far := (late.trans_eq (late_eq_kept _ B)).trans ((kept_le_whole B).trans ((whole_le_whole pos le cnt).trans
    (add_le_add (whole_le_late pos le cnt (n := n) (by omega) hv) le_rfl)))
  have r : √(Hide.chance C true (player (Fintype.card H) B ()) out) ≤ root :=
    near.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) le_rfl)
  have z : 0 ≤ Hide.chance C true (player (Fintype.card H) B ()) out := ENNReal.toReal_nonneg
  have sq : Hide.chance C true (player (Fintype.card H) B ()) out ≤ root ^ 2 :=
    (Real.sq_sqrt z).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) r 2)
  refine ⟨?_, (Real.sqrt_nonneg _).trans r⟩
  linarith [early_le_kept pos le cnt (n := n) (by omega) hv, kept_le_early (Fintype.card H) B]
end ShortLived.Veiled
