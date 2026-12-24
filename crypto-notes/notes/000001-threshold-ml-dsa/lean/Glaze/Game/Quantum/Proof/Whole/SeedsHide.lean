import JointTest.Quantum.Proof.Pass
import Common.Tools.OracleTable
import Common.OracleGames.Proof.Chains
/-! # Tables that differ at hidden points, against calls in superposition -/
noncomputable section
namespace Glaze.Game.Quantum.Whole.Unseed
open Common Common.Hop Classical Function
open JointTest.Quantum.Proof (Forwards plain plain_run profile_plain spends_up)
open scoped ENNReal
variable {I Q Q' W α σ Ω : Type} {R : Q → Type} {R' : Q' → Type} {U : W → Type}

/-! ## Bounds in root form as families of lines -/
theorem line_of_near {l r x e t : ℝ} (h : Near l r x e) (l0 : 0 ≤ l) (b0 : 0 ≤ r + e) (t0 : 0 < t) :
    l ≤ (1 + t) * (r + e) + (1 + 1 / t) * x ^ 2 := by
  have a := chains.2.2.2 _ _ _ _ l0 h
  have s := Real.sq_sqrt b0
  generalize √(r + e) = s₀ at a s
  have : 1 / t * (t * s₀ - x) ^ 2 = t * s₀ ^ 2 - 2 * s₀ * x + 1 / t * x ^ 2 := by field_simp; ring
  have := mul_nonneg (one_div_pos.2 t0).le (sq_nonneg (t * s₀ - x))
  rw [← s]; nlinarith
theorem near_of_lines {l r x e : ℝ} (b0 : 0 ≤ r + e) (x0 : 0 ≤ x) (h : ∀ t, 0 < t → l ≤ (1 + t) * (r + e) + (1 + 1 / t) * x ^ 2) :
    Near l r x e := by
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have s := Real.sq_sqrt b0
  have s0 := Real.sqrt_nonneg (r + e)
  rw [← s] at h
  generalize √(r + e) = s₀ at *
  have t0 : 0 < (x + ε / 2) / (s₀ + ε / 2) := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, (h _ t0).trans (le_trans (b := (1 + (x + ε / 2) / (s₀ + ε / 2)) * (s₀ + ε / 2) ^ 2 +
    (1 + 1 / ((x + ε / 2) / (s₀ + ε / 2))) * (x + ε / 2) ^ 2) (by gcongr <;> linarith) (le_of_eq ?_))⟩
  field_simp; ring

/-! ## Programs under hosts -/
theorem serve_at {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {r : (x : Q) → Prog Q' R' (R x)} {s : σ} (e : ∀ x, h x s = (·, s) <$> r x)
    (p : Prog Q R α) : p.serve h s = (·, s) <$> p.via r := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs _ l k ih => exact congrArg (Prog.draw l) (funext ih)
  | hc x k ih => simp only [serve_seq, serve_call, e, bind_map_left, ih, Common.via_bind, via_call, _root_.map_bind]
theorem quiet_serve {c : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x s, Law.Calls c (h x s) 0) (p : Prog Q R α) (s : σ) :
    Law.Calls c (p.serve h s) 0 := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b s
  | ask x k ih => exact calls_add (m := 0) (e x s) fun r => ih r.1 r.2
theorem quiet_via {c : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (e : ∀ x, Law.Calls c (r x) 0) (p : Prog Q R α) :
    Law.Calls c (p.via r) 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact calls_add (m := 0) (e x) ih

/-! ## The host -/
variable (ν : (w : W) → PMF (U w))
/-- A message reads the oracle, and a call reads the table first. -/
def route (T : Tab U) : (c : Hide.Call W W) → Prog W U (c.Reply U U)
  | .send w => call w
  | .ask w | .look w => (T w).elim (call w) pure
/-- The chance that the player accepts when its calls read the table first. -/
def worth (D : Hide.Player U U Bool) (T : Tab U) : ℝ≥0∞ := lazy ν (D.via (route T)) (fun _ => none) true
variable (μ : PMF Ω) (T : Ω → Tab U) (T' : Tab U)
/-- World true reads a drawn table, and world false a fixed one. -/
abbrev host : Hide.Host U U U where
  σ := Ω
  ν := ν
  start := sample μ
  send w t := (·, t) <$> call w
  read b t w := ((if b then T t else T') w).elim (call w) pure
  hit t w := pure (decide (T t w ≠ T' w))
theorem host_ok : (host ν μ T T').Ok := by
  refine ⟨fun b t w => ?_, fun _ _ => trivial, fun g t w e => ?_⟩
  · simp only [host]
    cases (if b then T t else T') w
    exacts [fun _ => trivial, trivial]
  · have : T t w = T' w := by_contra fun c => by simpa [host, fixed_pure, c] using congrArg (· true) e
    simp [host, this]
theorem chance_host (b : Bool) (D : Hide.Player U U α) (out : α → Ω → Bool) :
    Hide.chance (host ν μ T T') b D (fun a t => pure (out a t)) =
      (mean μ fun t => mean (lazy ν (D.via (route (if b then T t else T'))) fun _ => none) fun a => ind (out a t)).toReal := by
  refine congrArg ENNReal.toReal ((bind_true ..).trans (congrArg _ (funext fun t => ?_)))
  have := serve_at (h := (host ν μ T T').answer b) (r := route (if b then T t else T')) (s := t) (fun c => by cases c <;> rfl) D
  show lazy ν (D.serve _ t >>= _) _ true = _
  rw [this, bind_map_left, ← map_eq_bind, lazy_map, ← mean_ind_eq, mean_map]
variable {ν μ T T'} {ε : ℝ}
theorem hidden (ε0 : 0 ≤ ε) (h : ∀ w, mean μ (fun t => ind (T t w ≠ T' w)) ≤ .ofReal ε) : Hide.Hidden (host ν μ T T') ε := fun P => by
  have e : (fun (o : Option W) t => o.elim (pure false) ((host ν μ T T').hit t)) = fun o t => pure (o.any fun w => decide (T t w ≠ T' w)) := by
    funext o t; cases o <;> rfl
  rw [Hide.names, e, chance_host]
  refine ENNReal.toReal_le_of_le_ofReal ε0 ?_
  simp only [Bool.false_eq_true, if_false]
  rw [mean_comm]
  refine mean_le _ fun o _ => ?_
  cases o with
  | none => simp [ind]
  | some w => simpa using h w
/-- **Hidden points.** Code runs an adversary, and answers its oracle calls by single calls and all else by messages. If each point has another entry in
a drawn table than in a fixed one with chance at most ε, the adversary gains by hiding alone. -/
theorem near_worth {o : Q → Bool} {A : I → Prog Q R α} {v : Gains} (b : v.Bounds o A)
    (c : _root_.Quantum.Code I R α Unit (Hide.Call.Reply U U) Bool) {i s} (first : c.first () = pure (i, s))
    (fw : Forwards o (· matches .ask _) c.host) (quiet : ∀ x s, ¬ o x → Law.Calls (fun y => !y matches .send _) (c.host x s) 0)
    (last : ∀ a s, Law.Calls (fun y => !y matches .send _) (c.last a s) 0)
    (ε0 : 0 ≤ ε) (h : ∀ w, mean μ (fun t => ind (T t w ≠ T' w)) ≤ .ofReal ε) :
    Near (mean μ fun t => worth ν (c.run A ()) (T t)).toReal (worth ν (c.run A ()) T').toReal (v.hideX 1 0 ε) (v.hideE 1 0 ε) := by
  have less {m : Hide.Call W W → Bool} (l : ∀ w, m (.send w) = false) {β : Type} {p : Hide.Player U U β}
      (u : Law.Calls (fun y => !y matches .send _) p 0) : Law.Calls m p 0 := by
    induction p with
    | ret a => trivial
    | draw q k ih => exact fun a ha => ih a (u a ha)
    | ask y k ih =>
      rcases y with w | w | w
      · exact ⟨by simp [l], fun r => by simpa using ih r (u.2 r)⟩
      all_goals exact absurd u.1 (by simp)
  have mine (p : Prog Q R α) : ∀ s, (plain c).Mine o (onBelow (· matches .ask _)) p s 0 := by
    induction p with
    | ret a => exact fun s => Law.calls_iff.2 (spends_up (Law.calls_iff.1 (less (fun _ => rfl) (last a s))))
    | draw q k ih => exact fun s a _ => ih a s
    | ask x k ih =>
      intro s; unfold Layer.Mine; split_ifs with hx
      · exact fun r => ih r s
      · exact spends_up (Law.spends_of_calls (less (fun _ => rfl) (quiet x s hx)) le_rfl fun r m _ => Pass.mine_mono (ih r.1 r.2) m.zero_le)
  have gains := (passes _ _ _ _ _ _ _ _ (plain c) o _ id (profile_plain fw)).1 ⟨s⟩ A v 0 (fun _ => by
    simp only [plain, first]; exact mine _ s) b
  rw [JointTest.Quantum.Proof.under_id, plain_run] at gains
  have looks : Law.Calls (· matches .look _) (c.run A ()) 0 := by
    rw [_root_.Quantum.Code.run, first, pure_bind]
    refine calls_add (m := 0) (quiet_serve (fun x s => ?_) _ _) fun r => less (fun _ => rfl) (last ..)
    by_cases hx : o x
    · rcases fw x s hx with ⟨r, e⟩ | ⟨y, m, hy, e⟩ <;> rw [e]
      · trivial
      · cases y <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | cases hy
    · exact less (fun _ => rfl) (quiet x s hx)
  have := hides _ _ _ _ (c.run A) v 0 ε ε0 (by convert gains using 2 with y; cases y <;> rfl) (by convert looks using 2 with y; cases y <;> rfl) _ _
    (host ν μ T T') (fun a _ => pure a) (host_ok ..) (hidden ε0 h)
  rw [chance_host (out := fun a _ => a), chance_host (out := fun a _ => a)] at this
  simpa only [worth, mean_ind_eq, if_true, Bool.false_eq_true, if_false, mean_const] using this

end Glaze.Game.Quantum.Whole.Unseed
