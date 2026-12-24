import Channels.Statement.Draws
import Channels.Proof.Secrecy
/-! From expanded draws to ideal ones, one session at a time. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

theorem host_congr {Q Q' α σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h h' : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (g : (x : Q') → τ → Closed (R' x × τ)) (e : ∀ x s t ψ, ex ((h x s).serve g t) ψ = ex ((h' x s).serve g t) ψ)
    (p : Prog Q R α) (s : σ) (t : τ) (ψ : (α × σ) × τ → ℝ≥0∞) :
    ex ((p.serve h s).serve g t) ψ = ex ((p.serve h' s).serve g t) ψ := by
  induction p generalizing s t with
  | ret a => rfl
  | draw p k ih => simp only [serve_draw, ex_draw, ih]
  | ask x k ih => simp only [serve_ask, serve_bind, ex_bind, ih, e]

variable (G : Setting) (F : Key → Bytes → Blocks) (n m N : ℕ) (fake : Option Key) (A : Timed) (P : Prop × State → Prop) (k : ℕ)

def atHybrid (get : Bytes → Keyed Blocks) : ℝ≥0∞ :=
  ex ((A.serve (hybrid G F n m fake call k get) start).serve (store G.toSuite N) ([], [])) fun r => Consensus.ind (P r.1)

theorem hybrid_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → Prog Q' R' (R x))
    (ask : KeyCall → Prog Q R (Option Bytes)) (get : Bytes → Prog Q R Blocks) (c : Call × Bytes) (st : State) :
    (hybrid G F n m fake ask k get c st).via H =
      hybrid G F n m fake (fun c => (ask c).via H) k (fun x => (get x).via H) c st := by
  simp only [hybrid, answer_via, boxOf, Box.via, map_eq, via_bind, via_ret, apply_ite (Prog.via H), expanded, sample_eq,
    draw_bind, ret_bind, via_draw]
theorem ex_toSource (w : Bytes → Closed Blocks) :
    ex ((toSource G F n m N fake A P k).via (outer w)) Consensus.ind =
      atHybrid G F n m N fake A P k fun x => (w x).via fun e => e.elim := by
  simp only [toSource, map_eq, via_bind, via_ret, pass_via, via_serve (inner w), hybrid_via, ex_bind, ex_ret, call_eq,
    via_ask, inner, bind_ret]
  rfl

theorem hybrid_calls (c : Call × Bytes) (st : State) :
    let p : Both Blocks _ := hybrid G F n m fake (fun c => call (Sum.inl c)) k (fun x => call (Sum.inr x)) c st
    p.Calls Sum.isRight 0 ∨
      st.sessions.length = k ∧ p.Calls Sum.isRight 1 ∧ Leaves (fun r => k < r.2.sessions.length) p := by
  obtain ⟨x, aux⟩ := c
  by_cases e : st.sessions.length = k
  · cases x with
    | dial i ns peer =>
      simp only [hybrid, answer, e, lt_irrefl, if_false, if_true]
      split
      · split
        · exact .inr ⟨trivial, ⟨le_rfl, fun _ => trivial⟩, fun _ => by show k < _; rw [add_length]; omega⟩
        · exact .inl trivial
      · exact .inl trivial
    | listen i ns peer ek =>
      simp only [hybrid, answer, e, lt_irrefl, if_false, if_true]
      split
      · split
        · exact .inr ⟨trivial, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
            fun _ _ => by show k < _; rw [add_length]; omega⟩
        · exact .inl trivial
      · exact .inl trivial
    | _ =>
      refine .inl ?_
      simp only [hybrid, answer, bind_eq, map_eq, pure_eq, call_eq, ask_bind, ret_bind]
      repeat' first | trivial | split | refine ⟨le_rfl, fun _ => ?_⟩
  · refine .inl ?_
    cases x <;>
      simp only [hybrid, answer, boxOf, expanded, if_neg e, bind_eq, map_eq, pure_eq, call_eq, sample_eq, ask_bind,
        ret_bind, draw_bind] <;>
      repeat' first | trivial | split | refine ⟨le_rfl, fun _ => ?_⟩ | intro _
theorem source_calls (st : State) :
    (A.serve (hybrid G F n m fake (fun c => call (Sum.inl c)) k fun x => call (Sum.inr x)) st : Both Blocks _).Calls Sum.isRight
      (if st.sessions.length ≤ k then 1 else 0) := by
  induction A generalizing st with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b st
  | ask x f ih =>
    rcases hybrid_calls G F n m fake k x st with h | ⟨e, h, u⟩
    · rw [← Nat.zero_add (ite _ _ _)]
      refine calls_bind (P := fun r => Moves st r.2) h (by unfold hybrid; exact answer_moves ..) fun r mv => calls_mono (ih r.1 r.2) ?_
      have := mv.length
      split <;> split <;> omega
    · rw [if_pos e.le]
      exact calls_bind (b := 0) h u fun r lt => by simpa only [if_neg lt.not_ge] using ih r.1 r.2
theorem one_draw : OneDraw := fun G F N n m fake A P k =>
  calls_map (pass_calls (calls_mono (source_calls G F n m fake A k start) (by split <;> omega)) _) _

theorem hybrid_early : atHybrid G F n m N fake A P k (expanded F) =
    ∑' e, unif Key e * atHybrid G F n m N fake A P k fun x => pure (F e x) := by
  have same : ∀ e x (s : State), s.sessions.length ≠ k →
      hybrid G F n m fake call k (fun x => pure (F e x)) x s = hybrid G F n m fake call k (expanded F) x s := by
    intro e x s h
    simp only [hybrid, if_neg h]
  refine early (Used := fun s => k < s.sessions.length) _ (unif Key) (fun b x s h => same b x s h.ne')
    (fun x s h => leaves_mono (answer_moves ..) fun _ mv => h.trans_le mv.length) (fun x s _ => ?_) A start _ _
  by_cases e : s.sessions.length = k
  swap
  · exact .inl fun b => same b x s e
  obtain ⟨x, aux⟩ := x
  cases x with
  | dial i ns peer =>
    simp only [hybrid, answer, e, lt_irrefl, if_false, if_true]
    split
    · split
      · exact .inr ⟨fun _ _ => rfl, fun _ => by show k < _; rw [add_length]; omega⟩
      · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
  | listen i ns peer ek =>
    simp only [hybrid, answer, e, lt_irrefl, if_false, if_true]
    split
    · split
      · exact .inr ⟨fun _ _ => rfl, fun _ _ => by show k < _; rw [add_length]; omega⟩
      · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
  | _ => exact .inl fun _ => rfl

theorem hybrid_next : (atHybrid G F n m N fake A P k fun _ => sample (unif Blocks)) =
    atHybrid G F n m N fake A P (k + 1) (expanded F) := by
  unfold atHybrid
  congr 3
  funext c st
  simp only [hybrid, ite_self]
  congr 2
  by_cases a : st.sessions.length < k
  · rw [if_pos a, if_pos (by omega)]
  · by_cases b : st.sessions.length = k
    · rw [if_neg a, if_pos b, if_pos (by omega)]
    · rw [if_neg a, if_neg b, if_neg (by omega)]

theorem hop_source : prfOf F (toSource G F n m N fake A P k) =
    (atHybrid G F n m N fake A P k (expanded F)).toReal - (atHybrid G F n m N fake A P (k + 1) (expanded F)).toReal := by
  have : fresh (X := Bytes) (unif Blocks) = outer fun _ => sample (unif Blocks) := by
    funext c; cases c with
    | inl e => exact e.elim
    | inr x => rfl
  rw [prfOf, prf_eq, chance_eq, chance_eq, once _ _ (one_draw G F N n m fake A P k), this, ex_draw, hybrid_early,
    ← hybrid_next]
  simp only [ex_toSource]
  rfl

theorem draws : Draws := fun G F N n m fake A P u => by
  have e : ∀ p : Keyed (Prop × State), chance (P <$> close G N p) =
      (ex (p.serve (store G.toSuite N) ([], [])) fun r => Consensus.ind (P r.1)).toReal := fun p => by
    rw [chance_map]; exact congrArg _ (ex_bind _ _ _)
  have e0 : chance (P <$> close G N (runDrawn G F n m fake A)) = (atHybrid G F n m N fake A P 0 (expanded F)).toReal := by
    rw [e, runDrawn, atHybrid]
    congr 4
    funext c st
    simp only [hybrid, Nat.not_lt_zero, if_false, ite_self]
  have en : chance (P <$> close G N (run G n m fake A.plain)) = (atHybrid G F n m N fake A P n (expanded F)).toReal := by
    rw [e, run, Timed.plain, serve_via, atHybrid]
    refine congrArg _ (host_congr _ (fun c st t ψ => ?_) A start _ _)
    obtain ⟨x, aux⟩ := c
    simp only [call_eq, serve_ask, serve_ret, Prod.mk.eta, bind_ret]
    cases x with
    | dial i ns peer =>
      simp only [hybrid, answer]
      split
      · split
        · simp only [real, u.1]
          exact mean_map _ _ _
        · rfl
      · rfl
    | listen i ns peer ek =>
      simp only [hybrid, answer]
      split
      · split
        · rename_i h
          simp only [if_pos h.1, real, u.2]
          exact mean_map _ _ _
        · rfl
      · rfl
    | _ => rfl
  rw [e0, en]
  simp only [hop_source]
  rw [← Finset.sum_range_sub' fun k => (atHybrid G F n m N fake A P k (expanded F)).toReal]
  exact Finset.abs_sum_le_sum_abs _ _

end Channels
