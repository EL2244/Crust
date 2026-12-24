import Channels.Proof.Rank
import Common.Tools.Mean
/-! The hops for one pair of sessions. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable {G : Setting} {n m N d l k : ℕ} {fake : Option Key}
section Early
variable (K : Store) (A : Adversary) (ψ : (Prop × State) × Store → ℝ≥0∞)

theorem seed_early :
    ex ((A.serve (answer G n m call (real G) fake) start).serve (store G.toSuite N) K) ψ =
      ∑' seed, G.seeds seed *
        ex ((A.serve (answer G n m call (given G d 0 (some seed) none) fake) start).serve (store G.toSuite N) K) ψ := by
  have same : ∀ b x (s : State), s.sessions.length ≠ d →
      answer G n m call (given G d 0 (some b) none) fake x s = answer G n m call (real G) fake x s := by
    intro b x s h
    cases x <;> first | rfl | simp only [answer, given, if_neg h]
  refine early (Used := fun s => d < s.sessions.length) _ G.seeds (fun b x s h => same b x s h.ne')
    (fun x s h => leaves_mono (answer_moves ..) fun _ mv => h.trans_le mv.length) (fun x s _ => ?_) A start K ψ
  by_cases e : s.sessions.length = d
  swap
  · exact .inl fun b => same b x s e
  cases x with
  | dial i ns peer =>
    simp only [answer]
    split
    · split
      · simp only [given, if_pos e]
        exact .inr ⟨fun _ _ => rfl, fun _ => by show d < _; rw [add_length]; omega⟩
      · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
  | _ => exact .inl fun _ => rfl

/-- A value that the answer of rank k draws may be drawn before the run. -/
theorem early_at {β : Type} (μ : PMF β) (f : Option Key) {lazy : ℕ → Box KeyCall fun _ => Option Bytes}
    {eager : β → ℕ → Box KeyCall fun _ => Option Bytes}
    (same : ∀ b l x (s : State), s.sessions.length ≠ l →
      answer G n m call (eager b l) f x s = answer G n m call (lazy l) f x s)
    (step : ∀ x (s : State), let l := s.sessions.length
      (∀ b, answer G n m call (eager b l) f x s = answer G n m call (lazy l) f x s) ∨
      (∀ t φ, ex ((answer G n m call (lazy l) f x s).serve (store G.toSuite N) t) φ =
        ∑' b, μ b * ex ((answer G n m call (eager b l) f x s).serve (store G.toSuite N) t) φ) ∧
      ∀ b, Leaves (fun r => r.2.sessions.length ≠ l) (answer G n m call (eager b l) f x s)) :
    ex ((A.serve (fun x s => answer G n m call (lazy (target G d k x s)) f x s) start).serve (store G.toSuite N) K) ψ =
      ∑' b, μ b * ex ((A.serve (fun x s => answer G n m call (eager b (target G d k x s)) f x s) start).serve
        (store G.toSuite N) K) ψ := by
  refine early (lazy := fun x s => answer G n m call (lazy (target G d k x s)) f x s)
    (eager := fun b x s => answer G n m call (eager b (target G d k x s)) f x s) (Used := fun s => ∃ l, At d k s l) _ μ
    (fun b x s ⟨l, h⟩ => same b _ x s (by rw [h.target]; exact h.1.lt.ne'))
    (fun x s ⟨l, h⟩ => leaves_mono (answer_moves ..) fun _ mv => ⟨l, h.moves mv⟩) (fun x s _ => ?_) A start K ψ
  by_cases e : target G d k x s = s.sessions.length
  · simp only [e]
    exact (step x s).imp_right fun h => ⟨h.1, fun b =>
      leaves_mono (leaves_and (h.2 b) (target_stays _ _ _ x s)) fun _ y => y.2.2 e y.1⟩
  · exact .inl fun b => same b _ x s (Ne.symm e)

theorem coins_early (seed : Option Bytes) :
    ex ((A.serve (answer G n m call (given G d 0 seed none) fake) start).serve (store G.toSuite N) K) ψ =
      ∑' c, G.coins c * ex ((A.serve (fun x s => answer G n m call (given G d (target G d k x s) seed (some c)) fake x s)
        start).serve (store G.toSuite N) K) ψ := by
  refine early_at K A ψ G.coins fake (lazy := fun _ => given G d 0 seed none) (eager := fun b l => given G d l seed (some b))
    (fun b l x s h => ?_) fun x s => ?_
  · cases x <;> first | rfl | simp only [answer, given, if_neg h]
  cases x with
  | listen i ns peer ek =>
    simp only [answer]
    split
    · split
      · simp only [given, if_true]
        exact .inr ⟨fun _ _ => rfl, fun _ _ => by show _ ≠ _; rw [add_length]; omega⟩
      · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
  | _ => exact .inl fun _ => rfl

theorem unif_keys (f : Keys → ℝ≥0∞) :
    ∑' k, unif Keys k * f k = ∑' r, unif Key r * ∑' k, unif Keys k * f (k.1, k.2.1, r) := by
  show mean _ f = mean _ fun r => mean _ fun k : Keys => f (k.1, k.2.1, r)
  simp only [unif_prod, mean_bind, mean_map, mean_const]
  rw [mean_comm (unif Key) (unif Key) fun r a => mean (unif Key) fun b => f (a, b, r)]
  exact congrArg _ (funext fun a => mean_comm _ _ _)

/-- With fresh keys for the pair, a given test string may as well be the third key. -/
theorem fake_early (ek ct : Bytes) :
    ex ((A.serve (fun x s => answer G n m call (planted G d (target G d k x s) ek ct none fun _ => sample (unif Keys)) none x s)
        start).serve (store G.toSuite N) K) ψ =
      ∑' r, unif Key r * ex ((A.serve (fun x s => answer G n m call
        (planted G d (target G d k x s) ek ct (some r) fun _ => sample (unif Keys)) none x s) start).serve
          (store G.toSuite N) K) ψ := by
  refine early_at K A ψ (unif Key) none (lazy := fun l => planted G d l ek ct none fun _ => sample (unif Keys))
    (eager := fun b l => planted G d l ek ct (some b) fun _ => sample (unif Keys)) (fun b l x s h => ?_) fun x s => ?_
  · cases x <;> first | rfl | simp only [answer, planted, h, false_and, if_false]
  cases x with
  | listen i ns peer ek' =>
    simp only [answer]
    split
    · split
      · by_cases e' : ek' = ek
        · simp only [planted, e', and_self, if_true]
          exact .inr ⟨fun t φ => unif_keys _, fun _ _ _ => by show _ ≠ _; rw [add_length]; omega⟩
        · simp only [planted, e', and_false, if_false]
          exact .inl fun _ => trivial
      · exact .inl fun _ => rfl
    · exact .inl fun _ => rfl
  | _ => exact .inl fun _ => rfl
end Early

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → Prog Q' R' (R x))
def Box.via (box : Box Q R) : Box Q' R' :=
  ⟨fun a => (box.gen a).via H, fun a ek input => (box.enc a ek input).via H, box.dec⟩
theorem answer_via (ask : KeyCall → Prog Q R (Option Bytes)) (box : Box Q R) (x : Call) (st : State) :
    (answer G n m ask box fake x st).via H = answer G n m (fun c => (ask c).via H) (box.via H) fake x st := by
  cases x <;> simp only [answer] <;> (try split) <;> (try split) <;>
    simp only [apply_ite (Prog.via H), via_bind, bind_eq, map_eq, pure_eq, via_ret, Box.via, *]
theorem planted_via (ek ct : Bytes) (get : Bytes → Prog Q R Keys) :
    (planted G d l ek ct fake get).via H = planted G d l ek ct fake fun x => (get x).via H := by
  simp only [planted, Box.via, real, apply_ite (Prog.via H), via_bind, map_eq, pure_eq, via_ret, sample_eq, draw_bind,
    via_draw, ret_bind]
theorem guess_via (ask : KeyCall → Prog Q R (Option Bytes)) (A : Adversary) (b : Bool) (ek ct : Bytes)
    (get : Bytes → Prog Q R Keys) :
    (guess G n m ask A b d k ek ct get).via H =
      guess G n m (fun c => (ask c).via H) A b d k ek ct fun x => (get x).via H := by
  simp only [guess, bind_eq, map_eq, sample_eq, draw_bind, ret_bind, via_draw, via_bind, via_ret, via_serve, answer_via,
    planted_via]
end Via

abbrev Both (V : Type) := Prog (KeyCall ⊕ Bytes) (Two (fun _ => Option Bytes) fun _ => V)
/-- The function of the solver against the derivation, answered by w. -/
def outer {V : Type} (w : Bytes → Closed V) : (c : Empty ⊕ Bytes) → Closed (Two (fun _ => Unit) (fun _ => V) c)
  | .inl e => call e
  | .inr x => w x
def inner {V : Type} (w : Bytes → Closed V) : (c : KeyCall ⊕ Bytes) → Keyed (Two (fun _ => Option Bytes) (fun _ => V) c)
  | .inl c => call c
  | .inr x => (w x).via fun e => e.elim
theorem serve_closed {α : Type} (p : Closed α) (K : Store) :
    (p.via (fun e => e.elim) : Keyed α).serve (store G.toSuite N) K = p.bind fun a => .ret (a, K) := by
  induction p with
  | ret a => rfl
  | draw p k ih => simp [ih]
  | ask x k ih => exact x.elim
theorem pass_via {α V : Type} (w : Bytes → Closed V) (p : Both V α) (K : Store) :
    (p.serve (pass G N) K).via (outer w) = (p.via (inner w)).serve (store G.toSuite N) K := by
  rw [via_serve, serve_via]
  congr 1
  funext c K
  cases c with
  | inl c => simp [pass, inner, via_closed]
  | inr x => simp [pass, inner, outer, serve_closed]
theorem toPrf_via (f : Bytes → Closed Keys) (A : Adversary) (b : Bool) :
    (toPrf G n m N A b d k).via (outer f) = .draw G.seeds fun seed => .draw G.coins fun c =>
      close G N (guess G n m call A b d k (G.pub seed) (G.enc (G.pub seed) c).1 fun x => (f x).via fun e => e.elim) := by
  simp only [toPrf, bind_eq, map_eq, sample_eq, draw_bind, ret_bind, via_draw, via_bind, via_ret, pass_via, guess_via,
    close, call_eq, via_ask, inner, bind_ret]
  rfl

/-! ## One call -/

theorem planted_calls (ek ct : Bytes) (x : Call) (st : State) :
    let p : Both Keys _ := answer G n m (fun c => call (Sum.inl c)) (planted G d l ek ct fake fun x => call (Sum.inr x)) none x st
    p.Calls Sum.isRight 0 ∨
      st.sessions.length = l ∧ p.Calls Sum.isRight 1 ∧ Leaves (fun r => l < r.2.sessions.length) p := by
  by_cases e : ∃ i ns peer, x = .listen i ns peer ek ∧ st.sessions.length = l
  · obtain ⟨i, ns, peer, rfl, e⟩ := e
    simp only [answer]
    split
    · split
      · simp only [planted, e, and_self, if_true]
        exact .inr ⟨trivial, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
          fun _ _ => by show l < _; rw [add_length]; omega⟩
      · exact .inl trivial
    · exact .inl trivial
  refine .inl ?_
  cases x with
  | listen i ns peer ek' =>
    have : ¬ (st.sessions.length = l ∧ ek' = ek) := fun y => e ⟨i, ns, peer, y.2 ▸ rfl, y.1⟩
    simp only [answer, planted, if_neg this]
    split
    · split
      · exact fun _ => ⟨le_rfl, fun _ => trivial⟩
      · trivial
    · trivial
  | _ =>
    simp only [answer, planted, real, bind_eq, map_eq, pure_eq, call_eq, sample_eq, ask_bind, ret_bind, draw_bind]
    repeat' first | trivial | split | refine ⟨le_rfl, fun _ => ?_⟩ | intro _

theorem guess_calls (A : Adversary) (ek ct : Bytes) (st : State) :
    (A.serve (fun x s => answer G n m (fun c => call (Sum.inl c))
      (planted G d (target G d k x s) ek ct fake fun x => call (Sum.inr x)) none x s) st : Both Keys _).Calls Sum.isRight
      (if ∃ l, At d k st l then 0 else 1) := by
  induction A generalizing st with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b st
  | ask x f ih =>
    rcases planted_calls (G := G) (n := n) (m := m) (d := d) (l := target G d k x st) (fake := fake) ek ct x st with
      h | ⟨e, h, u⟩
    · rw [← Nat.zero_add (ite _ _ _)]
      refine calls_bind h (answer_moves ..) fun r mv => calls_mono (ih r.1 r.2) ?_
      split
      · exact Nat.zero_le _
      · rename_i no
        rw [if_neg fun ⟨l, y⟩ => no ⟨l, y.moves mv⟩]
    · rw [if_neg fun ⟨l, y⟩ => y.1.lt.ne' (e.trans (y.target x))]
      exact calls_bind (b := 0) h (leaves_and u (target_stays (d := d) (k := k) _ _ _ x st)) fun r y => by
        simpa only [if_pos (y.2.2 e.symm (e ▸ y.1.ne'))] using ih r.1 r.2
theorem closed_calls {α V : Type} (p : Closed α) : (p.via (fun e => e.elim) : Asking V α).Calls Sum.isRight 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact x.elim
theorem pass_calls {α V : Type} {p : Both V α} {k : ℕ} (h : p.Calls Sum.isRight k) (K : Store) :
    (p.serve (pass G N) K).Calls Sum.isRight k := by
  induction p generalizing k K with
  | ret a => trivial
  | draw p f ih => exact fun b => ih b (h b) K
  | ask x f ih =>
    cases x with
    | inl c =>
      rw [← Nat.zero_add k]
      exact calls_bind (closed_calls _) (leaves_true _) fun r _ => ih r.1 (h.2 r.1) r.2
    | inr x => exact ⟨h.1, fun r => ih r (h.2 r) K⟩
theorem calls_map {Q α β : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {k : ℕ} (h : p.Calls o k) (f : α → β) :
    (f <$> p).Calls o k := calls_bind (b := 0) h (leaves_true _) fun _ _ => trivial
theorem one_call : OneCall := fun G N n m A b d k seed c => by
  refine calls_map (pass_calls ?_ _) _
  intro r
  exact calls_map (calls_mono (guess_calls A _ _ start) (by split <;> omega)) _

end Channels
