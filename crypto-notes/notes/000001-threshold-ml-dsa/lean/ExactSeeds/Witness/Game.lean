import ExactSeeds.Witness.GameZero
import ExactSeeds.Proof.FactorTools
import ExactSeeds.Proof.GameTheta
/-! # Witnesses for the online game

The game can be won, an honest run can release a valid signature, also on a carried part, the log counts, and the premise
`δ < 1` holds at the design's slots and cannot be dropped. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common Online Proof
open LowerBounds.Exact (law fixedHash Plain law_bind law_pure law_sample law_map)
open scoped BigOperators

/-! ## A forger with no bound on its work -/

/-- A short key under the public vector, if there is one. -/
def someKey (pk : Key) : Pair :=
  if h : ∃ s : Pair, (size s.1 ≤ 4 ∧ size s.2 ≤ 4) ∧ image pk.1.2 s = pk.2 then h.choose else 0
/-- The forger that finds a short key and signs on the nonce 0. It starts no attempt. -/
def solver (H : Bytes → Out) (e : Rho → Mat) : Forger (.plain H e) := fun pk => pure ([], zeroSig H pk.1 (someKey pk) [])

theorem solver_starts (H : Bytes → Out) (e : Rho → Mat) (N : ℕ) : Starts _ (solver H e) N := fun _ => trivial

/-- For every hash, ExpandA and setting, a forger that finds a short key wins both games surely, with no attempt. -/
theorem solver_wins (H : Bytes → Out) (e : Rho → Mat) (S : Setting) (strong : Bool) :
    (World.plain H e).Pr (game (.plain H e) S strong (solver H e)) = 1 := by
  have key (a : Rho × Mat) (s : Pair) (hs : s ∈ Stock.key.support) :
      (accepts (fixedHash H) 55 (.of a (image a.2 s)) [] (zeroSig H a (someKey (a, image a.2 s)) []) : Plain Prop) =
        pure True := by
    have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image a.2 s' = image a.2 s := ⟨s, Stock.key_short hs, rfl⟩
    have e : someKey (a, image a.2 s) = h.choose := dif_pos h
    have := zeroSig_accepts H a [] h.choose_spec.1.1 h.choose_spec.1.2
    rwa [h.choose_spec.2, ← e] at this
  have : law (sample (unif Rho) >>= fun rho => sample Stock.key >>= fun s =>
      (accepts (fixedHash H) 55 (.of (rho, e rho) (image (e rho) s)) []
        (zeroSig H (rho, e rho) (someKey ((rho, e rho), image (e rho) s)) []) : Plain Prop) >>= fun v =>
          pure (v ∧ if strong then (([] : Bytes), some (zeroSig H (rho, e rho) (someKey ((rho, e rho), image (e rho) s)) [])) ∉
            ([] : Log) else ([] : Bytes) ∉ ([] : Log).map Prod.fst)) True = 1 := by
    rw [← mean_ind_true, law_bind, law_sample, mean_bind]
    refine (mean_congr _ fun rho _ => ?_).trans (mean_const _ _)
    rw [law_bind, law_sample, mean_bind]
    refine (mean_congr _ fun s hs => ?_).trans (mean_const _ _)
    rw [key (rho, e rho) s hs, LowerBounds.Exact.prog_pure_bind, law_pure, mean_pure]
    exact ind_pos (by cases strong <;> simp)
  exact (congrArg ENNReal.toReal this).trans ENNReal.toReal_one

/-! ## The log counts -/
section Log
variable {Q₀ Q δ : Type} {R₀ : Q₀ → Type} {R : Q → Type}
/-- One step of an attempt, asked of the host. -/
def step (x : Ask) : Prog (Q₀ ⊕ Ask) (Two R₀ Ask.Reply) x.Reply := call (R := Two R₀ Ask.Reply) (Sum.inr x)

theorem leaves_ite {β : Type} {P : β → Prop} {c : Prop} {_ : Decidable c} {p p' : Prog Q R β} (h : Leaves P p)
    (h' : Leaves P p') : Leaves P (if c then p else p') := by split <;> assumption
theorem host_log (S : Setting) (up : (y : Q₀) → Prog Q R (R₀ y)) (core : Core Q R δ) (x : Q₀ ⊕ Ask) (st : State δ)
    {e : Bytes × Option Sig} (he : e ∈ st.log) : Leaves (fun r => e ∈ r.2.log) (host S up core x st) := by
  have keep {a : ℕ} {r : Rec δ} {more : Log} : e ∈ (st.put a r more).log := List.mem_append_right _ he
  rcases x with y | ((_ | a) | a | ⟨a, msg⟩ | ⟨a, lie⟩ | ⟨a, lie⟩ | ⟨a, named⟩ | a)
  · exact leaves_map_all _ fun _ => he
  · exact leaves_seq _ fun _ => he
  · simp only [host]; split
    · exact leaves_ite (leaves_seq _ fun _ => he) he
    · exact he
  · simp only [host]; split
    · exact leaves_seq _ fun _ => keep
    · exact he
  · simp only [host]; split
    · exact leaves_seq _ fun _ => keep
    · exact he
  · simp only [host]; split
    · exact leaves_seq _ fun _ => keep
    · exact he
  · simp only [host]; split
    · exact leaves_seq _ fun _ => keep
    · exact he
  · simp only [host]; split
    · refine leaves_ite ?_ ?_
      · exact leaves_seq _ fun _ => keep
      · exact he
    · exact he
  · simp only [host]; split
    · exact keep
    · exact he
end Log

/-- A forger that starts an attempt, gives it the message `msg`, runs any program and outputs a signature on `msg`. -/
def echo (W : World) (msg : Bytes) (rest : Key → Option Tops → Prog (W.Q ⊕ Ask) (Two W.R Ask.Reply) Sig) : Forger W :=
  fun pk => step (.attempt none) >>= fun _ => step (.top 0 msg) >>= fun w => rest pk w >>= fun σ => pure (msg, σ)

/-- In every world, the ordinary game is lost on a message that an attempt took, whatever the forger does next. -/
theorem echo_loses (W : World) (S : Setting) (msg : Bytes)
    (rest : Key → Option Tops → Prog (W.Q ⊕ Ask) (Two W.R Ask.Reply) Sig) : W.Pr (game W S false (echo W msg rest)) = 0 := by
  have lost : Leaves (fun P : Prop => ¬ P) (game W S false (echo W msg rest)) := by
    refine leaves_seq _ fun a => leaves_seq _ fun s => factor_leaves_bind
      (P := fun r => r.1.1 = msg ∧ (msg, none) ∈ r.2.log) ?_ ?_
    · simp only [echo, step, serve_seq, serve_call, serve_pure]
      refine factor_leaves_bind (P := fun r => ∃ h, r.2 = ⟨[⟨h, .ready, []⟩], []⟩) (leaves_seq _ fun h => ⟨h, rfl⟩) ?_
      rintro ⟨_, _⟩ ⟨h, rfl⟩
      refine factor_leaves_bind (P := fun r => (msg, none) ∈ r.2.log) (leaves_seq _ fun _ => List.mem_cons_self) fun r hr => ?_
      exact factor_leaves_bind (serve_leaves (Inv := fun st => (msg, none) ∈ st.log) (fun x st h => host_log S _ _ x st h) _ hr)
        fun r' hr' => ⟨rfl, hr'⟩
    · rintro ⟨⟨m, σ⟩, st⟩ ⟨rfl, h⟩
      exact leaves_seq _ fun v hv => hv.2 (List.mem_map.2 ⟨_, h, rfl⟩)
  rw [World.Pr, Env.pr_eq_mean, mean_congr _ fun s _ =>
    (mean_ind_eq_zero _ _).2 (lawWith_leaves (h := W.env.answer) lost s), mean_const, ENNReal.toReal_zero]

/-! ## A run with no lie releases a valid signature -/

theorem reach_bind {α β : Type} {p : Plain α} {f : α → Plain β} {b : β} (a : α) (ha : a ∈ (law p).support)
    (hb : b ∈ (law (f a)).support) : b ∈ (law (p >>= f)).support := by
  rw [law_bind]; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨a, ha, hb⟩
theorem reach_pure {α : Type} (a : α) : a ∈ (law (pure a : Plain α)).support := by simp
theorem reach_sample {α : Type} {p : PMF α} {a : α} (h : a ∈ p.support) : a ∈ (law (sample p : Plain α)).support := by
  rwa [law_sample]
theorem put_get {δ : Type} {st : State δ} {a : ℕ} {x : Rec δ} (h : st.attempts[a]? = some x) (r : Rec δ) (more : Log) :
    (st.put a r more).attempts[a]? = some r :=
  List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1

/-- The five steps on attempt `a` with no lie, where the adversary's summands of the gate are 0. -/
def drive (a : ℕ) (msg : Bytes) : Driver (Option Sig) :=
  step (.top a msg) >>= fun _ => step (.low a none) >>= fun _ => step (.nonce a none) >>= fun _ =>
    step (.window a 0) >>= fun _ => Option.join <$> step (.release a)
/-- One attempt on a new nonce. -/
def once (msg : Bytes) : Driver (Option Sig) := step (.attempt none) >>= fun _ => drive 0 msg
/-- A first attempt takes `first` and tests its low part. A second attempt carries its kept part and signs `msg`. -/
def carried (first msg : Bytes) : Driver (Option Sig) :=
  step (.attempt none) >>= fun _ => step (.top 0 first) >>= fun _ => step (.low 0 none) >>= fun _ =>
    step (.attempt (some 0)) >>= fun _ => drive 1 msg
/-- The run gave a signature on `msg` that is in the log and that the stock verifier accepts. -/
def Released (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (r : Option Sig × State Online.Truth) : Prop :=
  ∃ σ, r.1 = some σ ∧ (msg, some σ) ∈ r.2.log ∧ law (accepts (fixedHash H) 55 (.of a (image a.2 s)) msg σ) = .pure True

section Runs
variable (H : Bytes → Out) (f : ℕ) (carry : Bool) (a : Rho × Mat) {s : Pair} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
/-- The host of the true game at the design's slots. -/
abbrev trueHost (s : Pair) := host (Q₀ := Empty) (R₀ := fun _ => Unit) ⟨design, f, carry⟩ (fun y => call y)
  (real (fixedHash H) ⟨design, f, carry⟩ a s)

theorem host_top {st : State Online.Truth} {j : ℕ} {ct c m} (h : st.attempts[j]? = some ⟨⟨0, ct, c⟩, .ready, m⟩) (msg : Bytes) :
    trueHost H f carry a s (.inr (.top j msg)) st = pure (some 0, st.put j ⟨zeroData H a msg s, .topped, msg⟩ [(msg, none)]) := by
  simp only [host, h, top_at_zero]; rfl
theorem host_low {st : State Online.Truth} {j : ℕ} {ct c m} (h : st.attempts[j]? = some ⟨⟨0, ct, c⟩, .topped, m⟩) :
    trueHost H f carry a s (.inr (.low j none)) st = pure (some none, st.put j ⟨⟨0, ct, c⟩, .low true, m⟩) := by
  simp only [host, h, low_at_zero]; rfl
theorem host_nonce {st : State Online.Truth} {j : ℕ} {ct c m} (h : st.attempts[j]? = some ⟨⟨0, ct, c⟩, .low true, m⟩) :
    trueHost H f carry a s (.inr (.nonce j none)) st = pure (some none, st.put j ⟨⟨0, ct, c⟩, .nonce true true, m⟩) := by
  simp only [host, h, nonce_at_zero]; rfl
theorem host_window {st : State Online.Truth} {j : ℕ} {d m} (h : st.attempts[j]? = some ⟨d, .nonce true true, m⟩) :
    ∃ v, (v, st.put j ⟨d, .opened true, m⟩) ∈ (law (trueHost H f carry a s (.inr (.window j 0)) st)).support := by
  obtain ⟨v, hv⟩ := (law ((real (fixedHash H) ⟨design, f, carry⟩ a s).window d true 0)).support_nonempty
  refine ⟨some v, ?_⟩
  simp only [host, h]
  rw [if_pos fun k => ⟨le_rfl, by positivity⟩]
  exact reach_bind v hv (reach_pure _)
theorem make_zero (j : ℕ) (old : Option Online.Truth) (ho : ∀ d ∈ old, d.y = 0) :
    (⟨0, [], 0⟩ : Online.Truth) ∈ (law ((real (fixedHash H) ⟨design, f, carry⟩ a s).make j old)).support := by
  refine reach_bind 0 ?_ (reach_bind 0 (reach_sample (zero_mem_nonce 2)) (by rw [join_zero]; exact reach_pure _))
  cases old with
  | none => exact reach_sample (zero_mem_nonce 3)
  | some d => rw [Option.elim_some, ho d rfl]; exact reach_pure _
theorem host_new (st : State Online.Truth) : (some (), ⟨st.attempts ++ [⟨⟨0, [], 0⟩, .ready, []⟩], st.log⟩) ∈
    (law (trueHost H f carry a s (.inr (.attempt none)) st)).support :=
  reach_bind _ (make_zero H f carry a _ none (by simp)) (reach_pure _)
theorem host_carry {st : State Online.Truth} {j : ℕ} {d g m} (h : st.attempts[j]? = some ⟨d, g, m⟩) (hg : g.Free)
    (hd : d.y = 0) : (some (), ⟨st.attempts.set j ⟨d, .closed, m⟩ ++ [⟨⟨0, [], 0⟩, .ready, []⟩], st.log⟩) ∈
      (law (trueHost H f true a s (.inr (.attempt (some j))) st)).support := by
  simp only [host, h]
  rw [if_pos ⟨trivial, hg⟩]
  exact reach_bind _ (make_zero H f true a _ (some d) (by rintro _ ⟨⟩; exact hd)) (reach_pure _)
include h1 h2

theorem drive_releases {st : State Online.Truth} {j : ℕ} {ct c m} (h : st.attempts[j]? = some ⟨⟨0, ct, c⟩, .ready, m⟩)
    (msg : Bytes) : ∃ r ∈ (law ((drive j msg).serve (trueHost H f carry a s) st)).support, Released H a s msg r := by
  obtain ⟨s1, q1, e1⟩ : ∃ s1 : State Online.Truth, trueHost H f carry a s (.inr (.top j msg)) st = pure (some 0, s1) ∧
      s1.attempts[j]? = some ⟨zeroData H a msg s, .topped, msg⟩ := ⟨_, host_top H f carry a h msg, put_get h _ _⟩
  obtain ⟨s2, q2, e2⟩ : ∃ s2 : State Online.Truth, trueHost H f carry a s (.inr (.low j none)) s1 = pure (some none, s2) ∧
      s2.attempts[j]? = some ⟨zeroData H a msg s, .low true, msg⟩ := ⟨_, host_low H f carry a e1, put_get e1 _ _⟩
  obtain ⟨s3, q3, e3⟩ : ∃ s3 : State Online.Truth, trueHost H f carry a s (.inr (.nonce j none)) s2 = pure (some none, s3) ∧
      s3.attempts[j]? = some ⟨zeroData H a msg s, .nonce true true, msg⟩ := ⟨_, host_nonce H f carry a e2, put_get e2 _ _⟩
  obtain ⟨v, s4, q4, e4⟩ : ∃ v, ∃ s4 : State Online.Truth,
      (v, s4) ∈ (law (trueHost H f carry a s (.inr (.window j 0)) s3)).support ∧
      s4.attempts[j]? = some ⟨zeroData H a msg s, .opened true, msg⟩ :=
    (host_window H f carry a (s := s) e3).imp fun v hv => ⟨_, hv, put_get e3 _ _⟩
  refine ⟨(some (zeroSig H a s msg), s4.put j ⟨zeroData H a msg s, .closed, msg⟩ [(msg, some (zeroSig H a s msg))]), ?_,
    zeroSig H a s msg, rfl, List.mem_cons_self, by rw [zeroSig_accepts H a msg h1 h2, law_pure]⟩
  simp only [drive, step, serve_seq, serve_call, serve_map]
  rw [q1, LowerBounds.Exact.prog_pure_bind, q2, LowerBounds.Exact.prog_pure_bind, q3, LowerBounds.Exact.prog_pure_bind]
  refine reach_bind _ q4 ?_
  simp only [host, e4, release_at_zero H a msg _ h2]
  exact reach_pure _

omit h1 h2 in
theorem pos_of_reach {P : Driver (Option Sig)} {msg : Bytes}
    (h : ∃ r ∈ (law (P.serve (trueHost H f carry a s) ⟨[], []⟩)).support, Released H a s msg r) :
    0 < (run ⟨design, f, carry⟩ (real (fixedHash H) ⟨design, f, carry⟩ a s) P).toOuterMeasure {r | Released H a s msg r} := by
  obtain ⟨r, hr, hR⟩ := h
  exact pos_iff_ne_zero.2 fun z => Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 z) hr hR

/-- For every hash, matrix, short key and message, at the design's slots: an attempt that is driven with no lie releases a
signature that the stock verifier accepts, with positive chance. -/
theorem once_releases (msg : Bytes) : 0 < (run ⟨design, f, carry⟩ (real (fixedHash H) ⟨design, f, carry⟩ a s)
    (once msg)).toOuterMeasure {r | Released H a s msg r} := by
  obtain ⟨r, hr, hR⟩ := drive_releases H f carry a h1 h2 (st := ⟨[⟨⟨0, [], 0⟩, .ready, []⟩], []⟩) (j := 0) rfl msg
  refine pos_of_reach H f carry a ⟨r, ?_, hR⟩
  simp only [once, step, serve_seq, serve_call]
  exact reach_bind _ (host_new H f carry a _) hr

/-- The same for an attempt that carries the kept part of an earlier attempt, which took a message and tested its low part. -/
theorem carried_releases (first msg : Bytes) : 0 < (run ⟨design, f, true⟩ (real (fixedHash H) ⟨design, f, true⟩ a s)
    (carried first msg)).toOuterMeasure {r | Released H a s msg r} := by
  obtain ⟨s0, q0, e0, l0⟩ : ∃ s0 : State Online.Truth,
      (some (), s0) ∈ (law (trueHost H f true a s (.inr (.attempt none)) ⟨[], []⟩)).support ∧
      s0.attempts[0]? = some ⟨⟨0, [], 0⟩, .ready, []⟩ ∧ s0.attempts.length = 1 := ⟨_, host_new H f true a _, rfl, rfl⟩
  obtain ⟨s1, q1, e1, l1⟩ : ∃ s1 : State Online.Truth, trueHost H f true a s (.inr (.top 0 first)) s0 = pure (some 0, s1) ∧
      s1.attempts[0]? = some ⟨zeroData H a first s, .topped, first⟩ ∧ s1.attempts.length = 1 :=
    ⟨_, host_top H f true a e0 first, put_get e0 _ _, List.length_set.trans l0⟩
  obtain ⟨s2, q2, e2, l2⟩ : ∃ s2 : State Online.Truth, trueHost H f true a s (.inr (.low 0 none)) s1 = pure (some none, s2) ∧
      s2.attempts[0]? = some ⟨zeroData H a first s, .low true, first⟩ ∧ s2.attempts.length = 1 :=
    ⟨_, host_low H f true a e1, put_get e1 _ _, List.length_set.trans l1⟩
  obtain ⟨s3, q3, e3⟩ : ∃ s3 : State Online.Truth,
      (some (), s3) ∈ (law (trueHost H f true a s (.inr (.attempt (some 0))) s2)).support ∧
      s3.attempts[1]? = some ⟨⟨0, [], 0⟩, .ready, []⟩ :=
    ⟨_, host_carry H f a e2 trivial rfl, by simp [l2]⟩
  obtain ⟨r, hr, hR⟩ := drive_releases H f true a h1 h2 e3 msg
  refine pos_of_reach H f true a ⟨r, ?_, hR⟩
  simp only [carried, step, serve_seq, serve_call]
  refine reach_bind _ q0 ?_
  rw [q1, LowerBounds.Exact.prog_pure_bind, q2, LowerBounds.Exact.prog_pure_bind]
  exact reach_bind _ q3 hr
end Runs

/-! ## The premise on overflows -/

theorem rate_le {n : ℕ} (σ : Sorting n) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hn : (n * 256 : ℕ) * r ≤ 2)
    (big : ∀ S, σ.Over S → 8 ≤ #S) : σ.rate r ≤ 1 / 4 := by
  have sum := Fintype.sum_pow_mul_eq_add_pow (Fin (n * 256)) (2 * r) (1 - r)
  rw [Fintype.card_fin] at sum
  have a : 256 * σ.rate r ≤ (2 * r + (1 - r)) ^ (n * 256) := by
    rw [← sum, Sorting.rate, mul_sum]
    refine (sum_le_sum fun S hS => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))
    exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (big S (mem_filter.1 hS).2))
  have b : (2 * r + (1 - r)) ^ (n * 256) ≤ Real.exp 1 ^ 2 :=
    calc _ ≤ Real.exp r ^ (n * 256) := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) _
      _ = Real.exp ((n * 256 : ℕ) * r) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((2 : ℕ) * 1) := Real.exp_le_exp.2 (by simpa using hn)
      _ = _ := Real.exp_nat_mul _ _
  have c : Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  linarith
theorem tree_big {n J : ℕ} {pos : 0 < J} {nodes starts : List (ℕ × ℕ)} (hJ : 7 ≤ J) (hn : ∀ x ∈ nodes, 7 ≤ x.2)
    (hs : ∀ x ∈ starts, 7 ≤ x.2) (S) (h : (tree n J pos nodes starts).Over S) : 8 ≤ #S := by
  rcases h with h | ⟨x, hx, u, h⟩ | ⟨x, hx, h⟩
  · omega
  · have := hn x hx; have := h.trans_le (card_filter_le _ _); omega
  · have := hs x hx; have := h.trans_le (card_filter_le _ _); omega
/-- The design's slots meet the premise `δ < 1`. -/
theorem design_delta_lt_one : design.delta < 1 := by
  have a := rate_le design.low (r := 631 / 523383) (by norm_num) (by norm_num) (by norm_num)
    (tree_big (by decide) (by decide) (by decide))
  have b := rate_le design.kept (r := 631 / 1048183) (by norm_num) (by norm_num) (by norm_num)
    (tree_big (by decide) (by decide) (by decide))
  have c := rate_le design.fresh (r := 631 / 1048183) (by norm_num) (by norm_num) (by norm_num)
    (tree_big (by decide) (by decide) (by decide))
  unfold Slots.delta; linarith

/-- A sorting in which every part overflows. -/
def alwaysOver (n : ℕ) : Sorting n := ⟨1, one_pos, fun _ => True, fun _ _ => trivial⟩
theorem alwaysOver_rate (n : ℕ) (r : ℝ) : (alwaysOver n).rate r = 1 := by
  have sum := Fintype.sum_pow_mul_eq_add_pow (Fin (n * 256)) r (1 - r)
  rw [Fintype.card_fin, add_sub_cancel, one_pow] at sum
  rw [← sum, Sorting.rate, filter_true_of_mem (p := (alwaysOver n).Over) fun _ _ => trivial]
/-- Control: the bound of unforgeability fails if the premise `δ < 1` is dropped. -/
theorem delta_needed : ¬ ∀ (H : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (N L : ℕ)
    (B : Forger (.plain H expandA)), Starts _ B N →
    let W : World := .plain H expandA
    W.Pr (game W S false B) ≤ S.theta ^ N *
      (W.euf65 true (L + 1) (toStock W S L B) + (𝔼 rho, min 1 (N * S.term (expandA rho))) + N / 2 ^ 299) := by
  intro h
  let S : Setting := ⟨⟨alwaysOver 6, alwaysOver 3, alwaysOver 2⟩, 0, false⟩
  have := h (fun _ _ => 0) (fun _ => 0) S 1 0 (solver _ _) (solver_starts _ _ 1)
  dsimp only at this
  rw [solver_wins] at this
  have t : S.theta ^ 1 ≤ 0 := by simp only [S, Setting.theta, Slots.delta, alwaysOver_rate]; norm_num
  refine absurd (this.trans (mul_nonpos_of_nonpos_of_nonneg t (add_nonneg (add_nonneg (Env.pr_nonneg _ _) ?_) ?_)))
    (by norm_num)
  · exact expect_nonneg fun _ _ => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (Terms.term_nonneg _ _))
  · exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
end ExactSeeds.Witness
