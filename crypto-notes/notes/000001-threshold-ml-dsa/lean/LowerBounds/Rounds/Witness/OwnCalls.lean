import LowerBounds.Rounds.Witness.OneOracleChances
import LowerBounds.Rounds.Proof.Level
import LowerBounds.Rounds.Proof.OwnCalls
/-! # The bound of `NamedSigner65` at 17 signers

The protocol `many` is `shares` with `T` signers: a stock key in `T` uniform additive shares, one public commitment and
one round. Each signer hashes the point. A list costs the four calls of one signer, so at 17 signers the coordinator
with any one signer forges at no more than $2^{117}$ calls for each success, with every call counted. As in `shares`, the nonce is zero
and a signature shows the key, so the protocol only shows that the premises hold together on the standard's verifier. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle Fips204
attribute [local irreducible] challenges Key.pk restOf times wZero ballSize inKey inDigest inPoint inStream Answer.first
  request chalAt add
set_option exponentiation.threshold 600

/-- The sum of `T` vectors. -/
def total {T : ℕ} (v : Fin T → Vector Rq 5) : Vector Rq 5 := (List.ofFn v).foldr add (zeroQ 5)

theorem times_zero (c : Chal) : times c (zeroQ 5) = zeroQ 5 := by
  have h := times_add c (zeroQ 5) (zeroQ 5)
  have e : add (zeroQ 5) (zeroQ 5) = zeroQ 5 := by
    unfold add; exact Vector.ext fun i hi => Vector.ext fun j hj => by simp [zeroQ]
  rw [e] at h
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  have := congrArg (fun v : Vector Rq 5 => v[i][j]) h
  unfold add at this
  simpa [zeroQ] using this

theorem total_times (c : Chal) : ∀ {T : ℕ} (v : Fin T → Vector Rq 5),
    total (fun i => times c (v i)) = times c (total v)
  | 0, _ => (times_zero c).symm
  | T + 1, v => by
    have := total_times c fun i : Fin T => v i.succ
    unfold total at this ⊢
    rw [List.ofFn_succ, List.ofFn_succ, List.foldr_cons, List.foldr_cons, this, times_add]

/-- The additive sharings of $\mathbf{s}_1$ among `T` signers. -/
abbrev Sharing (T : ℕ) (k : Key) := {ω : Fin T → Fin 5 → Fin 256 → Common.Fq // total (fun i => share (ω i)) = modq k.s1}

theorem total_zero : ∀ T : ℕ, total (fun _ : Fin T => share fun _ _ => 0) = zeroQ 5
  | 0 => rfl
  | T + 1 => by
    have := total_zero T
    unfold total at this ⊢
    rw [List.ofFn_succ, List.foldr_cons, this]
    unfold add; exact Vector.ext fun i hi => Vector.ext fun j hj => by simp [zeroQ, share]

instance (T : ℕ) (k : Key) : Nonempty (Sharing (T + 1) k) :=
  ⟨⟨Fin.cases (fun i j => (modq k.s1)[i][j]) fun _ _ _ => 0, by
    have := total_zero T
    unfold total at this ⊢
    rw [List.ofFn_succ, List.foldr_cons]
    simp only [Fin.cases_zero, Fin.cases_succ, this]
    unfold add; exact Vector.ext fun i hi => Vector.ext fun j hj => by simp [zeroQ, share]⟩⟩

variable {ℓ nb : ℕ} (hℓ : 1952 ≤ ℓ) (k : Key) (X₀ : Xof) (b : Bound) (c₀ : Chal)

/-- A signer's step: four calls, and the challenge times its share. -/
def answer (M : Str 64) (s : Vector Rq 5 × Option (Str 48 × Bytes)) {n : ℕ} : Tree Unit (Input ℓ) (Answer nb)
    ((Vector Rq 5 × Option (Str 48 × Bytes)) × (Fin (n + 1) → Option (Str 48 × Vector Rq 5))) :=
  .ask () (inKey hℓ k.pk) fun a => .ask () (inDigest hℓ M a) fun e => .ask () (inPoint hℓ wZero e) fun y =>
    .ask () (inStream hℓ y) fun u =>
    .ret (s, fun g => if g = 0 then some (y.first 48, times (chalAt X₀ b c₀ y u) s.1) else none)

/-- The coordinator's output: the sum of the answers, once all name one hash value. -/
def gather {T : ℕ} (box : Fin (T + 1) → Option (Str 48 × Vector Rq 5)) : Option (Str 48 × Bytes) :=
  @dite _ (∃ y, ∀ i : Fin T, (box i.succ).map Prod.fst = some y) (propDecidable _)
    (fun e => some (e.choose, restOf (total fun i => ((box i.succ).getD request).2))) fun _ => none

theorem gather_eq {T : ℕ} (hT : 0 < T) (box : Fin (T + 1) → Option (Str 48 × Vector Rq 5)) (y : Str 48)
    (z : Fin T → Vector Rq 5) (h : ∀ i : Fin T, box i.succ = some (y, z i)) : gather box = some (y, restOf (total z)) := by
  have e : ∃ y', ∀ i : Fin T, (box i.succ).map Prod.fst = some y' := ⟨y, fun i => by rw [h]; rfl⟩
  have ec : e.choose = y := by
    have := e.choose_spec ⟨0, hT⟩
    rw [h] at this
    exact (Option.some.inj this).symm
  rw [gather, dif_pos e, ec]
  simp only [h, Option.getD_some]

/-- One round at the public commitment zero, with `T` signers. Host 0 adds the answers once all name one hash value. -/
def many (T nb : ℕ) : Signer (T + 1) ℓ nb (Sharing T k) (Vector Rq 5 × Option (Str 48 × Bytes))
    (Str 48 × Vector Rq 5) where
  G := ⊤
  connected := SimpleGraph.connected_top
  coord := 0
  setup ω := .ret ((k.pk, fun h => (Fin.cases (zeroQ 5) (fun i => share (ω.1 i)) h, none)), [])
  step M h s box :=
    if h = 0 then .ret ((s.1, gather box), fun _ => some request) else answer hℓ k X₀ b c₀ M s
  out s := s.2

variable {T : ℕ} (M : Str 64) (O : Input ℓ → Answer nb) (A : ℕ → Fin (T + 1) → Prop)
  (st : Fin (T + 1) → Vector Rq 5 × Option (Str 48 × Bytes))

theorem dist_many (h : Fin (T + 1)) (h0 : h ≠ 0) : (many hℓ k X₀ b c₀ T nb).net.G.dist 0 h = 1 ∧
    (many hℓ k X₀ b c₀ T nb).net.G.dist h 0 = 1 :=
  ⟨Network.dist_adj _ (by simpa [Signer.net, many] using h0.symm), Network.dist_adj _ (by simpa [Signer.net, many] using h0)⟩

theorem step_zero (s box) : ((many hℓ k X₀ b c₀ T nb).net.step M 0 s box).tr O = [] := by
  simp [Signer.net, many, Tree.tr]

theorem step_succ (i : Fin T) (s box) : (many hℓ k X₀ b c₀ T nb).net.step M i.succ s box = answer hℓ k X₀ b c₀ M s := by
  simp [Signer.net, many, Fin.succ_ne_zero]

theorem asks_le (r : ℕ) (h : Fin (T + 1)) : ((many hℓ k X₀ b c₀ T nb).net.asks M O A st r h).length ≤ 4 := by
  unfold Network.asks
  split_ifs
  · rcases Fin.eq_zero_or_eq_succ h with rfl | ⟨i, rfl⟩
    · simp [step_zero]
    · simp [step_succ, answer, Tree.tr]
  · simp

theorem wakes_one (h0 : A 0 0) (i : Fin T) :
    (many hℓ k X₀ b c₀ T nb).net.wakes ((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 1) i.succ := by
  refine Or.inr ⟨0, ?_⟩
  have w : (many hℓ k X₀ b c₀ T nb).net.wakes ((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 0) 0 := Or.inl rfl
  rw [Network.cfg_succ]
  simp only [Network.inbox, Network.turn, h0, w, and_self, if_true]
  simp [Signer.net, many, Tree.run, (Fin.succ_ne_zero i).symm]

theorem state_one (i : Fin T) : ((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 1).st i.succ = st i.succ := by
  have w : ¬(many hℓ k X₀ b c₀ T nb).net.wakes ((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 0) i.succ := fun w => by
    have := Network.wakes_le _ M O A st 0 _ w
    rw [show (many hℓ k X₀ b c₀ T nb).net.coord = 0 from rfl, (dist_many hℓ k X₀ b c₀ _ (Fin.succ_ne_zero i)).1] at this
    omega
  rw [Network.cfg_succ]
  simp only [Network.turn, w, and_false, if_false]
  rfl

/-- The signature of a session in which the request, the answers and the last step take place. -/
theorem many_run (hT : 0 < T) (h0 : A 0 0) (h1 : ∀ i : Fin T, A 1 i.succ) (h2 : A 2 0)
    (hs : total (fun i => (st i.succ).1) = modq k.s1) :
    ((many hℓ k X₀ b c₀ T nb).session M A st 2).run O = some (sigOf k X₀ b c₀ O M) := by
  set y := O (inPoint hℓ wZero (O (inDigest hℓ M (O (inKey hℓ k.pk)))))
  have box : ∀ i : Fin T, (many hℓ k X₀ b c₀ T nb).net.inbox ((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 2) 0 i.succ =
      some (y.first 48, times (chalAt X₀ b c₀ y (O (inStream hℓ y))) (st i.succ).1) := fun i => by
    have adj : (many hℓ k X₀ b c₀ T nb).net.G.Adj i.succ 0 := by simp [Signer.net, many, Fin.succ_ne_zero]
    rw [Network.cfg_succ]
    simp only [Network.inbox, adj, if_true, Network.turn, h1 i, wakes_one hℓ k X₀ b c₀ M O A st h0 i, and_self,
      step_succ, state_one]
    simp [answer, Tree.run, y]
  have w : (many hℓ k X₀ b c₀ T nb).net.wakes ((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 2) 0 :=
    Or.inr ⟨(⟨0, hT⟩ : Fin T).succ, by rw [box]; simp⟩
  rw [Signer.session, Tree.run_map]
  change (((many hℓ k X₀ b c₀ T nb).net.cfg M O A st 3).st 0).2 = _
  rw [Network.cfg_succ]
  simp only [Network.turn, h2, w, and_self, if_true]
  have z : ∀ s box, (((many hℓ k X₀ b c₀ T nb).net.step M 0 s box).run O).1.2 = gather box := fun s box => by
    simp [Signer.net, many, Tree.run]
  rw [z]
  rw [gather_eq hT _ _ _ box, total_times, hs, sigOf, digest_eq hℓ, points_eq hℓ, ← chalAt_eq hℓ]

theorem many_calls : (((many hℓ k X₀ b c₀ T nb).session M A st 2).tr O).length ≤ 12 * (T + 1) := by
  have one : ∀ r, (List.ofFn ((many hℓ k X₀ b c₀ T nb).net.asks M O A st r)).flatten.length ≤ (T + 1) * 4 := fun r => by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    exact (sum_le_sum fun h _ => asks_le hℓ k X₀ b c₀ M O A st r h).trans (by simp)
  rw [Signer.session, Tree.tr_map, Network.tr_succ, Network.tr_succ, Network.tr_succ]
  simp only [List.length_append]
  have := one 0; have := one 1; have := one 2
  have z : (((many hℓ k X₀ b c₀ T nb).net.upTo M A st 0).tr O).length = 0 := rfl
  omega

/-- A list runs one step of the signer `g`. -/
theorem many_own (g : Fin (T + 1)) (s : Pk × (Fin (T + 1) → Vector Rq 5 × Option (Str 48 × Bytes))) :
    ((many hℓ k X₀ b c₀ T nb).ownCalls 2 {g} s M O).Sublist
      (((answer hℓ k X₀ b c₀ M (s.2 g) (n := T)).tr O).map fun q => (q.1, g)) := by
  set S := many hℓ k X₀ b c₀ T nb with hS
  set A : ℕ → Fin (T + 1) → Prop := fun r h => S.net.Useful 2 r h ∧ S.net.Clean (S.outside {g}) r h
  have none : ∀ r h, ¬(r = 1 ∧ h = g ∧ g ≠ 0) → S.net.asks M O A (S.view {g} s).2 r h = [] := fun r h hn => by
    unfold Network.asks
    split_ifs with hact
    · by_cases h0 : h = 0
      · subst h0; simp [hS, step_zero]
      · exfalso
        have w := Network.wakes_le _ M O A _ r h hact.2
        by_cases hg : h = g
        · have u := hact.1.1
          unfold Network.Useful at u
          rw [show S.net.coord = 0 from rfl] at w u
          rw [(dist_many hℓ k X₀ b c₀ h h0).1] at w
          rw [(dist_many hℓ k X₀ b c₀ h h0).2] at u
          exact hn ⟨by omega, hg, hg ▸ h0⟩
        · have := S.net.blank_asleep 2 _ r h ⟨h0, by simpa using hg⟩ hact.1
          omega
    · rfl
  have flat : ∀ r, r ≠ 1 → (List.ofFn (S.net.asks M O A (S.view {g} s).2 r)).flatten = [] := fun r hr => by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hl
    exact none r h fun e => hr e.1
  have one : ∀ {m : ℕ} (f : Fin m → List (Input ℓ × Fin (T + 1))) (j : Fin m), (∀ h, h ≠ j → f h = []) →
      (List.ofFn f).flatten = f j := by
    intro m
    induction m with
    | zero => exact fun _ j => j.elim0
    | succ m ih =>
      intro f j hf
      rw [List.ofFn_succ, List.flatten_cons]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rw [List.flatten_eq_nil_iff.2, List.append_nil]
        intro l hl
        obtain ⟨h, rfl⟩ := List.mem_ofFn.1 hl
        exact hf _ (Fin.succ_ne_zero h)
      · rw [hf 0 (Fin.succ_ne_zero i).symm, List.nil_append]
        exact ih _ i fun h hh => hf _ fun e => hh (Fin.succ_injective _ e)
  rw [Signer.ownCalls, Signer.session, Tree.tr_map, Network.tr_succ, Network.tr_succ, Network.tr_succ,
    flat 0 (by decide), flat 2 (by decide), one _ g fun h hh => none 1 h fun e => hh e.2.1]
  change ([] ++ [] ++ _ ++ []).Sublist _
  simp only [List.nil_append, List.append_nil]
  rcases Fin.eq_zero_or_eq_succ g with rfl | ⟨i, rfl⟩
  · rw [none 1 0 fun e => e.2.2 rfl]; exact List.nil_sublist _
  · unfold Network.asks
    split_ifs
    · rw [hS, step_succ]; simp [answer, Tree.tr]
    · exact List.nil_sublist _

/-- No call in the set-up, four for a list and one point. -/
theorem many_listed : (many hℓ k X₀ b c₀ T nb).Listed X₀ (plain wZero _) 2 1 (12 * (T + 1)) 4 1 := by
  refine ⟨fun _ _ => ⟨by simp [many, Tree.tr], by simp [many, Tree.run]⟩, fun s M O =>
    ⟨many_calls hℓ k X₀ b c₀ M O _ _, fun F hF => ?_⟩⟩
  obtain ⟨g, rfl⟩ := card_eq_one.1 (mem_powersetCard.1 hF).2
  have h := many_own hℓ k X₀ b c₀ M O g s
  refine ⟨h.length_le.trans (by simp [answer, Tree.tr]), h.countP_le.trans ?_⟩
  refine (List.countP_mono_left (q := fun e => decide (asPoint e.1 ≠ none)) fun e _ he => ?_).trans ?_
  · simp only [decide_eq_true_eq] at he ⊢
    obtain ⟨-, x, h2, -⟩ := he
    rw [h2]; simp
  · simp [answer, Tree.tr, point_key, point_digest, point_point, point_stream]

variable {X₀ b k} (hA : expandA ml65 X₀ b k.rho = some k.A) (h1 : 221 ≤ b.ball) (h2 : b.ball ≤ nb)
include hA h1 h2

/-- Each signer hashes the point of the signature, with chance at least $1 - 2^{-340}$. -/
theorem many_asks (i : Fin (T + 1)) :
    1 - 1 / 2 ^ 340 ≤ (many hℓ k X₀ b c₀ (T + 1) nb).asks X₀ b c₀ (plain wZero _) 2 {i.succ} := by
  have bad : pr (fun x : Str 64 × Sharing (T + 1) k × (Input ℓ → Answer nb) =>
      sampleInBall ml65 (shake X₀ x.2.2) b (points x.2.2 (digest (shake X₀ x.2.2) k.pk x.1) wZero).1 = none) ≤
      1 / 2 ^ 340 := by
    rw [pr_eq, avg_prod]
    refine avg_le fun M => ?_
    rw [avg_prod]
    exact avg_le fun _ => runs_out_point hℓ k.pk h1 h2 _ M
  have good := pr_not fun x : Str 64 × Sharing (T + 1) k × (Input ℓ → Answer nb) =>
      sampleInBall ml65 (shake X₀ x.2.2) b (points x.2.2 (digest (shake X₀ x.2.2) k.pk x.1) wZero).1 = none
  refine le_trans (le_of_le_of_eq (sub_le_sub_left bad 1) good.symm) (pr_mono ?_)
  rintro ⟨M, ω, O⟩ hs
  have hl := sigOf_lands hA c₀ O M
  have hacc : Accepts (shake X₀ O) b k.pk M (sigOf k X₀ b c₀ O M) :=
    accept_of_valid X₀ O hℓ b c₀ k.pk M _ ⟨_, hl⟩ hs
  obtain ⟨w, hw, -⟩ := has_point_proof _ _ _ _ _ _ _ hacc
  obtain ⟨z, e1, e2⟩ := tie_lands X₀ O hℓ b c₀ k.pk M _ ⟨w, commitmentOf_length b hw⟩ hacc hw
  obtain ⟨e3, rfl⟩ := Prod.mk.inj (Option.some.inj e1)
  rw [← e3] at e2
  have e4 : wZero = ⟨w, commitmentOf_length b hw⟩ :=
    Option.some.inj ((commit_zero k (X := shake X₀ O) hA c₀ _).symm.trans e2)
  refine ⟨sigOf k X₀ b c₀ O M, many_run hℓ k X₀ b c₀ M O _ _ (Nat.succ_pos _) trivial (fun _ => trivial) trivial ω.2,
    hacc, wZero, hw.trans (congrArg (fun x : W1 => some x.1) e4.symm),
    ⟨(inPoint hℓ wZero (O (inDigest hℓ M (O (inKey hℓ k.pk)))), i.succ), ?_, mem_singleton_self _, ?_⟩,
    (), if_pos rfl, commit_zero k hA c₀ _⟩
  · rw [Signer.session, Tree.tr_map, Network.mem_tr]
    refine ⟨1, by decide, ?_⟩
    have u0 : (many hℓ k X₀ b c₀ (T + 1) nb).net.Useful 2 0 0 := by
      unfold Network.Useful; rw [show (many hℓ k X₀ b c₀ (T + 1) nb).net.coord = 0 from rfl]; simp
    have u1 : (many hℓ k X₀ b c₀ (T + 1) nb).net.Useful 2 1 i.succ := by
      unfold Network.Useful
      rw [show (many hℓ k X₀ b c₀ (T + 1) nb).net.coord = 0 from rfl, (dist_many hℓ k X₀ b c₀ _ (Fin.succ_ne_zero i)).2]
    unfold Network.asks
    rw [if_pos ⟨u1, wakes_one hℓ k X₀ b c₀ M O _ _ u0 i⟩, step_succ]
    simp [answer, Tree.tr]
  · rw [point_point]
    exact congrArg (fun μ => some (μ, wZero)) (digest_eq hℓ k.pk X₀ O M).symm

/-- **At 17 signers**, the coordinator and any one signer forge at no more than $2^{116}$ units, and $2^{117}$ calls, for each
success. -/
theorem seventeen_fall (i : Fin 17) :
    let S := many hℓ k X₀ b c₀ 17 nb
    let m := requests 1 4 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 4 (Fintype.card Unit) (ballSize 49)
    let s := S.success X₀ b c₀ (plain wZero _) 2 {i.succ} m m'
    (2 * (216 : ℕ) + m * (4 : ℕ) + m' : ℝ) ≤ 2 ^ 116 * s ∧
      (2 * (216 : ℕ) + (1 + m * (4 + 1 + 1) + 3 * m' : ℕ) + 1 : ℝ) ≤ 2 ^ 117 * s := by
  intro S m m' s
  have hp : (0.998 : ℝ) ≤ 0.999 - 1 / 2 ^ 400 := by norm_num
  have hg : 4.02 * (√(((1 : ℕ) : ℝ) * (4 : ℕ) * Fintype.card Unit * ballSize 49) / (0.999 - 1 / 2 ^ 400)) ≤
      0.85 * 2 ^ 116 := by
    have h : √(((1 : ℕ) : ℝ) * (4 : ℕ) * Fintype.card Unit * ballSize 49) ≤ 0.21 * 2 ^ 116 := by
      rw [Real.sqrt_le_left (by positivity), ball49]; norm_num
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) < 2 ^ 116 := by positivity
    nlinarith
  have hmm : m' ≤ 4 * m := by
    have hB : (0 : ℝ) < ballSize 49 := by rw [ball49]; norm_num
    have h1 : √((Fintype.card Unit * ballSize 49 / ((1 : ℕ) * (4 : ℕ)) : ℝ)) ≤ m := Nat.le_ceil _
    have hx : (0 : ℝ) < Fintype.card Unit * ballSize 49 / ((1 : ℕ) * (4 : ℕ)) := by simpa using hB
    have hm : (0 : ℝ) < m := (Real.sqrt_pos.2 hx).trans_le h1
    have h2 := (Real.sqrt_le_left hm.le).1 h1
    refine Nat.ceil_le.2 ?_
    change (Fintype.card Unit * ballSize 49 / (m * (1 : ℕ)) : ℝ) ≤ _
    simp only [Fintype.card_unit, Nat.cast_one, one_mul, mul_one, Nat.cast_ofNat, Nat.cast_mul] at h2 ⊢
    rw [div_le_iff₀ hm]
    nlinarith
  have := named_signer65_proof 18 ℓ nb _ _ _ Unit S X₀ b c₀ (plain wZero _) 2 1 216 4 1 {i.succ} 0.999 hℓ h1 h2
    (mem_powersetCard.2 ⟨by simp [S, many, Fin.succ_ne_zero], card_singleton _⟩)
    (fun j g hj hg => by
      obtain rfl := mem_singleton.1 hg
      have := (triangle_proof 18 _ _ _ _ _ _ _ _ _ S.net j i.succ hj.1 (Fin.succ_ne_zero i)
        fun e => hj.2 (e ▸ hg)).1
      omega)
    (many_listed hℓ k X₀ b c₀) one_pos (by norm_num) (by norm_num) (by linarith)
    (le_trans (by norm_num) (many_asks hℓ c₀ hA h1 h2 i))
    (by linarith [show (2 : ℝ) ^ 116 ≤ 4.02 * 2 ^ 200 by norm_num])
  have hs : (0 : ℝ) ≤ s := pr_nonneg _
  have hu : (2 * (216 : ℕ) + m * (4 : ℕ) + m' : ℝ) ≤ 0.85 * 2 ^ 116 * s :=
    this.2.1.trans (mul_le_mul_of_nonneg_right hg hs)
  have hm : (m' : ℝ) ≤ 4 * m := by exact_mod_cast hmm
  clear this
  clear_value s m m'
  have e : (2 : ℝ) ^ 117 * s = 2 * (2 ^ 116 * s) := by rw [pow_succ (2 : ℝ) 116, mul_comm _ (2 : ℝ), mul_assoc]
  have h0 : (0 : ℝ) ≤ 2 ^ 116 * s := mul_nonneg (by positivity) hs
  rw [mul_assoc (0.85 : ℝ)] at hu
  rw [e]
  generalize (2 : ℝ) ^ 116 * s = r at hu h0 ⊢
  push_cast at hu ⊢
  exact ⟨by linarith, by linarith⟩

end LowerBounds.Rounds.Witness
