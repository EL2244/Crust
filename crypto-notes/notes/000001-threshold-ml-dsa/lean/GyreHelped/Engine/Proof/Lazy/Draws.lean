import GyreHelped.Engine.Proof.Lazy.Cost
import GyreHelped.Engine.Proof.Lazy.Started
import GyreHelped.Engine.Proof.Circuit.Places
/-! # The bits that the simulator on cells draws -/
noncomputable section
namespace GyreHelped.Engine.Lazy
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField} {Q : Type} {R : Q → Type} (sl : Key.Slots L)

/-! ## Entries -/

theorem card_field : Nat.card L.F = q ^ sl.d := by
  rw [Nat.card_congr sl.basis.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
/-- The field elements in an entry of a private oracle or in a seed, at most. -/
def entry (N d : ℕ) : ℕ := (N + 1) * (3764 + N * d) + d
/-- The weight of a call of a private oracle: 368 bits for a coin, and `U` else. -/
def weigh (U : ℕ) : Oracle p L → ℕ | .coin _ => 368 | _ => U
theorem pow_le {a b : ℕ} (h : a ≤ b) : q ^ a ≤ q ^ b := Nat.pow_le_pow_right (by norm_num [q]) h
theorem law_small (x : Oracle p L) : (Oracle.law x).support.encard ≤ 2 ^ weigh (23 * entry p.N sl.d) x := by
  have e := card_field sl
  cases x with
  | coin => exact encard_le (k := 16) _ (by rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin])
  | _ =>
    refine encard_le _ ?_
    simp only [Oracle.Reply, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, e, ← pow_add, ← pow_mul]
    exact pow_le (by unfold entry; nlinarith [Nat.zero_le (p.N * sl.d), Nat.zero_le (p.N * p.N * sl.d)])
theorem seed_small : (unif L.F).support.encard ≤ 2 ^ (23 * entry p.N sl.d) :=
  encard_le _ ((card_field sl).le.trans (pow_le (Nat.le_add_left ..)))

/-! ## One move -/

variable {U : ℕ} (hU : 368 ≤ U) {w : Q → ℕ}
/-- The weights of the host's calls, with `w` for those of the outer world. -/
abbrev host (w : Q → ℕ) (U : ℕ) : Q ⊕ Oracle p L → ℕ := Sum.elim w (weigh U)
include hU in
theorem cost_ask (x : Oracle p L) : Cost (host w U) (ask (Q := Q) (R := R) x) U :=
  .call _ (by cases x <;> first | exact hU | exact le_rfl)
include hU in
theorem cost_step {κ : ℕ} {α : Type} (mk : Marks p κ) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
    (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan κ Fq α) (mv : Move p L) (x : Proc p κ) (said : Log p) :
    Cost (host w U) (stepPlan (Q := Q) (R := R) mk j cv sent c mv x said) U := by
  unfold stepPlan
  dsimp only
  split
  · trivial
  split
  case h_9 => exact (cost_ask hU _).map _
  all_goals trivial
include hU in
theorem cost_proc (expandA : Rho → Mat) (plant : Plant p L) (ω : Table p L) (mv : Move p L) (n : PId) (s : State p L) :
    Cost (host w U) (procStep (Q := Q) (R := R) expandA sl plant ω mv n s) U := by
  unfold procStep
  repeat' (first
    | exact (cost_step hU ..).map _
    | exact Cost.pure _ _
    | split)
include hU in
theorem cost_share (a : Name p) (j : Fin p.N) (named) : Cost (host w U) (shareOf (Q := Q) (R := R) (L := L) a j named) (p.M * U) := by
  unfold shareOf
  refine Cost.mono (n := p.M * U + 0) (Cost.bind (.each fun b => ?_) fun _ => .pure _ _) le_rfl
  split_ifs
  exacts [.pure _ _, cost_ask hU _, .pure _ _]
theorem run_stop {κ : ℕ} {S α : Type} (V : List (Input κ)) : (Plan.stop : Plan κ S α).run V = .stop := by
  induction V with
  | nil => rfl
  | cons i V ih => exact ih
theorem batch_cap {g : Geometry} {α : Type} (pub : (Fin g.κ → Fq) →ₗ[Fq] Fq) {n m : ℕ} (τ τ' : ℕ → Fq) (c : Circ g.κ Fq α)
    {V : List (Input g.κ)} {o : α} (h : (batch g pub n m τ τ' c).run V = .pass o) : n + m ≤ 2 ^ 24 := by
  by_contra hn
  unfold batch at h
  rw [if_pos (not_le.1 hn), run_stop] at h
  cases h
theorem task_le {expandA : Rho → Mat} {ω : Table p L} {x : Proc p p.κ} {V o} (h : x.signAt expandA ω V = .pass o) :
    x.task.val ≤ 70 := by
  unfold Proc.signAt Proc.signPlan at h
  split at h
  · have := batch_cap _ _ _ _ h
    rw [Circuit.size_eq, Circuit.shows_eq] at this
    split_ifs at this <;> omega
  · rw [run_stop] at h
    cases h

variable (H : Bytes → Out) (expandA : Rho → Mat) (hs : (unif L.F).support.encard ≤ 2 ^ U)
/-- The weight of a move. -/
def moveCost (U : ℕ) (mv : Move p L) : ℕ := 0 + 368 * (mv matches .coin _).toNat + (70 * p.N + p.M + 3) * U * (acts mv).toNat
theorem cost_digest {w : Q → ℕ} (pk : PK) (msg : Bytes) : Cost w (digest (fun x => (pure (H x) : Prog Q R Out)) pk msg) 0 := trivial
include hU hs in
theorem cost_answer (plant : Plant p L) (ω : Table p L) (mv : Move p L) (hm : ¬ mv matches .oracle _) (s : State p L) :
    Cost (host w U) (answerWith (Q := Q) (R := R) H expandA sl plant ω mv s) (moveCost U mv) := by
  have one : U ≤ (70 * p.N + p.M + 3) * U * 1 := by nlinarith [Nat.zero_le (p.N * U), Nat.zero_le (p.M * U)]
  cases mv with
  | coin x => exact (Cost.call (w := host w U) (.inr (.coin x)) (by simp [moveCost, weigh, acts])).map _
  | oracle => exact absurd rfl hm
  | deal n _ | take n _ _ | send n | shown n _ | echo n | pass n | lists n _ | sealed n _ | toss n =>
    exact (cost_proc sl hU expandA plant ω _ n s).mono (one.trans (Nat.le_add_left ..))
  | handoff n rq named =>
    simp only [answerWith]
    repeat' (first | exact Cost.pure _ _ | split)
    rename_i hx _ hr
    have hl : rq.groups.length ≤ 70 := by
      rw [← List.toFinset_card_of_nodup hr.1.2.1]
      refine (card_le_card (t := range 70) fun g hg => mem_range.2 ?_).trans (card_range _).le
      exact (hr.2.2 g (List.mem_toFinset.1 hg)).1.trans_le (task_le hx)
    refine Cost.mono (n := rq.groups.length * (p.N * U + 0) + 0) (Cost.bind (.mapM (fun g => Cost.bind (.each fun j => ?_)
      fun _ => .pure _ _) _) fun _ => .pure _ _) ?_
    · split_ifs
      exacts [.pure _ _, cost_ask hU _, .pure _ _]
    · simp only [moveCost, acts, Bool.toNat_true, Bool.toNat_false]
      nlinarith [Nat.mul_le_mul_right (p.N * U) hl, Nat.zero_le (p.M * U)]
  | round1 a j msg | round2 a j e =>
    simp only [answerWith]
    repeat' (first | exact Cost.pure _ _ | refine (cost_digest H _ _).free fun _ => ?_ | split)
    refine Cost.mono (n := p.M * U + (U + 0)) ((cost_share hU ..).bind fun _ => (cost_ask hU _).bind fun _ => .pure _ _) ?_
    simp only [moveCost, acts, Bool.toNat_true, Bool.toNat_false]
    nlinarith [Nat.zero_le (p.N * U)]
  | round3 a j psi psi' =>
    simp only [answerWith]
    repeat' (first | exact Cost.pure _ _ | refine (cost_digest H _ _).free fun _ => ?_ | split)
    refine Cost.mono (n := U + (U + (U + (p.M * U + 0)))) ((Cost.sample hs).bind fun _ => (cost_ask hU _).bind fun _ =>
      (cost_ask hU _).bind fun _ => (cost_share hU ..).bind fun _ => .pure _ _) ?_
    simp only [moveCost, acts, Bool.toNat_true, Bool.toNat_false]
    nlinarith [Nat.zero_le (p.N * U)]
  | _ =>
    simp only [answerWith]
    repeat' (first | exact Cost.pure _ _ | split)
include hU hs in
theorem cost_host {w : BareQ H expandA p L → ℕ} (g : ℕ) (pk) (ω : Table p L) (mv : Move p L) (hm : ¬ mv matches .oracle _)
    (z : SimState p L) : Cost (host w U) (simHost H expandA sl g pk ω mv z) (moveCost U mv) := by
  refine ((cost_answer sl hU H expandA hs (w := w) _ ω mv hm z.s).serve (fun x c => ?_) _).map _
  unfold simCall
  split
  · split
    · exact .pure _ _
    · exact (cost_ask hU _).map _
  · exact (Cost.call _ le_rfl).map _
/-- The weights of the bare layer's asks: `G` for a call of its oracle, `X` for a round, and nothing for keys and hand-offs. -/
def bareCost (G X : ℕ) : BareQ H expandA p L → ℕ
  | .inr (.oracle ..) => G | .inr (.round1 ..) | .inr (.round2 ..) | .inr (.round3 ..) => X | _ => 0
/-- The weight of a move, with these. -/
def fullCost (U G X : ℕ) (mv : Move p L) : ℕ := moveCost U mv + G * (mv matches .oracle _).toNat + X * (acts mv).toNat
variable {G X : ℕ}
theorem cost_bare (x : Bare.Ask (Name p) L p.N) :
    Cost (host (bareCost H expandA G X) U) (bare H expandA x) (bareCost H expandA G X (.inr x)) := .call _ le_rfl
include hU hs in
attribute [local irreducible] simHost in
theorem cost_sim (g n : ℕ) (pk) (ω : Table p L) (mv : Move p L) (z : SimState p L) :
    Cost (host (bareCost H expandA G X) U) (simAnswer H expandA sl g n pk ω mv z) (fullCost U G X mv) := by
  have h := fun hm => (cost_host sl hU H expandA hs (w := bareCost H expandA G X) g pk ω mv hm z).mono
    (m := fullCost U G X mv) (by unfold fullCost; omega)
  have few : p.M * U ≤ (70 * p.N + p.M + 3) * U * 1 := by nlinarith [Nat.zero_le (p.N * U)]
  cases mv with
  | oracle y =>
    simp only [simAnswer]
    split
    · exact .pure _ _
    · exact ((cost_bare H expandA _).map _).mono (by simp [bareCost, fullCost]; omega)
  | accept i lab named =>
    simp only [simAnswer]
    refine Cost.mono (n := _ + 0) ((h (by simp)).bind fun y => ?_) le_rfl
    repeat' (first
      | exact Cost.pure _ _
      | exact (cost_bare H expandA _).map _
      | refine Cost.free (cost_bare H expandA _) fun _ => ?_
      | refine (Cost.foldlM (fun _ _ => ?_) _ _).free fun _ => ?_
      | split)
  | round1 a j _ | round2 a j _ =>
    simp only [simAnswer]
    repeat' (first | exact h (by simp) | exact Cost.pure _ _ | refine (cost_digest H _ _).free fun _ => ?_ | split)
    refine Cost.mono (n := p.M * U + (X + 0)) ((cost_share hU ..).bind fun _ => (cost_bare H expandA _).bind fun _ => .pure _ _) ?_
    simp only [fullCost, moveCost, acts, Bool.toNat_true]
    omega
  | round3 a j _ _ =>
    simp only [simAnswer]
    repeat' (first | exact h (by simp) | exact Cost.pure _ _ | refine (cost_digest H _ _).free fun _ => ?_ | split)
    refine Cost.mono (n := X + (p.M * U + 0)) ((cost_bare H expandA _).bind fun _ => (cost_share hU ..).bind fun _ => .pure _ _) ?_
    simp only [fullCost, moveCost, acts, Bool.toNat_true]
    omega
  | _ => exact h (by simp)
theorem cost_cells {w : BareQ H expandA p L ⊕ Oracle p L → ℕ} {g n : ℕ} {pk} {mv : Move p L} {z : SimState p L} {m : ℕ}
    (h : ∀ ω, Cost w (simAnswer H expandA sl g n pk ω mv z) m) :
    Cost (Sum.elim w fun _ => 0) (answer H expandA sl g n pk mv z) m := by
  unfold answer
  cases batchOf z.s mv <;> cases runOf z.s mv
  exacts [(h _).left, ⟨Nat.zero_le _, fun _ => (h _).left⟩, ⟨Nat.zero_le _, fun _ => (h _).left⟩,
    ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => (h _).left⟩⟩]

/-! ## The claims -/

theorem noting_eq : noting (p := p) (L := L) H expandA = note := by
  funext x S
  rcases x with x | c
  · rfl
  · simp only [noting, note, read]
    congr!
/-- The simulator's cost, with weights on the bare layer's asks. -/
theorem cost_toBare (small : Small) {𝒜 : Adversary p L} (g n : ℕ) {d Qc QG a b r : ℕ} (hsl : L.ℓ * sl.d ≤ 3124) (hd : Draws 𝒜 d)
    (hc : 𝒜.Calls (fun mv => mv matches .coin _) Qc) (hG : G = 0 ∨ 𝒜.Calls (fun mv => mv matches .oracle _) QG) (ha : 𝒜.Calls acts a)
    (hb : 𝒜.Calls (fun mv => mv matches .start ..) b) (hr : 𝒜.Calls (fun mv => mv matches .keygen ..) r) (pk) :
    Cost (bareCost H expandA G X) (toBare H expandA sl g n 𝒜 pk)
      (d + 23 * (b * batchSize p.M + r * runSize p.M p.N) + 368 * Qc + a * perMove p.M p.N sl.d + G * QG + X * a) := by
  let U := 23 * entry p.N sl.d
  have hU : 368 ≤ U := by simp only [U, entry]; nlinarith [Nat.zero_le (p.N * sl.d), Nat.zero_le (p.N * (p.N * sl.d))]
  have h0 : Cost (moveCost U) 𝒜 (d + 368 * Qc + (70 * p.N + p.M + 3) * U * a) :=
    ((Cost.of_draws hd).add_calls hc 368).add_calls ha _
  have hA : Cost (fullCost U G X) 𝒜 (d + 368 * Qc + (70 * p.N + p.M + 3) * U * a + G * QG + X * a) := by
    refine Cost.add_calls ?_ ha X
    rcases hG with rfl | hG
    · simpa only [Nat.zero_mul, Nat.add_zero] using h0
    · exact h0.add_calls hG G
  have hcode : Cost (Sum.elim (host (bareCost H expandA G X) U) fun _ => 0) (code H expandA sl g n 𝒜 pk)
      (d + 368 * Qc + (70 * p.N + p.M + 3) * U * a + G * QG + X * a) :=
    (hA.serve (fun mv z => cost_cells sl H expandA fun ω => cost_sim sl hU H expandA (seed_small sl) g n pk ω mv z) _).map _
  let u : Cell p → ℕ := fun c => 23 * c.elim (fun _ => batchSize p.M) fun _ => runSize p.M p.N
  have hν (c : Cell p) : (Cell.law (L := L) c).support.encard ≤ 2 ^ u c :=
    have := (small.1 p L sl hsl c).1
    encard_le _ (small.1 p L sl hsl c).2
  have hR : ∀ x : (BareQ H expandA p L ⊕ Oracle p L) ⊕ Cell p, Nonempty (Two (Two (BareR H expandA p L) Oracle.Reply) (Cell.Value L) x) := by
    rintro (((x | x) | x) | x)
    · exact Empty.elim x
    · cases x <;> infer_instance
    · exact ⟨(Oracle.law x).support_nonempty.some⟩
    · exact ⟨(Cell.law x).support_nonempty.some⟩
  have hk : Leaves (fun y => ∑ c ∈ y.2, u c ≤ 23 * (b * batchSize p.M + r * runSize p.M p.N) + ∑ c ∈ ∅, u c)
      ((code H expandA sl g n 𝒜 pk).serve note ∅) := by
    rw [← noting_eq]
    refine leaves_mono (started p L sl H expandA 𝒜 g n b r hb hr pk) fun y hy => ?_
    rw [sum_empty, add_zero, ← toLeft_disjSum_toRight (u := y.2), sum_disjSum]
    simp only [u, Sum.elim_inl, Sum.elim_inr, sum_const, smul_eq_mul]
    nlinarith [Nat.mul_le_mul_right (batchSize p.M) hy.1, Nat.mul_le_mul_right (runSize p.M p.N) hy.2]
  refine (Cost.aside (law_small sl) ((hcode.once hR hν hk (T := fun _ => none) (by simp)).map Prod.fst)).mono (le_of_eq ?_)
  simp only [U, perMove, entry]
  ring
theorem counted_of (small : Small) : Counted := fun _ _ sl H expandA _ g n _ _ _ _ _ hsl hd hc ha hb hr pk =>
  have drop (m a : ℕ) : m + 0 * 0 + 0 * a ≤ m := by omega
  ((cost_toBare sl H expandA (G := 0) (X := 0) (QG := 0) small g n hsl hd hc (.inl rfl) ha hb hr pk).mono (drop ..)).draws

theorem wholeTable : Whole := by
  intro p L sl H expandA 𝒜 g n m pk ⟨b, hb, hs, _⟩
  rw [PMF.support_uniformOfFintype, Set.top_eq_univ, Set.encard_univ, ENat.card_eq_coe_natCard] at hs
  have h1 : Nat.card (Table p L) ≤ 2 ^ b := by exact_mod_cast hs
  have h2 : Nat.card (Slot p → Fq) ≤ Nat.card (Table p L) :=
    Nat.card_le_card_of_injective (fun f => ((f, 0, 0) : Table p L)) fun _ _ e => congrArg Prod.fst e
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card] at h2
  have h3 : 2 ^ (22 * Fintype.card (Slot p)) ≤ q ^ Fintype.card (Slot p) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num [q]) _
  exact ((Nat.pow_le_pow_iff_right one_lt_two).1 (h3.trans (h2.trans h1))).trans hb
theorem figures : Figures := by
  simp only [Figures, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, perMove, batchSize, runSize]
  norm_num
end GyreHelped.Engine.Lazy
