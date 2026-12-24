import Ml87.Glaze.Joined.Proof.Session.StepsReal
-- A copy of `Glaze.Joined.Proof.Session.Offs` at the constants of ML-DSA-87.
/-! # Sessions: a false total rarely fits the link -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Qa Qs : ℕ) (k : Public)

/-! ## The operations of the steps -/
theorem runs_hashes {ok : Op Γ → Prop} (h : ∀ x, ok (.hash x)) (pk m) :
    Runs ok (fun _ => True) (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := ⟨h _, fun _ => ⟨h _, fun _ => trivial⟩⟩
/-- The operations that the steps Score, Prove and Answer use. -/
def Op.late : Op Γ → Prop | .join .. | .commit .. | .open .. => False | _ => True
theorem late_steer (t mu x) : Runs Op.late (fun _ => True) (steer (Γ := Γ) t k mu x) :=
  (Runs.each (P := fun _ _ => True) fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ =>
    (Runs.each (P := fun _ _ => True) fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => Runs.pure trivial
theorem late_climb (d p x s) : Runs Op.late (fun _ => True) (HashTree.climb (fun l r => op (Γ := Γ) (.ora (.sumTree l r))) d p x s) := by
  induction d generalizing p s with
  | zero => trivial
  | succ d ih =>
    cases s
    · trivial
    · exact (ih ..).bind fun _ _ => Runs.elim (fun _ => trivial) fun _ _ =>
        Runs.map (Runs.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => ⟨trivial, fun _ => trivial⟩)
theorem late_rebound (id) (p : Held Γ) (b n sum path seeds) : Runs Op.late (fun _ => True) (rebound id p b n sum path seeds) :=
  (runs_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ =>
    (late_climb ..).bind fun _ _ => Runs.elim (fun _ => trivial) fun _ _ => ⟨trivial, fun _ => trivial⟩⟩⟩
/-- Score, Prove and Answer keep the ledger, or move one block to a stage after Reveal. -/
theorem control_late (i run) (x : In Γ) (hx : 5 ≤ kind (.step i run (.inr x) : Move (scheme Γ))) (l : Ledger Γ) :
    Runs Op.late (fun r => r.2 = l ∨ ∃ id b st, ∃ p ∈ l.pools id, r.2 = l.staged id p b st ∧ st ≠ .fresh ∧ st ≠ .committed)
      (control k i run (.inr x) l) := by
  cases x with
  | join | ready | commit | reveal => simp [kind] at hx
  | score id b picks =>
    simp only [control]
    split
    · rename_i p e
      split
      · refine Runs.bind (Runs.each (P := fun _ _ => True) fun n => ?_) fun _ _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩
        exact ⟨trivial, fun _ => Runs.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial⟩
      · exact .inl rfl
    · exact .inl rfl
  | prove id b n sum path seeds os =>
    simp only [control]
    split
    · rename_i p e
      split
      · refine Runs.ite (fun _ => (late_rebound ..).bind fun _ _ => (runs_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ =>
          (late_steer ..).bind fun _ _ => Runs.elim (fun _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩) fun _ _ => Runs.ite
            (fun _ => ⟨trivial, fun r => ?_⟩) fun _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩) fun _ => .inl rfl
        cases r <;> exact .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩
      · exact .inl rfl
    · exact .inl rfl
  | answer id b ls =>
    simp only [control]
    split
    · rename_i p e
      split
      · exact ⟨trivial, fun _ => (runs_members _ _ fun _ => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => Runs.ite
          (fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩⟩⟩) fun _ => .inr ⟨id, b, _, p, e, rfl, nofun, nofun⟩⟩
      · exact .inl rfl
    · exact .inl rfl
/-- A hidden party joins only the pools `J`, and only parties of `U` call the check in their own name. -/
def Asks (J : Finset (Sid × Order Γ)) : Inner Γ → Prop
  | .act _ (.join id _ B) => (id, B) ∈ J
  | .ask c _ => ∀ i ∈ c, i ∈ U.1
  | _ => True
/-- Only the step Join asks to join. -/
theorem control_asks {J} (i run) (x : Command (types Γ) ⊕ In Γ) (hx : ∀ id S B, x = .inr (.join id S B) → (id, B) ∈ J) (l : Ledger Γ) :
    Runs (fun y => Asks U J (.act i y)) (fun _ => True) (control k i run x l) := by
  rcases x with x | x
  · cases x <;> trivial
  have late (h) := (control_late k i run x h l).mono (ok₂ := fun y => Asks U J (.act i y)) (P₂ := fun _ => True)
    (fun y h => by cases y <;> first | trivial | exact h.elim) fun _ _ => trivial
  cases x with
  | join => exact Runs.ite (fun _ => ⟨hx _ _ _ rfl, fun _ => Runs.ite (fun _ => trivial) fun _ => trivial⟩) fun _ => trivial
  | score | prove | answer => exact late (by simp [kind])
  | ready id =>
    simp only [control]
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
  | commit id b =>
    simp only [control]
    split
    · exact Runs.ite (fun _ => ⟨trivial, fun _ => trivial⟩) fun _ => trivial
    · trivial
  | reveal id b e =>
    simp only [control]
    split
    · exact Runs.ite (fun _ => (runs_hashes (fun _ => trivial) ..).bind fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩)
        fun _ => trivial
    · trivial
theorem joins_add (w : Log (scheme Γ)) (i run x o n) : joins (w.add (.step i run x o n)) =
    match x with | .inr (.join id _ B) => insert (id, B) (joins w) | _ => joins w := by
  rcases x with x | x
  · rfl
  · cases x <;> simp [joins, Log.add]
/-- A move joins only pools that the log names after it, and these stay within the count. -/
theorem ruling_asks (x : Move (scheme Γ)) (t : Top Γ) (cap : ∑ p ∈ joins t.1, p.2.size ≤ Qa) : ∃ J, joins t.1 ⊆ J ∧ ∑ p ∈ J, p.2.size ≤ Qa ∧
    Runs (Asks U J) (fun r => joins r.2.1 = J) (ruling U Qa Qs k x t) := by
  rcases x with (x | z) | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨_, Subset.rfl, cap, trivial, fun _ => rfl⟩
  · exact ⟨_, Subset.rfl, cap, trivial, fun _ => rfl⟩
  · rw [ruling]
    split_ifs with c
    swap; · exact ⟨_, Subset.rfl, cap, rfl⟩
    have all {J} (hx) := (control_asks U k (J := J) i run x hx (t.2 i)).via (h := fun y => call (R := Inner.Ans) (.act i y)) (ok' := Asks U J)
      fun y hy => by exact ⟨hy, fun _ => trivial⟩
    by_cases j : ∃ id S B, x = .inr (.join id S B)
    · obtain ⟨id, S, B, rfl⟩ := j
      exact ⟨_, subset_insert .., c.2.1, Runs.map ((all fun _ _ _ e => by cases e; exact mem_insert_self ..).mono (fun _ h => h) fun _ _ => joins_add ..)⟩
    · refine ⟨_, Subset.rfl, cap, Runs.map ((all fun _ _ _ e => (j ⟨_, _, _, e⟩).elim).mono (fun _ h => h) fun _ _ => (joins_add ..).trans ?_)⟩
      split
      · exact (j ⟨_, _, _, rfl⟩).elim
      · rfl
  · exact ⟨_, Subset.rfl, cap, rfl⟩
  · exact ⟨_, Subset.rfl, cap, Runs.ite (fun c => ⟨c, fun _ => rfl⟩) fun _ => rfl⟩

/-! ## Pools before and after the toss -/
variable {J : Finset (Sid × Order Γ)} {id : Sid} {z z' z'' : Pools Γ}
/-- The pool has the size of its row, all members entered before the toss, and an entry of a hidden party lies in a pool of `J`. -/
structure Rostered (J : Finset (Sid × Order Γ)) (id : Sid) (p : Pool Γ) : Prop where
  size : #p.set = p.order.line.T'
  full : p.tossed ≠ none → ∀ l ∈ p.set, p.entries l ≠ none
  asked : ∀ i ∉ U.1, p.entries i ≠ none → (id, p.order) ∈ J
def Rosters (J : Finset (Sid × Order Γ)) (z : Pools Γ) : Prop := ∀ id, ∀ p ∈ z id, Rostered U J id p
/-- The pool with this name and order was tossed. `SomeOff`: some pool has a false total that fits. -/
def Thrown (z : Pools Γ) (x : Sid × Order Γ) : Prop := ∃ p ∈ z x.1, p.order = x.2 ∧ p.tossed ≠ none
def SomeOff (z : Pools Γ) : Prop := ∃ id, ∃ p ∈ z id, Off p
/-- The pools stay in order, tossed pools stay tossed, and no new false total fits. -/
def Still (J : Finset (Sid × Order Γ)) (z z' : Pools Γ) : Prop := Rosters U J z' ∧ (∀ x, Thrown z x → Thrown z' x) ∧ (SomeOff z' → SomeOff z)
variable {U} in
theorem Still.refl (h : Rosters U J z) : Still U J z z := ⟨h, fun _ h => h, fun h => h⟩
variable {U} in
theorem Still.trans (h : Still U J z z') (h' : Still U J z' z'') : Still U J z z'' := ⟨h'.1, fun _ e => h'.2.1 _ (h.2.1 _ e), fun e => h.2.2 (h'.2.2 e)⟩
variable {U} in
theorem Rosters.put (h : Rosters U J z) {q} (hq : Rostered U J id q) (old : ∀ p ∈ z id, q.order = p.order ∧ (p.tossed ≠ none → q.tossed ≠ none)) :
    Rosters U J (update z id (some q)) ∧ (∀ x, Thrown z x → Thrown (update z id (some q)) x) ∧ (SomeOff (update z id (some q)) → SomeOff z ∨ Off q) := by
  refine ⟨fun id' p hp => ?_, fun x ⟨p, hp, e⟩ => ?_, fun ⟨id', p, hp, e⟩ => ?_⟩
  · by_cases c : id' = id
    · subst c; cases update_on.symm.trans hp; exact hq
    · exact h id' p ((update_off c).symm.trans hp)
  · by_cases c : x.1 = id
    · subst c; exact ⟨q, update_on, (old p hp).1.trans e.1, (old p hp).2 e.2⟩
    · exact ⟨p, (update_off c).trans hp, e⟩
  · by_cases c : id' = id
    · subst c; cases update_on.symm.trans hp; exact .inr e
    · exact .inl ⟨id', p, (update_off c).symm.trans hp, e⟩
/-- The call tosses the pool. -/
def Tosses (p : Pool Γ) (c : Option (Party Γ.ρ)) (x : Ask Γ) : Prop :=
  c = none ∧ (∃ id due due', x = .toss id due due') ∧ p.tossed = none ∧ ∀ l ∈ p.set, p.entries l ≠ none
theorem serve_untossed {p : Pool Γ} (h : Rostered U J id p) (c x) (toss : ¬ Tosses p c x)
    (enter : ∀ i ∈ c, i ∉ U.1 → ∀ id' e, x = .enter id' e → (id, p.order) ∈ J) {f : Pool Γ → PMF _} {g : Pool Γ → Tossed → ℕ → PMF _} :
    Runs (R := Hashes Γ) (fun _ => False) (fun r => r.2.order = p.order ∧ r.2.tossed = p.tossed ∧ Rostered U J id r.2 ∧ (Off r.2 → Off p))
      (p.serve sample (fun p _ => sample (f p)) (fun p τ n => sample (g p τ n)) c x) := by
  have same (a b c d) (q : Pool Γ) (e : q = { p with spins := a, shares := b, links := c, proved := d }) :
      q.order = p.order ∧ q.tossed = p.tossed ∧ Rostered U J id q ∧ (Off q → Off p) := e ▸ ⟨rfl, rfl, ⟨h.1, h.2, h.3⟩, fun h => h⟩
  have early {i} (hi : i ∈ p.set) (e : p.entries i = none) : p.tossed = none := by_contra fun c => h.full c i hi e
  rcases c with _ | i <;> cases x <;> simp only [Pool.serve]
  case none.toss => rw [if_neg fun c => toss ⟨rfl, ⟨_, _, _, rfl⟩, c⟩]; exact same _ _ _ _ _ rfl
  case some.join =>
    refine Runs.pure ?_
    split_ifs with c
    · exact ⟨rfl, rfl, ⟨h.1, h.2, h.3⟩, fun ⟨τ, e, _⟩ => by cases (early (c.1 ▸ c.2.2.1) c.2.2.2.2).symm.trans e⟩
    · exact same _ _ _ _ _ rfl
  case some.enter =>
    refine Runs.pure ?_
    split_ifs with c
    · refine ⟨rfl, rfl, ⟨h.1, fun e => (e (early c.1 c.2)).elim, fun l hl e => ?_⟩, fun ⟨τ, e, _⟩ => by cases (early c.1 c.2).symm.trans e⟩
      by_cases e' : l = i
      · exact enter i rfl (e' ▸ hl) _ _ rfl
      · exact h.asked l hl fun a => e ((update_off e').trans a)
    · exact same _ _ _ _ _ rfl
  case none.name => refine Runs.pure ?_; split_ifs <;> exact same _ _ _ _ _ rfl
  all_goals first
    | exact same _ _ _ _ _ rfl
    | exact Runs.ite (fun _ => (runs_cell _ _ (Runs.sample _)).bind fun _ _ => same _ _ _ _ _ rfl) fun _ => same _ _ _ _ _ rfl
    | exact Runs.elim (fun _ => same _ _ _ _ _ rfl) fun _ _ => Runs.ite (fun _ => (runs_cell _ _ (Runs.sample _)).bind fun _ _ => same _ _ _ _ _ rfl)
        fun _ => same _ _ _ _ _ rfl
    | exact Runs.elim (fun _ => same _ _ _ _ _ rfl) fun _ _ => Runs.ite (fun _ => (runs_cell _ _ (Runs.sample _)).bind fun _ _ =>
        (runs_cell _ _ (Runs.sample _)).bind fun _ _ => same _ _ _ _ _ rfl) fun _ => same _ _ _ _ _ rfl
theorem check_still (h : Rosters U J z) (c) (x : Ask Γ) (toss : ∀ p ∈ z x.pool, ¬ Tosses p c x)
    (enter : ∀ i ∈ c, i ∉ U.1 → ∀ id e, x = .enter id e → ∀ p ∈ z id, (id, p.order) ∈ J) :
    Runs (fun _ => False) (fun r => Still U J z r.2) (check c x z) := by
  refine Runs.elim (fun _ => .refl h) fun p e => ?_
  have old (hp : p ∈ z x.pool) : Runs (R := Hashes Γ) (fun _ => False) (fun r => Still U J z (update z x.pool (some r.2))) (p.serve sample
      (fun p _ => sample (indep fun _ => spinning Γ.R p.order.K)) (fun p τ n => sample (p.sharing τ n)) c x) :=
    (serve_untossed U (h _ p hp) c x (toss p hp) fun i hi hU _ _ e => by subst e; exact enter i hi hU _ _ rfl p hp).mono (fun _ h => h) fun r hr =>
      have := h.put hr.2.2.1 fun q hq => by cases hp.symm.trans hq; exact ⟨hr.1, fun c => hr.2.1 ▸ c⟩
      ⟨this.1, this.2.1, fun o => (this.2.2 o).elim (fun o => o) fun o => ⟨_, p, hp, hr.2.2.2 o⟩⟩
  cases x with
  | join id S B =>
    rcases e' : z id with _ | q <;> simp only [poolFor, e', Option.none_or, Option.some_or] at e
    · split_ifs at e with c; cases e
      refine Runs.map ((serve_untossed U (J := J) (id := id) ⟨c.1, fun a => (a rfl).elim, fun _ _ a => (a rfl).elim⟩ _ _ (fun a => by
        obtain ⟨-, ⟨_, _, _, ⟨⟩⟩, -⟩ := a) fun _ _ _ _ _ e => by cases e).mono (fun _ h => h) fun r hr => ?_)
      have := h.put hr.2.2.1 fun q hq => by cases e'.symm.trans hq
      exact ⟨this.1, this.2.1, fun o => (this.2.2 o).elim (fun o => o) fun o => by obtain ⟨_, ⟨⟩, -⟩ := hr.2.2.2 o⟩
    · exact Runs.map (old (e'.trans e))
  | _ => exact Runs.map (old e)
theorem check_join (h : Rosters U J z) (i S B) : Runs (fun _ => False) (fun r => Still U J z r.2 ∧ (r.1 = true → ∀ p ∈ r.2 id, p.order = B))
    (check (some i) (.join id S B) z) := by
  have still := check_still U h (some i) (.join id S B) (fun _ _ a => by cases a.1) nofun
  unfold check at still ⊢
  rcases e : poolFor z (.join id S B) with _ | p <;> rw [e] at still
  · exact ⟨still, nofun⟩
  refine ⟨still, ?_⟩
  dsimp only
  split_ifs with c
  · intro _ q hq; cases update_on.symm.trans hq; exact c.2.1
  · nofun
/-- The calls other than an entry. -/
def NoEntry : (Bytes ⊕ Ora Γ) ⊕ Ask Γ → Prop | .inr (.enter ..) => False | _ => True
theorem operate_noEntry (i) (x : Op Γ) (hx : ∀ id S B, x ≠ .join id S B) (V) : Runs NoEntry (fun _ => True) (operate k i x V) := by
  cases x with
  | join => exact (hx _ _ _ rfl).elim
  | hash | ora | tag | link | check => exact ⟨trivial, fun _ => trivial⟩
  | prove => exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩
  | «open» => trivial
  | commit =>
    refine Runs.sample_bind fun _ => Runs.call_bind trivial fun _ => Runs.call_bind trivial fun _ =>
      Runs.bind (Runs.each (P := fun _ _ => True) fun n => ?_) fun _ _ => trivial
    split
    · exact fun _ => ⟨trivial, fun _ => trivial⟩
    · trivial
  | score =>
    refine Runs.call_bind trivial fun E => ?_
    split
    · exact fun _ => trivial
    · trivial
  | respond =>
    refine Runs.bind (P := fun _ => True) ?_ fun _ _ => trivial
    unfold masks
    exact (runs_members _ _ fun l => by exact ⟨trivial, fun _ => trivial⟩).bind fun _ _ => Runs.pure trivial
theorem real_still (y : Inner Γ) (hy : Asks U J y) (s : Real Γ) (h : Rosters U J s.pools)
    (toss : ∀ c x, y = .ask c x → ∀ p ∈ s.pools x.pool, ¬ Tosses p c x) : Runs (fun _ => True) (fun r => Still U J s.pools r.2.pools) (real k y s) := by
  rcases y with x | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact Runs.map ⟨trivial, fun _ => .refl h⟩
  · exact Runs.map ⟨trivial, fun _ => .refl h⟩
  · exact Runs.map ((check_still U h c x (toss c x rfl) fun i hi hU => (hU (hy i hi)).elim).mono (fun _ h => h.elim) fun _ h => h)
  refine Runs.map ?_
  by_cases j : ∃ id S B, x = .join id S B
  · obtain ⟨id, S, B, rfl⟩ := j
    simp only [operate, ask, serve_seq, serve_call]
    refine ((check_join U h i S B).mono (fun _ h => h.elim) fun _ h => h).bind fun r hr => ?_
    split_ifs with c
    · refine fun d => Runs.bind ((check_still U hr.1.1 (some i) (.enter id _) (fun _ _ a => by cases a.1) fun _ _ _ _ _ e p hp => ?_).mono
        (fun _ h => h.elim) fun _ h => h) fun u hu => hr.1.trans hu
      cases e; exact hr.2 c p hp ▸ hy
    · exact hr.1
  · refine ((operate_noEntry k i x (fun _ _ _ e => j ⟨_, _, _, e⟩) _).serve (J := Still U J s.pools) (fun a z ha hz => ?_) (.refl h)).mono
      (fun _ h => h) fun _ h => h.2
    rcases a with a | a
    · exact Runs.map ⟨trivial, fun _ => hz⟩
    · exact (check_still U hz.1 (some i) a (fun _ _ a => by cases a.1) fun _ _ _ _ _ e => by subst e; exact ha.elim).mono
        (fun _ h => h.elim) fun _ h => hz.trans h

/-! ## The toss -/
theorem sum_rare {V : Type} [AddCommGroup V] [Fintype V] [Fintype (Fin 4 → V)] (f : Fin 4 → V → V) (μ : V) (q : Fin 4) (h : Injective (f q)) :
    mean (Common.unif (Fin 4 → V)) (fun lam => ind (μ + ∑ p, f p (lam p) = 0)) ≤ (Fintype.card V : ℝ≥0∞)⁻¹ := by
  let e : V × (Fin 4 → V) ≃ V × (Fin 4 → V) := Involutive.toPerm (fun y => (y.2 q, update y.2 q y.1)) fun y => by simp
  have := mean_unif_equiv e fun y => ind (μ + ∑ p, f p (y.2 p) = 0)
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  rw [← this, mean_comm]
  refine mean_le _ fun v _ => (mean_unif_set {a | μ + ∑ p, f p (update v q a p) = 0} 1 (Set.encard_le_one_iff.2 fun a b ha hb => ?_)).trans
    (by rw [Nat.cast_one, one_div])
  have sum (a) : μ + ∑ p, f p (update v q a p) = f q a + (μ + ∑ p ∈ univ.erase q, f p (v p)) := by
    rw [← add_sum_erase _ _ (mem_univ q), update_self, add_left_comm]
    exact congrArg (_ + ·) (congrArg (_ + ·) (sum_congr rfl fun p hp => by rw [update_of_ne (ne_of_mem_erase hp)]))
  exact h (add_right_cancel ((sum a).symm.trans (ha.trans (hb.symm.trans (sum b)))))
theorem card_four (p : ℕ) [NeZero p] : (Fintype.card (Fin 4 → ZMod p) : ℝ≥0∞) = (p : ℝ≥0∞) ^ 4 := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
theorem link_rare (E μ : Four) (q : Fin 4) (h : E q ≠ 0) :
    mean (Common.unif Columns) (fun lam => ind (linkOf lam E μ = 0)) ≤ ((prime : ℝ≥0∞) ^ 4)⁻¹ :=
  (sum_rare (fun p a => E p • a) μ q (smul_right_injective Four h)).trans_eq (congrArg _ (card_four prime))
theorem off_rare (p : Pool Γ) (due due') : mean (Common.unif (Dig × Columns)) (fun r => ind (Off { p with tossed := some ⟨r.1, r.2, due, due'⟩ })) ≤
    (p.order.size : ℕ) * ((prime : ℝ≥0∞) ^ 4)⁻¹ := by
  let G := gap p ⟨0, 0, due, due'⟩
  rw [mean_unif_prod]
  refine mean_le _ fun _ _ => le_trans (mean_mono _ fun lam _ => ind_mono fun ⟨τ, e, n, hn, h⟩ => ?_)
    ((mean_ind_exists_le (range p.order.size) _ fun n lam => (G n).1 (Fin.ofNat _ n) ≠ 0 ∧ linkOf lam (G n).1 (G n).2 = 0).trans
      ((sum_le_sum (g := fun _ => ((prime : ℝ≥0∞) ^ 4)⁻¹) fun n _ => ?_).trans (by rw [sum_const, card_range, nsmul_eq_mul])))
  · cases e; exact ⟨n, mem_range.2 hn, h⟩
  · by_cases c : (G n).1 (Fin.ofNat _ n) = 0
    · exact mean_le _ fun _ _ => (ind_neg fun a => a.1 c).trans_le zero_le
    · exact (mean_mono _ fun _ _ => ind_mono (·.2)).trans (link_rare _ _ _ c)

/-! ## The potential -/
/-- The attempts that may still be tossed. -/
def untossed (J : Finset (Sid × Order Γ)) (z : Pools Γ) : ℕ := Qa - ∑ x ∈ J with Thrown z x, x.2.size
theorem untossed_le {J'} (hJ : J ⊆ J') (h : ∀ x, Thrown z x → Thrown z' x) : untossed Qa J' z' ≤ untossed Qa J z :=
  Nat.sub_le_sub_left (sum_le_sum_of_subset fun x hx => mem_filter.2 ((mem_filter.1 hx).imp (@hJ x) (h x))) _
theorem untossed_toss (cap : ∑ p ∈ J, p.2.size ≤ Qa) {x} (hx : x ∈ J) (h : ∀ x, Thrown z x → Thrown z' x) (h0 : ¬ Thrown z x) (h1 : Thrown z' x) :
    untossed Qa J z' + x.2.size ≤ untossed Qa J z := by
  have a : ∑ y ∈ insert x {y ∈ J | Thrown z y}, y.2.size ≤ ∑ y ∈ J with Thrown z' y, y.2.size := sum_le_sum_of_subset
    (insert_subset (mem_filter.2 ⟨hx, h1⟩) fun y hy => mem_filter.2 ((mem_filter.1 hy).imp_right (h y)))
  have b : ∑ y ∈ J with Thrown z' y, y.2.size ≤ Qa := (sum_le_sum_of_subset (filter_subset ..)).trans cap
  rw [sum_insert fun c => h0 (mem_filter.1 c).2] at a
  exact (fun (a b c Q : ℕ) (_ : c + a ≤ b) (_ : b ≤ Q) => (by omega : Q - b + c ≤ Q - a)) _ _ _ _ a b
def offLevel (J : Finset (Sid × Order Γ)) (s : Seen Γ) : ℝ≥0∞ :=
  ind (s.1.2.stop = some .off ∨ SomeOff s.1.1.pools) + untossed Qa J s.1.1.pools * ((prime : ℝ≥0∞) ^ 4)⁻¹
theorem note_off (w : Watch Γ) (s s' : Real Γ) (y : Inner Γ) (v : y.Ans) (h : (w.note U s s' y v).stop = some .off) :
    w.stop = some .off ∨ SomeOff s'.pools := by
  have halt (c : Option (Cause Γ)) (h : (w.halt c).stop = some .off) : w.stop = some .off ∨ c = some .off := by
    rcases e : w.stop with _ | c' <;> simp_all [Watch.halt]
  rcases y with _ | z | ⟨c, x⟩ | ⟨i, x⟩
  · exact .inl h
  · exact .inl ((halt _ h).resolve_right (by split_ifs <;> simp))
  · cases x
    case toss => exact (halt _ h).imp_right fun e => by split_ifs at e with c; exact ⟨_, c⟩
    all_goals exact .inl h
  · cases x <;> first | exact .inl h | exact .inl ((halt _ h).resolve_right (by split_ifs <;> simp))
variable (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T')
include hT
/-- No call raises the potential in the mean. -/
theorem inner_off (cap : ∑ p ∈ J, p.2.size ≤ Qa) (y : Inner Γ) (s : Seen Γ) (hy : Asks U J y) (h : Rosters U J s.1.1.pools) :
    (∀ r ∈ (watchHost U k y s).support, Rosters U J r.2.1.1.pools) ∧ mean (watchHost U k y s) (fun r => offLevel Qa J r.2) ≤ offLevel Qa J s := by
  by_cases toss : ∀ c x, y = .ask c x → ∀ p ∈ s.1.1.pools x.pool, ¬ Tosses p c x
  · have st (r) (hr : r ∈ (watchHost U k y s).support) := (real_still U k y hy _ h toss).result _ (mem_watchHost U k hr).1
    refine ⟨fun r hr => (st r hr).1, mean_le _ fun r hr => add_le_add (ind_mono fun e => ?_) (by gcongr; exact untossed_le Qa Subset.rfl (st r hr).2.1)⟩
    exact (e.elim (fun e => note_off U _ _ _ y _ ((mem_watchHost U k hr).2 ▸ e)) .inr).imp_right (st r hr).2.2
  push Not at toss
  obtain ⟨_, _, rfl, p, hp, rfl, ⟨id, due, due', rfl⟩, c⟩ := toss
  have e : real k (.ask none (.toss id due due')) s.1.1 = (fun r : Dig × Columns => ((), { s.1.1 with
      pools := update s.1.1.pools id (some { p with tossed := some ⟨r.1, r.2, due, due'⟩ }) })) <$> sample (Common.unif _) := by
    have hp : s.1.1.pools id = some p := hp
    simp only [real, check, poolFor, Ask.pool, hp, Option.elim, Pool.serve, if_pos c, Functor.map_map]
  have put (τ : Tossed) := h.put (id := id) (q := { p with tossed := some τ }) ⟨(h id p hp).1, fun _ => c.2, (h id p hp).3⟩
    fun q hq => by cases hp.symm.trans hq; exact ⟨rfl, fun _ => nofun⟩
  obtain ⟨i, hi, hU⟩ := exists_mem_notMem_of_card_lt_card (s := U.1) (t := p.set) (by rw [U.2, (h id p hp).size]; exact hT _)
  refine ⟨fun r hr => ?_, ?_⟩
  · have := (mem_watchHost U k hr).1
    rw [e] at this
    obtain ⟨v, -, e'⟩ := mem_lawWith_map.1 this
    rw [show r.2.1.1 = _ from (congrArg (·.1.2) e').symm]; exact (put _).1
  rw [mean_watchHost, e, mean_lawWith_map, lawWith_sample, mean_map]
  refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (ENNReal.natCast_ne_top p.order.size)
    (b := ((prime : ℝ≥0∞) ^ 4)⁻¹) (ENNReal.inv_ne_top.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _)))))).1 ?_
  rw [← mean_add_const]
  refine le_trans (mean_mono _ fun r _ => ?_) ((mean_add _ (fun _ => _) _).trans_le (add_le_add (mean_const ..).le (off_rare p due due')))
  have := untossed_toss Qa cap ((h id p hp).asked i hU (c.2 i hi)) (put ⟨r.1, r.2, due, due'⟩).2.1
    (fun ⟨q, hq, _, a⟩ => by cases hp.symm.trans hq; exact a c.1) ⟨_, update_on, rfl, nofun⟩
  simp only [offLevel]
  rw [add_assoc, ← add_mul, ← Nat.cast_add, add_right_comm]
  refine add_le_add ((ind_mono fun e => or_assoc.2 ?_).trans (ind_or_le ..)) (by gcongr)
  exact (e.elim (note_off U _ _ _ _ _) .inr).imp_right (put _).2.2
/-- No move raises the potential in the mean. -/
theorem move_off (x : Move (scheme Γ)) (u : Top Γ × Seen Γ) (h : ∑ p ∈ joins u.1.1, p.2.size ≤ Qa ∧ Rosters U (joins u.1.1) u.2.1.1.pools) :
    (∀ r ∈ (under (watchHost U k) (ruling U Qa Qs k) x u).support, ∑ p ∈ joins r.2.1.1, p.2.size ≤ Qa ∧ Rosters U (joins r.2.1.1) r.2.2.1.1.pools) ∧
    mean (under (watchHost U k) (ruling U Qa Qs k) x u) (fun r => offLevel Qa (joins r.2.1.1) r.2.2) ≤ offLevel Qa (joins u.1.1) u.2 := by
  obtain ⟨J, sub, cap, run⟩ := ruling_asks U Qa Qs k x u.1 h.1
  have b : Rosters U J u.2.1.1.pools := fun id p hp => ⟨(h.2 id p hp).1, (h.2 id p hp).2, fun i hi e => sub ((h.2 id p hp).3 i hi e)⟩
  have law := run.law (J := fun s : Seen Γ => Rosters U J s.1.1.pools) (fun y s hy hs => (inner_off U Qa k hT cap y s hy hs).1) b
  refine ⟨fun r hr => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_under.1 hr
    exact (law y hy).1 ▸ ⟨cap, (law y hy).2⟩
  · rw [under, mean_map]
    refine (mean_congr _ fun r hr => congrArg (offLevel Qa · r.2) (law r hr).1).trans_le
      ((run.potential (inner_off U Qa k hT cap) b).trans (add_le_add le_rfl ?_))
    gcongr; exact untossed_le Qa sub fun _ h => h
omit hT

theorem offs : Offs := by
  intro Γ n U B fit
  refine stopped_le U n B _ (by positivity) fun k d K => ?_
  have none : joins (top₀ U k (d.estimate ∅)).1 = ∅ := by
    simp [joins, top₀, List.filterMap_map, Function.comp_def]
  rw [outer, mean_lawWith_serve]
  refine le_trans (mean_mono _ fun r _ => (ind_mono .inl).trans le_self_add) (((Runs.all _).potential (Ψ := fun u : Top Γ × Seen Γ => offLevel n.Qa (joins u.1.1) u.2)
    (fun x u _ => move_off U n.Qa n.Qs k (fun t => ?_) x u) ⟨by rw [none]; exact zero_le, fun _ _ h => by cases h⟩).trans (le_of_eq ?_))
  · have := lines_sizes _ (fit.lines.2 t)
    exact (Nat.sub_lt this.1 one_pos).trans_le this.2.1
  · rw [none, offLevel, ind_neg (not_or.2 ⟨by simp only [watch₀]; split_ifs <;> simp, nofun⟩), untossed, filter_empty, sum_empty, Nat.sub_zero, zero_add,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]

end Glaze.Game.Joined.Sess
