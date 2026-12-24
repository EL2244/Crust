import Ml87.Glaze.Centred.Game.Proof.Argument.Argues.Keeps
-- A copy of `Glaze.Centred.Game.Proof.Argument.Argues.Calm` at the constants of ML-DSA-87.
/-! # Steps over the check that call neither coins nor board -/
noncomputable section
namespace Glaze.Game.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} {g : Fixed Γ} {k : Public} {i : Party Γ.ρ} {s t : State₂ Γ} {G : Ghost Γ} {id : B32} {run : ℕ}
  {sent : Party Γ.ρ → Option Four}

/-- The answers to operations that the reduction reads off the reply `y`. -/
def echoAt (g : Fixed Γ) (r : Rounds Γ) (y : Said₂ Γ) (x : Op Γ) : x.Ans := Hop.eval (asMoves g) (echo r y x)
/-- The ledger that the reduction forms. -/
def ledgerAt (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (y : Said₂ Γ) (t : State₂ Γ) : Ledger Γ :=
  (Hop.eval (asMoves g) ((control k i run x t.1.2.1).via (echo t.2 y))).2
theorem Shadow.ledgerAt (h : Shadow s t) (x y) :
    ledgerAt g k i run x y t = (Hop.eval (echoAt g t.2 y) (control k i run x s.1.2.1)).2 := by
  rw [Host.ledgerAt, eval_via, h.ledger]; rfl
def Hashy : Op Γ → Prop | .hash _ | .ora _ => True | _ => False
/-- The value of code that calls oracles alone. -/
def value {α : Type} (g : Fixed Γ) (p : Code Γ α) : α := Hop.eval (echoAt g (fun _ => none) (.inner .refused)) p
theorem serve_hashy {α : Type} {p : Code Γ α} (h : Only Hashy p) (pair u) : p.serve (opAt g k i pair sent) u = pure (value g p, u) :=
  h.serve fun x hx => by cases x <;> first | rfl | exact hx.elim
theorem eval_hashy {α : Type} {p : Code Γ α} (h : Only Hashy p) (r y) : Hop.eval (echoAt g r y) p = value g p :=
  h.congr fun x hx => by cases x <;> first | rfl | exact hx.elim
theorem only_members {Q α : Type} {R : Q → Type} {A : Q → Prop} {S : Finset (Party Γ.ρ)} {d : α} {f : Party Γ.ρ → Prog Q R α}
    (h : ∀ l, Only A (f l)) : Only A (forMembers S d f) := Only.each fun l => by split; exacts [h l, trivial]
theorem only_digest {Q : Type} {R : Q → Type} {A : Q → Prop} {hash : Bytes → Prog Q R Out} (h : ∀ x, Only A (hash x)) (pk m) :
    Only A (digest hash pk m) := (h _).bind fun _ => (h _).bind fun _ => trivial
theorem only_steer {A : Op Γ → Prop} (h : ∀ x, A (.hash x)) (t k mu x) : Only A (steer (Γ := Γ) t k mu x) := by
  refine Only.bind (Only.each fun _ => .call (h _)) fun y => Only.bind (p := challenges _ y) ?_ fun _ => trivial
  exact Only.each (n := 64) fun _ => .map (.call (h _))
theorem steer_short {t' k mu x c} (e : value g (steer t' k mu x) = some c) (t) : |c t| ≤ 1 := by
  simp only [value, steer, challenges, eval_bind, eval_pure, eval_each, eval_map, Option.map_eq_some_iff] at e
  obtain ⟨j, -, rfl⟩ := e
  exact sampleInBall_abs ..

/-- What holds after a step over the check that leaves rounds and ghost alone. -/
def Plain (g : Fixed Γ) (k : Public) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In Γ) (s : State₂ Γ) (G : Ghost Γ)
    (r : Said Γ × State₂ Γ) : Prop :=
  Sound i k r.2 G ∧ ∀ t, Shadow s t → Shadow r.2 ((t.1.1, ledgerAt g k i run x (.inner r.1) t, t.1.2.2), t.2)
theorem inner_pure {x y l} (e : control s.1.1 i run x s.1.2.1 = pure (y, l)) :
    innerAt g i sent run x s = pure (y, (s.1.1, l, s.1.2.2), s.2) := by rw [innerAt, e]; rfl
theorem plain_still {x} (h : Sound i k s G) (e : control s.1.1 i run x s.1.2.1 = pure (.refused, s.1.2.1)) :
    Plain g k i run x s G (.refused, s) := ⟨h, fun t ht => by
  rw [ht.ledgerAt, ← h.key, e]; exact ⟨ht.key, rfl, ht.rounds, ht.link⟩⟩
theorem quiet_still {x} (h : Sound i k s G) (e : control s.1.1 i run x s.1.2.1 = pure (.refused, s.1.2.1)) :
    Quiet (Plain g k i run x s G) (innerAt g i sent run x s) := by rw [inner_pure e]; exact plain_still h e

theorem plain_command (h : Sound i k s G) (c) : Quiet (Plain g k i run (.inl c) s G) (innerAt g i sent run (.inl c) s) := by
  cases c <;> try exact quiet_still h rfl
  rename_i r
  by_cases m : r.share = holding s.1.1
  · have e : control s.1.1 i run (.inl (.sign r)) s.1.2.1 = pure (.done, _) := congrArg pure (if_pos m)
    rw [inner_pure e]
    exact ⟨⟨h.key, h.round, h.held, h.committed, h.proved⟩, fun t ht => by
      rw [ht.ledgerAt, ← h.key, e]; exact ⟨ht.key, rfl, ht.rounds, ht.link⟩⟩
  · exact quiet_still h (congrArg pure (if_neg m))
theorem plain_ready (h : Sound i k s G) : Quiet (Plain g k i run (.inr (.ready id)) s G) (innerAt g i sent run (.inr (.ready id)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    obtain ⟨p, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.held id x e
    simp only [innerAt, control, e, op, serve_seq, serve_call, op_tag, pure_bind, serve_pure, map_pure, e₁, Option.bind_some]
    by_cases m : x.tag = none ∧ p.step = 7
    · simp only [m, if_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
      refine ⟨h.holds (Grows.refl none G).toRises h.committed ⟨p, e₁, e₂, e₃, e₄, fun _ => m.2, fun b => ⟨fun n => ?_, (e₆ b).2⟩⟩
        fun id' b n => ?_, fun t ht => ?_⟩
      · exact (((e₆ b).1 n).1 m.1).elim
      · split
        · subst id'; obtain ⟨y, e', sp⟩ := h.proved id b n; rwa [Option.some_inj.1 (e'.symm.trans e)] at sp
        · exact n
      · obtain ⟨p', e', f⟩ := ht.of e₁ e₄
        have : p'.seed = p.seed := congrArg (·.2.2.2.2.1) f
        simp only [ht.ledgerAt, control, e, op, eval_bind, eval_call, echoAt, echo, eval_pure, if_true, e', Option.map_some, this, m.1,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self]
        exact ht.plain fun b ct n c os st => ⟨x, e, st⟩
    · have : ¬ (x.tag = none ∧ (if p.step = 7 then some p.seed else none) ≠ none) := fun n => m ⟨n.1, by simpa using n.2⟩
      simp only [if_neg this]
      refine ⟨h, fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, op, eval_bind, eval_call, echoAt, echo, eval_pure, Said₂.inner.injEq, reduceCtorEq, if_false,
        ne_eq, not_true_eq_false, and_false]
      exact ⟨ht.key, rfl, ht.rounds, ht.link⟩
theorem plain_commit (h : Sound i k s G) (b) :
    Quiet (Plain g k i run (.inr (.commit id b)) s G) (innerAt g i sent run (.inr (.commit id b)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    by_cases m : x.tag ≠ none ∧ b < x.order.blocks ∧ x.stage b = .fresh
    · simp only [innerAt, control, e, if_pos m, op, serve_seq, serve_call, serve_pure, _root_.map_bind, map_pure]
      refine (op_commit g _ i _ sent id _ _ _ b).bind fun r hr => ?_
      rw [hr]
      refine ⟨h.staged e (Grows.refl none G).toRises rfl (.inr ⟨m.1, m.2.1⟩) (by simp) (.inl ⟨by simp [m.2.2, Spent], rfl⟩), fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, if_pos m, op, eval_bind, eval_call, echoAt, echo, eval_pure]
      exact ht.staged e (by simp)
    · exact quiet_still h (by simp only [control, e, if_neg m])
theorem plain_reveal (h : Sound i k s G) (b cms sums) :
    Quiet (Plain g k i run (.inr (.reveal id b cms sums)) s G) (innerAt g i sent run (.inr (.reveal id b cms sums)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    cases e' : s.1.2.1.approved run with
    | none => exact quiet_still h (by simp only [control, e, e'])
    | some M =>
      by_cases m : x.stage b = .committed (cms i)
      · have d (pk m) : Only Hashy (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
        simp only [innerAt, control, e, e', if_pos m, serve_seq, serve_hashy (d ..), pure_bind]
        simp only [op, serve_call, op_ora, op_open, pure_bind, serve_pure, map_pure]
        refine ⟨h.staged e (Grows.refl none G).toRises rfl (.inl (by simp [m])) (by simp) (.inl ⟨by simp [m, Spent], rfl⟩), fun t ht => ?_⟩
        simp only [ht.ledgerAt, control, e, e', if_pos m, eval_bind, fun pk m => eval_hashy (g := g) (d pk m), eval_pure, ← h.key]
        exact ht.staged e (y := .bound ..) nofun
      · exact quiet_still h (by simp only [control, e, e', if_neg m])
theorem number_mod {B : Order Γ} (b : ℕ) {n : ℕ} (h : n < B.K) : B.number b n % B.K = n := by
  rw [Order.number, Nat.mul_add_mod_of_lt h]
theorem number_div {B : Order Γ} (b : ℕ) {n : ℕ} (h : n < B.K) : B.number b n / B.K = b := by
  rw [Order.number, add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, zero_add]
theorem plain_score (h : Sound i k s G) (b seeds) :
    Quiet (Plain g k i run (.inr (.score id b seeds)) s G) (innerAt g i sent run (.inr (.score id b seeds)) s) := by
  cases e : s.1.2.1.pools id with
  | none => exact quiet_still h (by simp only [control, e])
  | some x =>
    cases st : x.stage b <;> try (refine quiet_still h ?_; simp only [control, e, st]; done)
    rename_i v ct
    have d (pk m) : Only Hashy (digest (fun x => op (Γ := Γ) (.hash x)) pk m) := only_digest (fun _ => .call trivial) ..
    have c₁ : Only Hashy (forMembers x.set 0 fun j => op (.ora (.padCommit id j b (seeds j)))) := only_members fun _ => .call trivial
    have c₂ (n) : Only Hashy (forMembers x.set 0 fun j => op (.ora (.cellPad id j b (seeds j) n))) := only_members fun _ => .call trivial
    have c₃ (k mu y) : Only Hashy (steer (Γ := Γ) x.order.rules k mu y) := only_steer (fun _ => trivial) ..
    simp only [innerAt, control, e, st, serve_seq, serve_hashy c₁, pure_bind]
    split
    · rename_i m
      simp only [serve_seq, serve_hashy (d ..), pure_bind, serve_pure, _root_.map_bind, map_pure]
      refine (Quiet.serve_each (I := (· = (s.1.2.2, s.2))) (A := fun (n : Fin x.order.K) r => r.1 = value g (steer x.order.rules s.1.1 (value g (digest
        (fun x => op (.hash x)) s.1.1.pk v.msg)) (v.sums n - ∑ j ∈ x.set, trim x.order.rules.ten (value g (forMembers x.set 0 fun j =>
          op (.ora (.cellPad id j b (seeds j) n))) j))) ∧ (r.1 = none → r.2 = 0)) (fun n u eu => ?_) rfl).bind fun r hr => ?_
      · simp only [serve_seq, serve_hashy (c₂ _), serve_hashy (c₃ ..), pure_bind, serve_map]
        generalize value g (steer ..) = c
        rcases c with _ | c
        · exact ⟨⟨rfl, fun _ => rfl⟩, eu⟩
        · refine Quiet.map (P := (·.2 = u)) ?_ fun r hr => ⟨⟨rfl, nofun⟩, hr.trans eu⟩
          exact (serve_call (opAt g s.1.1 i s.1.2.2.pair sent) (.score id x.set x.order (x.order.number b n) c) u).symm ▸ op_score g _ i _ sent id _ _ _ _ _
      rw [hr.2]
      refine ⟨h.staged e (Grows.refl none G).toRises rfl (.inl (by simp [st])) (fun _ _ _ q n c e => ?_) (.inl ⟨by simp [st, Spent], rfl⟩),
        fun t ht => ?_⟩
      · obtain ⟨-, rfl, -⟩ := Stage.scored.inj q
        unfold padWith at e; split at e
        · exact ⟨‹_›, steer_short ((hr.1 _).1.symm.trans e)⟩
        · cases e
      simp only [ht.ledgerAt, control, e, st, eval_bind, eval_hashy c₁, if_pos m, fun pk m => eval_hashy (g := g) (d pk m), eval_each,
        fun n => eval_hashy (g := g) (c₂ n), fun k mu y => eval_hashy (g := g) (c₃ k mu y), eval_map, eval_pure, ← h.key, ← fun n => (hr.1 n).1]
      have (n : Fin x.order.K) : Hop.eval (echoAt g t.2 (.inner (.scores (padWith 0 fun m => (r.1 m).2))))
          ((r.1 n).1.elim (pure 0) fun c => op (.score id x.set x.order (x.order.number b n) c)) = (r.1 n).2 := by
        cases q : (r.1 n).1
        · exact ((hr.1 n).2 q).symm
        · show padWith 0 (fun m => (r.1 m).2) (x.order.number b n % x.order.K) = _
          rw [number_mod b n.2, padWith, dif_pos n.2]
      exact (congrArg (fun o => Shadow _ ((t.1.1, s.1.2.1.staged id x b (.scored ct _ (padWith 0 o)), t.1.2.2), t.2)) (funext this)).mpr
        (ht.staged e (by simp))
    · rename_i m
      refine ⟨h, fun t ht => ?_⟩
      simp only [ht.ledgerAt, control, e, st, eval_bind, eval_hashy c₁, if_neg m, eval_pure]
      exact ⟨ht.key, rfl, ht.rounds, ht.link⟩

end Glaze.Game.Argument.Host
