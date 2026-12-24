import Gyre.Async.Proof.Strong.Base
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Strong
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {α β : Type}

structure Outer where (H : Bytes → Common.Out) (u : Public) (i : ℕ) (ω : Omega) (k : Key) (s1 : Vec 5 Fq)
structure World where (l : Log) (g : Many) (s : Circuit.State)
variable (o : Outer)
def Outer.tr : Bytes := take 64 (o.H (pkEncode o.k.rho o.k.t))
abbrev Outer.mid := many (Q := Arith.Call) Coin.call o.u (fun _ => none) (some (o.i, o.ω, o.k.t))
abbrev Outer.top := Circuit.respond id o.tr (realFin o.k.A o.k.t o.s1)
def Outer.run (q : Game.Sim α) (w : World) : Coin.P (α × World) :=
  (fun r => (r.1.1.1, ⟨r.1.1.2, r.1.2, r.2⟩)) <$> ((q.serve noted w.l).serve o.mid w.g).serve o.top w.s
def Outer.May (p : Coin.P α) (a : α) : Prop := a ∈ (distH o.H p).support
variable {o}
theorem may_bind {p : Coin.P α} {f : α → Coin.P β} {b : β} : o.May (p >>= f) b ↔ ∃ a, o.May p a ∧ o.May (f a) b := by
  unfold Outer.May
  rw [distH_bind, PMF.mem_support_bind_iff]
theorem may_ret {a b : α} : o.May (.ret a) b ↔ b = a := PMF.mem_support_pure_iff _ _
theorem may_map {p : Coin.P α} {f : α → β} {b : β} : o.May (f <$> p) b ↔ ∃ a, o.May p a ∧ b = f a := by
  simp only [map_def, may_bind, pure_def, may_ret]
theorem may_of_pure {p : Coin.P α} {a b : α} (e : distH o.H p = PMF.pure a) (h : o.May p b) : b = a := by
  unfold Outer.May at h
  rwa [e, PMF.mem_support_pure_iff] at h
theorem Outer.May.leaf {p : Coin.P α} {a : α} (h : o.May p a) : Arith.Leaf p a := leaf_of_distH h
theorem run_bind (q : Game.Sim α) (f : α → Game.Sim β) (w : World) : o.run (q >>= f) w = o.run q w >>= fun r => o.run (f r.1) r.2 := by
  simp only [Outer.run, Level.serve_bind, map_bind, bind_map_left]
theorem run_map (f : α → β) (q : Game.Sim α) (w : World) : o.run (f <$> q) w = (fun r => (f r.1, r.2)) <$> o.run q w := by
  rw [map_def, run_bind]
  rfl
theorem may_coin {n : ℕ} {k : Fin (n + 1) → Game.Sim α} {w r} (h : o.May (o.run (.coin n k) w) r) : ∃ j, o.May (o.run (k j) w) r := by
  have e : o.run (.coin n k) w = .coin n fun j => o.run (k j) w := rfl
  unfold Outer.May at h
  rw [e, distH_coin, PMF.mem_support_bind_iff] at h
  exact h.imp fun _ h => h.2
def note : Ask → Log → Log | .message κ j m, l => (κ, j, m) :: l | _, l => l
theorem run_call (x : Ask) (w : World) : o.run (Coin.call x) w =
    (fun r => (r.1.1, ⟨note x w.l, r.1.2, r.2⟩)) <$> (o.mid x w.g).serve o.top w.s := by
  have e : (Coin.call x : Game.Sim x.Reply).serve noted w.l = (·, note x w.l) <$> Coin.call x := by cases x <;> rfl
  rw [Outer.run, e, serve_map, serve_map, Functor.map_map]
  have e2 : (Coin.call x : Game.Sim x.Reply).serve o.mid w.g = o.mid x w.g := bind_pure (o.mid x w.g)
  rw [e2]
theorem top_lift (p : Coin.P α) (s : Circuit.State) :
    (Game.lift Coin.call p : Coin.Prog Arith.Call Arith.Call.Reply α).serve o.top s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih =>
    rw [Level.lift_askR, call_bind, serve_ask]
    simp only [Circuit.respond, id, map_def, bind_assoc, pure_bind, ih]
    rfl
theorem top_call (x : Arith.Call) (g : Many) (s : Circuit.State) :
    ((·, g) <$> Coin.call x : Coin.Prog Arith.Call Arith.Call.Reply _).serve o.top s = (fun r => ((r.1, g), r.2)) <$> o.top x s := by
  rw [serve_map]
  exact congrArg _ (bind_pure (o.top x s))

theorem may_top_call {x : Arith.Call} {g : Many} {s : Circuit.State} {a}
    (h : o.May (((·, g) <$> Coin.call x : Coin.Prog Arith.Call Arith.Call.Reply _).serve o.top s) a) :
    a.1.2 = g ∧ o.May (o.top x s) (a.1.1, a.2) := by
  rw [top_call] at h
  obtain ⟨b, k, e⟩ := may_map.1 h
  rw [e]
  exact ⟨rfl, k⟩
theorem may_lift {p : Coin.P α} {s : Circuit.State} {a}
    (h : o.May ((Game.lift Coin.call p : Coin.Prog Arith.Call Arith.Call.Reply α).serve o.top s) a) : a.2 = s ∧ Arith.Leaf p a.1 := by
  rw [top_lift] at h
  obtain ⟨b, k, e⟩ := may_map.1 h
  rw [e]
  exact ⟨rfl, k.leaf⟩
variable {w : World}
theorem may_call {x : Ask} {r} (h : o.May (o.run (Coin.call x) w) r) : r.2.l = note x w.l ∧
    o.May ((o.mid x w.g).serve o.top w.s) ((r.1, r.2.g), r.2.s) := by
  rw [run_call] at h
  obtain ⟨a, k, e⟩ := may_map.1 h
  rw [e]
  exact ⟨rfl, k⟩

attribute [local irreducible] Coin.unif Arith.box prepare finish Arith.respond St.step Game.lift
theorem on_hash {x r} (h : o.May (o.run (Coin.call (Ask.hash x)) w) r) : r.2.l = w.l ∧ r.2.g = w.g ∧ r.2.s = w.s := by
  obtain ⟨h0, h1⟩ := may_call h
  obtain ⟨h2, h3⟩ := may_top_call (x := .hash x) h1
  obtain ⟨c, -, e⟩ := may_map.1 h3
  exact ⟨h0, h2, (Prod.mk.inj e).2⟩
theorem on_commit {κ c l x r} (h : o.May (o.run (Coin.call (Ask.commit κ c l x)) w) r) :
    r.2.l = w.l ∧ r.2.g.order = w.g.order ∧ r.2.s = w.s := by
  obtain ⟨h0, h1⟩ := may_call h
  simp only [Outer.mid, many, Level.serve_unif] at h1
  obtain ⟨b, h2, e⟩ := may_map.1 h1
  obtain ⟨c, -, e'⟩ := may_map.1 h2
  rw [e'] at e
  exact ⟨h0, congrArg (·.1.2.order) e, congrArg (·.2) e⟩
theorem on_tee {κ r} (h : o.May (o.run (Coin.call (Ask.tee κ)) w) r) :
    r.2.l = w.l ∧ r.2.g = w.g ∧ r.2.s = w.s ∧ (w.g.order[o.i]? = some κ → r.1 = o.k.t) := by
  obtain ⟨h0, h1⟩ := may_call h
  simp only [Outer.mid, many, pure_def, serve_ret] at h1
  have e := may_ret.1 h1
  refine ⟨h0, congrArg (·.1.2) e, congrArg (·.2) e, fun hp => (congrArg (·.1.1) e).trans ?_⟩
  simp only [Level.passed_some, if_pos hp, Option.map_some, Option.getD_some]
theorem on_omega {κ r} (hκ : κ ∉ w.g.order) (h : o.May (o.run (Coin.call (Ask.omega κ)) w) r) :
    r.2.l = w.l ∧ r.2.g.order = w.g.order ++ [κ] ∧ r.2.s = w.s ∧ ((w.g.order ++ [κ])[o.i]? = some κ → r.1 = o.ω) := by
  obtain ⟨h0, h1⟩ := may_call h
  simp only [Outer.mid, many, hκ, not_false_iff, if_true, Level.passed_some] at h1
  by_cases hp : (w.g.order ++ [κ])[o.i]? = some κ
  · simp only [if_pos hp, pure_def, serve_ret] at h1
    have e := may_ret.1 h1
    exact ⟨h0, congrArg (·.1.2.order) e, congrArg (·.2) e, fun _ => congrArg (·.1.1) e⟩
  · simp only [if_neg hp] at h1
    obtain ⟨h2, h3⟩ := may_lift h1
    obtain ⟨c, hc, h4⟩ := leaf_bind.1 h3
    exact ⟨h0, (congrArg (·.2.order) (leaf_pure.1 h4)).trans (Level.get_leaf hc).1, h2, fun e' => (hp e').elim⟩
theorem on_step {κ j r} (h : o.May (o.run (Coin.call (Ask.step κ j)) w) r) : r.2.l = w.l ∧ r.2.g.order = w.g.order ∧
    if w.g.order[o.i]? = some κ then o.May (w.s.step j) (r.1, r.2.s) else r.2.s = w.s := by
  obtain ⟨h0, h1⟩ := may_call h
  simp only [Outer.mid, many, Level.passed_some] at h1
  by_cases hp : w.g.order[o.i]? = some κ
  · simp only [if_pos hp, Option.isSome_some, if_true] at h1 ⊢
    obtain ⟨h2, h3⟩ := may_top_call (x := .step j) h1
    exact ⟨h0, congrArg (·.order) h2, h3⟩
  · simp only [if_neg hp, Option.isSome_none, Bool.false_eq_true, if_false] at h1 ⊢
    obtain ⟨h2, h3⟩ := may_lift h1
    obtain ⟨c, -, h4⟩ := leaf_bind.1 h3
    exact ⟨h0, congrArg (·.2.order) (leaf_pure.1 h4), h2⟩
theorem on_message {κ j m r} (h : o.May (o.run (Coin.call (Ask.message κ j m)) w) r) :
    r.2.l = (κ, j, m) :: w.l ∧ r.2.g.order = w.g.order ∧
      if w.g.order[o.i]? = some κ then o.May (o.top (.message j m) w.s) (r.1, r.2.s) else r.2.s = w.s := by
  obtain ⟨h0, h1⟩ := may_call h
  simp only [Outer.mid, many, Level.passed_some] at h1
  by_cases hp : w.g.order[o.i]? = some κ
  · simp only [if_pos hp, Option.isSome_some, if_true] at h1 ⊢
    obtain ⟨h2, h3⟩ := may_top_call (x := .message j m) h1
    exact ⟨h0, congrArg (·.order) h2, h3⟩
  · simp only [if_neg hp, Option.isSome_none, Bool.false_eq_true, if_false] at h1 ⊢
    cases hk : w.g.known κ with
    | none =>
      simp only [hk, Option.elim_none, pure_def, serve_ret] at h1
      have e := may_ret.1 h1
      exact ⟨h0, congrArg (·.1.2.order) e, congrArg (·.2) e⟩
    | some b' =>
      simp only [hk, Option.elim_some] at h1
      obtain ⟨h2, h3⟩ := may_lift h1
      obtain ⟨_, -, h4⟩ := leaf_bind.1 h3
      obtain ⟨_, -, h5⟩ := leaf_bind.1 h4
      exact ⟨h0, congrArg (·.2.order) (leaf_pure.1 h5), h2⟩

theorem step_may {s s' : Circuit.State} {j v} (h : o.May (s.step j) (v, s')) :
    o.May (next Coin.call (s.attempts j)) (v, s'.attempts j) ∧ s'.made = s.made ∧ ∀ j' ≠ j, s'.attempts j' = s.attempts j' := by
  obtain ⟨⟨v', c⟩, k, e⟩ := may_map.1 h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  rw [e1, e2]
  exact ⟨by simpa only [Function.update_self] using k, rfl, fun j' hj => Function.update_of_ne hj ..⟩
def Outer.mu (o : Outer) (m : Bytes) : Bytes := take 64 (o.H (o.tr ++ m))
theorem message_may {s s' : Circuit.State} {j m v} (h : o.May (o.top (.message j m) s) (v, s')) : s' = s ∨ ∃ rd,
    s.attempts j = .ret (some rd) ∧ o.May (next Coin.call (finish o.k.A o.k.t o.s1 rd (o.mu m))) (v, s'.attempts j) ∧
      s'.made = givesH o.H o.k.A o.k.t rd.d m (o.mu m)
        (stepsOn o.H 0 4 (finish o.k.A o.k.t o.s1 rd (o.mu m), 0)).1 ++ s.made ∧
      ∀ j' ≠ j, s'.attempts j' = s.attempts j' := by
  simp only [Outer.top, Circuit.respond, id] at h
  split at h
  · rename_i rd e
    obtain ⟨y, hy, k1⟩ := may_bind.1 h
    rw [may_of_pure (distH_call _) hy] at k1
    obtain ⟨z, hz, k2⟩ := may_bind.1 k1
    obtain ⟨l, hl, hz'⟩ := may_bind.1 hz
    rw [may_of_pure (distH_gives (still_finish o.k.A o.k.t o.s1 rd (o.mu m)) 0 0 o.k.A o.k.t rd.d m (o.mu m)) hl] at hz'
    rw [may_ret.1 hz'] at k2
    obtain ⟨h1, h2, h3⟩ := step_may k2
    refine .inr ⟨rd, e, by simpa only [Function.update_self, Outer.mu] using h1, h2, fun j' hj => (h3 j' hj).trans ?_⟩
    exact Function.update_of_ne hj ..
  · exact .inl (Prod.mk.inj (may_ret.1 h)).2
inductive Path (o : Outer) : Attempt → List (List Fq) → Attempt → Prop
  | nil (c) : Path o c [] c
  | cons {c v c' vs c''} : o.May (next Coin.call c) (v, c') → Path o c' vs c'' → Path o c (v :: vs) c''
theorem Path.walk {c vs c'} (h : Path o c vs c') : Walk c vs c' := by
  induction h with
  | nil c => exact .nil c
  | cons h _ ih => exact .cons h.leaf ih
theorem Path.still {c vs c'} (h : Path o c vs c') : Eager.Fresh c 0 → ∀ u, vs = (stepsOn o.H 0 vs.length (c, u)).1 := by
  induction h with
  | nil c => exact fun _ _ => rfl
  | @cons c v c' vs c'' h _ ih =>
    intro hc u
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (may_of_pure (distH_next_still c 0 u hc) h)
    exact congrArg (List.cons _) (ih (still_nextOn 0 c u hc) _)
theorem on_steps {κ j} : ∀ (n : ℕ) {w : World} {r}, o.May (o.run (steps κ j n) w) r →
    r.1.length = n ∧ r.2.l = w.l ∧ r.2.g.order = w.g.order ∧ r.2.s.made = w.s.made ∧
      (∀ j' ≠ j, r.2.s.attempts j' = w.s.attempts j') ∧
      if w.g.order[o.i]? = some κ then Path o (w.s.attempts j) r.1 (r.2.s.attempts j) else r.2.s = w.s
  | 0, w, r, h => by
    rw [may_ret.1 h]
    refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    split
    · exact .nil _
    · rfl
  | n + 1, w, r, h => by
    rw [steps, run_bind] at h
    obtain ⟨a, ha, h⟩ := may_bind.1 h
    rw [run_map] at h
    obtain ⟨b, hb, rfl⟩ := may_map.1 h
    obtain ⟨a1, a2, a3⟩ := on_step ha
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := on_steps n hb
    rw [a2] at b5
    by_cases e : w.g.order[o.i]? = some κ
    · rw [if_pos e] at a3 b5 ⊢
      obtain ⟨c1, c2, c3⟩ := step_may a3
      exact ⟨congrArg (· + 1) b0, b1.trans a1, b2.trans a2, b3.trans c2, fun j' hj => (b4 j' hj).trans (c3 j' hj), .cons c1 b5⟩
    · rw [if_neg e] at a3 b5 ⊢
      exact ⟨congrArg (· + 1) b0, b1.trans a1, b2.trans a2, a3 ▸ b3, a3 ▸ b4, b5.trans a3⟩
end Gyre.Async.Strong
