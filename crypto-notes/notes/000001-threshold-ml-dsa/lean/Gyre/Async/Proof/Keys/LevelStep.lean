import Gyre.Async.Proof.Arith.Base2
import Gyre.Async.Statement.Game.Ideal
open Gyre.Async.Arith.Base Gyre.Async.Circuit Common Common.Coin
noncomputable section
namespace Gyre.Async.Game.Level
open Gyre.Async.Arith Gyre.Async.Base Classical
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

theorem serve_bind (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (p : Coin.Prog Q R α) (f : α → Coin.Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i s)
  | ask x k ih => simp only [ask_bind, serve_ask, bind_assoc, ih]

theorem serve_unif [Fintype β] [Nonempty β] (h : (x : Q) → σ → Coin.Prog Q' R' (R x × σ)) (f : β → α) (s : σ) :
    (f <$> Coin.unif β : Coin.Prog Q R α).serve h s = (·, s) <$> f <$> Coin.unif β := rfl

theorem lift_askR (out : (x : Call) → Coin.Prog Q R x.Reply) (x : Bytes) (k : Common.Out → Coin.P α) :
    lift out (.ask x k) = out (.hash x) >>= fun o => lift out (k o) := by
  simp only [lift, serve_ask, map_def, bind_assoc, pure_bind]

theorem lift_out {out : (x : Call) → Coin.P x.Reply} (h : ∀ x, out (.hash x) = Coin.call x) (p : Coin.P α) : lift out p = p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih => rw [lift_askR, h]; exact congrArg (Coin.Prog.ask x) (funext ih)

theorem hash_none {s : St} (hs : s.set = fun _ => none) : s.hash = Coin.call := by
  funext x; simp only [St.hash, hs]; rfl

theorem serve_lift (tr : Bytes) (fin : Arith.Finisher) {s : St} (hs : s.set = fun _ => none) (p : Coin.P α) :
    (lift Coin.call p : Coin.Prog Call Call.Reply α).serve (Arith.respond tr fin) s = (·, s) <$> p := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext ih)
  | ask x k ih =>
    rw [lift_askR, call_bind, serve_ask]
    simp only [Arith.respond, hash_none hs, map_def, bind_assoc, pure_bind, ih]
    rfl

def EqvAt (x : Bytes) (o : Common.Out) (p p' : Coin.P α) : Prop :=
  ∀ (k : α → Coin.P Bool) (T : Table), T x = some o → Coin.law (p >>= k) T = Coin.law (p' >>= k) T
variable {x : Bytes} {o : Common.Out}
theorem EqvAt.of_eq {p p' : Coin.P α} (h : p = p') : EqvAt x o p p' := fun _ _ _ => h ▸ rfl
theorem EqvAt.trans {p p' p'' : Coin.P α} (h : EqvAt x o p p') (h' : EqvAt x o p' p'') : EqvAt x o p p'' :=
  fun k T hT => (h k T hT).trans (h' k T hT)
theorem EqvAt.bind_left {p p' : Coin.P α} (h : EqvAt x o p p') (f : α → Coin.P β) : EqvAt x o (p >>= f) (p' >>= f) :=
  fun k T hT => by rw [bind_assoc, bind_assoc]; exact h _ T hT
theorem EqvAt.bind_right {p : Coin.P α} {f g : α → Coin.P β} (h : ∀ a, Arith.Leaf p a → EqvAt x o (f a) (g a)) :
    EqvAt x o (p >>= f) (p >>= g) := fun k T hT => by
  rw [bind_assoc, bind_assoc, dist_bind, dist_bind]
  exact Base.bind_congr fun r hr => h r.1 (leaf_of_run hr) k r.2 (run_keeps hr hT)
theorem EqvAt.call (f : Common.Out → Coin.P α) : EqvAt x o (Coin.call x >>= f) (f o) := fun k T hT => by
  rw [bind_assoc, call_bind, dist_ask_some hT]
theorem EqvAt.after {f g : Common.Out → Coin.P α} (h : ∀ o, EqvAt x o (f o) (g o)) :
    Eqv (Coin.call x >>= f) (Coin.call x >>= g) := fun k T => by
  simp only [call_bind, ask_bind]
  cases hx : T x with
  | some o => rw [dist_ask_some hx, dist_ask_some hx, h o k T hx]
  | none =>
    rw [dist_ask_none hx, dist_ask_none hx]
    exact congrArg _ (funext fun o => h o k _ (Function.update_self ..))

variable {out : (x : Call) → Coin.P x.Reply} (u : Public) (i : ℕ) (b : Blank)
abbrev inner (out : (x : Call) → Coin.P x.Reply) := many out u (fun _ => none) none
abbrev passer := many (Q := Call) Coin.call u (fun _ => none) (some (i, b.ω, (b.key u).t))
abbrev resp (tr : Bytes) := Arith.respond tr fun s r mu => pure (finish (b.key u).A (b.key u).t b.s1 r mu, s)
def freshR : St := ⟨fun _ => prepare (b.key u).A, [], fun _ => none⟩
def merge (κ : ℕ) (g : Many) (s : St) : Many :=
  { g with blank := Function.update g.blank κ b, st := Function.update g.st κ s }
def close (g : Many) (s : St) : Many := match g.order[i]? with | some κ => merge b κ g s | none => g
def aim : Ask → Option ℕ | .omega κ | .tee κ | .step κ _ | .message κ .. => some κ | _ => none
def after (g : Many) : Ask → List ℕ | .omega κ => if κ ∉ g.order then g.order ++ [κ] else g.order | _ => g.order

theorem respond_hash (tr : Bytes) (fin : Arith.Finisher) (x : Bytes) (s : St) : Arith.respond tr fin (.hash x) s = (·, s) <$> s.hash x := rfl
theorem respond_step (tr : Bytes) (fin : Arith.Finisher) (j : ℕ) (s : St) : Arith.respond tr fin (.step j) s = s.step j := rfl

attribute [local irreducible] Coin.unif box prepare finish Arith.respond St.step lift

theorem passed_none (g : Many) (κ : ℕ) : g.passed none κ = none := rfl
theorem passed_some (g : Many) (κ : ℕ) (y : Omega × Vec 6 Fq) :
    g.passed (some (i, y)) κ = if g.order[i]? = some κ then some y else none := by
  unfold Many.passed
  split_ifs with h <;> simp [h]

theorem other (h : ∀ x, out (.hash x) = Coin.call x) (tr : Bytes) {s : St} (hs : s.set = fun _ => none) (x : Ask) (g : Many)
    (hx : ∀ κ ∈ aim x, (after g x)[i]? ≠ some κ) :
    (passer u i b x g).serve (resp u b tr) s = (·, s) <$> inner u out x g := by
  cases x with
  | hash x =>
    simp only [passer, inner, many, h, map_def, call_bind, serve_ask, resp, respond_hash, hash_none hs, ask_bind,
      pure_def, ret_bind, serve_ret]
  | commit κ c l x =>
    simp only [passer, inner, many, serve_unif]
  | omega κ =>
    have := hx κ rfl
    simp only [passer, inner, many, passed_none, passed_some]
    rw [if_neg (by
      simp only [after] at this
      split_ifs at this ⊢ <;> exact this)]
    simp only [serve_lift _ _ hs, lift_out h]
  | tee κ =>
    have : g.order[i]? ≠ some κ := hx κ rfl
    simp only [passer, inner, many, passed_none, passed_some, if_neg this]
    rfl
  | step κ j =>
    have : g.order[i]? ≠ some κ := hx κ rfl
    simp only [passer, inner, many, passed_none, passed_some, if_neg this, Option.isSome_none, Bool.false_eq_true,
      if_false, serve_lift _ _ hs, lift_out h]
  | message κ j m =>
    have : g.order[i]? ≠ some κ := hx κ rfl
    simp only [passer, inner, many, passed_none, passed_some, if_neg this, Option.isSome_none, Bool.false_eq_true,
      if_false]
    cases g.known κ with
    | none => rfl
    | some b' => simp only [Option.elim_some, serve_lift _ _ hs, lift_out h]

theorem get_merge {κ κ' : ℕ} (hκ : κ' ≠ κ) (g : Many) (s : St) :
    (merge b κ g s).get κ' = (fun r => (r.1, merge b κ r.2 s)) <$> g.get κ' := by
  unfold Many.get
  simp only [merge, Function.update_of_ne hκ]
  cases g.blank κ' with
  | some b' => rfl
  | none => simp only [map_def, bind_assoc, pure_bind, Function.update_comm hκ]

theorem beside (h : ∀ x, out (.hash x) = Coin.call x) (κ : ℕ) (s : St) (x : Ask) (g : Many) (hx : aim x ≠ some κ) :
    inner u out x (merge b κ g s) = (fun r => (r.1, merge b κ r.2 s)) <$> inner u out x g := by
  cases x with
  | hash x => simp only [inner, many, map_def, bind_assoc, pure_bind]
  | commit κ c l x => simp only [inner, many, map_def, bind_assoc, pure_bind]; rfl
  | omega κ' =>
    have hk : κ' ≠ κ := fun e => hx (e ▸ rfl)
    simp only [inner, many, passed_none, lift_out h]
    have e : (merge b κ g s).order = g.order := rfl
    simp only [e]
    by_cases hn : κ' ∈ g.order
    · simp only [hn, not_true, if_false, get_merge b hk, map_def, bind_assoc, pure_bind]
    · simp only [hn, not_false_iff, if_true]
      refine Eq.trans (congrArg (· >>= _) (get_merge b hk { g with order := g.order ++ [κ'] } s)) ?_
      simp only [map_def, bind_assoc, pure_bind, merge, Function.update_comm hk]
  | tee κ' =>
    have hk : κ' ≠ κ := fun e => hx (e ▸ rfl)
    simp only [inner, many, passed_none, Many.known, merge, Function.update_of_ne hk]
    rfl
  | step κ' j =>
    have hk : κ' ≠ κ := fun e => hx (e ▸ rfl)
    simp only [inner, many, passed_none, Option.isSome_none, Bool.false_eq_true, if_false, lift_out h, merge,
      Function.update_of_ne hk, map_def, bind_assoc, pure_bind, Function.update_comm hk]
  | message κ' j m =>
    have hk : κ' ≠ κ := fun e => hx (e ▸ rfl)
    have e : (merge b κ g s).known κ' = g.known κ' := by simp only [Many.known, merge, Function.update_of_ne hk]
    simp only [inner, many, passed_none, Option.isSome_none, Bool.false_eq_true, if_false, e]
    cases g.known κ' with
    | none => rfl
    | some b' => simp only [Option.elim_some, lift_out h, merge, Function.update_of_ne hk, map_def, bind_assoc, pure_bind,
        Function.update_comm hk]

theorem onKey (h : ∀ x, out (.hash x) = Coin.call x) {κ : ℕ} (s : St) (x : Ask) (g : Many) (hg : g.order[i]? = some κ)
    (hx : aim x = some κ) : EqvAt (pkEncode (b.key u).rho (b.key u).t) o (inner u out x (merge b κ g s))
      ((fun r => (r.1.1, merge b κ r.1.2 r.2)) <$> (passer u i b x g).serve (resp u b (take 64 o)) s) := by
  have hm : κ ∈ g.order := List.mem_of_getElem? hg
  have e : (merge b κ g s).order = g.order := rfl
  have e1 : (merge b κ g s).known κ = some b := by simp only [Many.known, e, if_pos hm]; simp only [merge, Function.update_self]
  have e2 : (merge b κ g s).st κ = s := by simp only [merge, Function.update_self]
  cases x with
  | hash x => cases hx
  | commit κ c l x => cases hx
  | omega κ' =>
    cases hx
    refine .of_eq ?_
    simp only [passer, inner, many, passed_none, passed_some, lift_out h, e, hm, not_true, if_false, if_pos hg]
    simp only [Many.get, merge, Function.update_self]
    rfl
  | tee κ' =>
    cases hx
    refine .of_eq ?_
    simp only [passer, inner, many, passed_none, passed_some, if_pos hg, e1]
    rfl
  | step κ' j =>
    cases hx
    refine .of_eq ?_
    simp only [passer, inner, many, passed_none, passed_some, if_pos hg, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, if_false, if_true, lift_out h, e2, map_def, call_bind, serve_ask, bind_assoc, resp, respond_step]
    simp only [merge, Function.update_idem, pure_def, serve_ret, ret_bind]
  | message κ' j m =>
    cases hx
    simp only [passer, inner, many, passed_none, passed_some, if_pos hg, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, if_false, if_true, lift_out h, e1, e2, Option.elim_some]
    refine (EqvAt.call _).trans (.of_eq ?_)
    simp only [map_def, call_bind, serve_ask, bind_assoc, merge, Function.update_idem, pure_def, serve_ret, ret_bind, resp]
end Gyre.Async.Game.Level
