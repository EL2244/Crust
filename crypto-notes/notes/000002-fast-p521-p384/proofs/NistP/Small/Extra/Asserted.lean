import Mathlib.Tactic
import NistP.Edge.Memory
import NistP.Edge.Rules
import NistP.Small.Check.ExtraClaims
/-! # A call that ends with the test for large numbers in shorten ends without it -/
namespace NistP.Small.Extra
open NistP.Edge

/-- y does what x does, but for the trace. -/
def Like {α : Type} (x y : M α) : Prop := ∀ v m s r v' m' s', x ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩) → ∀ t, ∃ t', y ⟨v, m, t⟩ = some (r, ⟨v', m', t'⟩)

namespace Like
variable {α β : Type} {x y : M α}
theorem pure' (a : α) : Like (pure a : M α) (pure a) := fun _ _ _ _ _ _ _ h t => by cases h; exact ⟨t, rfl⟩
theorem throw' (j : Jump) : Like (throw j : M α) (throw j) := fun _ _ _ _ _ _ _ h t => by cases h; exact ⟨t, rfl⟩
theorem stuck' : Like stuck y := fun _ _ _ _ _ _ _ h => nomatch h
theorem bind' {f g : α → M β} (hx : Like x y) (hf : ∀ a, Like (f a) (g a)) : Like (x >>= f) (y >>= g) := by
  intro v m s r v' m' s' h t
  rw [bind_run] at h ⊢
  rcases e : x ⟨v, m, s⟩ with _ | ⟨j | a, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h
  · cases h
  · obtain ⟨u, q⟩ := hx _ _ _ _ _ _ _ e t; cases h; exact ⟨u, by rw [q]⟩
  · obtain ⟨u, q⟩ := hx _ _ _ _ _ _ _ e t; rw [q]; exact hf a _ _ _ _ _ _ _ h u
theorem tryCatch' {f g : Jump → M α} (hx : Like x y) (hf : ∀ a, Like (f a) (g a)) : Like (tryCatch x f) (tryCatch y g) := by
  intro v m s r v' m' s' h t
  rw [tryCatch_run] at h ⊢
  rcases e : x ⟨v, m, s⟩ with _ | ⟨j | a, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h
  · cases h
  · obtain ⟨u, q⟩ := hx _ _ _ _ _ _ _ e t; rw [q]; exact hf j _ _ _ _ _ _ _ h u
  · obtain ⟨u, q⟩ := hx _ _ _ _ _ _ _ e t; cases h; exact ⟨u, by rw [q]⟩
theorem act' {f : State → Option (α × State)} (hf : Sim.Local f) : Like (act f) (act f) := by
  intro v m s r v' m' s' h t
  simp only [act_run] at h ⊢
  rw [hf] at h ⊢
  rcases e : f ⟨v, m, []⟩ with _ | ⟨a, ⟨v1, m1, s1⟩⟩ <;> rw [e] at h <;> cases h
  exact ⟨_, rfl⟩
theorem must' (o : Option α) : Like (must o) (must o) := act' fun _ _ _ => by cases o <;> rfl
theorem need' (c : Mem → Bool) : Like (need c) (need c) := act' fun _ m _ => by by_cases h : c m <;> simp [h]
theorem see' (l k : List Edge.Event) : Like (see l) (see k) := fun _ _ _ _ _ _ _ h _ => by cases h; exact ⟨_, rfl⟩
theorem assign' (i : Nat) (w : Val) : Like (assign i w) (assign i w) := act' fun v _ _ => by by_cases h : i < v.size <;> simp [h]
theorem closing' {b w} {x y : M Val} (h : Like x y) : Like (closing b w x) (closing b w y) := by
  intro v m s r v' m' s' e t
  simp only [closing] at e ⊢
  rcases ex : x ⟨v, m, s⟩ with _ | ⟨a, ⟨v1, m1, s1⟩⟩ <;> rw [ex] at e <;> cases e
  obtain ⟨u, q⟩ := h _ _ _ _ _ _ _ ex t
  exact ⟨u, by rw [q]; rfl⟩
theorem turns' {x y : M Val} (h : Like x y) : ∀ n, Like (turns x n) (turns y n)
  | 0 => stuck'
  | n + 1 => bind' (tryCatch' (bind' h fun _ => pure' _) fun j => by split <;> first | exact pure' _ | exact throw' _)
    fun go => by cases go; exacts [pure' _, turns' h n]
theorem catching' {x y : M Val} {h} (hx : Like x y) : Like (catching x h) (catching y h) := tryCatch' hx fun j => by cases h j; exacts [throw' _, pure' _]
theorem ite' {p : Prop} [Decidable p] {x' y' : M α} (h1 : Like x x') (h2 : Like y y') : Like (if p then x else y) (if p then x' else y') := by split <;> assumption

variable {c d : String → List Val → M Val} {n : Nat}
set_option hygiene false in
macro "like_step" : tactic => `(tactic| first
  | exact pure' _ | exact throw' _ | exact stuck' | exact must' _ | exact see' _ _ | exact assign' _ _ | exact need' _ | exact hc _ _ | exact act' fun _ _ _ => rfl
  | apply bind' | apply closing' | apply ite' | (show ∀ _, Like _ _; intro x) | (cases x <;> (try dsimp only)))
mutual
theorem eval' (hc : ∀ f a, Like (c f a) (d f a)) : ∀ e : Code, Like (eval c n e) (eval d n e)
  | .unset | .num _ | .fn _ | .brk | .cont | .nil | .arg .. | .stop | .glob _ => by simp only [eval]; repeat like_step
  | .get i => act' fun v _ _ => by cases (v[i]?.filter (· != .unset)) <;> rfl
  | .set _ a | .cast _ _ a | .span a | .toInt a | .toPtr a | .load _ a | .probe _ a | .alloca a | .ret a => by
    simp only [eval, fetch]; repeat (first | exact eval' hc a | like_step)
  | .loop a b => turns' (bind' (catching' (eval' hc a)) fun _ => eval' hc b) n
  | .bin _ _ a b | .step _ _ a b | .narrow a b | .store _ a b | .seq a b | .scope _ a _ b => by
    simp only [eval, put]; repeat (first | exact eval' hc a | exact eval' hc b | like_step)
  | .copy _ a b e | .fill a b e | .ite a b e => by
    simp only [eval, put, fetch]; repeat (first | exact eval' hc a | exact eval' hc b | exact eval' hc e | like_step)
  | .apart a b e k => by simp only [eval]; repeat (first | exact eval' hc a | exact eval' hc b | exact eval' hc e | exact eval' hc k | like_step)
  | .call f a => by simp only [eval]; repeat (first | exact eval' hc f | exact evals' hc a | like_step)
theorem evals' (hc : ∀ f a, Like (c f a) (d f a)) : ∀ e : Code, Like (evals c n e) (evals d n e)
  | .arg a r => by simp only [evals]; repeat (first | exact eval' hc a | exact evals' hc r | like_step)
  | .nil => pure' _
  | .unset | .num _ | .fn _ | .glob _ | .get _ | .set .. | .bin .. | .cast .. | .step .. | .narrow .. | .span _ | .toInt _
  | .toPtr _ | .load .. | .store .. | .probe .. | .copy .. | .fill .. | .apart .. | .alloca _ | .scope .. | .seq .. | .ite ..
  | .loop .. | .brk | .cont | .ret _ | .call .. | .stop => stuck'
end

/-- Functions with the same text -/
theorem run' {P Q : Program} {Y f g a} (e : P.funcs.lookup f = Q.funcs.lookup g) (o : P.funcs.lookup f = none → f = g) (hc : ∀ f a, Like (run P Y n f a) (run Q Y n f a)) :
    Like (run P Y (n + 1) f a) (run Q Y (n + 1) g a) := by
  simp only [run, ← e]
  cases k : P.funcs.lookup f with
  | none => exact o k ▸ bind' (see' _ _) fun _ => act' fun _ m _ => by cases Y f a m <;> rfl
  | some F =>
    exact bind' (see' _ _) fun _ => bind' (need' _) fun _ => bind' (act' fun _ _ _ => rfl) fun _ =>
      closing' (tryCatch' (bind' (eval' hc _) fun _ => pure' _) fun j => by cases j; exacts [stuck', stuck', pure' _])
end Like

/-- The two top bits of the nine words at p -/
def topAt (m : Mem) (p : Ptr) : Option ℕ :=
  if (p.lo ≤ p.off + 64 ∧ p.off + 64 ≤ p.hi) ∧ m.ok { p with off := p.off + 64 } 8 8 then
    ((Edge.decode (m.read { p with off := p.off + 64 } 8)).bind (·.nat)).bind (Op.eval .shr ⟨64, false, true⟩ · 62) else none

theorem step_run {c n i z k v m s} {p : Ptr} (e : v[i]? = some (.ptr p)) (hk : 2 * k < 2 ^ 32) : eval c n (.step (z : ℕ) ⟨32, true, false⟩ (.get i) (.num k)) ⟨v, m, s⟩ =
    if p.lo ≤ p.off + z * k ∧ p.off + z * k ≤ p.hi then some (.ok (.ptr { p with off := p.off + z * k }), ⟨v, m, s⟩) else none := by
  have a : Ty.val ⟨32, true, false⟩ k = k := ite_eq_right (by simp; omega)
  simp only [eval, bind_run, act_run, must, e, Option.filter, Val.place, Val.nat, pure_run, Option.map, a, show (Val.ptr p != .unset) = true from rfl, ite_true]
  norm_cast
  split <;> rfl

theorem bind_inv {α β} {x : M α} {f : α → M β} {s r t} (h : (x >>= f) s = some (r, t)) : (∃ a u, x s = some (.ok a, u) ∧ f a u = some (r, t)) ∨ ∃ j, x s = some (.error j, t) ∧ r = .error j := by
  rw [bind_run] at h
  split at h
  · cases h
  · exact .inl ⟨_, _, ‹_›, h⟩
  · cases h; exact .inr ⟨_, ‹_›, rfl⟩

theorem top_eval {c n a l m s r t} (h : eval c n (topBits (.get 0)) ⟨⟨a :: l⟩, m, s⟩ = some (r, t)) :
    ∃ p k, a = .ptr p ∧ topAt m p = some k ∧ r = .ok (.int k) ∧ t.vars = ⟨a :: l⟩ ∧ t.mem = m := by
  cases a
  case ptr p =>
    have := step_run (c := c) (n := n) (i := 0) (z := 8) (k := 8) (v := ⟨.ptr p :: l⟩) (m := m) (s := s) rfl (by decide)
    rw [topBits, eval.eq_7, bind_run, eval.eq_14, bind_run, show (8 : ℤ) = (8 : ℕ) from rfl, this] at h
    unfold topAt
    by_cases b : p.lo ≤ p.off + 64 ∧ p.off + 64 ≤ p.hi <;> simp only [b, ite_true, ite_false, and_self, reduceCtorEq] at h
    by_cases o : m.ok { p with off := p.off + 64 } 8 8 <;> simp only [fetch, bind_run, must, need, see, look, act_run, Val.place, Option.map, o, ite_true, ite_false, reduceCtorEq, Bool.false_eq_true, Nat.reduceMul] at h
    rcases e : Edge.decode (m.read { p with off := p.off + 64 } 8) with _ | _ | _ | _ | _ <;> simp only [e, Val.nat, eval, pure_run, reduceCtorEq] at h
    rename_i w
    rcases q : Op.eval .shr ⟨64, false, true⟩ w 62 with _ | k <;> simp only [q, reduceCtorEq] at h
    cases h
    exact ⟨p, k, rfl, by simp [b, o, e, Val.nat, q], rfl, rfl, rfl⟩
  all_goals simp [topBits, eval, bind_run, act_run, must, Option.filter, Val.place] at h

variable {Q : Program} {Y : Outside}
theorem run_ok {n f a s r t} (h : run Q Y n f a s = some (r, t)) : ∃ z, r = .ok z := by
  obtain ⟨v, m, s⟩ := s
  rcases n with _ | n; · cases h
  cases e : Q.funcs.lookup f with
  | none => rw [run_none e] at h; obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨_, rfl⟩
  | some F =>
    rw [run_some e] at h
    split at h; swap; · cases h
    obtain ⟨⟨x, u⟩, b, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    rw [body, tryCatch_run] at b
    split at b
    · cases b
    · cases b; exact ⟨_, rfl⟩
    · rename_i j _ _; cases j <;> cases b; exact ⟨_, rfl⟩

theorem through {n g bad f a v m s r v' m' s'} (e : Q.funcs.lookup g = some (unlessLarge bad f)) (l : Q.funcs.lookup "large" = some ⟨1, 1, .ret (topBits (.get 0))⟩)
    (h : run Q Y (n + 1) g a ⟨v, m, s⟩ = some (r, ⟨v', m', s'⟩)) : ∃ p, a.head? = some (.ptr p) ∧
      if topAt m p = some 0 ∧ topAt m { p with off := p.off + 72 } = some 0 then
        ∃ w t z m1 t', run Q Y n f a ⟨w, m, t⟩ = some (.ok z, ⟨w, m1, t'⟩) ∧ r = .ok (z.outlive m.size) ∧ m' = m1.shrink m.size
      else bad ≠ .stop := by
  rw [run_some e] at h
  split at h; swap; · cases h
  rename_i len
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.1 len.1
  obtain ⟨⟨r1, u⟩, b, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have ways {G A B s r t} {w : Array Val} (h : eval (run Q Y n) n (.ite G A B) ⟨w, m, s⟩ = some (r, t)) (k) (pure : ∀ r t, eval (run Q Y n) n G ⟨w, m, s⟩ = some (r, t) → r = .ok (.int k) ∧ t.vars = w ∧ t.mem = m) :
      ∃ s, eval (run Q Y n) n (if k = 0 then B else A) ⟨w, m, s⟩ = some (r, t) := by
    rcases bind_inv h with ⟨_, ⟨_, _, s1⟩, e1, h'⟩ | ⟨j, e1, -⟩ <;> obtain ⟨⟨⟩, rfl, rfl⟩ := pure _ _ e1
    by_cases k0 : k = 0 <;> simp only [bind_run, must, see, act_run, Val.truth, Option.map, k0, bne_iff_ne, ne_eq, not_true, not_false_iff, ite_true, ite_false] at h' ⊢ <;> exact ⟨_, h'⟩
  obtain ⟨r2, e0, fin⟩ : ∃ r2, eval (run Q Y n) n (unlessLarge bad f).body ⟨⟨[x, y, z]⟩, m, .call g [] :: s⟩ = some (r2, u) ∧ ∀ z, r2 = .error (.ret z) → r1 = .ok z := by
    rw [body, tryCatch_run] at b
    split at b
    · cases b
    · cases b; rcases bind_inv ‹_› with ⟨_, _, q, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩; exact ⟨_, q, nofun⟩
    · rename_i j _ q
      rcases bind_inv q with ⟨_, _, -, ⟨⟩⟩ | ⟨_, q, ⟨⟩⟩
      cases j <;> cases b; exact ⟨_, q, by rintro _ ⟨⟩; rfl⟩
  obtain ⟨_, _, e1⟩ : ∃ r t, eval (run Q Y n) n (topBits (.get 0)) ⟨⟨[x, y, z]⟩, m, .call g [] :: s⟩ = some (r, t) := by
    rcases bind_inv e0 with ⟨_, _, q, -⟩ | ⟨_, q, -⟩ <;> exact ⟨_, _, q⟩
  obtain ⟨p, k, rfl, tk, -⟩ := top_eval e1
  obtain ⟨s1, e2⟩ := ways e0 k fun r t q => by obtain ⟨_, _, ⟨⟩, a, b⟩ := top_eval q; cases tk.symm.trans a; exact b
  refine ⟨p, rfl, ?_⟩
  split at e2; swap
  · rw [ite_eq_right (by simp [*])]; rintro rfl; cases e2
  subst k
  have second (r t) (q : eval (run Q Y n) n (.call (.fn "large") (.arg (.step 72 ⟨32, true, false⟩ (.get 0) (.num 1)) .nil)) ⟨⟨[.ptr p, y, z]⟩, m, s1⟩ = some (r, t)) :
      ∃ k, topAt m { p with off := p.off + 72 } = some k ∧ r = .ok (.int k) ∧ t.vars = ⟨[.ptr p, y, z]⟩ ∧ t.mem = m := by
    have := step_run (c := run Q Y n) (n := n) (i := 0) (z := 72) (k := 1) (v := ⟨[.ptr p, y, z]⟩) (m := m) (s := s1) rfl (by decide)
    change (evals _ _ _ >>= run Q Y n "large") _ = _ at q
    rw [bind_run, evals.eq_2, bind_run, show (72 : ℤ) = (72 : ℕ) from rfl, this] at q
    split_ifs at q
    change run Q Y n "large" [.ptr { p with off := p.off + 72 }] _ = _ at q
    rcases n with _ | n; · cases q
    rw [run_some l, ite_eq_left ⟨rfl, le_rfl⟩] at q
    obtain ⟨⟨r3, u3⟩, b, ⟨⟩⟩ := Option.map_eq_some_iff.1 q
    rw [body, tryCatch_run, bind_run, eval.eq_27, bind_run] at b
    rcases e3 : eval (run Q Y n) n (topBits (.get 0)) ⟨⟨[.ptr { p with off := p.off + 72 }]⟩, m, .call "large" [] :: s1⟩ with _ | ⟨_, ⟨v3, m3, _⟩⟩ <;> erw [e3] at b
    · cases b
    obtain ⟨_, k, ⟨⟩, a, rfl, -, hm⟩ := top_eval e3
    obtain rfl : m = m3 := hm.symm
    cases b
    exact ⟨k, a, rfl, rfl, by simp⟩
  obtain ⟨k, tk', -⟩ : ∃ k, topAt m { p with off := p.off + 72 } = some k ∧ True := by
    rcases bind_inv e2 with ⟨_, _, q, -⟩ | ⟨_, q, -⟩ <;> exact (second _ _ q).imp fun _ h => ⟨h.1, trivial⟩
  obtain ⟨s2, e3⟩ := ways e2 k fun r t q => by obtain ⟨_, a, b⟩ := second _ _ q; cases tk'.symm.trans a; exact b
  split at e3; swap
  · rw [ite_eq_right (by simp [*])]; rintro rfl; cases e3
  subst k
  rw [ite_eq_left ⟨tk, tk'⟩]
  have call {r t} (q : eval (run Q Y n) n (.call (.fn f) (.arg (.get 0) (.arg (.get 1) (.arg (.get 2) .nil)))) ⟨⟨[.ptr p, y, z]⟩, m, s2⟩ = some (r, t)) :
      run Q Y n f [.ptr p, y, z] ⟨⟨[.ptr p, y, z]⟩, m, s2⟩ = some (r, t) := by
    by_cases a : y = .unset <;> by_cases b : z = .unset <;> simp [eval, evals, bind_run, act_run, pure_run, Option.filter, a, b] at q
    exact q
  rcases bind_inv e3 with ⟨w, ⟨_, m1, t'⟩, q, ⟨⟩⟩ | ⟨_, q, -⟩
  · obtain ⟨rfl, -⟩ := run_vars (call q)
    cases fin _ rfl
    exact ⟨_, _, _, _, _, call q, rfl, rfl⟩
  · obtain ⟨_, ⟨⟩⟩ := run_ok (call q)

theorem Like.fuel {n k f a} (h : n ≤ k) : Like (run Q Y n f a) (run Q Y k f a) := fun v m s r v' m' s' e t => by
  have same : ∀ n f a, Like (run Q Y n f a) (run Q Y n f a) := fun n => by
    induction n with
    | zero => exact fun _ _ => Like.stuck'
    | succ n ih => exact fun _ _ => Like.run' rfl (fun _ => rfl) ih
  exact same k f a _ _ _ _ _ _ _ (Sim.run' (t := []) h f a _ _ _ _ _ _ _ e) t

theorem asserted_like {P : Program} {F} (e : P.funcs.lookup "curve.c:shorten" = some F) : ∀ n f a, Like (run (asserting P) Y n f a) (run (helped P) Y n f a) := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro f a
  rcases n with _ | n; · exact Like.stuck'
  by_cases c : f = "curve.c:shorten"; swap
  · exact Like.run' (by rw [asserting, List.lookup_cons, beq_false_of_ne c]) (fun _ => rfl) (ih n n.lt_succ_self)
  subst c
  intro v m s r v' m' s' h t
  obtain rfl := (run_vars h).1
  obtain ⟨p, hp, h'⟩ := through rfl rfl h
  clear h; rename' h' => h
  split at h; swap; · exact absurd rfl h
  obtain ⟨w, _, z, m1, _, h, rfl, rfl⟩ := h
  rcases n with _ | n; · cases h
  obtain ⟨p', hp', h'⟩ := through rfl rfl h
  clear h; rename' h' => h
  cases hp.symm.trans hp'
  rw [ite_eq_left ‹_›] at h
  obtain ⟨w, _, z, m1, _, h, ⟨⟩, rfl⟩ := h
  replace h := (ih n (by omega) _ _ _ _ _ _ _ _ _ h []).choose_spec
  rcases n with _ | n; · cases h
  have a1 : (helped P).funcs.lookup "shorten" = some F := by simp [helped, e, List.lookup]
  have a2 : (helped P).funcs.lookup "curve.c:shorten" = some F := by simp [helped, e, List.lookup]
  obtain ⟨_, h⟩ := Like.run' (a1.trans a2.symm) (by simp [a1]) (fun _ _ => Like.fuel le_rfl) _ _ _ _ _ _ _ h []
  have fixed : z.outlive m.size = z ∧ m1.shrink m.size = m1 := by
    rw [run_some a2] at h
    split at h; swap; · cases h
    obtain ⟨⟨x, u⟩, -, k⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq, State.mk.injEq] at k
    obtain ⟨k, -, rfl, -⟩ := k
    refine ⟨?_, by simp⟩
    split at k <;> cases k
    · unfold Val.outlive; split <;> simp [*, Val.before]
    · rename_i q _; exact absurd rfl (q z)
  simp only [fixed.1, fixed.2]
  exact Like.fuel (by omega) _ _ _ _ _ _ _ ((run_vars h).2 v') t

/-- STATUS: a call that ends with the test in shorten ends in the same way without it. -/
theorem asserted {P : Program} {F f args m K} (e : P.funcs.lookup "curve.c:shorten" = some F) (h : Edge.Call (asserting P) Y f args m K) : Edge.Call (helped P) Y f args m K := by
  obtain ⟨r, m', ⟨_, ran⟩, q⟩ := h
  obtain ⟨n, h⟩ := runs_iff.1 ran
  obtain ⟨t, h⟩ := asserted_like e n f args _ _ _ _ _ _ _ h []
  exact ⟨r, m', ⟨t, runs_iff.2 ⟨n, h⟩⟩, q⟩

end NistP.Small.Extra
