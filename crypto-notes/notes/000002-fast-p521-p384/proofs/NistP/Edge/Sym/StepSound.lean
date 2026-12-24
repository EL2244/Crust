import NistP.Edge.Sym.Step
/-! # The small steps follow the executor -/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

/-- From some bound on, x ends so. -/
def Lim {α : Type} (x : Nat → SM α) (s : S) (a : α) (t : S) : Prop := ∃ k, ∀ n, k ≤ n → x n s = some (a, t)

theorem bind_eq {α β : Type} {x : SM α} {f : α → SM β} {s a t} (h : x s = some (a, t)) : (x >>= f) s = f a t := by
  show (x s).bind _ = _; rw [h]; rfl

theorem bind_ex {α β : Type} {x : SM α} {f : α → SM β} {s r} (h : (x >>= f) s = some r) : ∃ a t, x s = some (a, t) ∧ f a t = some r := by
  cases e : x s with
  | none => have : (x >>= f) s = none := by show (x s).bind _ = _; rw [e]; rfl
            rw [this] at h; cases h
  | some y => exact ⟨y.1, y.2, rfl, (bind_eq (a := y.1) (t := y.2) e).symm.trans h⟩

namespace Lim
variable {α β : Type} {x : Nat → SM α} {s t u : S} {a : α}
theorem bind {f : Nat → α → SM β} {b} (h : Lim x s a t) (k : Lim (f · a) t b u) : Lim (fun n => x n >>= f n) s b u :=
  let ⟨i, h⟩ := h; let ⟨j, k⟩ := k
  ⟨max i j, fun n e => (bind_eq (h n (by omega))).trans (k n (by omega))⟩
theorem succ (h : Lim (fun n => x (n + 1)) s a t) : Lim x s a t :=
  let ⟨i, h⟩ := h; ⟨i + 1, fun | n + 1, e => h n (by omega)⟩
theorem const {y : SM α} (h : y s = some (a, t)) : Lim (fun _ => y) s a t := ⟨0, fun _ _ => h⟩
theorem of {y : Nat → SM α} {s'} (h : Lim y s' a t) (e : ∀ n, x n s = y n s') : Lim x s a t := let ⟨i, h⟩ := h; ⟨i, fun n k => (e n).trans (h n k)⟩
end Lim

section
variable (E : Env) (n : Nat)

def Ctl.run : Ctl → SM R
  | .ev c => do pure (.v (← expr E n c))
  | .st c => do pure (.o (← stmt E n c))
  | .as c => do pure (.l (← exprs E n c))
  | .give r => pure r

def opsRun (c : Code) : List Code → List V → SM V
  | [], done => apply E c done
  | a :: l, done => do let x ← expr E n a; opsRun c l (x :: done)

def fork (v : SV) (a b : SM R) : SM R := branch v a b (joinR v)

def iteRun (x : V) (a b : SM R) : SM R := do
  match ← condAt E x with
  | .inl true => a
  | .inl false => b
  | .inr (v, neg) => do
    match ← peek fun s => E.path[s.tests.length]? with
    | some nz => do assume v nz; bif nz != neg then a else b
    | none => bif neg then fork v b a else fork v a b

def Fr.run : Fr → R → SM R
  | .ops c l done, .v x => do pure (.v (← opsRun E n c l (x :: done)))
  | .seqE b, .v _ => Ctl.run E n (.ev b)
  | .iteE a b, .v x => iteRun E x (Ctl.run E n (.ev a)) (Ctl.run E n (.ev b))
  | .iteS a b, .v x => iteRun E x (Ctl.run E n (.st a)) (Ctl.run E n (.st b))
  | .callF args, .v (.fn f) => do let l ← exprs E n args; pure (.v (← call E n f l))
  | .callA f, .l l => do pure (.v (← call E n f l))
  | .argL a, .v x => do need (alive E · x); let l ← exprs E n a; pure (.l (x :: l))
  | .argR x, .l l => pure (.l (x :: l))
  | .scopeE x al body, .v (.k k) => do let t ← opened x al k; let r ← Ctl.run E n (.ev body); Sym.pop t; pure r
  | .scopeS x al body, .v (.k k) => do let t ← opened x al k; let r ← Ctl.run E n (.st body); Sym.pop t; pure r
  | .pop t, r => do Sym.pop t; pure r
  | .loopE, .o (.next live) => do check (live == cst 1); pure (.v .void)
  | .ret, .v x => pure (.o (.ret x))
  | .drop, .v _ => pure (.o (.next (cst 1)))
  | .both _, .o (.ret v) | .loopB .., .o (.ret v) => pure (.o (.ret v))
  | .both b, .o (.next live) => do pure (.o (← rest E n live b))
  | .loopB body next, .o (.next (.c v)) => bif v == 0 then pure (.o (.next (cst 1))) else do let _ ← expr E n next; pure (.o (← loop E n body next))
  | .loopB body next, .o (.next live) => fork live (do let _ ← expr E n next; pure (.o (← loop E n body next))) (pure (.o (.next (cst 1))))
  | .loopN body next, .v _ => do pure (.o (← loop E n body next))
  | .back old args rules, .o o => do pure (.v (← backTo E old args rules o))
  | .first c b k, r => fun y => (do let z ← Ctl.run E n b; rejoin c r y.kept k.nz z : SM R) (k.on y.b y.fresh)
  | .second c x k nz, r => rejoin c x k nz r
  | _, _ => fail
end

variable {E : Env} {L : Nat} {fin : R × S} {tg : String → Target}

/-- What tg finds is so. -/
def Finds (E : Env) (tg : String → Target) : Prop := ∀ f, tg f = .none ∨ ∃ n, tg f = (target E f).allow n

def EndsK (E : Env) (fin : R × S) : List Fr → R → S → Prop
  | [], r, s => (r, s) = fin
  | f :: K, r, s => ∃ r' s', Lim (Fr.run E · f r) s r' s' ∧ EndsK E fin K r' s'

def Goes (E : Env) (fin : R × S) (x : Nat → SM R) (K : List Fr) (s : S) : Prop := ∃ r t, Lim x s r t ∧ EndsK E fin K r t

/-- The configuration leads to this result and state. -/
def Ends (E : Env) (fin : R × S) (c : Conf) : Prop := Goes E fin (Ctl.run E · c.ctl) c.todo c.s

namespace Goes
variable {x y : Nat → SM R} {K : List Fr} {s : S}
theorem push {f} (h : Goes E fin x (f :: K) s) : Goes E fin (fun n => x n >>= Fr.run E n f) K s :=
  let ⟨_, _, a, r, t, b, c⟩ := h; ⟨r, t, a.bind b, c⟩
theorem of {s'} (h : Goes E fin y K s') (e : ∀ n, x n s = y n s') : Goes E fin x K s := let ⟨r, t, a, b⟩ := h; ⟨r, t, a.of e, b⟩
theorem succ {s'} (h : Goes E fin y K s') (e : ∀ n, x (n + 1) s = y n s') : Goes E fin x K s := let ⟨r, t, a, b⟩ := h; ⟨r, t, .succ (a.of e), b⟩
theorem after {α : Type} {z : Nat → SM α} {g : Nat → α → SM R} {a t} (h : Lim z s a t) (k : Goes E fin (g · a) K t) : Goes E fin (fun n => z n >>= g n) K s :=
  let ⟨r, u, a, b⟩ := k; ⟨r, u, h.bind a, b⟩
theorem give {r} : Goes E fin (fun _ => pure r) K s ↔ EndsK E fin K r s :=
  ⟨fun ⟨_, _, ⟨k, a⟩, b⟩ => by cases a k (Nat.le_refl _); exact b, fun h => ⟨r, s, .const rfl, h⟩⟩
theorem frame {f r} (h : Goes E fin (Fr.run E · f r) K s) : EndsK E fin (f :: K) r s := h
end Goes

theorem given_ends {α : Type} {f : α → R} {K} {x : SM α} {s c} (e : given f K (x s) = some c) (h : Ends E fin c) :
    Goes E fin (fun _ => do pure (f (← x))) K s := by
  cases k : x s <;> rw [k] at e <;> cases e
  exact .after (g := fun _ a => pure (f a)) (.const k) h

theorem atomOf_some {v a} (h : atomOf v = some a) : v = atomSV a := by cases v <;> cases h <;> rfl

theorem repeatA_eq (a) : ∀ n l, repeatA a n l = .replicate n a ++ l
  | 0, _ => rfl
  | n + 1, l => by rw [repeatA, repeatA_eq a n, List.replicate_succ', List.append_assoc]; rfl

theorem nodesA_eq : ∀ n top l, n ≤ top → nodesA n top l = (List.range n).map (fun t => .n (top - n + t)) ++ l
  | 0, _, _, _ => rfl
  | n + 1, top, l, h => by
    rw [nodesA, nodesA_eq n _ _ (by simp; omega), List.range_succ, List.map_append, List.append_assoc]
    simp only [Nat.pred_eq_sub_one, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    · exact List.map_congr_left fun t _ => by congr 1; omega
    · congr 2; omega

theorem atoms_list : ∀ {c : Cells} {lo hi l r}, c.atoms lo hi l = some r → ∀ m, ∃ x y, c.list lo hi m = some (x ++ m) ∧ r = y ++ l ∧ x.map (·.v) = y.map atomSV
  | .nil, lo, hi, l, r, e, m => by
    simp only [Cells.atoms, Cells.list] at e ⊢
    cases q : Nat.blt lo hi <;> rw [q] at e <;> cases e
    exact ⟨[], [], rfl, rfl, rfl⟩
  | .same a, lo, hi, l, r, e, m => by
    simp only [Cells.atoms] at e
    split at e <;> cases e
    exact ⟨_, _, congrArg some (Cells.copies_eq ..), repeatA_eq .., by simp [atomOf_some ‹_›]⟩
  | .run u d x, lo, hi, l, r, e, m => by
    simp only [Cells.atoms, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq] at e
    split at e <;> cases e
    refine ⟨_, _, congrArg some (Cells.nodes_eq ..), nodesA_eq _ _ _ (by omega), ?_⟩
    simp only [List.map_map, Nat.sub_eq]
    exact List.map_congr_left fun t _ => by simp only [Function.comp, atomSV]; congr 1; omega
  | .split p a b, lo, hi, l, r, e, m => by
    simp only [Cells.atoms, Cells.list] at e ⊢
    cases q : Nat.ble hi p <;> simp only [q, cond_true, cond_false] at e ⊢
    · cases w : Nat.ble p lo <;> simp only [w, cond_true, cond_false] at e ⊢
      · split at e
        case h_2 => cases e
        rename_i g
        obtain ⟨x, y, e1, rfl, e3⟩ := atoms_list g m
        obtain ⟨x', y', f1, rfl, f3⟩ := atoms_list e (x ++ m)
        exact ⟨x' ++ x, y' ++ y, by rw [e1]; simpa using f1, by simp, by simp [e3, f3]⟩
      · exact atoms_list e m
    · exact atoms_list e m

theorem fitAtoms_eq {s objs b} : ∀ {ps args l}, fitAtoms E s objs ps args = some l → fitArgs E s objs ps args b = some (l.map atomSV, b) := by
  have bm {α β : Type} {x : BM α} {f : α → BM β} {a} (h : x b = some (a, b)) : (x >>= f) b = f a b := by show (x b).bind _ = _; rw [h]; rfl
  intro ps args
  fun_induction fitAtoms E s objs ps args <;> intro l e
  · cases e; rfl
  · rename_i ps n vs q ih
    obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [fitArgs, bm (a := ⟨cst n, n, n⟩) (by simp only [num, q]; rfl), bm (ih e1)]; rfl
  · cases e
  · rename_i ps a vs ih
    obtain ⟨x, q, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [fitArgs, bm (a := a) rfl, bm (ih e1), atomOf_some q]; rfl
  · rename_i n ps n' vs q ih
    rw [fitArgs, bm (a := ()) (by rw [q]; rfl)]; exact ih e
  · cases e
  · rename_i i reads writes ps r lo hi off ex vs ih
    obtain ⟨h, q1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨o, q2, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y, q3, e⟩ := Option.bind_eq_some_iff.1 e
    generalize q4 : (_ && _) = c at e
    cases c
    · cases e
    rw [fitArgs, bm (a := h) (by rw [q1]; rfl), bm (a := o) (by rw [q2]; rfl), bm (a := ()) (by rw [q4]; rfl)]
    cases reads
    · cases e; rw [bm (a := []) rfl, bm (ih q3)]; rfl
    · obtain ⟨x, z, e1, rfl, e3⟩ := atoms_list e []
      rw [bm (a := x) (by simp only [cond_true, cellsAt, Nat.beq_refl, e1, List.append_nil]; rfl), bm (ih q3), e3, List.map_append]; rfl
  · cases e

theorem toAtoms_atoms (b) : ∀ l : List Atom, toAtoms (l.map atomSV) b = some (l, b)
  | [] => rfl
  | a :: l => by cases a <;> simp only [List.map, toAtoms, atomSV, toAtom, toAtoms_atoms b l]

theorem nodesFrom_eq : ∀ k i, nodesFrom i k = (List.range k).map fun t => .n (i + t)
  | 0, _ => rfl
  | k + 1, i => by rw [nodesFrom, nodesFrom_eq k, List.range_succ_eq_map, List.map_cons, List.map_map]; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]

theorem setRun_nodes (c : Cells) (i m x) : ∀ k n, c.setRun i ⟨.n m, x, top⟩ n ((nodesFrom (m + n) k).map (⟨·, x, top⟩)) = c.flush i ⟨.n m, x, top⟩ (n + k)
  | 0, _ => rfl
  | k + 1, n => by
    simp only [nodesFrom, List.map, Cells.setRun, Cells.follows, Nat.add_eq, Nat.beq_refl, Bool.and_self, cond_true]
    rw [Nat.add_assoc, setRun_nodes c i m x k (n + 1), Nat.add_right_comm n 1 k, Nat.add_assoc]

theorem laid_eq (c : Cells) (i m x) : ∀ w, setCells c i 1 ((nodesFrom m w).map (⟨·, x, top⟩)) = laid c i m x w
  | 0 => rfl
  | w + 1 => (setRun_nodes c i m x w 1).trans (by rw [Nat.add_comm]; rfl)

theorem backsFrom_eq {objs ps args m} : ∀ {k}, nOut objs ps ≤ k → backs E objs ps args (nodesFrom m k) = backsFrom E objs ps args m := by
  fun_induction backsFrom E objs ps args m <;> intro k h
  · rename_i g ih
    simp only [nOut] at h
    have t {m} : (nodesFrom m k).take (width g) = nodesFrom m (width g) := by
      simp only [nodesFrom_eq, ← List.map_take, List.take_range]; rw [Nat.min_eq_left (Nat.le_trans (Nat.le_add_right ..) h)]
    have d {m} : (nodesFrom m k).drop (width g) = nodesFrom (m + width g) (k - width g) := by
      simp only [nodesFrom_eq]; apply List.ext_getElem <;> simp; omega
    rw [backs]
    simp only [g] at t d ih ⊢
    simp only [t, d, laid_eq, ih (Nat.le_sub_of_add_le' h)]
  · rw [backs]; assumption
  · rename_i p ps v vs m a b ih
    rw [backs]
    · refine ih (Nat.le_trans ?_ h)
      rw [nOut]; exact Nat.le_refl _
      exact fun i r q => b i r q
    all_goals assumption
  · rw [backs] <;> assumption

theorem bySumA_eq (u args) : bySumA E u args = bySum E u args := by
  funext s
  unfold bySumA
  split
  · rfl
  · rename_i l q
    unfold bySum
    rw [bind_eq (a := l.map atomSV) (t := s) (by simp only [lift, fitAtoms_eq q]; rfl)]
    refine congrFun (bind_congr fun _ => bind_congr fun _ => ?_) s
    funext t
    have a : lift (fun _ => app u.id (l.map atomSV) (nOut u.objs u.params + u.ret.toNat)) t =
        some (nodesFrom (t.b.node (.app u.id l (nOut u.objs u.params + u.ret.toNat))).1 (nOut u.objs u.params + u.ret.toNat), { t with b := (t.b.node (.app u.id l (nOut u.objs u.params + u.ret.toNat))).2 }) := by
      simp [lift, app, builds, keepCall, toAtoms_atoms, nodesFrom_eq, isPoison]
    rw [bind_eq a, bind_eq (x := lift _) rfl, backsFrom_eq (Nat.le_add_right ..)]
    cases u.ret
    · rfl
    · simp [nodesFrom_eq]

theorem bySums_filter {f args} : ∀ l, bySumsA E args (l.filter (·.name == f)) = bySums E f args l
  | [] => rfl
  | u :: r => by
    funext s
    cases c : u.name == f <;> simp only [List.filter, c, bySums, bySumsA, bySumA_eq, cond_true, cond_false, bySums_filter r] <;> rfl

theorem prepare_filter {f args} : ∀ l, prepare E f args (l.filter (·.name == f)) = prepare E f args l
  | [] => rfl
  | u :: r => by
    funext s
    cases c : u.name == f <;> simp only [List.filter, c, prepare, cond_true, cond_false, prepare_filter r]

theorem call_sums {f l} (e : target E f = .sums l) (n args) : call E (n + 1) f args = bySumsA E args l := by
  unfold target at e
  cases k : E.sums.any (·.name == f) <;> simp only [k, cond_true, cond_false] at e
  · split at e <;> cases e
  · cases e; simp only [call, k, cond_true, bySums_filter]

theorem call_body {f} {F : Func} {rules} (e : ∃ k, target E f = .body F rules k) (n : Nat) (args : List V) :
    call E (n + 1) f args = (do let y ← entering E f F rules args; let r ← stmt E n F.body; backTo E y.2 args y.1 r) := by
  obtain ⟨_, e⟩ := e
  unfold target at e
  cases k : E.sums.any (·.name == f) <;> simp only [k, cond_true, cond_false] at e
  · split at e <;> cases e
    rename_i q
    simp only [call, k, cond_false, q, entering, prepare_filter, backTo, bind_assoc, pure_bind]
    rfl
  · cases e

theorem Finds.sums (T : Finds E tg) {f l} (q : tg f = .sums l) : target E f = .sums l := by
  rcases T f with z | ⟨n, z⟩ <;> rw [q] at z
  · cases z
  · cases w : target E f <;> rw [w] at z <;> cases z; rfl
theorem Finds.body (T : Finds E tg) {f F l n} (q : tg f = .body F l n) : ∃ n, target E f = .body F l n := by
  rcases T f with z | ⟨n, z⟩ <;> rw [q] at z
  · cases z
  · cases w : target E f <;> rw [w] at z <;> cases z; exact ⟨_, rfl⟩

theorem calling_ends (T : Finds E tg) {f args K s c} (e : calling E tg f args K s = some c) (h : Ends E fin c) : Goes E fin (fun n => do pure (.v (← call E n f args))) K s := by
  unfold calling at e
  split at e
  · rename_i l q
    exact (given_ends e h).succ fun n => by rw [call_sums (T.sums q)]
  · rename_i F rules _ q
    split at e <;> cases e
    rename_i y t ey
    refine Goes.succ (.after (g := fun n y => Ctl.run E n (.st F.body) >>= Fr.run E n (.back y.2 args y.1)) (.const ey) h.push) fun n => ?_
    simp only [call_body (T.body q), bind_assoc, pure_bind, Ctl.run, Fr.run]
  · cases e

theorem split_ends {c a b K s} {x : Nat → SM R} (h : Goes E fin x (.first c b s.kept :: K) { s with nz := c :: s.nz }) (e : x = a) :
    Goes E fin (fun n => fork c (a n) (Ctl.run E n b)) K s := by
  subst e
  refine h.push.of fun n => ?_
  simp only [fork, branch, bind, StateT.bind, Option.bind]
  cases x n { s with nz := c :: s.nz } with
  | none => rfl
  | some y =>
    simp only [Fr.run, bind, StateT.bind, Option.bind, Kept.on, S.kept]
    cases Ctl.run E n b _ <;> rfl

theorem testing_ends (hL : E.path.length ≤ L) {x a b K s c} (e : testing E L x a b K s = some c) (h : Ends E fin c) :
    Goes E fin (fun n => iteRun E x (Ctl.run E n a) (Ctl.run E n b)) K s := by
  unfold testing at e
  have same {r t} (k : condAt E x s = some (r, t)) : t = s := by
    simp only [condAt, Option.map_eq_some_iff, Prod.mk.injEq] at k; obtain ⟨_, -, -, k⟩ := k; exact k.symm
  split at e
  · rename_i q t k
    cases e; cases same k
    cases q <;> exact Goes.of h fun n => bind_eq k
  · rename_i v neg t k
    cases same k
    cases l : Nat.ble L s.tests.length <;> rw [l] at e <;> cases e
    have p : E.path[s.tests.length]? = none := List.getElem?_eq_none (Nat.le_trans hL (Nat.ble_eq ▸ l))
    cases neg <;> exact (split_ends h rfl).of fun n => by rw [iteRun, bind_eq k]; dsimp only; rw [bind_eq (x := peek _) rfl, p]; rfl
  · cases e

theorem branch_map {α : Type} (f : α → R) (j : α → α → BM α) {c} (hj : ∀ x y, joinR c (f x) (f y) = do pure (f (← j x y))) (a b : SM α) :
    (do pure (f (← branch c a b j)) : SM R) = fork c (do pure (f (← a))) (do pure (f (← b))) := by
  funext s
  simp only [fork, branch, bind, StateT.bind, pure, StateT.pure]
  cases a _ with
  | none => rfl
  | some x =>
    simp only [Option.bind]
    cases b _ with
    | none => rfl
    | some y =>
      simp only [hj, bind, StateT.bind, pure, StateT.pure, Option.bind]
      cases j _ _ _ with
      | none => rfl
      | some z => dsimp only; cases merge _ _ _ _ <;> rfl

theorem branch_v (c a b) : (do pure (.v (← branch c a b (mergeE c))) : SM R) = fork c (do pure (.v (← a))) (do pure (.v (← b))) := branch_map .v _ (fun _ _ => rfl) a b
theorem branch_o (c a b) : (do pure (.o (← branch c a b (joinOut c))) : SM R) = fork c (do pure (.o (← a))) (do pure (.o (← b))) := branch_map .o _ (fun _ _ => rfl) a b

theorem loop_succ (n body next) : (do pure (R.o (← loop E (n + 1) body next)) : SM R) = Ctl.run E n (.st body) >>= Fr.run E n (.loopB body next) := by
  simp only [loop, Ctl.run, bind_assoc, pure_bind]
  congr 1; funext o
  rcases o with live | v
  · cases live <;> simp only [Fr.run, branch_o, bind_assoc, pure_bind]
    rename_i v; cases v == 0 <;> simp only [cond_true, cond_false, bind_assoc, pure_bind]
  · simp only [Fr.run, pure_bind]

theorem loop_ends {body next K s} (h : Ends E fin ⟨.st body, .loopB body next :: K, s⟩) : Goes E fin (fun n => do pure (.o (← loop E n body next))) K s :=
  Goes.succ (Goes.push h) fun n => by rw [loop_succ]

theorem ite_v (n c a b) : Ctl.run E (n + 1) (.ev (.ite c a b)) = Ctl.run E n (.ev c) >>= Fr.run E n (.iteE a b) := by
  simp only [Ctl.run, expr, Fr.run, iteRun, bind_assoc, pure_bind]
  congr 1; funext x; congr 1; funext y
  rcases y with (_ | _) | ⟨v, neg⟩ <;> try rfl
  simp only [bind_assoc]
  congr 1; funext z
  rcases z with _ | nz
  · cases neg <;> exact branch_v ..
  · simp only [bind_assoc]; cases (nz != neg) <;> rfl

theorem ite_o (n c a b) : Ctl.run E (n + 1) (.st (.ite c a b)) = Ctl.run E n (.ev c) >>= Fr.run E n (.iteS a b) := by
  simp only [Ctl.run, stmt, Fr.run, iteRun, bind_assoc, pure_bind]
  congr 1; funext x; congr 1; funext y
  rcases y with (_ | _) | ⟨v, neg⟩ <;> try rfl
  simp only [bind_assoc]
  congr 1; funext z
  rcases z with _ | nz
  · cases neg <;> exact branch_o ..
  · simp only [bind_assoc]; cases (nz != neg) <;> rfl

theorem both_succ (n a b) : (do pure (R.o (← both E (n + 1) a b)) : SM R) = Ctl.run E n (.st a) >>= Fr.run E n (.both b) := by
  simp only [both, Ctl.run, bind_assoc, pure_bind]
  congr 1; funext o
  cases o <;> simp only [Fr.run, pure_bind]

theorem both_ends {a b K s} (h : Ends E fin ⟨.st a, .both b :: K, s⟩) : Goes E fin (fun n => do pure (.o (← both E n a b))) K s :=
  Goes.succ (Goes.push h) fun n => by rw [both_succ]

/-! ## Code as functions -/

/-- What x hands on, y gives from some bound on. -/
structure Hands {α : Type} (x : Run α) (y : Nat → SM α) : Prop where
  out : ∀ {s k c}, x s k = some c → ∃ a t, Lim y s a t ∧ k a t = some c
/-- x begins c. -/
structure Begins (E : Env) (x : Into) (c : Ctl) : Prop where
  out : ∀ {fin K s d}, x K s = some d → Ends E fin d → Ends E fin ⟨c, K, s⟩

instance {α : Type} {x : Run α} {y} : CoeFun (Hands x y) fun _ => ∀ {s k c}, x s k = some c → ∃ a t, Lim y s a t ∧ k a t = some c := ⟨Hands.out⟩
instance {x c} : CoeFun (Begins E x c) fun _ => ∀ {fin K s d}, x K s = some d → Ends E fin d → Ends E fin ⟨c, K, s⟩ := ⟨Begins.out⟩
theorem Begins.never {c} : Begins E (fun _ _ => none) c := ⟨nofun⟩

structure Box.Ok (E : Env) (x : Box) (c : Code) : Prop where
  v : Hands x.v (expr E · c)
  l : Hands x.l (exprs E · c)
  o : Hands x.o (stmt E · c)
  pre : ∀ {y b}, Hands y (stmt E · b) → Hands (x.pre y) (stmt E · (.seq c b))
  e : Begins E x.e (.ev c)
  m : Begins E x.m (.st c)
  mpre : ∀ {y b}, Begins E y (.st b) → Begins E (x.mpre b y) (.st (.seq c b))

theorem orElse_some {x y c} (e : orElse x y = some c) : x = some c ∨ y () = some c := by
  cases x
  · exact .inr e
  · exact .inl e

theorem thru_some {α : Type} {x : SM α} {s k c} (e : thru x s k = some c) : ∃ a t, x s = some (a, t) ∧ k a t = some c := by
  unfold thru at e
  split at e
  · exact ⟨_, _, ‹_›, e⟩
  · cases e

namespace Hands
variable {α β : Type}
theorem never {y : Nat → SM α} : Hands never y := ⟨nofun⟩
theorem thru {x : SM α} : Hands (thru x) fun _ => x := ⟨fun e => let ⟨a, t, p, q⟩ := thru_some e; ⟨a, t, .const p, q⟩⟩
theorem pure {a : α} : Hands (fun s k => k a s) fun _ => pure a := ⟨fun e => ⟨_, _, .const rfl, e⟩⟩
theorem bind {x : Run α} {y} {f : α → Run β} {g : Nat → α → SM β} (h : Hands x y) (k : ∀ a, Hands (f a) (g · a)) :
    Hands (fun s k => x s fun a t => f a t k) fun n => y n >>= g n := ⟨fun e =>
  let ⟨a, _, p, e⟩ := h e; let ⟨b, u, q, e⟩ := k a e; ⟨b, u, p.bind q, e⟩⟩
theorem succ {x : Run α} {y z : Nat → SM α} (h : Hands x z) (e : ∀ n, y (n + 1) = z n) : Hands x y := ⟨fun q =>
  let ⟨a, t, p, q⟩ := h q; ⟨a, t, .succ (p.of fun n => by rw [e]), q⟩⟩
/-- A shorter way to what a step gives -/
theorem short {x : Run α} {y : SM α} (h : ∀ s k c, x s k = some c → Sym.thru y s k = some c) : Hands x fun _ => y := ⟨fun e => thru.out (h _ _ _ e)⟩
end Hands

theorem getter_eq : ∀ n k t, 0 < k → k ≤ n → (getter n k).run t = t.getC k
  | 0, _, _, _, _ => by omega
  | n + 1, k, t, a, b => by
    unfold getter
    cases p : Nat.beq k 1 <;> cases q : Nat.beq (Nat.land k 1) 0 <;> cases t <;> simp only [cond_true, cond_false, Trie.getC, p, q]
    all_goals
      have := Nat.ne_of_beq_eq_false p
      exact getter_eq n _ _ (show 0 < k / 2 by omega) (show k / 2 ≤ n by omega)

theorem setter_eq : ∀ n k x t, (setter n k).run x t = t.setC (some x) k
  | 0, _, _, _ => by simp only [setter, Trie.setR_eq]
  | n + 1, k, x, t => by
    unfold setter
    cases p : Nat.beq k 1 <;> cases q : Nat.beq (Nat.land k 1) 0 <;> cases t <;> simp only [cond_true, cond_false, Trie.setC, p, q, Trie.setR_eq, setter_eq n]
    all_goals
      cases Nat.eq_of_beq_eq_true p; rfl

theorem room_le (t : Ty) : room t ≤ 2 ^ t.bits := by
  unfold room; cases t.signed
  · exact Nat.le_refl _
  · exact Nat.div_le_self ..

theorem val_room {t : Ty} {a} (h : a < room t) : t.val a = a := by
  unfold room at h; unfold Ty.val
  cases s : t.signed <;> simp only [s, cond_true, cond_false, Bool.false_eq_true, false_and, if_false, true_and] at h ⊢
  have h : a < 2 ^ t.bits / 2 := h
  rw [if_neg (by omega)]

theorem pat_lt {t : Ty} {a : Nat} (h : a < 2 ^ t.bits) : t.pat a = a := by
  unfold Ty.pat
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]; rfl

theorem fit_room {t : Ty} {a : Nat} (h : a < room t) : t.fit a = some a := by
  have p := pat_lt (Nat.lt_of_lt_of_le h (room_le t))
  simp only [Ty.fit, p, val_room h, or_true, if_true]

theorem opOf_eq (o t a b) : (opOf o t).run a b = o.eval t a b := by
  have both (f : Nat) (h : a < room t → b < room t → o.eval t a b = some f) :
      (bif Nat.blt a (room t) then bif Nat.blt b (room t) then some f else o.eval t a b else o.eval t a b) = o.eval t a b := by
    simp only [cond_eq_ite, Nat.blt_eq]; split
    · split
      · exact (h ‹_› ‹_›).symm
      · rfl
    · rfl
  cases o <;> simp only [opOf]
  case lt | le | gt | ge => refine both _ fun p q => ?_; simp only [Edge.Op.eval, val_room p, val_room q, cond_eq_ite, Nat.blt_eq, Nat.ble_eq]; split <;> simp <;> omega
  case and | or | xor => rfl
  case eq | ne => simp only [Edge.Op.eval, cond_eq_ite, Nat.beq_eq]; split <;> simp [*, bne, beq_eq_false_iff_ne.2]
  all_goals simp only [cond_eq_ite, Nat.blt_eq, Nat.ble_eq, Bool.and_eq_true, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; split <;> try rfl
  case add h => simp only [Edge.Op.eval, val_room (show a < room t by omega), val_room (show b < room t by omega)]; exact (fit_room h).symm
  case sub h =>
    simp only [Edge.Op.eval, val_room h.2, val_room (show b < room t by omega)]
    rw [← Int.natCast_sub h.1]; exact (fit_room (by omega)).symm
  case mul h =>
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add] at h
    simp only [Edge.Op.eval, val_room (show a < room t by omega), val_room (show b < room t by omega)]
    rw [← Int.natCast_mul]; exact (fit_room (by omega)).symm
  case div h =>
    simp only [Edge.Op.eval, val_room (show a < room t by omega), val_room (show b < room t by omega), if_neg (show b ≠ 0 by omega)]
    exact (fit_room (Nat.lt_of_le_of_lt (Nat.div_le_self a b) (show a < room t by omega))).symm
  case mod h =>
    simp only [Edge.Op.eval, val_room (show a < room t by omega), val_room (show b < room t by omega), if_neg (show b ≠ 0 by omega)]
    rw [show (a : Int).tdiv b = (a / b : Nat) from rfl, fit_room (Nat.lt_of_le_of_lt (Nat.div_le_self a b) (show a < room t by omega)), show (a : Int).tmod b = (a % b : Nat) from rfl,
      pat_lt (Nat.lt_of_le_of_lt (Nat.mod_le a b) (Nat.lt_of_lt_of_le (by omega) (room_le t)))]; rfl
  case shl.isTrue h =>
    split
    · rename_i q
      have e : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
      rw [e] at q ⊢
      have := Nat.le_mul_of_pos_right a (Nat.two_pow_pos b)
      simp only [Edge.Op.eval, val_room (show a < room t by omega)]
      rw [if_pos ⟨h, .inr (by omega)⟩, show (a : Int) * 2 ^ b = (a * 2 ^ b : Nat) by simp]; exact (fit_room q).symm
    · rfl
  case shl.isFalse h => simp only [Edge.Op.eval]; rw [if_neg fun c => h c.1]
  case shr h =>
    simp only [Edge.Op.eval, val_room h.2, if_pos h.1]
    rw [show (a : Int) >>> b = (a >>> b : Nat) from rfl, pat_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le a b) (Nat.lt_of_lt_of_le h.2 (room_le t)))]; rfl

theorem living_some {s r k c} (e : living E s r k = some c) : ∃ o, objOf E s r = some o ∧ k o = some c := by
  unfold living at e
  split at e <;> split at e <;> try cases e
  · exact ⟨_, ‹_›, e⟩
  · rename_i o q
    simp only [cond_eq_ite] at e
    split at e <;> try cases e
    split at e <;> try cases e
    exact ⟨o, by simp [objOf, *], e⟩

theorem bif_some {α : Type} {b : Bool} {x : Option α} {c} (e : (bif b then x else none) = some c) : b = true ∧ x = some c := by
  cases b
  · cases e
  · exact ⟨rfl, e⟩

theorem getK_ok (x : Nat) : Hands (fun s k => getK E ((getter (Nat.succ x) (Nat.succ x)).run s.vars) s k) (expr E · (.get x)) := by
  refine Hands.succ (.short (y := do let v ← some? (← peek fun s => (s.vars.get x).bind (near E s)); need (alive E · v); pure v) fun s k c e => ?_) fun _ => rfl
  rw [getter_eq _ _ _ (Nat.succ_pos x) (Nat.le_refl _), ← Trie.getR_eq] at e
  change getK E (s.vars.get x) s k = _ at e
  unfold thru
  rw [bind_eq (x := peek _) rfl]
  unfold getK at e
  split at e <;> rename_i q <;> rw [q]
  · exact e
  · exact e
  · obtain ⟨o, p, e⟩ := living_some e
    dsimp only [Option.bind, near]
    rw [bind_eq (x := some? _) rfl, bind_eq (a := ()) (t := s) (by simp only [need, alive, p]; rfl)]
    exact e
  · exact e
  · cases e

theorem setK_ok (x v) : Hands (setK x (setter (Nat.succ x) (Nat.succ x)).run v) (fun _ => do setVar x v; pure v) := .short fun s k c e => by
  unfold setK at e
  rw [setter_eq, ← Trie.setR_eq] at e
  cases q : Nat.blt x s.nvars <;> rw [q] at e
  · cases e
  · unfold thru; rw [bind_eq (by simp only [setVar, q]; rfl)]; exact e

theorem binK_ok (o t x y) : Hands (binK (opOf o t).run o t x y) fun _ => lift (bin ·.nz o t x y) := .short fun s k c e => by
  unfold binK at e
  split at e
  · rw [opOf_eq] at e
    split at e
    · rename_i q; simp only [thru, lift, bin, q]; exact e
    · cases e
  · exact e

theorem castK_ok (a t x) : Hands (castK (min (room a) (Nat.pow 2 t.bits)) a t x) fun _ => lift fun _ => cast a t x := .short fun s k c e => by
  unfold castK at e
  split at e
  · simp only [cond_eq_ite, Nat.blt_eq, Nat.lt_min] at e
    split at e
    · rename_i n q; simp only [thru, lift, cast, val_room q.1, pat_lt q.2]; exact e
    · exact e
  · exact e

theorem stepK_ok (z t p i) : Hands (stepK E z (room t) t p i) fun _ => doStep E (.ofNat z) t p i := .short fun s k c e => by
  unfold stepK at e
  split at e
  · rename_i r lo hi off ex n
    cases q : Nat.blt n (room t) <;> simp only [q, cond_true, cond_false] at e
    · exact e
    · obtain ⟨w1, e⟩ := bif_some e
      obtain ⟨w2, e⟩ := bif_some e
      obtain ⟨o, w, e⟩ := living_some e
      simp only [Nat.blt_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq] at q w1 w2
      · have v : (off : Int) + Int.ofNat z * t.val n = (off + z * n : Nat) := by rw [val_room q]; simp
        unfold thru doStep
        rw [bind_eq (a := ()) (t := s) (by simp only [need, alive, w]; rfl)]
        simp only [faulty, step, v]
        rw [decide_eq_true (show (lo : Int) ≤ (off + z * n : Nat) ∧ ((off + z * n : Nat) : Int) ≤ hi by omega)]
        exact e
  · exact e

theorem wordK_ok {r lo hi off ex} (h : rawLoad E 8 (.ptr r lo hi off ex) = none) (s k c) (e : wordK E r lo hi off ex s k = some c) : thru (doLoad E 8 (.ptr r lo hi off ex)) s k = some c := by
  obtain ⟨o, q, e⟩ := living_some e
  cases w : Nat.beq o.ew 8 <;> rw [w] at e
  · exact e
  have w := Nat.eq_of_beq_eq_true w
  obtain ⟨z1, e⟩ := bif_some e
  obtain ⟨z2, e⟩ := bif_some e
  obtain ⟨z3, e⟩ := bif_some e
  obtain ⟨z4, e⟩ := bif_some e
  split at e
  case h_2 => cases e
  rename_i a g
  have p : partLoad E s 8 (.ptr r lo hi off ex) = none := by simp [partLoad, q, w, guard]
  have f : fits o lo hi off 8 = true := by simp only [fits, w, Bool.and_eq_true]; exact ⟨⟨⟨⟨rfl, z1⟩, z2⟩, z3⟩, z4⟩
  unfold thru doLoad
  simp only [h]
  rw [bind_eq (x := peek _) rfl, p]
  dsimp only
  rw [bind_eq (a := .ptr r lo hi off ex) (t := s) rfl]
  have g : o.cells.get (off / 8) = some a := g
  simp only [lift, load, q, bind, StateT.bind, some?, Option.map, Option.bind, f, g, check, cond_true]
  exact e

theorem loadK_ok (p) : Hands (loadK E p) fun _ => doLoad E 8 p := .short fun s k c e => by
  unfold loadK at e
  split at e
  · exact wordK_ok rfl s k c e
  · rename_i g _ _ _ _
    cases q : E.raw.get g <;> rw [q] at e
    · exact wordK_ok (by simp only [rawLoad, q]; rfl) s k c e
    · exact e
  · exact e

theorem halfK_ok (p) : Hands (halfK E p) fun _ => doLoad E 4 p := .short fun s k c e => by
  unfold halfK at e
  split at e
  case h_2 => exact e
  rename_i j st lo hi off ex
  obtain ⟨o, q, e⟩ := living_some e
  generalize z : (_ && _) = b at e
  cases b
  · exact e
  simp only [cond_true] at e
  split at e
  case h_2 => exact e
  rename_i w _ _ g
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.add_eq] at z
  obtain ⟨⟨⟨⟨z0, z1⟩, z2⟩, z3⟩, z4⟩ := z
  have z1 : off % 4 = 0 := z1
  have g : o.cells.get (off / 8) = _ := g
  have p : partLoad E s 4 (.ptr (.obj j st) lo hi off ex) = some (do let w ← op (.ext (8 * (off % 8)) 32) (.c w) (cst 0); pure (mk w (256 ^ 4 - 1))) := by
    simp [partLoad, q, z0, z1, z2, z3, z4, g, guard]
  unfold thru doLoad
  simp only [rawLoad]
  rw [bind_eq (x := peek _) rfl, p]
  refine Eq.trans ?_ e
  show k (.k (W.ext w (8 * (off % 8)) 32).toNat) s = _
  congr 2
  have := Nat.and_two_pow_sub_one_eq_mod (w.toNat >>> (8 * (off % 8))) 32
  rw [W.ext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact this.symm

theorem narrowK_ok (p n) : Hands (narrowK E p n) fun _ => doNarrow E p n := .short fun s k c e => by
  unfold narrowK at e
  split at e
  case h_2 => exact e
  obtain ⟨a, e⟩ := bif_some e
  obtain ⟨b, e⟩ := bif_some e
  obtain ⟨o, q, e⟩ := living_some e
  unfold thru doNarrow
  rw [bind_eq (a := ()) (t := s) (by simp only [need, alive, q]; rfl)]
  have b : Nat.ble (_ + _) _ = true := b
  simp only [narrow, a, b]
  exact e

theorem argK_some {v s k c} (e : argK E v s k = some c) : alive E s v = true ∧ k () = some c := by
  unfold argK at e
  split at e
  · exact ⟨rfl, e⟩
  · obtain ⟨o, q, e⟩ := living_some e; exact ⟨by simp only [alive, q]; rfl, e⟩
  · exact bif_some e

theorem varsOf_eq (l) : varsOf l = Trie.ofList l := by unfold varsOf; split <;> rfl

theorem plainCall_ok {f} {F : Func} {body l} (h : Hands body (stmt E · F.body)) (p : Nat.ble F.params F.vars = true) :
    Hands (plainCall F body l) (fun n => do let y ← entering E f F [] l; let r ← stmt E n F.body; backTo E y.2 l y.1 r) := by
  refine ⟨fun {s k c} e => ?_⟩
  obtain ⟨a, e⟩ := bif_some e
  obtain ⟨r, t, q, e⟩ := h e
  obtain ⟨b, e⟩ := bif_some e
  have w : entering E f F [] l s = some (([], s.vars, s.nvars, s.top), { s with vars := varsOf l, nvars := F.vars }) := by
    simp only [entering, prepare, pure_bind, varsOf_eq]; rw [bind_eq (by simp only [enter, a, p]; rfl)]; rfl
  have z : leave (s.vars, s.nvars, s.top) t = some ((), { t with vars := s.vars, nvars := s.nvars, top := s.top }) := by simp only [leave, b]; rfl
  cases r with
  | ret v => exact ⟨_, _, (Lim.const w).bind (q.bind (.const ((bind_eq z).trans rfl))), e⟩
  | next live =>
    obtain ⟨d, e⟩ := bif_some e
    exact ⟨_, _, (Lim.const w).bind (q.bind (.const ((bind_eq z).trans (by simp only [d]; rfl)))), e⟩

theorem Hands.withNum {c n} {x : Run V} {f : V → V → Run V} {g : V → V → SM V} (h : Hands x (expr E · c)) (k : ∀ a, Hands (f a (.k n)) fun _ => g a (.k n)) :
    Hands (fun s k => x s fun a t => f a (.k n) t k) (fun m => do let a ← expr E m c; let b ← expr E m (.num n); g a b) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨a, t, p, e⟩ := h e
  obtain ⟨b, u, q, e⟩ := k a e
  exact ⟨b, u, p.bind (Lim.bind (x := (expr E · (.num n))) (.succ (.const rfl)) q), e⟩

theorem putK_ok {n j st lo hi off ex a v} (h : ∀ b, num v b = some (a, b)) (s k c) (e : putK E n j st lo hi off a v s k = some c) :
    thru (doStore E n (.ptr (.obj j st) lo hi off ex) v) s k = some c := by
  obtain ⟨o, q, e⟩ := living_some e
  obtain ⟨z1, e⟩ := bif_some e
  obtain ⟨z2, e⟩ := bif_some e
  obtain ⟨z3, e⟩ := bif_some e
  obtain ⟨z4, e⟩ := bif_some e
  obtain ⟨z5, e⟩ := bif_some e
  obtain ⟨z6, e⟩ := bif_some e
  obtain ⟨z7, e⟩ := bif_some e
  have z : (_ ∧ fits o lo hi off n = true) ∧ _ := ⟨⟨z1, by simp only [fits, Bool.and_eq_true]; exact ⟨⟨⟨⟨z2, z3⟩, z4⟩, z5⟩, z6⟩⟩, z7⟩
  obtain ⟨_, t, w, e⟩ : ∃ u t, wrote E j o (o.cells.set (Nat.div off n) a) s = some (u, t) ∧ k v t = some c := by
    cases y : E.over <;> rw [y] at e
    · exact ⟨(), _, by simp only [wrote, y, Bool.false_and, cond_false], e⟩
    · exact thru_some e
  unfold thru doStore
  rw [bind_eq (a := .ptr (.obj j st) lo hi off ex) (t := s) rfl, bind_eq (a := ()) (t := t)]
  · exact e
  · unfold commit
    rw [bind_eq (a := (j, o, o.cells.set (off / n) a)) (t := s)]
    · exact w
    · have z1 : Nat.blt a.most (256 ^ n) = true := z.1.1
      simp only [lift, store, bind, StateT.bind, h, Option.bind, check, z1, q, some?, z.1.2, z.2, Option.map, Bool.and_self, cond_true]; rfl

theorem storeK_ok (n p v) : Hands (storeK E n p v) fun _ => doStore E n p v := .short fun s k c e => by
  unfold storeK at e
  split at e
  · rename_i x
    cases q : Nat.ble x top <;> rw [q] at e
    · cases e
    · exact putK_ok (fun b => by simp only [num, q]; rfl) s k c e
  · exact putK_ok (fun _ => rfl) s k c e
  · exact e

theorem knownK_some {x s a b o c} (e : knownK E x s a b o = some c) :
    condAt E x s = some (.inl true, s) ∧ a () = some c ∨ condAt E x s = some (.inl false, s) ∧ b () = some c ∨ o () = some c := by
  have same {r t} (k : condAt E x s = some (r, t)) : t = s := by
    simp only [condAt, Option.map_eq_some_iff, Prod.mk.injEq] at k; obtain ⟨_, -, -, k⟩ := k; exact k.symm
  unfold knownK at e
  split at e
  · rename_i n
    cases n
    · exact .inr (.inl ⟨rfl, e⟩)
    · exact .inl ⟨rfl, e⟩
  · split at e
    · rename_i q; cases same q; exact .inl ⟨q, e⟩
    · rename_i q; cases same q; exact .inr (.inl ⟨q, e⟩)
    · exact .inr (.inr e)

theorem Hands.known {α : Type} {w : Run V} {x y : Run α} {p q r : Nat → SM α} {c} (hw : Hands w (expr E · c)) (hx : Hands x p) (hy : Hands y q)
    (h : ∀ n z s t, expr E n c s = some (z, t) → (condAt E z t = some (.inl true, t) → r (n + 1) s = p n t) ∧ (condAt E z t = some (.inl false, t) → r (n + 1) s = q n t)) :
    Hands (fun s k => w s fun z t => knownK E z t (fun _ => x t k) (fun _ => y t k) fun _ => none) r := by
  refine ⟨fun e => ?_⟩
  obtain ⟨z, t, ⟨i, a⟩, e⟩ := hw e
  rcases knownK_some e with ⟨b, e⟩ | ⟨b, e⟩ | e
  · obtain ⟨v, u, ⟨j, d⟩, e⟩ := hx e; exact ⟨v, u, .succ ⟨max i j, fun n l => ((h n _ _ _ (a n (by omega))).1 b).trans (d n (by omega))⟩, e⟩
  · obtain ⟨v, u, ⟨j, d⟩, e⟩ := hy e; exact ⟨v, u, .succ ⟨max i j, fun n l => ((h n _ _ _ (a n (by omega))).2 b).trans (d n (by omega))⟩, e⟩
  · cases e

theorem known_v (c a b n z s t) (e : expr E n c s = some (z, t)) : (condAt E z t = some (.inl true, t) → expr E (n + 1) (.ite c a b) s = expr E n a t) ∧
    (condAt E z t = some (.inl false, t) → expr E (n + 1) (.ite c a b) s = expr E n b t) := by
  constructor <;> intro k <;> rw [expr, bind_eq e, bind_eq k]
theorem known_o (c a b n z s t) (e : expr E n c s = some (z, t)) : (condAt E z t = some (.inl true, t) → stmt E (n + 1) (.ite c a b) s = stmt E n a t) ∧
    (condAt E z t = some (.inl false, t) → stmt E (n + 1) (.ite c a b) s = stmt E n b t) := by
  constructor <;> intro k <;> rw [stmt, bind_eq e, bind_eq k]

theorem plainPre_ok {o c y b} (h : Hands o (stmt E · c)) (q : ∀ n, stmt E (n + 1) (.seq c b) = both E n c b) (k : Hands y (stmt E · b)) : Hands (plainPre o y) (stmt E · (.seq c b)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨r, t, a, e⟩ := h e
  unfold onTo at e
  split at e
  · exact ⟨_, t, .succ (.of (.succ (a.bind (.const rfl))) fun n => by rw [q]), e⟩
  · rename_i v
    cases z : v == 0 <;> rw [z] at e
    · obtain ⟨r, u, d, e⟩ := k e
      exact ⟨r, u, .succ (.of (.succ (a.bind (f := fun n => fun | .ret v => pure (.ret v) | .next live => rest E n live b) (.succ (d.of fun n => by simp only [rest, z, cond_false])))) fun n => by rw [q]), e⟩
    · exact ⟨_, t, .succ (.of (.succ (a.bind (f := fun n => fun | .ret v => pure (.ret v) | .next live => rest E n live b) (.succ (Lim.of (.const (y := pure _) rfl) fun n => by simp only [rest, z, cond_true]; rfl)))) fun n => by rw [q]), e⟩
  · cases e

theorem stmt_ends {c K s r t} (q : Lim (stmt E · c) s r t) (h : EndsK E fin K (.o r) t) : Ends E fin ⟨.st c, K, s⟩ := .after (g := fun _ a => pure (.o a)) q (Goes.give.2 h)

theorem plainM_ok {ok o m c y b} (h : Hands o (stmt E · c)) (hm : Begins E m (.st c)) (q : ∀ n, stmt E (n + 1) (.seq c b) = both E n c b) (k : Begins E y (.st b)) :
    Begins E (plainM ok o m b y) (.st (.seq c b)) := by
  refine ⟨fun {fin K s d} e z => ?_⟩
  refine (both_ends (a := c) (b := b) (K := K) (s := s) ?_).succ fun n => by simp only [Ctl.run, q]
  cases ok
  · exact hm e z
  simp only [plainM, cond_true] at e
  rcases orElse_some e with e | e
  · obtain ⟨r, t, a, e⟩ := h e
    refine stmt_ends a ?_
    unfold onTo at e
    split at e
    · cases e; exact Goes.frame z
    · rename_i v
      cases w : v == 0 <;> simp only [w, cond_true, cond_false] at e
      · exact Goes.frame (Goes.succ (y := (Ctl.run E · (.st b))) ((orElse_some e).elim (fun e => k e z) fun e => by cases e; exact z)
          fun n => by simp only [Fr.run, rest, w, cond_false, Ctl.run])
      · cases e; exact Goes.frame (Goes.succ z fun n => by simp only [Fr.run, rest, w, cond_true, pure_bind, Ctl.run])
    · cases e; exact Goes.give.1 z
  · exact hm e z

theorem tried_ok {α : Type} {ok} {f : α → R} {x y slow c} (h : Hands x y) (q : ∀ n, Ctl.run E n c = do pure (f (← y n))) (k : Begins E slow c) : Begins E (tried ok f x slow) c := by
  refine ⟨fun e z => ?_⟩
  cases ok
  · exact k e z
  simp only [tried, cond_true] at e
  rcases orElse_some e with e | e
  · obtain ⟨a, t, p, e⟩ := h e
    cases e
    exact (Goes.after (g := fun _ a => pure (f a)) p z).of fun n => by rw [q]
  · exact k e z

theorem ofStmt_ok {ok v o e m c} (hv : Hands v (expr E · c)) (ho : Hands o (stmt E · c)) (he : Begins E e (.ev c)) (hm : Begins E m (.st c))
    (q : ∀ b n, stmt E (n + 1) (.seq c b) = both E n c b) : (ofStmt ok v o e m).Ok E c :=
  ⟨hv, .never, ho, plainPre_ok ho (q _), he, hm, plainM_ok ho hm (q _)⟩

theorem ofExpr_ok {ok v slow c} (hv : Hands v (expr E · c)) (hs : Begins E slow (.ev c)) (p : ∀ n, stmt E (n + 1) c = do let _ ← expr E n c; pure (.next (cst 1)))
    (q : ∀ b n, stmt E (n + 1) (.seq c b) = both E n c b) : (ofExpr ok v slow).Ok E c :=
  have ho := (hv.bind (f := fun _ t k => k (Out.next (cst 1)) t) fun _ => .pure).succ p
  ofStmt_ok hv ho (tried_ok hv (fun _ => rfl) hs) (tried_ok ho (fun _ => rfl) ⟨fun e z =>
    Goes.succ (Goes.push (hs e z)) fun n => by simp only [Ctl.run, p, Fr.run, bind_assoc, pure_bind]⟩) q

theorem ofOps_ok {ok v c a} {x : Box} (hv : Hands v (expr E · c)) (ha : x.Ok E a) (r : ∀ n, expr E (n + 1) c = opsRun E n c (a :: (operands c).tail) [])
    (p : ∀ n, stmt E (n + 1) c = do let _ ← expr E n c; pure (.next (cst 1))) (q : ∀ b n, stmt E (n + 1) (.seq c b) = both E n c b) : (ofOps c ok v x).Ok E c :=
  ofExpr_ok hv ⟨fun e z => Goes.succ (Goes.push (ha.e e z)) fun n => by simp only [Ctl.run, r, Fr.run, opsRun, bind_assoc, pure_bind]⟩ p q

theorem iteInto_ok {w : Box} {c f a b ca cb top} (hw : w.Ok E c) (ha : Begins E a ca) (hb : Begins E b cb)
    (q : ∀ n x, Fr.run E n f (.v x) = iteRun E x (Ctl.run E n ca) (Ctl.run E n cb)) (r : ∀ n, Ctl.run E (n + 1) top = Ctl.run E n (.ev c) >>= Fr.run E n f) :
    Begins E (iteInto E w f a b ca cb) top := by
  refine ⟨fun {fin K s d} e z => ?_⟩
  refine Goes.succ (Goes.push (x := (Ctl.run E · (.ev c))) (f := f) ?_) fun n => by rw [r]
  unfold iteInto at e
  cases o : w.ok <;> rw [o] at e
  · exact hw.e e z
  simp only [cond_true] at e
  rcases orElse_some e with e | e
  · obtain ⟨x, t, p, e⟩ := hw.v e
    refine .after (g := fun _ a => pure (.v a)) p ?_
    rcases knownK_some e with ⟨k, e⟩ | ⟨k, e⟩ | e
    · exact Goes.give.2 (Goes.frame (Goes.of (y := (Ctl.run E · ca)) ((orElse_some e).elim (fun e => ha e z) fun e => by cases e; exact z) fun n => by rw [q]; exact bind_eq k))
    · exact Goes.give.2 (Goes.frame (Goes.of (y := (Ctl.run E · cb)) ((orElse_some e).elim (fun e => hb e z) fun e => by cases e; exact z) fun n => by rw [q]; exact bind_eq k))
    · cases e; exact z
  · exact hw.e e z

theorem inScope_ok {α : Type} {x al n} {w : Box} {body : Run α} {y} (hw : w.Ok E n) (h : Hands body y) : Hands (inScope x al w body) (fun m => do
    match ← expr E m n with
    | .k k => do let t ← opened x al k; let r ← y m; pop t; pure r
    | _ => fail) := hw.v.bind fun z => by
  cases z <;> try exact .never
  exact Hands.thru.bind fun _ => h.bind fun _ => Hands.thru.bind fun _ => .pure

theorem args_ends (T : Finds E tg) {f args K s c} {l : Run (List V)} (hl : Hands l (exprs E · args)) (e : orElse (l s fun l t => calling E tg f l K t) (fun _ => some ⟨.as args, .callA f :: K, s⟩) = some c)
    (h : Ends E fin c) : Goes E fin (fun n => do let l ← exprs E n args; pure (.v (← call E n f l))) K s := by
  rcases orElse_some e with e | e
  · obtain ⟨l, t, q, e⟩ := hl e
    exact .after (g := fun n l => do pure (.v (← call E n f l))) q (calling_ends T e h)
  · cases e; exact (Goes.push h).of fun n => by simp only [Fr.run, Ctl.run, bind_assoc, pure_bind]

theorem call_fn (n f args) : expr E (n + 1) (.call (.fn f) args) = (do let _ ← expr E n (.fn f); let l ← exprs E n args; call E n f l) := by
  cases n with
  | zero => rfl
  | succ n => simp only [expr, pure_bind]

theorem farOf_none (h : (E.wins.isEmpty && E.tabs.isEmpty) = true) {n size t p i s a u} (e : (do let p ← expr E n p; let i ← expr E n i; doStep E size t p i : SM V) s = some (a, u)) :
    farOf E s p i = none := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  unfold farOf
  split
  · split
    · rename_i q
      obtain ⟨_, _, e, -⟩ := bind_ex e
      cases n with
      | zero => cases e
      | succ n => rw [expr, bind_eq (x := peek _) rfl, q] at e; simp [near, resolve, h.1, some?, bind, StateT.bind] at e
    · rfl
  · rfl
  · simp [h.2]
  · rfl

theorem turnsK_ok {x y body next} (hx : Hands x (stmt E · body)) (hy : Hands y (expr E · next)) : ∀ n, Hands (turnsK x y n) (loop E · body next)
  | 0 => .never
  | n + 1 => ⟨fun e => by
    obtain ⟨r, t, a, e⟩ := hx e
    split at e
    · exact ⟨_, t, .succ (a.bind (.const rfl)), e⟩
    · rename_i v
      cases z : v == 0 <;> rw [z] at e
      · obtain ⟨_, u, b, e⟩ := hy e
        obtain ⟨r, w, c, e⟩ := turnsK_ok hx hy n e
        exact ⟨r, w, .succ (a.bind ((b.bind (f := fun n _ => loop E n body next) c).of fun n => by simp only [z, cond_false])), e⟩
      · exact ⟨_, t, .succ (a.bind (Lim.of (.const (y := pure _) rfl) fun n => by simp only [z, cond_true])), e⟩
    · cases e⟩

theorem comp_ok (T : Finds E tg) {inl most} (I : ∀ f g, inl f = some g → ∀ l, Hands (g l) (call E · f l)) : ∀ c, (comp E tg inl most c).Ok E c := by
  have leaf {v c} (h : Hands v (expr E · c)) (p : ∀ n, stmt E (n + 1) c = do let _ ← expr E n c; pure (.next (cst 1))) (q : ∀ b n, stmt E (n + 1) (.seq c b) = both E n c b) :
      (leafOf v).Ok E c := ofExpr_ok h .never p q
  intro c
  induction c
  case unset | num | fn => exact leaf (Hands.pure.succ fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case glob g =>
    unfold comp
    split
    · rename_i q; exact leaf (Hands.pure.succ fun _ => by rw [expr, q]; rfl) (fun _ => rfl) fun _ _ => rfl
    · exact leaf .never (fun _ => rfl) fun _ _ => rfl
  case get x => exact leaf (getK_ok x) (fun _ => rfl) fun _ _ => rfl
  case set x a ia => exact ofOps_ok ((ia.v.bind (setK_ok x)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case bin o t a b ia ib =>
    unfold comp
    dsimp only
    split
    · split
      · split
        · rename_i r q
          rw [opOf_eq] at q
          refine leaf ⟨fun e => ⟨_, _, ⟨2, fun | n + 2, _ => ?_⟩, e⟩⟩ (fun _ => rfl) fun _ _ => rfl
          simp only [expr, pure_bind, lift, bin, q]; rfl
        · exact leaf .never (fun _ => rfl) fun _ _ => rfl
      · exact ofOps_ok ((ia.v.withNum fun x => binK_ok o t x _).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
    · exact ofOps_ok ((ia.v.bind fun x => ib.v.bind (binK_ok o t x)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case cast s t a ia => exact ofOps_ok ((ia.v.bind (castK_ok s t)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case step size t p i ia ib =>
    unfold comp
    cases w : E.wins.isEmpty && E.tabs.isEmpty
    · exact leaf .never (fun _ => rfl) fun _ _ => rfl
    have lim {s a u} (h : Lim (fun n => do let p ← expr E n p; let i ← expr E n i; doStep E size t p i) s a u) : Lim (expr E · (.step size t p i)) s a u :=
      have f := farOf_none w (h.choose_spec _ (Nat.le_refl _))
      .succ (h.of fun n => by rw [expr, bind_eq (x := peek _) rfl, f]; rfl)
    have all {ok v} (h : Hands v fun n => do let p ← expr E n p; let i ← expr E n i; doStep E size t p i) : (ofOps (.step size t p i) ok v (comp E tg inl most p)).Ok E (.step size t p i) := by
      refine ofExpr_ok ⟨fun e => (h.out e).imp fun _ => .imp fun _ z => ⟨lim z.1, z.2⟩⟩ ⟨fun e z => ?_⟩ (fun _ => rfl) fun _ _ => rfl
      obtain ⟨r, u, ⟨n, a⟩, b⟩ := Goes.push (ia.e e z)
      simp only [Ctl.run, Fr.run, operands, List.tail, opsRun, apply, bind_assoc, pure_bind] at a
      obtain ⟨v, u', a0, q⟩ := bind_ex (x := do let p ← expr E n p; let i ← expr E n i; doStep E size t p i) (f := fun v => pure (R.v v)) (by simpa only [bind_assoc] using a n (Nat.le_refl _))
      have f := farOf_none w a0
      exact ⟨r, u, .succ ⟨n, fun m hm => by
        simp only [Ctl.run, expr, bind_assoc]; rw [bind_eq (x := peek _) rfl, f]; simpa only [doStep, bind_assoc] using a m hm⟩, b⟩
    cases size
    · dsimp only [cond_true]
      split
      · exact all (ia.v.withNum fun x => stepK_ok _ t x _)
      · exact all (ia.v.bind fun x => ib.v.bind (stepK_ok _ t x))
    · exact all (ia.v.bind fun x => ib.v.bind fun _ => .thru)
  case narrow a b ia ib => exact ofOps_ok ((ia.v.bind fun x => ib.v.bind (narrowK_ok x)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case span a ia => exact ofOps_ok ((ia.v.bind fun _ => .thru).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case load k a ia =>
    unfold comp
    cases w : Nat.beq k 8
    · cases w : Nat.beq k 4
      · exact ofOps_ok ((ia.v.bind fun _ => .thru).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
      · cases Nat.eq_of_beq_eq_true w
        exact ofOps_ok ((ia.v.bind halfK_ok).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
    · cases Nat.eq_of_beq_eq_true w
      exact ofOps_ok ((ia.v.bind loadK_ok).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case store k a b ia ib => exact ofOps_ok ((ia.v.bind fun x => ib.v.bind (storeK_ok k x)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case probe k a ia => exact ofOps_ok ((ia.v.bind fun x => .thru (x := doProbe E k x)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case copy o a b c ia ib ic => exact ofOps_ok ((ia.v.bind fun _ => ib.v.bind fun _ => ic.v.bind fun _ => .thru).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case fill a b c ia ib ic => exact ofOps_ok ((ia.v.bind fun _ => ib.v.bind fun _ => ic.v.bind fun _ => .thru).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case apart a b c d ia ib ic id =>
    exact ofOps_ok ((ia.v.bind fun _ => ib.v.bind fun _ => ic.v.bind fun _ => id.v.bind fun _ => .thru).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case alloca a ia => exact ofOps_ok ((ia.v.bind fun x => .thru (x := doAlloca x)).succ fun _ => rfl) ia (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  case seq a b ia ib =>
    have hv := (ia.v.bind (f := fun _ => (comp E tg inl most b).v) fun _ => ib.v).succ (y := (expr E · (.seq a b))) fun _ => rfl
    have he : Begins E (tried ((comp E tg inl most a).ok && (comp E tg inl most b).ok) .v _ fun K => (comp E tg inl most a).e (.seqE b :: K)) (.ev (.seq a b)) :=
      tried_ok hv (fun _ => rfl) ⟨fun e z => Goes.succ (Goes.push (ia.e e z)) fun n => by simp only [Ctl.run, expr, Fr.run, bind_assoc, pure_bind]⟩
    unfold comp
    cases w : breaks (.seq a b)
    · exact ofStmt_ok hv (ia.pre ib.o) he (ia.mpre ib.m) fun _ _ => by simp only [stmt, w, cond_false]
    · have q (r n) : stmt E (n + 1) (.seq (.seq a b) r) = stmt E n (.seq a (.seq b r)) := by rw [stmt]; simp only [w, cond_true]
      exact ⟨hv, .never, ia.pre ib.o, fun h => (ia.pre (ib.pre h)).succ (q _), he, ia.mpre ib.m,
        fun h => ⟨fun e z => Goes.succ ((ia.mpre (ib.mpre h)).out e z) fun n => by simp only [Ctl.run, q]⟩⟩
  case ite c a b ic ia ib =>
    have hv : Hands _ (expr E · (.ite c a b)) := Hands.known ic.v ia.v ib.v (known_v c a b)
    have ho : Hands _ (stmt E · (.ite c a b)) := Hands.known ic.v ia.o ib.o (known_o c a b)
    have he := iteInto_ok ic ia.e ib.e (fun _ _ => rfl) (ite_v · c a b)
    have hm := iteInto_ok ic ia.m ib.m (fun _ _ => rfl) (ite_o · c a b)
    unfold comp
    cases w : isUnset b && returns a
    · refine ofStmt_ok hv ho he hm fun _ _ => ?_
      cases b <;> first | rfl | (simp only [isUnset, Bool.true_and] at w; simp only [stmt, w, cond_false])
    · rw [Bool.and_eq_true] at w
      obtain rfl : b = .unset := by cases b <;> first | rfl | cases w.1
      have q (r n) : stmt E (n + 1) (.seq (.ite c a .unset) r) = stmt E n (.ite c (.seq a r) r) := by rw [stmt]; simp only [w.2, cond_true]
      exact ⟨hv, .never, ho, fun h => (Hands.known ic.v (ia.pre h) h (known_o c _ _)).succ (q _), he, hm,
        fun h => ⟨fun e z => Goes.succ ((iteInto_ok ic (ia.mpre h) h (fun _ _ => rfl) (ite_o · c _ _)).out e z) fun n => by simp only [Ctl.run, q]⟩⟩
  case call c args ic il =>
    unfold comp
    dsimp only
    split
    · rename_i f
      have slow : Begins E (bif (comp E tg inl most args).ok then fun K s => orElse ((comp E tg inl most args).l s fun l t => calling E tg f l K t) fun _ => some ⟨.as args, .callA f :: K, s⟩
          else fun K s => some ⟨.as args, .callA f :: K, s⟩) (.ev (.call (.fn f) args)) := by
        refine ⟨fun {fin K s d} e z => ?_⟩
        refine Goes.succ (Goes.after (g := fun n _ => exprs E n args >>= fun l => do pure (.v (← call E n f l))) (z := (expr E · (.fn f))) (a := .fn f) (t := s) (.succ (.const rfl)) ?_)
          fun n => by simp only [Ctl.run]; rw [call_fn]; simp only [bind_assoc]
        cases w : (comp E tg inl most args).ok <;> rw [w] at e
        · exact args_ends T (l := never) .never e z
        · exact args_ends T il.l e z
      split
      · rename_i g q
        refine ofExpr_ok ⟨fun e => ?_⟩ slow (fun _ => rfl) fun _ _ => rfl
        obtain ⟨a, t, p, e⟩ := (il.l.bind (I f g q)).out e
        exact ⟨a, t, .succ (.of (Lim.bind (x := (expr E · (.fn f))) (.succ (.const rfl)) p) fun n => by rw [call_fn]), e⟩
      · exact ofExpr_ok .never slow (fun _ => rfl) fun _ _ => rfl
    · refine ofExpr_ok .never ⟨fun e z => Goes.succ (Goes.push (ic.e e z)) fun n => ?_⟩ (fun _ => rfl) fun _ _ => rfl
      simp only [Ctl.run, expr, bind_assoc, pure_bind]
      refine congrFun (bind_congr fun x => ?_) _
      cases x <;> simp only [Fr.run, bind_assoc] <;> rfl
  case scope x n al body ia ib =>
    refine ofStmt_ok ((inScope_ok ia ib.v).succ fun _ => ?_) ((inScope_ok ia ib.o).succ fun _ => ?_) ⟨fun e z => Goes.succ (Goes.push (ia.e e z)) fun n => ?_⟩
      ⟨fun e z => Goes.succ (Goes.push (ia.e e z)) fun n => ?_⟩ fun _ _ => rfl
    · simp only [expr, opened, bind_assoc, pure_bind]; rfl
    · simp only [stmt, opened, bind_assoc, pure_bind]; rfl
    all_goals
      simp only [Ctl.run, expr, stmt, bind_assoc, pure_bind]
      refine congrFun (bind_congr fun x => ?_) _
      cases x <;> simp only [Fr.run, Ctl.run, opened, bind_assoc, pure_bind] <;> rfl
  case loop body next ib ix =>
    refine ofStmt_ok .never ?_ ⟨fun e z => ?_⟩ ⟨fun e z => ?_⟩ fun _ _ => rfl
    · cases w : E.turns.isEmpty
      · exact .never
      · exact (turnsK_ok ib.o ix.v most).succ fun n => by simp only [stmt, w, Bool.not_true, Bool.false_and]
    · cases e
      refine Goes.succ (Goes.push z) fun n => ?_
      simp only [Ctl.run, expr, bind_assoc, pure_bind]
      refine congrFun (bind_congr fun x => ?_) _
      cases x <;> simp only [Fr.run, bind_assoc, pure_bind] <;> rfl
    · cases w : E.turns.isEmpty <;> rw [w] at e
      · cases e
      · exact (loop_ends (ib.m e z)).succ fun n => by simp only [Ctl.run, stmt, w, Bool.not_true, Bool.false_and]
  case brk => exact ofStmt_ok .never (Hands.pure.succ fun _ => rfl) .never ⟨fun e z => by cases e; exact Goes.succ z fun _ => rfl⟩ fun _ _ => rfl
  case ret a ia =>
    have ho := (ia.v.bind (f := fun v t k => k (Out.ret v) t) fun _ => .pure).succ (y := (stmt E · (.ret a))) fun _ => rfl
    exact ofStmt_ok .never ho .never (tried_ok ho (fun _ => rfl) ⟨fun e z => Goes.succ (Goes.push (ia.e e z)) fun n => by simp only [Ctl.run, stmt, Fr.run, bind_assoc, pure_bind]⟩) fun _ _ => rfl
  case nil => exact { leaf (c := .nil) .never (fun _ => rfl) (fun _ _ => rfl) with l := Hands.pure.succ fun _ => rfl }
  case arg a r ia ir =>
    refine { leaf (c := .arg a r) .never (fun _ => rfl) (fun _ _ => rfl) with l := (ia.v.bind fun v => ?_).succ fun _ => rfl }
    refine ⟨fun {t k c} e => ?_⟩
    obtain ⟨w, e⟩ := argK_some e
    · obtain ⟨l, u, p, e⟩ := ir.l e
      exact ⟨_, u, Lim.bind (.const (by simp only [need, w]; rfl)) (p.bind (.const rfl)), e⟩
  all_goals exact leaf .never (fun _ => rfl) fun _ _ => rfl

theorem atOnce_ok (T : Finds E tg) : ∀ d f g, atOnce E tg d f = some g → ∀ l, Hands (g l) (call E · f l)
  | 0, f, g, e, l => by
    unfold atOnce bySummary at e
    split at e <;> cases e
    exact Hands.thru.succ (call_sums (T.sums ‹_›) · l)
  | d + 1, f, g, e, l => by
    unfold atOnce byBody at e
    split at e
    · cases e; exact Hands.thru.succ (call_sums (T.sums ‹_›) · l)
    · rename_i F rules n q
      dsimp only at e
      cases w : (comp E tg (atOnce E tg d) n F.body).ok <;> rw [w] at e
      · cases e
      cases z : rules.isEmpty && Nat.ble F.params F.vars <;> rw [z] at e <;> cases e
      · exact (Hands.thru.bind fun _ => (comp_ok T (atOnce_ok T d) F.body).o.bind fun _ => .thru).succ (call_body (T.body q) · l)
      · rw [Bool.and_eq_true, List.isEmpty_iff] at z
        cases z.1
        exact (plainCall_ok (comp_ok T (atOnce_ok T d) F.body).o z.2).succ (call_body (T.body q) · l)
    · cases e

theorem resume_ends (T : Finds E tg) {bx} (B : ∀ c, (bx c).Ok E c) (hL : E.path.length ≤ L) {r K s c} (e : resume E tg bx L r K s = some c) (h : Ends E fin c) : EndsK E fin K r s := by
  unfold resume at e
  split at e
  · cases e
  rename_i f K
  refine Goes.frame ?_
  split at e
  · rename_i b v
    cases z : v == 0 <;> rw [z] at e
    · exact Goes.succ ((B b).m e h) fun n => by simp only [Fr.run, rest, z, cond_false, Ctl.run]
    · cases e; exact Goes.succ h fun n => by simp only [Fr.run, rest, z, cond_true, pure_bind, Ctl.run]
  · rename_i b live no
    cases e
    refine (split_ends (a := (Ctl.run E · (.st b))) h rfl).succ fun n => ?_
    cases live <;> first | exact (no _ rfl).elim | simp only [Fr.run, rest, branch_o, Ctl.run, pure_bind]
  · cases e; exact h
  · cases e; exact h
  · rename_i body next v
    cases z : v == 0 <;> simp only [z, cond_true, cond_false] at e
    · rcases orElse_some e with e | e
      · obtain ⟨_, t, q, e⟩ := (B next).v e
        exact (Goes.after (g := fun n _ => do pure (.o (← loop E n body next))) q (loop_ends ((orElse_some e).elim (fun e => (B body).m e h) fun e => by cases e; exact h))).of
          fun n => by simp only [Fr.run, z, cond_false]
      · cases e; exact (Goes.push h).of fun n => by simp only [Fr.run, z, cond_false, Ctl.run, bind_assoc, pure_bind]
    · cases e; exact Goes.of h fun n => by simp only [Fr.run, z, cond_true, Ctl.run]
  · rename_i body next live no
    cases e
    refine (split_ends (a := fun n => Ctl.run E n (.ev next) >>= Fr.run E n (.loopN body next)) (Goes.push h) rfl).of fun n => ?_
    cases live <;> first | exact (no _ rfl).elim | simp only [Fr.run, Ctl.run, bind_assoc, pure_bind]
  · cases e; exact loop_ends h
  · exact given_ends e h
  · exact (Goes.push ((B _).e e h)).of fun n => by simp only [Fr.run, Ctl.run, opsRun, bind_assoc, pure_bind]
  · exact (B _).e e h
  · exact testing_ends hL e h
  · exact testing_ends hL e h
  · exact args_ends T (B _).l e h
  · exact calling_ends T e h
  · rename_i a x
    cases z : alive E s x <;> rw [z] at e <;> cases e
    refine (Goes.push h).of fun n => ?_
    simp only [Fr.run, Ctl.run, bind_assoc, pure_bind]
    exact bind_eq (by simp only [need, z]; rfl)
  · cases e; exact h
  · obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .after (g := fun n t => Ctl.run E n (.ev _) >>= Fr.run E n (.pop t)) (.const q) (Goes.push h)
  · obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact .after (g := fun n t => Ctl.run E n (.st _) >>= Fr.run E n (.pop t)) (.const q) (Goes.push h)
  · exact (given_ends e h).of fun n => by cases r <;> rfl
  · rename_i live
    cases z : live == cst 1 <;> rw [z] at e <;> cases e
    exact Goes.of h fun n => by simp only [Fr.run, z]; rfl
  · cases e; exact h
  · cases e; exact h
  · exact given_ends e h
  · cases e; exact (Goes.push h).of fun n => by cases r <;> rfl
  · exact (given_ends e h).of fun n => by cases r <;> simp only [Fr.run, id, bind_pure]
  · cases e

theorem move_ends (T : Finds E tg) (hL : E.path.length ≤ L) {c d} (e : move E tg L c = some d) (h : Ends E fin d) : Ends E fin c := by
  obtain ⟨ctl, K, s⟩ := c
  have B := comp_ok (most := 0) T (atOnce_ok T 6)
  unfold move moveBy at e
  split at e <;> rename_i q <;> cases q
  · exact (B _).m e h
  · exact (B _).e e h
  · exact Goes.give.2 (resume_ends T B hL e h)
  · cases e; exact Goes.succ h fun n => rfl
  · rcases orElse_some e with e | e
    · obtain ⟨l, t, q, e⟩ := (B _).l e
      cases e
      exact .after (g := fun _ a => pure (.l a)) q h
    · exact Goes.succ (Goes.push ((B _).e e h)) fun n => by simp only [Ctl.run, exprs, Fr.run, bind_assoc, pure_bind]
  · cases e

theorem choose_ends {i nz c d} (p : E.path[i]? = some nz) (e : choose E i nz c = some d) (h : Ends E fin d) : Ends E fin c := by
  obtain ⟨ctl, K, s⟩ := c
  unfold choose at e
  split at e
  case h_2 => cases e
  rename_i x f K q1 q2
  cases q1; cases q2
  split at e
  case h_2 => cases e
  rename_i a b v neg t q k
  have : t = s := by simp only [condAt, Option.map_eq_some_iff, Prod.mk.injEq] at k; obtain ⟨_, -, -, k⟩ := k; exact k.symm
  subst this
  cases z : Nat.beq t.tests.length i <;> rw [z] at e
  · cases e
  obtain ⟨y, w, rfl⟩ := Option.map_eq_some_iff.1 e
  have g : Goes E fin (fun n => iteRun E x (Ctl.run E n a) (Ctl.run E n b)) K t := Goes.of h fun n => by
    rw [iteRun, bind_eq k]; dsimp only; rw [bind_eq (x := peek _) rfl, Nat.eq_of_beq_eq_true z, p]; dsimp only
    rw [bind_eq (a := y.1) (t := y.2) w]; cases (nz != neg) <;> rfl
  refine Goes.give.2 (Goes.frame ?_)
  split at q <;> cases q <;> exact g

theorem finds_in {t} {l : List (Nat × List (String × Target))} (e : t = l.foldr (fun x t => t.set x.1 x.2) Trie.nil) (h : ∀ x ∈ l, ∀ y ∈ x.2, ∃ n, y.2 = (target E y.1).allow n) :
    Finds E (targetIn t) := fun f => by
  subst e
  unfold targetIn
  split
  · rename_i r q
    have : ∃ x ∈ l, x.2 = r := by
      clear h
      induction l with
      | nil => cases q
      | cons x l ih =>
        rw [List.foldr_cons, Trie.get_set] at q
        split at q
        · cases q; exact ⟨x, .head _, rfl⟩
        · exact (ih q).imp fun _ z => ⟨.tail _ z.1, z.2⟩
    obtain ⟨x, hx, rfl⟩ := this
    cases p : x.2.lookup f with
    | none => exact .inl rfl
    | some y =>
      obtain ⟨a, b, p, -⟩ := List.lookup_eq_some_iff.1 p
      exact .inr (h x hx (f, y) (by rw [p]; simp))
  · exact .inl rfl

theorem whole_ends {u ins c d outs s} (a : opening E u = some (ins, c)) (h : ∀ fin, Ends E fin d → Ends E fin c) (b : closing E u d = some (outs, s)) :
    ∃ n, whole E u n = some (ins, outs, s) := by
  obtain ⟨ctl, K, t⟩ := d
  unfold closing at b
  split at b
  case h_2 => cases b
  rename_i v q1 q2
  cases q1; cases q2
  simp only [opening] at a
  generalize g : (_ && _) = z at a
  cases z
  · cases a
  simp only [cond_true] at a
  split at a <;> cases a
  rename_i s0 e
  obtain ⟨r, w, ⟨n, k⟩, z⟩ := Goes.give.1 (h (.v v, t) (Goes.give.2 rfl))
  cases z
  obtain ⟨v', t', k, z⟩ := bind_ex (k n (Nat.le_refl _))
  cases z
  refine ⟨n, ?_⟩
  simp only [whole, g, guard, if_true]
  rw [bind_eq e, bind_eq k]
  simp only [lastly] at b
  obtain ⟨_, t1, b1, b⟩ := bind_ex b
  obtain ⟨o, t2, b2, b⟩ := bind_ex b
  rw [bind_eq b1, bind_eq b2]
  cases q : u.ret <;> simp only [q, cond_true, cond_false] at b ⊢ <;> obtain ⟨_, t3, b3, b⟩ := bind_ex b <;> cases b <;> rw [bind_eq b3] <;> rfl

end NistP.Edge.Sym
