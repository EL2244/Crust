import NistP.Small.Step.Shows
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # From the steps to calls -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint Isa.Sym

variable {P : Program} {X : Outside} {E : Env} {Post : Val → Mem → Val → Mem → Prop}

abbrev Fc := Frame Val (Array Val)
inductive Frame.R (nD : ℕ) : Fr → Fc → Fc → Prop
  | ops {h k l x y r} : Vals l x y → R nD (.ops h k l r) (.ops h k x r) (.ops h k y r)
  | seq {b} : R nD (.seq b) (.seq b) (.seq b)
  | ite {a b} : R nD (.ite a b) (.ite a b) (.ite a b)
  | fn {a} : R nD (.fn a) (.fn a) (.fn a)
  | body {a b} : R nD (.body a b) (.body a b) (.body a b)
  | next {a b} : R nD (.next a b) (.next a b) (.next a b)
  | scope {b} : nD ≤ b → R nD (.scope b) (.scope b) (.scope b)
  | back {b o x y} : nD ≤ b → Holds o.1 o.2 x y → R nD (.back b o) (.back b x) (.back b y)
inductive Frames (nD : ℕ) : List Fr → List Fc → List Fc → Prop
  | nil : Frames nD [] [] []
  | cons {f x y K Kx Ky} : Frame.R nD f x y → Frames nD K Kx Ky → Frames nD (f :: K) (x :: Kx) (y :: Ky)
def Res.R : Res → Except Jump Val → Except Jump Val → Prop
  | .ok v, .ok x, .ok y | .ret v, .error (.ret x), .error (.ret y) => v.R x y
  | .brk, .error .brk, .error .brk | .cont, .error .cont, .error .cont => True
  | _, _, _ => False

def Last (Post : Val → Mem → Val → Mem → Prop) (u : Val) (x : State) (w : Val) (y : State) : Prop := x.vars = #[] ∧ y.vars = #[] ∧ x.seen = y.seen ∧ Post u x.mem w y.mem
/-- With the frames K and the state s, two runs of m and m' come to an end that meets Post. -/
def Good (P : Program) (X : Outside) (E : Env) (Post : Val → Mem → Val → Mem → Prop) (K : List Fr) (s : S) (m m' : M Val) : Prop :=
  ∀ Kx Ky x y, Frames E.nD K Kx Ky → Rel E.strict E.nD s x y → Ends E.strict (Last Post) (den P X Kx m x) (den P X Ky m' y)
abbrev Good' (P : Program) (X : Outside) (E : Env) (Post : Val → Mem → Val → Mem → Prop) (c : Code) (K : List Fr) (s : S) : Prop := Good P X E Post K s (means P X c) (means P X c)
def Next.Good (P : Program) (X : Outside) (E : Env) (Post : Val → Mem → Val → Mem → Prop) : Next → Prop
  | .run c _ K s => Good' P X E Post c K s
  | .fork a b K s => Good' P X E Post a K s ∧ Good' P X E Post b K s
  | .last => True
def G.Good (P : Program) (X : Outside) (E : Env) (Post : Val → Mem → Val → Mem → Prop) : G → Prop
  | .done => True
  | .run c _ K s ways => Good' P X E Post c K s ∧ ∀ w ∈ ways, Good' P X E Post w.1 w.2.1 w.2.2

theorem Good.via {K s m m'} (h : ∀ Kx Ky x y, Frames E.nD K Kx Ky → Rel E.strict E.nD s x y → E.strict = false ∧ (m x = none ∨ m' y = none) ∨
    ∃ K' s' n n' Kx' Ky' x' y', Good P X E Post K' s' n n' ∧ Frames E.nD K' Kx' Ky' ∧ Rel E.strict E.nD s' x' y' ∧ den P X Kx m x = den P X Kx' n x' ∧ den P X Ky m' y = den P X Ky' n' y') :
    Good P X E Post K s m m' := fun Kx Ky x y F R => by
  rcases h Kx Ky x y F R with ⟨a, b⟩ | ⟨_, _, _, _, _, _, _, _, g, F', R', e1, e2⟩
  · exact .inl ⟨a, b.imp den_none den_none⟩
  · rw [e1, e2]; exact g _ _ _ _ F' R'
theorem Good.push {K s m m' f fx fy} (r : Frame.R E.nD f fx fy) (h : Good P X E Post (f :: K) s m m') : Good P X E Post K s (fx.den P X m) (fy.den P X m') :=
  fun _ _ _ _ F R => h _ _ _ _ (.cons r F) R
theorem Good.pull {K s m m' f} (h : ∀ fx fy, Frame.R E.nD f fx fy → Good P X E Post K s (fx.den P X m) (fy.den P X m')) : Good P X E Post (f :: K) s m m' := by
  rintro _ _ x y (_ | ⟨r, F⟩) R; exact h _ _ r _ _ _ _ F R
theorem Good.step {K s s' m m' n n'} (g : Good P X E Post K s' n n') (h : ∀ x y, Rel E.strict E.nD s x y → ∃ x' y', Rel E.strict E.nD s' x' y' ∧ m x = n x' ∧ m' y = n' y') : Good P X E Post K s m m' :=
  fun Kx Ky x y F R => by obtain ⟨x', y', R', e1, e2⟩ := h x y R; rw [den_congr e1, den_congr e2]; exact g _ _ _ _ F R'
theorem Good.stuck {K s m m'} (l : E.strict = false) (h : ∀ x y, m x = none ∨ m' y = none) : Good P X E Post K s m m' := .via fun _ _ x y _ _ => .inl ⟨l, h x y⟩
theorem Good.eq {K s m m' n n'} (g : Good P X E Post K s n n') (a : ∀ x, m x = n x) (b : ∀ x, m' x = n' x) : Good P X E Post K s m m' := g.step fun x y R => ⟨x, y, R, a x, b y⟩
/-- After code that ran in one step. -/
theorem Good.after {K s c go z} {m m' : M Val} (f f' : Fc) (d : Does E.strict E.nD c m m') (e : c s go = some z)
    (h : ∀ v s u w, go v s = some z → v.R u w → Good P X E Post K s (f.den P X (pure u)) (f'.den P X (pure w))) : Good P X E Post K s (f.den P X m) (f'.den P X m') :=
  .via fun Kx Ky x y F R => by
    rcases d s go z x y R e with ⟨a, b⟩ | ⟨u, x', w, y', e1, e2, v, s', e, r, R'⟩
    · exact .inl ⟨a, b.imp Frame.den_none Frame.den_none⟩
    · exact .inr ⟨_, _, _, _, _, _, _, _, h v s' u w e r, F, R', den_congr (Frame.den_some e1), den_congr (Frame.den_some e2)⟩
theorem Good.then {K s c go z} {m m' : M Val} (d : Does E.strict E.nD c m m') (e : c s go = some z)
    (h : ∀ v s u w, go v s = some z → v.R u w → Good P X E Post K s (pure u) (pure w)) : Good P X E Post K s m m' :=
  .via fun Kx Ky x y F R => by
    rcases d s go z x y R e with ⟨a, b⟩ | ⟨u, x', w, y', e1, e2, v, s', e, r, R'⟩
    · exact .inl ⟨a, b⟩
    · exact .inr ⟨_, _, _, _, _, _, _, _, h v s' u w e r, F, R', den_congr e1, den_congr e2⟩
theorem first_some {a b z} (e : first a b = some z) : a = some z ∨ b () = some z := by unfold first at e; split at e <;> [exact .inl e; exact .inr e]

theorem branch_good {v a b K s z u w} (e : branch E v a b K s = some z) (g : z.Good P X E Post) (r : v.R u w) :
    Good P X E Post K s ((Frame.ite a b).den P X (pure u)) ((Frame.ite a b).den P X (pure w)) := by
  have way {c : Bool} {u w : Val} (h1 : u.truth = some c) (h2 : w.truth = some c) (g : Good' P X E Post (if c then a else b) K s) :
      Good P X E Post K s ((Frame.ite a b).den P X (pure u)) ((Frame.ite a b).den P X (pure w)) := g.step fun x y R =>
    ⟨_, _, R.see [.turn c], by simp only [Frame.den, pure_bind, h1, must_some]; rw [bind_run]; cases c <;> rfl, by simp only [Frame.den, pure_bind, h2, must_some]; rw [bind_run]; cases c <;> rfl⟩
  cases v
  case int n => obtain ⟨rfl, rfl⟩ := r; cases n <;> cases e <;> [exact way (c := false) rfl rfl g; exact way (c := true) rfl rfl g]
  case ptr | fn => obtain ⟨rfl, rfl⟩ := r; cases e; exact way (c := true) rfl rfl g
  case unset | sec => cases e
  case pub =>
    cases (r : _ = _)
    simp only [branch] at e
    cases l : E.strict <;> rw [l] at e <;> cases e
    rcases t : u.truth with _ | _ | _
    · exact .stuck l fun _ _ => .inl (by simp only [Frame.den, pure_bind, t, must_none]; rfl)
    · exact way t t g.2
    · exact way t t g.1

theorem vals_known : ∀ {l x y k}, Vals l x y → l.mapM (·.toA.get) = some k → x = k ∧ y = k
  | _, _, _, _, .nil, e => by cases e; exact ⟨rfl, rfl⟩
  | _, _, _, _, .cons r L, e => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨p, e1, k, e2, rfl⟩ := e
    have := A.R.of r e1; have := vals_known L e2
    simp_all
theorem Vals.append : ∀ {l x y l' x' y'}, Vals l x y → Vals l' x' y' → Vals (l ++ l') (x ++ x') (y ++ y')
  | _, _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, _, .cons r L, h => .cons r (L.append h)
theorem Vals.reverse : ∀ {l x y}, Vals l x y → Vals l.reverse x.reverse y.reverse
  | _, _, _, .nil => .nil
  | _, _, _, .cons r L => by simpa using L.reverse.append (.cons r .nil)

def shut (b : ℕ) : Except Jump Val → Except Jump Val | .ok v => .ok (v.outlive b) | .error (.ret v) => .error (.ret (v.outlive b)) | e => e

variable (O : E.Ok P X Post)
include O

theorem calling_good {f l K s go z x y} (e : calling E f l K s go = some z) (g : z.Good P X E Post) (L : Vals l x y)
    (h : ∀ v s u w, go v s = some z → v.R u w → Good P X E Post K s (pure u) (pure w)) : Good P X E Post K s (means.call P X f x.reverse) (means.call P X f y.reverse) := by
  unfold calling at e
  split at e <;> [rename_i F eF; rename_i F _ _ eF; rename_i eF; cases e]
  · split at e <;> [rename_i n p; cases e]
    split at e <;> [rename_i B eB; cases e]
    obtain ⟨hb, rfl⟩ := get_some eB
    rw [bif_eq] at e
    split at e <;> [rename_i c; cases e]
    rcases L with _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩
    obtain ⟨rfl, rfl⟩ := r1; obtain ⟨rfl, rfl⟩ := r2
    obtain ⟨l, rfl⟩ := (O.look _ _ eF).imp id (·.1 _ rfl)
    refine .via fun Kx Ky a b F R => ?_
    rcases shows_ends (X := X) l R hb c with ⟨l, d⟩ | ⟨_, x', _, y', d1, d2, rfl, rfl, R'⟩
    · exact .inl ⟨l, d⟩
    · exact .inr ⟨_, _, _, _, _, _, _, _, h _ _ _ _ e ⟨rfl, rfl⟩, F, R', den_congr d1, den_congr d2⟩
  · refine .via fun Kx Ky a b F R => .inr ?_
    obtain ⟨c, t, e, R'⟩ := enter_rel f e L R
    cases e
    exact ⟨_, _, _, _, _, _, _, _, g, .cons (.back c.2.2.2 R.vars) F, R', by rw [den_congr (call_some (O.look _ _ eF).1 ⟨c.1, c.2.2.1⟩), ← R.mem.size.1]; rfl,
      by rw [den_congr (call_some (O.look _ _ eF).1 ⟨c.2.1, c.2.2.1⟩), ← R.mem.size.2]; rfl⟩
  · split at e <;> [rename_i k ek; cases e]
    split at e <;> [rename_i v hp eo; cases e]
    obtain ⟨e1, e2⟩ := vals_known L.reverse ek
    rw [e1, e2]
    have n : P.funcs.lookup f = none := (O.look _ _ eF).1
    have c (a : State) : means.call P X f k a = (X f k a.mem).map fun r => (.ok r.1, ⟨a.vars, r.2, .call f k :: a.seen⟩) := by
      rw [means.call]; simp only [n, bind_run, see, act_run, Option.map_some, Option.map_map]; rfl
    refine .via fun Kx Ky a b F R => ?_
    rcases O.out _ _ _ _ _ _ _ eo R.mem with ⟨l, d⟩ | ⟨u, x', w, y', d1, d2, r, M⟩
    · exact .inl ⟨l, d.imp (by rw [c, ·]; rfl) (by rw [c, ·]; rfl)⟩
    · exact .inr ⟨_, _, _, _, _, _, ⟨a.vars, x', .call f k :: a.seen⟩, ⟨b.vars, y', .call f k :: b.seen⟩, h _ _ _ _ e r, F, ⟨R.vars, M, by rw [R.seen]⟩, den_congr (by rw [c, d1]; rfl), den_congr (by rw [c, d2]; rfl)⟩

theorem handing_good {f K go z} (g : z.Good P X E Post) (h : ∀ v s u w, go v s = some z → v.R u w → Good P X E Post K s (pure u) (pure w)) :
    ∀ {r l s x y}, (handing E f r).run l K s go = some z → Vals l x y → Good P X E Post K s (rest P X (.call f) x r) (rest P X (.call f) y r)
  | [], _, _, _, _, e, L => calling_good O e g L h
  | (k, a) :: r, _, _, x, y, e, L => .after (.ops (.call f) k x r) (.ops (.call f) k y r) (fast_does O a) e fun v s u w e q => by
    plainly at e
    split at e <;> [rename_i c; cases e]
    simp only [Frame.den, pure_bind]
    cases a : k.ok u
    · exact .stuck (by cases l : E.strict <;> [rfl; simpa [a] using passes_ok q c l]) fun _ _ => .inl rfl
    cases b : k.ok w
    · exact .stuck (by cases l : E.strict <;> [rfl; simpa [b] using passes_ok q c l]) fun _ _ => .inr rfl
    exact handing_good g h e (.cons q L)

theorem called_good {v args K s go z u w} (e : called E v args K s go = some z) (g : z.Good P X E Post) (r : v.R u w)
    (h : ∀ v s u w, go v s = some z → v.R u w → Good P X E Post K s (pure u) (pure w)) : Good P X E Post K s ((Frame.fn args).den P X (pure u)) ((Frame.fn args).den P X (pure w)) := by
  unfold called at e
  split at e <;> [rename_i f el; rename_i f k a t el; cases e] <;> obtain ⟨rfl, rfl⟩ := r <;> have := listed_eq (P := P) (X := X) f [] el <;>
    simp only [Frame.den, pure_bind, target, List.reverse_nil, List.nil_append] at this ⊢ <;> rw [this]
  · exact calling_good O e g .nil h
  · rcases first_some e with e | e
    · exact handing_good O g h e .nil
    · cases e; exact Good.push (.ops .nil) g

theorem pop_good {z} (g : z.Good P X E Post) : ∀ {K r s rx ry}, pop E K r s = some z → r.R rx ry → Good P X E Post K s (lift rx) (lift ry)
  | [], r, s, rx, ry, e, q => by
    cases r <;> simp only [pop, reduceCtorEq] at e
    plainly at e
    split at e <;> [rename_i c; cases e]
    rcases rx with _ | u <;> [exact q.elim; skip]; rcases ry with _ | w <;> [exact q.elim; skip]
    rintro _ _ x y ⟨⟩ R
    exact .ok ⟨Array.eq_empty_of_size_eq_zero (R.vars.1.trans c.1), Array.eq_empty_of_size_eq_zero (R.vars.2.1.trans c.1), R.seen, O.fin _ _ _ _ _ _ c.2 q R.mem⟩
  | f :: K, r, s, rx, ry, e, q => by
    have ih {r s rx ry} := pop_good g (K := K) (r := r) (s := s) (rx := rx) (ry := ry)
    have val {v s u w} (e : pop E K (.ok v) s = some z) (r : v.R u w) : Good P X E Post K s (pure u) (pure w) := ih (rx := .ok u) (ry := .ok w) e r
    have loop {b n} (s) (h : Good' P X E Post b (.body b n :: K) s) : Good' P X E Post (.loop b n) K s := by unfold Good'; rw [means]; exact h.push .body
    have turn {b n s u w} (h : Good' P X E Post b (.body b n :: K) s) : Good P X E Post K s ((Frame.next b n).den P X (pure u)) ((Frame.next b n).den P X (pure w)) :=
      (loop s h).eq (fun x => by simp [Frame.den, again, bind_run, tryCatch_run, pure_run]) fun x => by simp [Frame.den, again, bind_run, tryCatch_run, pure_run]
    have ahead {b n s} (e : first ((fast E n).ev s fun _ s => some (.run b true (.body b n :: K) s)) (fun _ => some (.run n false (.next b n :: K) s)) = some z) :
        Good P X E Post K s ((Frame.next b n).den P X (means P X n)) ((Frame.next b n).den P X (means P X n)) := by
      rcases first_some e with e | e
      · exact .after _ _ (fast_does O n) e fun _ _ _ _ e _ => by cases e; exact turn g
      · cases e; exact Good.push .next g
    have closes {b f f' g g' s r rx ry} {t : ℕ × Vars} {m m' : M Val} (l : E.nD ≤ b) (e : pop E K (Res.closed b r) ⟨t.1, t.2, shrunk s.heap b⟩ = some z) (q : r.R rx ry) (hm : ∀ x, m x = some (rx, x)) (hm' : ∀ x, m' x = some (ry, x))
        (v : ∀ x y, Holds s.nv s.vars x y → Holds t.1 t.2 (g x) (g' y)) (ef : f = Edge.closing b g m) (ef' : f' = Edge.closing b g' m') : Good P X E Post K s f f' := by
      subst f f'
      refine (ih (rx := shut b rx) (ry := shut b ry) e ?_).step fun x y R =>
        ⟨⟨g x.vars, x.mem.shrink b, x.seen⟩, ⟨g' y.vars, y.mem.shrink b, y.seen⟩, ⟨v _ _ R.vars, R.mem.shrunk l, R.seen⟩, by simp only [Edge.closing, hm]; rfl, by simp only [Edge.closing, hm']; rfl⟩
      cases r <;> rcases rx with (_ | _ | _) | _ <;> rcases ry with (_ | _ | _) | _ <;> first | exact q.elim | exact V.R.outlive q _ | trivial
    have outl {b s} (x y) (h : Holds s.nv s.vars x y) : Holds (S.nv s) (s.vars.map (·.outlive b) s.nv) (x.map (·.outlive b)) (y.map (·.outlive b)) := by
      refine ⟨by simpa using h.1, by simpa using h.2.1, h.2.2.1, fun i => ?_⟩
      have k (x : Array Val) : (x.map (·.outlive b)).getD i .unset = (x.getD i .unset).outlive b := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases x[i]? <;> rfl
      have r := h.2.2.2 i
      rw [k, k]
      rcases get_map (f := (·.outlive b)) rfl s.nv s.vars i with e | ⟨c, e⟩ <;> rw [e] <;> [exact r.outlive b; skip]
      rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (h.1 ▸ c), Array.getElem?_eq_none (h.2.1 ▸ c)] at r ⊢
    refine .pull fun fx fy fr => ?_
    cases r <;> rcases rx with (_ | _ | u) | u <;> rcases ry with (_ | _ | w) | w <;> try exact q.elim
    · rename_i v
      cases fr <;> simp only [pop] at e
      case ops h k l x y t L =>
        plainly at e
        split at e <;> [rename_i c; cases e]
        have test (g : Good P X E Post K s (rest P X h (u :: x) t) (rest P X h (w :: y) t)) : Good P X E Post K s ((Frame.ops h k x t).den P X (pure u)) ((Frame.ops h k y t).den P X (pure w)) := by
          simp only [Frame.den, pure_bind]
          cases a : k.ok u
          · exact .stuck (by cases l : E.strict <;> [rfl; simpa [a] using passes_ok q c l]) fun _ _ => .inl rfl
          cases b : k.ok w
          · exact .stuck (by cases l : E.strict <;> [rfl; simpa [b] using passes_ok q c l]) fun _ _ => .inr rfl
          exact g
        refine test ?_
        split at e
        · cases e; exact Good.push (.ops (.cons q L)) g
        split at e
        · rcases L with _ | _
          · exact ih (rx := .error (.ret u)) (ry := .error (.ret w)) e q
          · cases e
        · exact calling_good O e g (.cons q L) fun _ _ _ _ => val
        · exact .then (apply_does (.cons q L)) e fun _ _ _ _ => val
      case seq b => cases e; exact Good.eq g (fun _ => by simp [Frame.den, lift, bind_run]) fun _ => by simp [Frame.den, lift, bind_run]
      case ite => exact branch_good e g q
      case fn => exact called_good O e g q fun _ _ _ _ => val
      case body => exact (ahead e).eq (fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run]) fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run]
      case next => cases e; exact turn g
      case scope b l => exact closes (t := (_, _)) (r := .ok v) l e q (fun _ => rfl) (fun _ => rfl) outl rfl rfl
      case back b o x y l H =>
        exact closes (r := .ok .unset) (rx := .ok .unset) (ry := .ok .unset) l e ⟨rfl, rfl⟩ (fun _ => by simp [lift, -bind_pure_comp, bind_run, tryCatch_run, pure_run])
          (fun _ => by simp [lift, -bind_pure_comp, bind_run, tryCatch_run, pure_run]) (fun _ _ _ => H) rfl rfl
    all_goals
      cases fr <;> simp only [pop, reduceCtorEq] at e
      case ops | seq | ite | fn => exact (ih e q).eq (fun _ => by simp [Frame.den, lift, bind_run]) fun _ => by simp [Frame.den, lift, bind_run]
      case scope b l => exact closes (t := (_, _)) l e q (fun _ => rfl) (fun _ => rfl) outl rfl rfl
      all_goals first
        | exact (val e ⟨rfl, rfl⟩).eq (fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run, throw_run, pure_run]) fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run, throw_run, pure_run]
        | exact (ahead e).eq (fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run, throw_run, pure_run]) fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run, throw_run, pure_run]
        | exact (ih e q).eq (fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run, throw_run, pure_run]) fun _ => by simp [Frame.den, again, catching, lift, -bind_pure_comp, bind_run, tryCatch_run, throw_run, pure_run]
        | (refine closes (r := .ok _) (rx := .ok u) (ry := .ok w) ‹_› e q ?_ ?_ (fun _ _ _ => ‹_›) rfl rfl <;> intro _ <;> simp [lift, -bind_pure_comp, bind_run, tryCatch_run, pure_run])

theorem value {z K v s u w} (g : z.Good P X E Post) (e : pop E K (.ok v) s = some z) (r : v.R u w) : Good P X E Post K s (pure u) (pure w) := pop_good O g (rx := .ok u) (ry := .ok w) e r

theorem apartOf_good {z c K s} (g : z.Good P X E Post) (e : (apartOf E c).run K s = some z) : Good' P X E Post c K s := by
  unfold apartOf at e
  split at e
  · unfold Good'; rw [means]
    dsimp only at e
    rcases first_some e with e | e
    · exact .after (.ite _ _) (.ite _ _) (fast_does O _) e fun _ _ _ _ e r => branch_good e g r
    · cases e; exact Good.push .ite g
  · rename_i f args
    have m : means P X (.call f args) = (Frame.fn args).den P X (means P X f) := by rw [means]; exact bind_congr fun v => by cases v <;> rfl
    unfold Good'; rw [m]
    dsimp only at e
    rcases first_some e with e | e
    · exact .after _ _ (fast_does O _) e fun _ _ _ _ e r => called_good O e g r fun _ _ _ _ => value O g
    · cases e; exact Good.push .fn g
  · split at e <;> [cases e; exact .then (fast_does O _) e fun _ _ _ _ => value O g]
    unfold Good'; rw [parts_eq ‹_›]
    exact Good.push (.ops .nil) g

theorem move_good {z c t K s} (g : z.Good P X E Post) (e : (move E c t).run K s = some z) : Good' P X E Post c K s := by
  induction n : sizeOf c using Nat.strongRecOn generalizing c t K s
  rename_i ih
  have ih {d t K s} (h : sizeOf d < sizeOf c) (e : (move E d t).run K s = some z) : Good' P X E Post d K s := ih _ (n ▸ h) e rfl
  clear n
  unfold move at e
  split at e
  · rename_i a b
    have m : means P X (.seq a b) = (Frame.seq b).den P X (means P X a) := by rw [means]; rfl
    unfold Good'; rw [m]
    plainly at e
    split at e
    · exact Good.push .seq (ih (by simp; omega) e)
    dsimp only at e
    rcases first_some e with e | e
    · exact .after _ _ (fast_does O _) e fun _ _ _ _ e _ => by simp only [Frame.den, pure_bind]; exact ih (by simp; omega) e
    · cases e; exact Good.push .seq g
  · unfold Good'; rw [means]; exact Good.push .body (ih (by simp; omega) e)
  · unfold Good'; rw [means]; exact pop_good O g (rx := .error .brk) (ry := .error .brk) e trivial
  · unfold Good'; rw [means]; exact pop_good O g (rx := .error .cont) (ry := .error .cont) e trivial
  · unfold Good'; rw [parts_eq rfl]; exact Good.push (.ops .nil) (ih (by simp; omega) e)
  · unfold Good'; rw [parts_eq rfl]
    plainly at e
    split at e <;> [exact Good.push (.ops .nil) (ih (by simp) e); dsimp only at e]
    rcases first_some e with e | e
    · exact .after (.ops .ret .any [] []) (.ops .ret .any [] []) (fast_does O _) e fun _ _ u w e r => (pop_good O g (rx := .error (.ret u)) (ry := .error (.ret w)) e r).eq
        (fun _ => by simp [Frame.den, Kind.ok, rest, applyC, lift, throw_run]) fun _ => by simp [Frame.den, Kind.ok, rest, applyC, lift, throw_run]
    · cases e; exact Good.push (.ops .nil) g
  · rename_i i n al body
    refine .via fun Kx Ky x y F R => ?_
    rw [means]
    rcases fast_does O n _ _ _ _ _ R e with ⟨a, b⟩ | ⟨u, x', w, y', e1, e2, v, s', e, r, R'⟩
    · exact .inl ⟨a, b.imp (by rw [bind_run, ·]) (by rw [bind_run, ·])⟩
    dsimp only at e
    split at e <;> [rename_i k; cases e]
    obtain ⟨rfl, rfl⟩ := r
    have low : E.nD ≤ s'.heap.top := R'.mem.low
    have c (a a' : State) (h : means P X n a = some (.ok (.int k), a')) : (means P X n >>= fun v => must v.nat >>= fun n => look (·.size) >>= fun b => see [.word n] >>= fun _ =>
        Edge.closing b (·.map (·.outlive b)) (do Edge.assign i (← Edge.birth n al); means P X body)) a =
        (Frame.scope a'.mem.size).den P X (do Edge.assign i (← Edge.birth k al); means P X body) { a' with seen := [.word k] ++ a'.seen } := by
      simp only [bind_run, h, Val.nat, must_some]; rfl
    rcases ((born_does _ _ _ _ _ (R'.see [.word k]) e).bind (f := fun p => do Edge.assign i p; pure p) (g := fun p => do Edge.assign i p; pure p) fun _ _ _ _ ⟨_, _, e, r, R⟩ => set_does (P := P) (X := X) r _ _ _ _ _ R e) with
      ⟨a, b⟩ | ⟨_, x2, _, y2, d1, d2, _, s2, e, -, R2⟩
    · refine .inl ⟨a, b.imp (fun d => ?_) fun d => ?_⟩ <;> [rw [c _ _ e1]; rw [c _ _ e2]] <;> refine Frame.den_none ?_ <;> revert d <;> simp only [bind_run] <;> split <;> (try split) <;> simp [pure_run]
    · cases e
      refine .inr ⟨_, _, _, _, _, _, _, _, g, .cons (.scope low) F, R2, ?_, ?_⟩ <;> [rw [den_congr (c _ _ e1), ← R'.mem.size.1]; rw [den_congr (c _ _ e2), ← R'.mem.size.2]] <;>
        refine den_congr (Frame.den_some ?_) <;> [revert d1; revert d2] <;> simp only [bind_run] <;> split <;> (try split) <;> simp +contextual [pure_run]
  · rename_i c a b
    unfold Good'; rw [means]
    dsimp only at e
    rcases first_some e with e | e
    · rw [fast_num] at e
      refine .after (.ite _ _) (.ite _ _) (fast_does O _) e fun v s _ _ e r => ?_
      cases v <;> try exact branch_good (by exact e) g r
      rename_i n
      cases n
      · exact branch_good (z := .run b true K s) rfl (ih (by simp; omega) e) r
      · exact branch_good (z := .run a true K s) rfl (ih (by simp; omega) e) r
    · cases e; exact Good.push .ite g
  · try dsimp only at e
    rcases first_some e with e | e
    · exact .then (fast_does O _) e fun _ _ _ _ => value O g
    · exact apartOf_good O g e
  · exact apartOf_good O g e

theorem step_good {a b} (e : step E a = some b) (g : b.Good P X E Post) : a.Good P X E Post := by
  cases a <;> simp only [step, reduceCtorEq] at e
  split at e <;> [skip; skip; skip; cases e] <;> rename_i m
  · cases e; exact ⟨move_good O (z := .run ..) g.1 m, g.2⟩
  · cases e; exact ⟨move_good O (z := .fork ..) ⟨g.1, g.2 _ (.head _)⟩ m, fun w h => g.2 w (.tail _ h)⟩
  · have := move_good O (z := .last) trivial m
    split at e <;> cases e <;> [exact ⟨this, fun _ h => absurd h List.not_mem_nil⟩; exact ⟨this, List.forall_mem_cons.2 g⟩]

theorem iter_good : ∀ {n a}, Isa.Kernel.iter (step E) n a = some .done → a.Good P X E Post
  | 0, _, e => by cases e; trivial
  | n + 1, a, e => by
    simp only [Isa.Kernel.iter] at e
    split at e <;> [exact step_good O ‹_› (iter_good e); cases e]

end NistP.Small.Step
