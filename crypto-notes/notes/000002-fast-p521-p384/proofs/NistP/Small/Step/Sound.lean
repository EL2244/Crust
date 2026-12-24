import NistP.Small.Step.Bytes
import NistP.Small.Step.Short
/-! # The steps of Check/Step follow two runs -/
namespace NistP.Small.Step
open NistP.Edge NistP.Small.Taint

section
variable (P : Program) (X : Outside)
noncomputable def rest (h : Head) : List Val → List (Kind × Code) → M Val
  | done, [] => applyC P X h done
  | done, (k, c) :: r => do let v ← means P X c; if k.ok v then rest h (v :: done) r else stuck
noncomputable def again (b n : Code) (t : M Val) : M Val := do
  let go ← tryCatch (do let _ ← t; pure true) fun j => if j = .brk then pure false else throw j
  if go then means P X (.loop b n) else pure .unset
noncomputable def target (args : Code) (v : Val) : M Val := match v with | .fn f => do means.call P X f (← means.args P X args) | _ => stuck
noncomputable def Frame.den : Frame Val (Array Val) → M Val → M Val
  | .ops h k done todo, m => do let v ← m; if k.ok v then rest P X h (v :: done) todo else stuck
  | .seq b, m => do let _ ← m; means P X b
  | .ite a b, m => do let c ← must (← m).truth; see [.turn c]; if c then means P X a else means P X b
  | .fn args, m => do target P X args (← m)
  | .body b n, m => again P X b n (do let _ ← catching m (fun j => if j = .cont then some .unset else none); means P X n)
  | .next b n, m => again P X b n m
  | .scope b, m => Edge.closing b (·.map (·.outlive b)) m
  | .back b old, m => Edge.closing b (fun _ => old) (tryCatch (do let _ ← m; pure .unset) fun | .ret v => pure v | _ => stuck)
noncomputable def den : List (Frame Val (Array Val)) → M Val → M Val
  | [], m => m
  | f :: K, m => den K (f.den P X m)
end

variable {P : Program} {X : Outside} {E : Env}

def lift (r : Except Jump Val) : M Val := fun s => some (r, s)
theorem Frame.den_none {f : Frame Val (Array Val)} {m : M Val} {s} (h : m s = none) : f.den P X m s = none := by
  cases f <;> simp only [Frame.den, again, catching, bind_run, tryCatch_run, Edge.closing, h, Option.map_none]
theorem Frame.den_some {f : Frame Val (Array Val)} {m m' : M Val} {s s'} (h : m s = m' s') : f.den P X m s = f.den P X m' s' := by
  cases f <;> simp only [Frame.den, again, catching, bind_run, tryCatch_run, Edge.closing, h]
theorem den_none : ∀ {K} {m : M Val} {s}, m s = none → den P X K m s = none
  | [], _, _, h => h
  | _ :: K, _, _, h => den_none (K := K) (Frame.den_none h)
theorem den_congr : ∀ {K} {m m' : M Val} {s s'}, m s = m' s' → den P X K m s = den P X K m' s'
  | [], _, _, _, _, h => h
  | _ :: K, _, _, _, _, h => den_congr (K := K) (Frame.den_some h)

theorem must_none {α β : Type} (f : α → M β) : (must none >>= f) = stuck := by funext s; rw [bind_run]; rfl
theorem must_some {α β : Type} (a : α) (f : α → M β) : (must (some a) >>= f) = f a := by funext s; rw [bind_run]; rfl
theorem stuck_bind {α β : Type} (f : α → M β) : (stuck >>= f) = stuck := by funext s; rw [bind_run]; rfl

theorem parts_eq {c h k a r} (e : parts c = some (h, k, a, r)) : means P X c = rest P X h [] ((k, a) :: r) := by
  cases c <;> cases e <;> rw [means] <;> simp only [rest, applyC] <;>
    repeat' first
      | rfl
      | (refine bind_congr fun v => ?_; cases v <;> simp only [Kind.ok, Val.nat, Val.place, must_none, must_some, if_true, Bool.false_eq_true, if_false])

theorem listed_eq (f : String) : ∀ {args l} (done : List Val), listed args = some l → (means.args P X args >>= fun r => means.call P X f (done.reverse ++ r)) = rest P X (.call f) done l := by
  intro args
  induction args <;> intro l done e <;> simp only [listed, reduceCtorEq] at e
  · cases e; rw [means.args]; simp [rest, applyC]
  · rename_i a r _ ih
    obtain ⟨l, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [means.args]
    simp only [rest, bind_assoc]
    refine bind_congr fun v => ?_
    rw [← ih _ e']
    cases v <;> simp [Kind.ok, stuck_bind]

/-! ## Code in one step -/

theorem Does.none {st nD m m'} : Does st nD (fun _ _ => none) m m' := fun _ _ _ _ _ _ e => nomatch e
theorem Does.bind {st nD a} {k : V → S → R} {m m' : M Val} {f g : Val → M Val} (ha : Does st nD a m m') (hk : ∀ v u w, V.R v u w → Does st nD (k v) (f u) (g w)) :
    Does st nD (fun s go => a s fun v s => k v s go) (m >>= f) (m' >>= g) := fun s go _ x y R e =>
  (ha s _ _ x y R e).bind fun _ _ _ _ ⟨_, s, e, r, R⟩ => hk _ _ _ r s go _ _ _ R e
theorem Does.val {st nD} {v : V} {u w} (h : v.R u w) : Does st nD (fun s go => go v s) (pure u) (pure w) := fun _ _ _ _ _ R e => .ok ⟨_, _, e, h, R⟩

theorem passes_ok {k v u w} (r : V.R v u w) (h : passes E k v = true) (s : E.strict = true) : k.ok u = true ∧ k.ok w = true := by
  cases v <;> first | (obtain ⟨rfl, rfl⟩ := r; cases k <;> simp_all [passes, Kind.ok]) | (cases k <;> simp_all [passes])
theorem Ends.test {α : Type} {st Q} {p q : Bool} {m m' : M α} {x y} (h : st = true → p = true ∧ q = true) (k : Ends st Q (m x) (m' y)) :
    Ends st Q ((if p then m else stuck) x) ((if q then m' else stuck) y) := by
  cases p
  · exact .inl ⟨by cases st <;> simp_all, .inl rfl⟩
  cases q
  · exact .inl ⟨by cases st <;> simp_all, .inr rfl⟩
  exact k

/-- The operands without their tests. -/
noncomputable def rest' (P : Program) (X : Outside) (h : Head) : List Val → List (Kind × Code) → M Val
  | done, [] => applyC P X h done
  | done, (_, c) :: r => do rest' P X h ((← means P X c) :: done) r
def Dead (P : Program) (X : Outside) (h : Head) : List Val → List (Kind × Code) → Prop
  | done, [] => ∀ s, applyC P X h done s = none
  | done, _ :: r => ∀ v, Dead P X h (v :: done) r
/-- The operation makes the tests again. -/
def Tests (P : Program) (X : Outside) (h : Head) : List Val → List (Kind × Code) → Prop
  | _, [] => True
  | done, (k, _) :: r => ∀ v, (k.ok v = false → Dead P X h (v :: done) r) ∧ Tests P X h (v :: done) r
theorem Dead.not {h} : ∀ {r done s v t}, Dead P X h done r → rest' P X h done r s ≠ some (.ok v, t)
  | [], _, s, _, _, d => by simp [rest', d s]
  | (_, c) :: r, _, s, _, _, d => by
    rw [rest', bind_run]
    split <;> [simp; exact (d _).not; simp]
theorem Tests.either {h} : ∀ {r done} (s), Tests P X h done r → rest P X h done r s = rest' P X h done r s ∨ rest P X h done r s = none ∧ ∀ v t, rest' P X h done r s ≠ some (.ok v, t)
  | [], _, _, _ => .inl rfl
  | (k, c) :: r, _, s, d => by
    rw [rest, rest', bind_run, bind_run]
    split <;> [exact .inl rfl; rename_i v t _; exact .inl rfl]
    cases e : k.ok v
    · exact .inr ⟨rfl, fun _ _ => ((d v).1 e).not⟩
    · exact (d v).2.either t
theorem parts_tests {c h k a r} (e : parts c = some (h, k, a, r)) : Tests P X h [] ((k, a) :: r) := by
  cases c <;> cases e <;> simp only [Tests, Dead, and_true] <;>
    repeat' first
      | (intro (v : Val); cases v)
      | refine ⟨?_, ?_⟩
      | (intro (h : _ = false); first | (cases h; done) | skip)
      | (intro (s : State); simp only [applyC, Val.nat, Val.place, must_none, must_some]; rfl)

def chain (E : Env) (q : Code → S → R) (h : Head) : List V → List (Kind × Code) → S → R
  | done, [] => apply E h done
  | done, (_, c) :: r => fun s go => q c s fun v s => chain E q h (v :: done) r s go
theorem chain_does {q h} : ∀ {r done x y}, Vals done x y → (∀ c ∈ r, Does E.strict E.nD (q c.2) (means P X c.2) (means P X c.2)) → Does E.strict E.nD (chain E q h done r) (rest' P X h x r) (rest' P X h y r)
  | [], _, _, _, L, _ => apply_does L
  | (_, c) :: r, done, _, _, L, k => Does.bind (a := q c) (k := fun v => chain E q h (v :: done) r) (k _ (.head _)) fun _ _ _ r => chain_does (.cons r L) fun c h => k c (.tail _ h)
theorem operation {q c h k a r} (e : parts c = some (h, k, a, r)) (H : ∀ c ∈ (k, a) :: r, Does E.strict E.nD (q c.2) (means P X c.2) (means P X c.2)) :
    Does E.strict E.nD (chain E q h [] ((k, a) :: r)) (means P X c) (means P X c) := fun s go g x y R z => by
  rw [parts_eq e]
  rcases chain_does .nil H s go g x y R z with ⟨c, n⟩ | ⟨u, x', v, y', e1, e2, t⟩
  · refine .inl ⟨c, n.imp (fun n => ?_) fun n => ?_⟩
    · exact ((parts_tests e).either x).elim (·.trans n) (·.1)
    · exact ((parts_tests e).either y).elim (·.trans n) (·.1)
  · exact .inr ⟨u, x', v, y', ((parts_tests e).either x).elim (·.trans e1) (absurd e1 <| ·.2 _ _), ((parts_tests e).either y).elim (·.trans e2) (absurd e2 <| ·.2 _ _), t⟩

theorem fixed_does : ∀ {c n}, fixed c = some n → Does E.strict E.nD (fun s go => go (.int n) s) (means P X c) (means P X c)
  | .num _, _, e => by cases e; rw [means]; exact .val ⟨rfl, rfl⟩
  | .bin o t a b, n, e => fun s go z x y R h => by
    simp only [fixed] at e
    split at e <;> [split at e; cases e] <;> [rename_i i ea _ j eb; cases e]
    refine operation (q := fun c s go => match fixed c with | some n => go (.int n) s | none => none) (c := .bin o t a b) rfl (fun c hc => ?_) s go z x y R ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · simpa only [ea] using fixed_does ea
      · simpa only [eb] using fixed_does eb
    · simp only [chain, ea, eb, apply, binA, opOf_eq, force_eq] at e ⊢
      obtain ⟨r, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2; rw [e1]; exact h

theorem Vals.length {l x y} (h : Vals l x y) : x.length = l.length ∧ y.length = l.length := by induction h <;> simp_all

section
variable {call : String → Once (List V → S → R)} (hc : ∀ f l x y, Vals l x y → Does E.strict E.nD ((call f).run l) (means.call P X f x.reverse) (means.call P X f y.reverse))
include hc
theorem quick_does (c : Code) : Does E.strict E.nD (quick E call c).ev (means P X c) (means P X c) ∧ ∀ f l x y, Vals l x y →
    Does E.strict E.nD ((quick E call c).args f l) (means.args P X c >>= fun r => means.call P X f (x.reverse ++ r)) (means.args P X c >>= fun r => means.call P X f (y.reverse ++ r)) := by
  have op {c h k a r} (e : parts c = some (h, k, a, r)) (z : (quick E call c).ev = chain E (fun c => (quick E call c).ev) h [] ((k, a) :: r))
      (H : ∀ c ∈ (k, a) :: r, Does E.strict E.nD (quick E call c.2).ev (means P X c.2) (means P X c.2)) : Does E.strict E.nD (quick E call c).ev (means P X c) (means P X c) := z ▸ operation e H
  induction c
  case unset | num | fn => exact ⟨by rw [means]; exact .val ⟨rfl, rfl⟩, fun _ _ _ _ _ => .none⟩
  case set a | cast a | span a | load a | probe a => refine ⟨op rfl rfl ?_, fun _ _ _ _ _ => .none⟩; simpa using a.1
  case bin o t a b ia ib =>
    refine ⟨?_, fun _ _ _ _ _ => by simp only [quick]; split <;> exact .none⟩
    cases e : fixed (.bin o t a b)
    · refine op rfl (by simp only [quick, e]; rfl) ?_; simpa using ⟨ia.1, ib.1⟩
    · simp only [quick, e]; exact fixed_does e
  case step a b | narrow a b | store a b => refine ⟨op rfl rfl ?_, fun _ _ _ _ _ => .none⟩; simpa using ⟨a.1, b.1⟩
  case copy a b c | fill a b c => refine ⟨op rfl rfl ?_, fun _ _ _ _ _ => .none⟩; simpa using ⟨a.1, b.1, c.1⟩
  case toInt | toPtr | apart | alloca | scope | loop | brk | cont | ret | stop => exact ⟨.none, fun _ _ _ _ _ => .none⟩
  case glob g =>
    refine ⟨fun s go z x y R e => ?_, fun _ _ _ _ _ => .none⟩
    simp only [quick, only] at e; plainly at e
    split at e <;> [rename_i hg; cases e]
    split at e <;> [rename_i B eB; cases e]
    obtain ⟨hb, rfl⟩ := get_some eB
    have := R.mem.fixed g hg
    have a := R.mem.size
    rw [means]
    simp only [Mem.extent, bind_run, look, must, act_run, Option.map_some, Array.getElem?_eq_getElem (a.1 ▸ hb), Array.getElem?_eq_getElem (a.2 ▸ hb), Option.getD_some] at this ⊢
    exact .ok ⟨_, _, e, ⟨by rw [this.2.2.1], by rw [this.2.2.2]⟩, R⟩
  case get i =>
    refine ⟨fun s go z x y R e => ?_, fun _ _ _ _ _ => .none⟩
    have r := R.vars.2.2.2 i
    simp only [quick, only] at e
    rw [means]
    simp only [act_run, Option.map_map]
    have fin {v} (e : go v s = some z) (r : v.R (x.vars.getD i .unset) (y.vars.getD i .unset)) (k : E.strict = true → x.vars.getD i .unset ≠ .unset ∧ y.vars.getD i .unset ≠ .unset) :
        Ends E.strict (After E.strict E.nD go z) ((x.vars[i]?.filter (· != .unset)).map fun a => (.ok a, x)) ((y.vars[i]?.filter (· != .unset)).map fun a => (.ok a, y)) := by
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?] at r k
      generalize a : x.vars[i]?.filter (· != .unset) = a'
      generalize b : y.vars[i]?.filter (· != .unset) = b'
      rcases a' with _ | u
      · exact .inl ⟨by cases h : E.strict <;> [rfl; (cases c : x.vars[i]? <;> simp_all)], .inl rfl⟩
      rcases b' with _ | w
      · exact .inl ⟨by cases h : E.strict <;> [rfl; (cases c : y.vars[i]? <;> simp_all)], .inr rfl⟩
      rw [Option.filter_eq_some_iff] at a b
      exact .ok ⟨_, _, e, by simpa [a.1, b.1] using r, R⟩
    unfold Many.get at r
    generalize (getter i).run s.vars = v at e r
    cases v <;> simp only [] at e
    case unset => cases e
    case pub | sec => cases l : E.strict <;> rw [l] at e <;> [exact l ▸ fin e r (not_strict l); cases e]
    all_goals exact fin e r fun _ => by rw [r.1, r.2]; simp
  case seq a b => exact ⟨by rw [means]; simp only [quick, only]; exact .bind a.1 fun _ _ _ _ => b.1, fun _ _ _ _ _ => .none⟩
  case ite c a b =>
    refine ⟨?_, fun _ _ _ _ _ => .none⟩
    rw [means]; simp only [quick, only]
    refine .bind c.1 fun v u w r s go z x y R e => ?_
    cases v <;> try cases e
    all_goals obtain ⟨rfl, rfl⟩ := r
    · rename_i n
      cases n
      · exact .some' (.see (b.1 _ _ _ _ _ (R.see _) e))
      · exact .some' (.see (a.1 _ _ _ _ _ (R.see _) e))
    all_goals exact .some' (.see (a.1 _ _ _ _ _ (R.see _) e))
  case call g args _ ih =>
    refine ⟨?_, fun _ _ _ _ _ => by cases g <;> exact .none⟩
    cases g <;> try exact .none
    rw [means, means, pure_bind]
    exact ih.2 _ _ _ _ .nil
  case nil => exact ⟨.none, fun f l x y L => by rw [means.args]; simpa [quick] using hc f l x y L⟩
  case arg a r =>
    refine ⟨.none, fun f l x y L => ?_⟩
    rw [means.args]
    simp only [bind_assoc, quick]
    refine .bind a.1 fun v u w rv s go z x' y' R e => ?_
    obtain ⟨c, e⟩ : passes E .value v = true ∧ (quick E call _).args f (v :: l) s go = some z := by
      cases v <;> first | exact ⟨rfl, e⟩ | (cases h : E.strict <;> simp only [h, cond_true, cond_false, reduceCtorEq] at e; exact ⟨by simp [passes, h], e⟩) | cases e
    have := r.2 f _ _ _ (.cons rv L) s go z x' y' R e
    have t (u : Val) (m : M (List Val)) (k : List Val → M Val) : ((if u = .unset then stuck else do pure (u :: (← m))) >>= k) = if Kind.ok .value u then m >>= fun r => k (u :: r) else stuck := by
      cases u <;> simp [Kind.ok, stuck_bind]
    rw [t, t]
    exact .test (passes_ok rv c) (by simpa using this)

theorem swift_does (c : Code) : Does E.strict E.nD (swift E call c).ev (means P X c) (means P X c) := (swift_eq c).1 ▸ (quick_does hc c).1

theorem ending_does : ∀ (c : Code) s go z x y, Rel E.strict E.nD s x y → (ending E call c).run s go = some z → E.strict = false ∧ (means P X c x = none ∨ means P X c y = none) ∨
    ∃ u x' w y', means P X c x = some (.error (.ret u), x') ∧ means P X c y = some (.error (.ret w), y') ∧ After E.strict E.nD go z u x' w y' := by
  intro c
  induction c <;> intro s go z x y R e <;> simp only [ending, reduceCtorEq] at e <;> rw [means] <;> simp only [bind_run]
  case seq a b _ ih =>
    rcases swift_does hc a _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, _, _, e, _, R⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    · rw [e1, e2]; exact ih _ _ _ _ _ R e
  case ite c a b _ ia ib =>
    rw [(swift_eq c).2.1, ← (swift_eq c).1] at e
    rcases swift_does hc c _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, v, _, e, r, R⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    rw [e1, e2]
    cases v <;> try cases e
    all_goals obtain ⟨rfl, rfl⟩ := r
    · rename_i n
      cases n
      · exact ib _ _ _ _ _ (R.see [.turn false]) e
      · exact ia _ _ _ _ _ (R.see [.turn true]) e
    all_goals exact ia _ _ _ _ _ (R.see [.turn true]) e
  case ret a _ =>
    rcases swift_does hc a _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, q⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    · rw [e1, e2]; exact .inr ⟨_, _, _, _, rfl, rfl, q⟩

theorem straight_does : ∀ c : Code, Does E.strict E.nD (straight E call c).run (tryCatch (do let _ ← means P X c; pure .unset) fun | .ret v => pure v | _ => stuck)
    (tryCatch (do let _ ← means P X c; pure .unset) fun | .ret v => pure v | _ => stuck) := by
  have plain (c) : Does E.strict E.nD (fun s go => (swift E call c).ev s fun _ s => go .unset s) (tryCatch (do let _ ← means P X c; pure .unset) fun | .ret v => pure v | _ => stuck)
      (tryCatch (do let _ ← means P X c; pure .unset) fun | .ret v => pure v | _ => stuck) := fun s go z x y R e => by
    simp only [tryCatch_run, bind_run]
    rcases swift_does hc c _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, _, _, e, _, R⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    · rw [e1, e2]; exact .ok ⟨_, _, e, ⟨rfl, rfl⟩, R⟩
  intro c
  induction c
  case seq a b _ ih =>
    intro s go z x y R e
    rw [means]
    simp only [tryCatch_run, bind_run] at ih ⊢
    rcases swift_does hc a _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, _, _, e, _, R⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    · rw [e1, e2]; simpa only [tryCatch_run, bind_run] using ih _ _ _ _ _ R e
  case ret a _ =>
    intro s go z x y R e
    rw [means]
    simp only [tryCatch_run, bind_run]
    rcases swift_does hc a _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, q⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    · rw [e1, e2]; exact .ok q
  case loop b _ _ _ =>
    intro s go z x y R e
    rw [means]
    simp only [tryCatch_run, bind_run, catching]
    rcases ending_does hc b _ _ _ _ _ R e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, q⟩
    · exact .inl ⟨a, .inl (by rw [n])⟩
    · exact .inl ⟨a, .inr (by rw [n])⟩
    · rw [e1, e2]; exact .ok q
  all_goals simp only [straight]; exact plain _
end

theorem bound_holds {ρ} {z : ρ} : ∀ {l x y n k}, Vals l x y → n ≤ 4680 → (bound n).run l k = some z → l.length = n ∧ ∃ t, k t = some z ∧ ∀ i, (t.get i).R (x.reverse.getD i .unset) (y.reverse.getD i .unset)
  | _, _, _, 0, _, .nil, _, e => ⟨rfl, _, e, fun i => by rw [Many.get, getter_nil]; exact ⟨rfl, rfl⟩⟩
  | _, _, _, n + 1, _, .cons (l := l) r L, h, e => by
    obtain ⟨rfl, t, e, ih⟩ := bound_holds L (by omega) e
    rw [setter_eq] at e
    refine ⟨rfl, _, e, fun i => ?_⟩
    have := L.length
    have ih := ih i
    rw [Many.get_set _ _ _ (by omega)]
    simp only [List.reverse_cons, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_reverse, this] at ih ⊢
    split
    · subst i; simpa using r
    · split
      · exact ih
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)] at ih ⊢; exact ih

theorem bound_of {ρ} {z : ρ} {n l k} (e : (bound' n).run l k = some z) : (bound n).run l k = some z := by
  unfold bound' at e
  split at e <;> try exact e
  all_goals dsimp only at e; split at e <;> [exact e; cases e]

theorem Mems.shrunk {st nD h x y b} (M : Mems st nD h x y) (l : nD ≤ b) : Mems st nD (shrunk h b) (x.shrink b) (y.shrink b) := by
  have t : (Step.shrunk h b).t = h.t := by unfold Step.shrunk; plainly; split <;> rfl
  have top : (Step.shrunk h b).top = min b h.top := by unfold Step.shrunk; plainly; split <;> [dsimp only; skip] <;> omega
  have := M.size; have := M.room; have := M.low
  have at' {m : Mem} {c} (h : c < b) : (m.shrink b)[c]? = m[c]? := by rw [Taint.shrunk, if_pos h]
  refine ⟨by simp [top]; omega, by omega, by omega, fun c hc o => ?_, fun c hc => ?_, fun s c hc => ?_⟩ <;> rw [t]
  · simpa only [Mem.cell, at' (show c < b by omega)] using M.cells c (by omega) o
  · simpa only [Mem.opened, Mem.extent, at' (show c < b by omega)] using M.fixed c hc
  · simpa only [Fit, Mem.opened, Mem.extent, Mem.aligned, at' (show c < b by omega)] using M.shape s c (by omega)

/-- What the proofs take of the table of functions, of the functions outside, and of the last test. -/
structure Env.Ok (E : Env) (P : Program) (X : Outside) (Post : Val → Mem → Val → Mem → Prop) : Prop where
  look : ∀ f o, E.look f = some o → P.funcs.lookup f = o.map Prod.fst ∧ (∀ F, o = some (F, .shows) → F = showWords) ∧ ∀ F, o = some (F, .bytes) → F = fromBytes
  out : ∀ f l h v h' x y, E.out f l h = some (v, h') → Mems E.strict E.nD h x y → E.strict = false ∧ (X f l x = none ∨ X f l y = none) ∨
    ∃ u x' w y', X f l x = some (u, x') ∧ X f l y = some (w, y') ∧ v.R u w ∧ Mems E.strict E.nD h' x' y'
  fin : ∀ v h u x w y, E.fin v h = true → v.R u w → Mems E.strict E.nD h x y → Post u x w y

theorem call_some {f F l} {x : State} (e : P.funcs.lookup f = some F) (h : l.length = F.params ∧ F.params ≤ F.vars) :
    means.call P X f l x = Frame.den P X (.back x.mem.size x.vars) (means P X F.body) (entered F f l x) := call_eq e h
theorem enter_rel {F l k z s x y u w} (f) (e : (enter F).run l s k = some z) (L : Vals l u w) (R : Rel E.strict E.nD s x y) :
    (u.reverse.length = F.params ∧ w.reverse.length = F.params ∧ F.params ≤ F.vars ∧ E.nD ≤ s.heap.top) ∧ ∃ t, k t = some z ∧ Rel E.strict E.nD t (entered F f u.reverse x) (entered F f w.reverse y) := by
  unfold enter at e; plainly at e
  split at e <;> [rename_i c; cases e]
  obtain ⟨n, t, e, h⟩ := bound_holds L (by omega) (bound_of e)
  have := L.length
  refine ⟨⟨by simp; omega, by simp; omega, c.1, R.mem.low⟩, _, e, ⟨by simp [entered]; omega, by simp [entered]; omega, c.2, fun i => ?_⟩, R.mem, by simp [entered, R.seen]⟩
  have k (l : List Val) (n) : (l.toArray ++ Array.replicate n Val.unset).getD i .unset = l.getD i .unset := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append, List.size_toArray, List.getElem?_toArray, Array.getElem?_replicate, List.getD_eq_getElem?_getD]
    split <;> [rfl; rw [List.getElem?_eq_none (by omega)]]; split <;> rfl
  simp only [entered, k]
  exact h i

section
variable {Post : Val → Mem → Val → Mem → Prop} (O : E.Ok P X Post)
include O
theorem inline_does : ∀ d f l x y, Vals l x y → Does E.strict E.nD ((inline E d f).run l) (means.call P X f x.reverse) (means.call P X f y.reverse)
  | 0, _, _, _, _, _ => .none
  | d + 1, f, l, u, w, L => fun s go z x y R e => by
    have whole := e
    simp only [inline] at e
    split at e <;> [rename_i F eF; rename_i F eF; cases e]
    case h_2 =>
      dsimp only at e
      split at e <;> [rename_i n p; cases e]
      rcases L with _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩
      obtain ⟨rfl, rfl⟩ := r1; obtain ⟨rfl, rfl⟩ := r2
      obtain ⟨l, -, k⟩ := O.look _ _ eF
      cases k _ rfl
      exact bytes_ends l R e
    obtain ⟨c, t, e, R'⟩ := enter_rel f ((inline_once d eF ..).symm.trans whole) L R
    rw [call_some (O.look _ _ eF).1 ⟨c.1, c.2.2.1⟩, call_some (O.look _ _ eF).1 ⟨c.2.1, c.2.2.1⟩, ← R.mem.size.1, ← R.mem.size.2]
    simp only [Frame.den, Edge.closing]
    rcases straight_does (inline_does d) F.body _ _ _ _ _ R' e with ⟨a, n | n⟩ | ⟨_, _, _, _, e1, e2, _, _, e, r, R2⟩
    · exact .inl ⟨a, .inl (by rw [n]; rfl)⟩
    · exact .inl ⟨a, .inr (by rw [n]; rfl)⟩
    · rw [e1, e2]; exact .ok ⟨_, _, e, r.outlive _, R.vars, R2.mem.shrunk c.2.2.2, R2.seen⟩
theorem fast_does (c : Code) : Does E.strict E.nD (fast E c).ev (means P X c) (means P X c) := swift_does (inline_does O 6) c
omit O in
theorem fast_num (c s kn kv) : (fast E c).num s kn kv = (fast E c).ev s (sorted kn kv) := by unfold fast; rw [(swift_eq c).2.1, (swift_eq c).1]
end

end NistP.Small.Step
