import Sylvanite.Proof.Impl.Tokens.Serve
import Sylvanite.Proof.Impl.Tokens.EngineShape
/-! How the objects of engine.rs correspond to those of the unlinkability game. -/
open Aeneas Aeneas.Std sylvanite_tokens machine
namespace Sylvanite.Impl.Tok.Engine
open Final hiding Bytes
open Final.Model Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Comp Shape

variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {code : U8}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} (ρ : Runs I code S H)

def KeyRel (t : S.Clients) (e : engine.Engine K St) (y : Obj) : Prop :=
  Option.Rel (fun k i => ∃ c, t.keys[i]? = some (some c) ∧ ρ.ck k c) e.key y.key

def Sess (t : S.Clients) (e : engine.Engine K St) (y : Obj) : Prop :=
  List.Forall₂ (fun s j => ∃ k ∈ e.key, ∃ a st, t.sessions[j]? = some (some (a, st)) ∧ ρ.st k s st)
    (e.states.val.drop e.next.val) y.opened ∧ y.opened.Nodup ∧ e.next.val ≤ e.states.length

/-- What does not change while an action is performed. -/
structure Base (o : Object K St) (key : Tok.Bytes) (y : Obj) : Prop where
  cfg : y.cfg = o.now.config
  mem : y.mem = o.now.memory
  pos : y.pos = o.now.at
  wallet : y.wallet = o.wallet
  suite : o.now.engine.code = code
  secret : bytesV o.now.engine.secret.val = key
  fresh : ∃ x, o.fresh = ⟨y.cfg, y.fresh, .Idle, 0#u64, ⟨code, o.now.engine.secret, none, .new _, 0#usize, false, x⟩⟩

structure ObjRel (t : S.Clients) (o : Object K St) (x : Note) (y : Obj) : Prop where
  base : Base (code := code) o x.key y
  todo : y.todo = o.todo
  last : ∀ a ∈ o.todo, x.last = some (redact a) ∧ (x.began = o.now.began ∧ x.drawn = o.now.engine.drawn) ∧ Fits y.pos a ∧ o.now.engine.states.length ≤ room y.pos
  key : KeyRel ρ t o.now.engine y
  sess : Sess ρ t o.now.engine y

/-- All objects but number `n` are related, and none shares a session with `l`. -/
structure Rest (n : Option ℕ) (l : List ℕ) (w : Site K St) (v : List Note) (g : World) (t : S.Clients) : Prop where
  wallets : w.wallets = g.wallets
  headers : w.headers = g.headers
  refs : w.refs = g.refs
  loads : g.loads = t.keys.length
  starts : g.starts = t.sessions.length
  len : w.objs.length = v.length ∧ g.objs.length = v.length
  obj : ∀ m o x y, some m ≠ n → w.objs[m]? = some o → v[m]? = some x → g.objs[m]? = some y →
    ObjRel ρ t o x y ∧ ∀ j ∈ l, j ∉ y.opened
  apart : ∀ m m' y y' j, some m ≠ n → some m' ≠ n → g.objs[m]? = some y → g.objs[m']? = some y' →
    j ∈ y.opened → j ∈ y'.opened → m = m'

abbrev Rel (w : Site K St) (s : List Note × World × S.Clients) : Prop := Rest ρ none [] w s.1 s.2.1 s.2.2

variable {ρ} {t t' : S.Clients} {w : Site K St} {v : List Note} {g : World}

theorem Sess.lt {e y} (h : Sess ρ t e y) : ∀ j ∈ y.opened, j < t.sessions.length := fun j hj => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  obtain ⟨_, _, _, _, e, _⟩ := (List.forall₂_iff_get.1 h.1).2 i (h.1.length_eq ▸ hi) hi
  exact (List.getElem?_eq_some_iff.1 e).1

theorem Sess.mono {e y} (h : Sess ρ t e y) (hs : ∀ j ∈ y.opened, t'.sessions[j]? = t.sessions[j]?) : Sess ρ t' e y := by
  refine ⟨?_, h.2⟩
  have := h.1
  generalize e.states.val.drop e.next.val = a, y.opened = b at this hs
  induction this with
  | nil => exact .nil
  | cons x _ ih => exact .cons (by rw [hs _ (by simp)]; exact x) (ih fun j hj => hs j (by simp [hj]))

theorem KeyRel.mono {e y} (h : KeyRel ρ t e y) (hk : ∀ (i : ℕ) c, t.keys[i]? = some c → t'.keys[i]? = some c) :
    KeyRel ρ t' e y := by
  unfold KeyRel at *
  generalize e.key = a, y.key = b at h
  cases h with
  | none => exact .none
  | some x => exact .some (x.imp fun _ x => ⟨hk _ _ x.1, x.2⟩)

theorem snoc_get {α} {l : List α} {x c} {i : ℕ} (h : l[i]? = some c) : (l ++ [x])[i]? = some c := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

/-- Sets object `n` aside. -/
theorem Rest.take (h : Rest ρ none [] w v g t) {n o} (ho : w.objs[n]? = some o) :
    ∃ x y, v[n]? = some x ∧ g.objs[n]? = some y ∧ ObjRel ρ t o x y ∧ Rest ρ (some n) y.opened w v g t := by
  have lt := (List.getElem?_eq_some_iff.1 ho).1
  have hx := List.getElem?_eq_getElem (h.len.1 ▸ lt)
  have hy := List.getElem?_eq_getElem (l := g.objs) (i := n) (by have := h.len; omega)
  refine ⟨_, _, hx, hy, (h.obj n _ _ _ (by simp) ho hx hy).1, { h with
    obj := fun m o x y ne a b c => ⟨(h.obj m o x y (by simp) a b c).1, fun j hj hj' => ?_⟩
    apart := fun m m' y y' j _ _ => h.apart m m' y y' j (by simp) (by simp) }⟩
  exact ne (congrArg some (h.apart m n _ _ j (by simp) (by simp) c hy hj' hj))

theorem Rest.note {n l} (h : Rest ρ (some n) l w v g t) (f) : Rest ρ (some n) l w (v.modify n f) g t :=
  { h with
    len := by simpa using h.len
    obj := fun m o x y ne a b c => h.obj m o x y ne a (by
      rwa [List.getElem?_modify_ne _ _ (by simpa [eq_comm] using ne)] at b) c }

/-- Puts it back. -/
theorem Rest.put {n l} (h : Rest ρ (some n) l w v g t) {o x y} (r : ObjRel ρ t o x y) (sub : ∀ j ∈ y.opened, j ∈ l)
    {v'} (hv : v'.length = v.length) (hn : ∀ z ∈ v'[n]?, z = x) (hm : ∀ m, m ≠ n → v'[m]? = v[m]?) (hd) :
    Rest ρ none [] { w with objs := w.objs.set n o, headers := w.headers ++ hd } v'
      { g with objs := g.objs.set n y, headers := g.headers ++ hd } t where
  wallets := h.wallets
  headers := by simp [h.headers]
  refs := h.refs
  loads := h.loads
  starts := h.starts
  len := by simp [hv, h.len]
  obj m o' x' y' _ a b c := by
    refine ⟨?_, by simp⟩
    by_cases e : m = n
    · subst e
      obtain rfl := hn _ b
      obtain rfl : o = o' := by simp [List.getElem?_set] at a; exact a.2
      obtain rfl : y = y' := by simp [List.getElem?_set] at c; exact c.2
      exact r
    · rw [List.getElem?_set_ne (Ne.symm e)] at a c
      exact (h.obj m _ _ _ (by simpa using e) a (hm m e ▸ b) c).1
  apart m m' a a' j _ _ e e' hj hj' := by
    have other : ∀ m a, m ≠ n → (g.objs.set n y)[m]? = some a → j ∈ a.opened → j ∉ y.opened := fun m a ne e hj hy => by
      rw [List.getElem?_set_ne ne.symm] at e
      have lt := (List.getElem?_eq_some_iff.1 e).1
      exact (h.obj m _ _ _ (by simpa using ne) (List.getElem?_eq_getElem (by have := h.len; omega))
        (List.getElem?_eq_getElem (h.len.2 ▸ lt)) e).2 j (sub j hy) hj
    have own : ∀ a, (g.objs.set n y)[n]? = some a → a = y := fun a e => by
      simp [List.getElem?_set] at e; exact e.2.symm
    by_cases c : m = n <;> by_cases c' : m' = n
    · rw [c, c']
    · exact (other m' a' c' e' hj' (own a (c ▸ e) ▸ hj)).elim
    · exact (other m a c e hj (own a' (c' ▸ e') ▸ hj')).elim
    · dsimp only at e e'
      rw [List.getElem?_set_ne (Ne.symm c)] at e; rw [List.getElem?_set_ne (Ne.symm c')] at e'
      exact h.apart m m' a a' j (by simpa using c) (by simpa using c') e e' hj hj'

/-- The OPRF clients change in keys and in sessions that the other objects do not hold. -/
theorem Rest.move {n l l'} (h : Rest ρ n l w v g t) {w' : Site K St} {g' : World} (ow : w'.objs = w.objs) (og : g'.objs = g.objs)
    (h1 : w'.wallets = g'.wallets) (h2 : w'.headers = g'.headers) (h3 : w'.refs = g'.refs)
    (h4 : g'.loads = t'.keys.length) (h5 : g'.starts = t'.sessions.length)
    (hk : ∀ (i : ℕ) c, t.keys[i]? = some c → t'.keys[i]? = some c)
    (hs : ∀ j < t.sessions.length, j ∉ l → t'.sessions[j]? = t.sessions[j]?)
    (hl : ∀ j ∈ l', j ∈ l ∨ t.sessions.length ≤ j) : Rest ρ n l' w' v g' t' where
  wallets := h1
  headers := h2
  refs := h3
  loads := h4
  starts := h5
  len := ow ▸ og ▸ h.len
  obj m o x y ne a b c := by
    obtain ⟨r, d⟩ := h.obj m o x y ne (ow ▸ a) b (og ▸ c)
    exact ⟨{ r with key := r.key.mono hk, sess := r.sess.mono fun j hj => hs j (r.sess.lt j hj) fun x => d j x hj },
      fun j hj hy => (hl j hj).elim (fun x => d j x hy) fun x => (r.sess.lt j hy).not_ge x⟩
  apart := og ▸ h.apart

theorem val_enter (c : engine.Client K St) (pos a) : engine.enter c pos a = .ok (a, { c with
    «at» := pos, engine := if ends a then { c.engine with states := .new _, next := 0#usize } else c.engine }) := by
  cases a <;> simp [engine.enter, engine.clear, ends]

/-- After the machine has run with result `r`. -/
theorem enter_rel {n l} (h : Rest ρ (some n) l w v g t) {o o' : Object K St} {z : Note} {y m} (b : Base (code := code) o' z.key y)
    (e1 : o'.fresh = o.fresh) (e2 : o'.wallet = o.wallet) (hz : v[n]? = some z) 
    (k : KeyRel ρ t o'.now.engine y) (r : Result ((At × Action) × Memory)) (bg : (val r).isSome → z.began = o'.now.began ∧ z.drawn = o'.now.engine.drawn) (gd : Post r fun r => Good m r.1)
    (hm : o'.now.engine.states.length ≤ m)
    (s : Post r fun r => ends r.1.2 ∨ Sess ρ t o'.now.engine y ∧ ∀ j ∈ y.opened, j ∈ l) (pos) :
    let a := w.enter n o (r >>= fun x => engine.enter { o'.now with memory := x.2, «at» := pos } x.1.1 x.1.2)
    let a' := g.enter n y r
    a.1 = a'.1 ∧ Rest ρ none [] a.2 (saw v n a'.1) a'.2 t := by
  obtain ⟨er, fr⟩ := b.fresh
  simp only [Site.enter, World.enter, val_bind]
  rcases e : val r with _ | ⟨⟨pos', a⟩, mem⟩
  · refine ⟨rfl, ?_⟩
    have := h.put (x := z) (v' := v) (o := { o with now := o.fresh, todo := none })
      (y := { y with pos := .Idle, todo := none, key := none, opened := [], mem := y.fresh })
      ⟨⟨by simp [← e1, fr], by simp [← e1, fr], by simp [← e1, fr], b.wallet.trans e2, by simp [← e1, fr],
        by simpa [← e1, fr] using b.secret, er, by simp [← e1, fr]⟩, rfl, by simp, by simp [KeyRel, ← e1, fr],
        by simp [Sess, ← e1, fr]⟩ (by simp) rfl (by simp [hz]) (by simp) []
    simpa [saw] using this
  have gd := gd _ (val_some.1 e)
  have s := s _ (val_some.1 e)
  simp only [Option.bind_some, val_enter, val_ok, saw, Option.elim]
  refine ⟨trivial, ?_⟩
  suffices Rest ρ none [] { w with
      objs := w.objs.set n { o with
        now := { o'.now with memory := mem, «at» := pos', engine := if ends a then
          { o'.now.engine with states := .new _, next := 0#usize } else o'.now.engine }
        todo := if ends a then none else some a }
      headers := w.headers ++ match a with | .Header h => [some (bytesV h.val)] | _ => [] }
      (v.modify n ({ · with last := redact a })) { g with
      objs := g.objs.set n { y with mem, pos := pos', todo := if ends a then none else some a
                                    opened := if ends a then [] else y.opened }
      headers := g.headers ++ match a with | .Header h => [some (bytesV h.val)] | _ => [] } t by
    cases a <;> exact this
  refine h.put (x := { z with last := redact a }) ?_ ?_ (by simp) (by simp [hz]) (fun m ne => by simp [List.getElem?_modify, ne.symm]) _
  · cases c : ends a
    · simp only [c, Bool.false_eq_true, false_or] at gd s
      exact ⟨⟨b.cfg, rfl, rfl, b.wallet.trans e2, b.suite, b.secret, er, e1 ▸ fr⟩, rfl, fun _ ha => by
        cases ha; exact ⟨rfl, bg (by simp [e]), gd.2, hm.trans (gd.1.resolve_left (by simp [c]))⟩, k, s.1⟩
    · exact ⟨⟨b.cfg, rfl, rfl, b.wallet.trans e2, b.suite, b.secret, er, e1 ▸ fr⟩, rfl, by simp, k, by simp [Sess]⟩
  · cases c : ends a
    · exact (s.resolve_left (by simp [c])).2
    · simp

end Sylvanite.Impl.Tok.Engine
