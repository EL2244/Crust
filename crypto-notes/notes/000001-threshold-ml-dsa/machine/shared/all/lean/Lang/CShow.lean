import Lang.CSound
import Lang.EraseLow
import Lang.Loud
/-! What the C text of an expression lays open to branches and timing is public. -/
namespace Threshold.Lang.C

variable {s t : St} {a b c : E} {x y x' y' : Nat} {w w' : W} {h : Head} {sc : List Nat} {l : Bool}
def Alike (s t : St) (e : E) : Prop := e.shows s = e.shows t
theorem Alike.upTo (ha : Alike s t a) : Alike s t (a.upTo w) := by unfold E.upTo; split <;> exact ha
theorem Alike.cut (ha : Alike s t a) : Alike s t (cut w a) := by unfold C.cut; split <;> exact ha
theorem Alike.bin {o : B} (ha : Alike s t a) (hb : Alike s t b) (h1 : o = .add ∨ o = .sub ∨ o = .and ∨ o = .xor ∨ o = .or) : Alike s t (.bin o a b) := by
  unfold Alike at *; rcases h1 with rfl | rfl | rfl | rfl | rfl <;> simp only [E.shows, B.shows, ha, hb]
theorem Alike.both {o : B} (ha : Alike s t a) (hb : Alike s t b) (ea : a.eval s = a.eval t) (eb : b.eval s = b.eval t) : Alike s t (.bin o a b) := by
  unfold Alike at *; cases o <;> simp only [E.shows, B.shows, ha, hb, ea, eb]
theorem Alike.shift {o : B} (ha : Alike s t a) (hb : Alike s t b) (eb : b.eval s = b.eval t) (h1 : o = .shl ∨ o = .shr) : Alike s t (.bin o a b) := by
  unfold Alike at *; rcases h1 with rfl | rfl <;> simp only [E.shows, B.shows, ha, hb, eb]
theorem Alike.ring {o : B} (ha : Alike s t a) (hb : Alike s t b) (h1 : o = .add ∨ o = .sub) : Alike s t (ring o w a b) := by
  unfold C.ring; split <;> exact .bin ha hb (by rcases h1 with rfl | rfl <;> simp)
theorem Alike.mul (ha : Alike s t a) (hb : Alike s t b) (a1 : Rep s a x w) (a2 : Rep t a x' w) (b1 : Rep s b y w) (b2 : Rep t b y' w)
    (k : w = .u64 → x / 2 ^ 32 = x' / 2 ^ 32 ∧ y / 2 ^ 32 = y' / 2 ^ 32) : Alike s t (.bin .mul a b) := by
  unfold Alike at *
  simp only [E.shows, B.shows, ha, hb, a1.u.ev, a2.u.ev, b1.u.ev, b2.u.ev, Option.map_some]
  split
  · rename_i q
    have : w = .u64 := by rcases Plain.join a1.ty b1.ty with p | p | p <;> first | exact p.2 | (rw [p] at q; exact absurd q (by decide))
    have := k this
    rw [show (x : Int) / 2 ^ 32 = x' / 2 ^ 32 by omega, show (y : Int) / 2 ^ 32 = y' / 2 ^ 32 by omega]
  · rfl
/-- A helper whose body shows the same on both lists of arguments. -/
theorem Alike.app {f : Fn} {es : List E} {vs vs' : List Nat} (he : E.showsAll s es = E.showsAll t es) (p : Args s (f.ps.map (·.2)) es vs)
    (q : Args t (f.ps.map (·.2)) es vs') (k : Alike ⟨vs.toArray, #[]⟩ ⟨vs'.toArray, #[]⟩ f.body) : Alike s t (f.app es) := by
  unfold Alike at *; simp only [Fn.app, E.shows, he, p.pass, q.pass, Option.getD_some, k]
theorem Alike.fixed {f : Fn} {es : List E} (he : E.showsAll s es = E.showsAll t es) (k : ∀ s t, Alike s t f.body) : Alike s t (f.app es) := by
  unfold Alike at *; simp only [Fn.app, E.shows, he]; rw [k]
theorem all2 (ha : Alike s t a) (hb : Alike s t b) : E.showsAll s [a, b] = E.showsAll t [a, b] := by unfold Alike at *; simp only [E.showsAll, ha, hb]
theorem Alike.cmp {plain : Bool} {o : B} {f g : Fn} (ha : Alike s t a) (hb : Alike s t b) (k : plain = true → a.eval s = a.eval t ∧ b.eval s = b.eval t)
    (hf : ∀ s t, Alike s t f.body) (hg : ∀ s t, Alike s t g.body) : Alike s t (if plain then .bin o a b else (if w == .u64 then g else f).app [a, b]) := by
  split
  · exact .both ha hb (k ‹_›).1 (k ‹_›).2
  · split <;> exact .fixed (all2 ha hb) ‹_›

theorem Alike.op {o : Op} {plain : Bool} (ha : Alike s t a) (hb : Alike s t b) (a1 : Rep s a x w) (a2 : Rep t a x' w)
    (b1 : Rep s b y (if o.isShift then .u64 else w)) (b2 : Rep t b y' (if o.isShift then .u64 else w)) (k1 : o.first = true ∨ plain = true → x = x')
    (k2 : o.second = true ∨ plain = true → y = y') (k3 : o.wide w = true → x / 2 ^ 32 = x' / 2 ^ 32 ∧ y / 2 ^ 32 = y' / 2 ^ 32) :
    Alike s t (op plain o w a b) := by
  have ea : o.first = true ∨ plain = true → a.eval s = a.eval t := fun k => by rw [a1.u.ev, a2.u.ev, k1 k]
  have eb : o.second = true ∨ plain = true → b.eval s = b.eval t := fun k => by rw [b1.u.ev, b2.u.ev, k2 k]
  have cmp := fun k => And.intro (ea (.inr k)) (eb (.inr k))
  cases o <;> simp only [Op.isShift, if_true, Bool.false_eq_true, if_false, Op.wide, beq_iff_eq] at b1 b2 k3
  case add | wadd => exact (ha.ring hb (.inl rfl)).cut
  case sub | wsub => exact (ha.ring hb (.inr rfl)).cut
  case mul | wmul =>
    simp only [C.op]; split
    · rename_i k
      have m := Nat.le_trans k (show 16 ≤ W.u32.bits by decide)
      exact Alike.mul (w := .u32) ha.upTo hb (a1.mono m).upTo.1 (a2.mono m).upTo.1 (b1.mono m) (b2.mono m) nofun
    · unfold C.ring; split
      · exact ha.mul hb a1 a2 b1 b2 k3
      · exact Alike.mul (a := .cast _ a) ha hb (a1.keep a1.lt) (a2.keep a2.lt) b1 b2 k3
  case shl | wshl => exact (ha.upTo.shift hb (eb (.inl rfl)) (.inl rfl)).cut
  case shr => simp only [C.op]; split <;> first | exact ha.upTo.shift hb (eb (.inl rfl)) (.inr rfl) | exact ha.shift hb (eb (.inl rfl)) (.inr rfl)
  case and | xor | or => exact ha.bin hb (by simp)
  case div | mod => exact ha.both hb (ea (.inl rfl)) (eb (.inl rfl))
  case lt | le | eq | ne => exact ha.cmp hb cmp (fun _ _ => rfl) fun _ _ => rfl
  case rotl =>
    obtain rfl := k2 (.inl rfl)
    refine .app (f := rotl w) (all2 ha hb) (.cons (of_ne w) a1.u (of_lim w ▸ a1.lt) (.cons (by decide) b1.u b1.lt .nil))
      (.cons (of_ne w) a2.u (of_lim w ▸ a2.lt) (.cons (by decide) b2.u b2.lt .nil)) ?_
    cases w <;> rfl
  case mulhi =>
    refine .app (f := mulhi w) (all2 ha hb) (.cons (of_ne w) a1.u (of_lim w ▸ a1.lt) (.cons (of_ne w) b1.u (of_lim w ▸ b1.lt) .nil))
      (.cons (of_ne w) a2.u (of_lim w ▸ a2.lt) (.cons (of_ne w) b2.u (of_lim w ▸ b2.lt) .nil)) ?_
    have v : ∀ {x y : Nat} (u : Ty), u ≠ .int → x < w.lim → y < w.lim → w.lim ≤ 2 ^ u.bits →
        (E.cast u (.var "a" (.of w) 0)).eval ⟨[x, y].toArray, #[]⟩ = some (x : Int) ∧ (E.var "b" (.of w) 1).eval ⟨[x, y].toArray, #[]⟩ = some (y : Int) :=
      fun u hu hx hy k => ⟨((U.var (v := _) (of_ne w) rfl (of_lim w ▸ hx)).keep hu (Nat.lt_of_lt_of_le hx k)).ev, (U.var (of_ne w) rfl (of_lim w ▸ hy)).ev⟩
    have := a1.lt; have := a2.lt; have := b1.lt; have := b2.lt
    cases w
    case u8 | u16 => rfl
    case u32 =>
      have p := v .u64 (by decide) a1.lt b1.lt (by decide); have q := v .u64 (by decide) a2.lt b2.lt (by decide)
      simp only [Alike, C.mulhi, two, fn, E.shows, B.shows, List.getD_cons_zero, List.getD_cons_succ, p, q, Option.map_some, W.lim, W.bits] at *
      rw [show (x : Int) / 2 ^ 32 = x' / 2 ^ 32 by omega, show (y : Int) / 2 ^ 32 = y' / 2 ^ 32 by omega]; rfl
    case u64 =>
      have p := v .u128 (by decide) a1.lt b1.lt (by decide); have q := v .u128 (by decide) a2.lt b2.lt (by decide)
      have := k3 rfl
      simp only [Alike, C.mulhi, two, fn, E.shows, B.shows, List.getD_cons_zero, List.getD_cons_succ, p, q, Option.map_some] at *
      rw [show (x : Int) / 2 ^ 32 = x' / 2 ^ 32 by omega, show (y : Int) / 2 ^ 32 = y' / 2 ^ 32 by omega]; rfl

/-- **Timing of the text.** On states that agree on public data, an expression that passes the type check shows the same. -/
theorem toC_shows {u u' : St} (hs : Typed h s) (ht : Typed h t) (lo : Low (h.env l) s t) (ku : InScope sc u s) (ku' : InScope sc u' t) :
    ∀ {e : Expr} {pub : Bool} {v v' : Nat}, e.wf h sc = .ok () →
    e.ok (h.env l) = true → (pub = true → e.hi (h.env l) = false) → e.eval s = some v → e.eval t = some v' →
    (toC h pub e).shows u = (toC h pub e).shows u' := by
  have same : ∀ {e : Expr} {v v' : Nat}, e.hi (h.env l) = false → e.eval s = some v → e.eval t = some v' → v = v' := fun k p q =>
    Option.some.inj (p.symm.trans ((lo.eval _ k).trans q))
  have low : ∀ {e : Expr} {pub : Bool}, (pub = true → e.hi (h.env l) = false) → (pub || Expr.isPub h e) = true → e.hi (h.env l) = false :=
    fun hp hb => (Bool.or_eq_true_iff.1 hb).elim hp isPub_low
  intro e
  induction e with
  | lit | var => intros; rfl
  | len a => intros; unfold toC lenOf; split <;> rfl
  | get a i ih | tab a i ih =>
    intro _ _ _ he ok _ hv hv'
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.ok, Bool.and_eq_true, Bool.not_eq_true'] at ok
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨j, hj, -⟩ := hv; obtain ⟨j', hj', -⟩ := hv'
    simp only [toC, E.shows, ih he.2 ok.1 (fun _ => ok.2) hj hj', (toC_at hs ku he.2 hj).u.ev, (toC_at ht ku' he.2 hj').u.ev, same ok.2 hj hj']
  | bin o w a b iha ihb =>
    intro pub _ _ he ok hp hv hv'
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨x, hx, y, hy, -⟩ := hv; obtain ⟨x', hx', y', hy', -⟩ := hv'
    rw [Expr.ok, Bool.and_eq_true] at ok
    obtain ⟨ok, wd⟩ := ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp] at ok
    have pl : (pub || Expr.isPub h (.bin o w a b)) = true → a.hi (h.env l) = false ∧ b.hi (h.env l) = false := fun k =>
      Bool.or_eq_false_iff.1 (low hp k)
    have ha : Alike u u' (toC h pub a) := iha he.1 ok.1.1.1 (fun k => (Bool.or_eq_false_iff.1 (hp k)).1) hx hx'
    have hb : Alike u u' (toC h (pub || o.isShift) b) := ihb he.2.1 ok.1.1.2 (fun k => (Bool.or_eq_true_iff.1 k).elim
      (fun k => (Bool.or_eq_false_iff.1 (hp k)).2) fun k => ok.2 (by cases o <;> first | rfl | cases k)) hy hy'
    have n1 := of_decide_eq_true (need_ok.1 he.2.2.1); have n2 := of_decide_eq_true (need_ok.1 he.2.2.2)
    have a1 := (toC_at (pub := pub) hs ku he.1 hx).mono n1; have a2 := (toC_at (pub := pub) ht ku' he.1 hx').mono n1
    have b1 := (toC_at (pub := pub || o.isShift) hs ku he.2.1 hy).mono n2; have b2 := (toC_at (pub := pub || o.isShift) ht ku' he.2.1 hy').mono n2
    have both : ∀ {c : B}, (pub || Expr.isPub h (.bin o w a b)) = true → Alike u u' (.bin c (toC h pub a) (toC h (pub || o.isShift) b)) := fun k =>
      ha.both hb (by rw [a1.u.ev, a2.u.ev, same (pl k).1 hx hx']) (by rw [b1.u.ev, b2.u.ev, same (pl k).2 hy hy'])
    simp only [toC]
    split
    · exact Alike.cut (a := .not _) ha.upTo
    split
    · rename_i k; simp only [Bool.and_eq_true] at k; exact both k.1.1
    split
    · rename_i k; simp only [Bool.and_eq_true] at k; exact both k.1.1
    refine ha.op hb a1 a2 b1 b2 (fun k => same (k.elim ok.1.2 fun k => (pl k).1) hx hx') (fun k => same (k.elim ok.2 fun k => (pl k).2) hy hy') fun k => ?_
    rw [k, Bool.not_true, Bool.false_or, Bool.and_eq_true] at wd
    have p := lo.upper wd.1; have q := lo.upper wd.2
    rw [hx, hx'] at p; rw [hy, hy'] at q
    exact ⟨p, q⟩
  | sel c a b ihc iha ihb =>
    intro pub _ _ he ok hp hv hv'
    simp only [Expr.wf, bind_ok, exists_unit] at he
    simp only [Expr.ok, Bool.and_eq_true] at ok
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨z, hz, x, hx, y, hy, -⟩ := hv; obtain ⟨z', hz', x', hx', y', hy', -⟩ := hv'
    have pl := fun k => Bool.or_eq_false_iff.1 (hp k)
    have hc := ihc he.1 ok.1.1 (fun k => (Bool.or_eq_false_iff.1 (pl k).1).1) hz hz'
    have ha := iha he.2.1 ok.1.2 (fun k => (Bool.or_eq_false_iff.1 (pl k).1).2) hx hx'
    have hb := ihb he.2.2 ok.2 (fun k => (pl k).2) hy hy'
    simp only [toC]
    split
    · rename_i k
      simp only [E.shows, hc, ha, hb, (toC_at hs ku he.1 hz).u.ev, (toC_at ht ku' he.1 hz').u.ev,
        same (Bool.or_eq_false_iff.1 (Bool.or_eq_false_iff.1 (low hp k)).1).1 hz hz']
    · split <;> exact Alike.fixed (by simp only [E.showsAll, hc, ha, hb]) fun _ _ => rfl
  | low w e ih | fit w e ih =>
    intro pub _ _ he ok hp hv hv'
    simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
    obtain ⟨x, hx, -⟩ := hv; obtain ⟨x', hx', -⟩ := hv'
    simp only [toC]
    split <;> exact ih he ok hp hx hx'

theorem into_shows {u u' : St} (hs : Typed h s) (ht : Typed h t) (lo : Low (h.env l) s t) (ku : InScope sc u s) (ku' : InScope sc u' t)
    {e : Expr} {v v' : Nat} (he : e.wf h sc = .ok ()) (ok : e.ok (h.env l) = true) (hv : e.eval s = some v) (hv' : e.eval t = some v') :
    (into h w e).shows u = (into h w e).shows u' := by
  have := toC_shows (pub := false) hs ht lo ku ku' he ok nofun hv hv'
  unfold into; simp only; split <;> exact this
theorem update_shows {u u' : St} (hs : Typed h s) (ht : Typed h t) (lo : Low (h.env l) s t) (ku : InScope sc u s) (ku' : InScope sc u' t)
    {e : Expr} {v v' : Nat} {same : Expr → Bool} (he : e.wf h sc = .ok ()) (ok : e.ok (h.env l) = true) (hv : e.eval s = some v)
    (hv' : e.eval t = some v') :
    (update h w same e).2.shows u = (update h w same e).2.shows u' ∧ ∀ p q x y, (update h w same e).1.elim [] (·.shows p q x y) = [] := by
  have plain := into_shows (w := w) hs ht lo ku ku' he ok hv hv'
  unfold update
  split
  · rename_i o w' a b
    split
    · simp only [Expr.wf, bind_ok, exists_unit] at he
      simp only [Expr.eval, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv hv'
      obtain ⟨x, hx, y, hy, -⟩ := hv; obtain ⟨x', hx', y', hy', -⟩ := hv'
      simp only [Expr.ok, Bool.and_eq_true] at ok
      exact ⟨into_shows hs ht lo ku ku' he.2.1 ok.1.1.1.2 hy hy', fun _ _ _ _ => by cases o <;> rfl⟩
    · exact ⟨plain, fun _ _ _ _ => rfl⟩
  · exact ⟨plain, fun _ _ _ _ => rfl⟩

end Threshold.Lang.C
