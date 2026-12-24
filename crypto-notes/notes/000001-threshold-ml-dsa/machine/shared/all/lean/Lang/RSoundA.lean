import Lang.RTo
import Lang.CSoundB
/-! Values of trees of Rust: the rules, and the helper functions. -/
namespace Threshold.Lang.Rust
variable {s : St} {a b c e : E} {t u r : Ty} {x y z v : Nat} {o : B} {w : W}

/-- In a place of type t, e has the value v. -/
structure A (s : St) (e : E) (t : Ty) (v : Nat) : Prop where
  ev : e.eval s t = some v
  lt : v < t.lim
  ok : ∀ u, e.ty = some u → u = t
theorem A.ty (h : A s e t v) (k : e.ty ≠ none) : e.ty = some t := by
  cases q : e.ty with
  | none => exact absurd q k
  | some u => rw [h.ok u q]
theorem A.cast' (h : A s e t v) (k : v = x) : A s e t x := k ▸ h
theorem same {p : Option Ty} (h : p = some t) : ∀ u, p = some u → u = t := fun _ k => Option.some.inj (k.symm.trans h)
theorem given_pos {p : Prop} [Decidable p] (h : p) : given p v = some v := if_pos h
theorem tlim_pos (t : Ty) : 0 < t.lim := Nat.two_pow_pos _
theorem of_ne (w : W) : Ty.of w ≠ .bool := by cases w <;> decide
theorem of_bits (w : W) : (Ty.of w).bits = w.bits := by cases w <;> rfl
theorem of_lim (w : W) : (Ty.of w).lim = w.lim := by cases w <;> rfl
theorem widens_of {v w : W} (h : v.bits ≤ w.bits) : widens (.of v) (.of w) := by revert h; cases v <;> cases w <;> decide
theorem widens_64 (w : W) : widens (.of w) .u64 := by cases w <;> decide
theorem widens_lim (h : widens u t) : u.lim ≤ t.lim := Nat.pow_le_pow_right (by decide) h.1

theorem A.lit {p : Option Ty} (hp : p = none ∨ p = some t) (ht : t ≠ .bool) (h : v < t.lim) : A s (.lit v p) t v := by
  refine ⟨?_, h, fun u k => ?_⟩
  · rw [E.eval]; exact given_pos ⟨by rcases hp with rfl | rfl <;> simp, ht, h⟩
  · rcases hp with rfl | rfl
    · cases k
    · exact (Option.some.inj k).symm
theorem A.var {n : String} {k : Nat} (e : s.var k = v) (h : v < t.lim) : A s (.var n t k) t v :=
  ⟨by rw [E.eval, e]; exact given_pos ⟨rfl, h⟩, h, same rfl⟩
theorem A.cast {q : Bool} (h : A s e u x) (k : e.ty ≠ none) (ht : t ≠ .bool) : A s (.cast t q e) t (x % t.lim) :=
  ⟨by simp only [E.eval, h.ty k, h.ev, Option.bind_eq_bind, Option.bind_some]; exact given_pos (by simp [ht]), Nat.mod_lt _ (tlim_pos t), same rfl⟩
theorem A.keep {q : Bool} (h : A s e u x) (k : e.ty ≠ none) (ht : t ≠ .bool) (l : x < t.lim) : A s (.cast t q e) t x :=
  (h.cast k ht).cast' (Nat.mod_eq_of_lt l)
theorem A.up (h : A s e u x) (k : e.ty ≠ none) (hw : widens u t) : A s (.from t e) t x :=
  ⟨by simp only [E.eval, h.ty k, h.ev, Option.bind_eq_bind, Option.bind_some]; exact given_pos ⟨by trivial, hw⟩,
   Nat.lt_of_lt_of_le h.lt (widens_lim hw), same rfl⟩
theorem A.into (h : A s e u x) (k : e.ty ≠ none) (hw : widens u t) : A s (.into e) t x :=
  ⟨by simp only [E.eval, h.ty k, h.ev, Option.bind_eq_bind, Option.bind_some]; exact given_pos hw,
   Nat.lt_of_lt_of_le h.lt (widens_lim hw), nofun⟩
theorem A.not (h : A s e t x) (k : e.ty ≠ none) : A s (.not e) t (t.lim - 1 - x) :=
  ⟨by simp only [E.eval, h.ev, Option.bind_eq_bind, Option.bind_some]; exact given_pos (h.ty k), by have := tlim_pos t; omega, h.ok⟩
theorem A.neg (h : A s e t x) (k : e.ty ≠ none) (ht : t ≠ .bool) : A s (.neg e) t ((t.lim - x) % t.lim) :=
  ⟨by simp only [E.eval, h.ev, Option.bind_eq_bind, Option.bind_some]; exact given_pos ⟨h.ty k, ht⟩, Nat.mod_lt _ (tlim_pos t), h.ok⟩
theorem A.hide (h : A s e t x) : A s (.hide e) t x := ⟨by rw [E.eval]; exact h.ev, h.lt, h.ok⟩
theorem A.assert (hc : A s c .bool 1) (h : A s e t x) : A s (.assert c e) t x :=
  ⟨by simp only [E.eval, hc.ev, Option.bind_eq_bind, Option.bind_some, if_true]; exact h.ev, h.lt, h.ok⟩
theorem either (ha : A s a t x) (hb : A s b t y) (k : a.ty ≠ none ∨ b.ty ≠ none) : (a.ty <|> b.ty) = some t := by
  cases q : a.ty with
  | none => simpa using hb.ty (k.resolve_left fun n => n q)
  | some u => rw [ha.ok u q]; rfl
theorem A.op (ha : A s a t x) (hb : b.eval s (if o.shift then b.ty.getD .u32 else if o = .rotl then .u32 else t) = some y) (hc : o.cmp = false)
    (ht : (E.bin o a b).ty = some t) (hv : o.eval t x y = some v) (lt : v < t.lim) : A s (.bin o a b) t v := by
  refine ⟨?_, lt, same ht⟩
  rw [E.eval, hc]
  simp only [Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some, ha.ev, hb, ht, if_true, hv]
theorem A.bin (ha : A s a t x) (hb : A s b t y) (k : a.ty ≠ none ∨ b.ty ≠ none) (ho : o.cmp = false ∧ o.shift = false ∧ o ≠ .rotl)
    (hv : o.eval t x y = some v) (lt : v < t.lim) : A s (.bin o a b) t v :=
  ha.op (by rw [ho.2.1, if_neg Bool.false_ne_true, if_neg ho.2.2]; exact hb.ev) ho.1
    (by rw [E.ty, ho.1, ho.2.1, if_neg Bool.false_ne_true, if_neg (by simp [ho.2.2])]; exact either ha hb k) hv lt
theorem A.cmp (ha : A s a t x) (hb : A s b t y) (k : a.ty ≠ none ∨ b.ty ≠ none) (ho : o.cmp = true) (hv : o.eval t x y = some v) (lt : v ≤ 1) :
    A s (.bin o a b) .bool v := by
  have ht : (E.bin o a b).ty = some .bool := by rw [E.ty, if_pos ho]
  have h2 : o.shift = false ∧ o ≠ .rotl := by revert ho; cases o <;> decide
  refine ⟨?_, Nat.lt_succ_of_le lt, same ht⟩
  rw [E.eval, ho]
  simp only [if_true, either ha hb k, Option.bind_eq_bind, Option.bind_some, ha.ev, h2.1, Bool.false_eq_true, if_false, h2.2, hb.ev, ht, hv]
theorem A.xor (ha : A s a t x) (hb : A s b t y) (k : a.ty ≠ none ∨ b.ty ≠ none) : A s (.bin .xor a b) t (x ^^^ y) :=
  ha.bin hb k (by decide) rfl (Nat.xor_lt_two_pow ha.lt hb.lt)
theorem A.and (ha : A s a t x) (hb : A s b t y) (k : a.ty ≠ none ∨ b.ty ≠ none) : A s (.bin .and a b) t (x &&& y) :=
  ha.bin hb k (by decide) rfl (Nat.lt_of_le_of_lt Nat.and_le_left ha.lt)
theorem A.or (ha : A s a t x) (hb : A s b t y) (k : a.ty ≠ none ∨ b.ty ≠ none) : A s (.bin .or a b) t (x ||| y) :=
  ha.bin hb k (by decide) rfl (Nat.or_lt_two_pow ha.lt hb.lt)
theorem A.shr (ha : A s a t x) (k : a.ty ≠ none) (ht : t ≠ .bool) (hb : b.eval s (b.ty.getD .u32) = some y) (hy : y < t.bits) :
    A s (.bin .shr a b) t (x >>> y) :=
  ha.op (o := .shr) hb rfl (ha.ty k) ((if_neg ht).trans (given_pos hy)) (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) ha.lt)

theorem pass_cons {ps es vs} (ha : e.eval s t = some x) (hr : E.pass s ps es = some vs) : E.pass s ((t, false) :: ps) (e :: es) = some (x :: vs) := by
  simp [E.pass, ha, hr]
theorem pass_any {ps es vs} (ha : A s e u x) (k : e.ty ≠ none) (hw : widens u t) (hr : E.pass s ps es = some vs) :
    E.pass s ((t, true) :: ps) (e :: es) = some (x :: vs) := by
  simp [E.pass, ha.ty k, ha.ev, hr, hw]
theorem pass_nil : E.pass s [] [] = some [] := by rw [E.pass]
theorem A.app {f : Fn} {es vs} (hp : E.pass s (f.ps.map (·.2)) es = some vs) (hb : A ⟨vs.toArray, #[]⟩ f.body f.ret v) : A s (f.app es) f.ret v :=
  ⟨by simp only [Fn.app, E.eval, hp, Option.bind_eq_bind, Option.bind_some, if_true]; exact hb.ev, hb.lt, same rfl⟩
theorem A.two {n : String} {f : E → E → E} (ha : A s a t x) (hb : A s b t y)
    (k : ∀ {s}, A s (.var "a" t 0) t x → A s (.var "b" t 1) t y → A s (f (.var "a" t 0) (.var "b" t 1)) r v) : A s ((two n r t f).app [a, b]) r v :=
  A.app (f := Rust.two n r t f) (vs := [x, y]) (pass_cons ha.ev (pass_cons hb.ev pass_nil)) (k (.var rfl ha.lt) (.var rfl hb.lt))
theorem A.top (h : A s e .u64 v) (k : e.ty ≠ none) (hz : v >>> 63 = z) (l : z ≤ 1) : A s (top e) .u8 z :=
  ((h.hide.shr (b := .lit 63 none) k (by decide) (A.lit (s := s) (t := .u32) (v := 63) (.inl rfl) (by decide) (by decide)).ev (by decide)).cast' hz).keep k (by decide)
    (Nat.lt_of_le_of_lt l (by decide))

theorem below_val (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (((2 ^ 64 - 1 - x) &&& y) ||| ((2 ^ 64 - 1 - (x ^^^ y)) &&& ((x + 2 ^ 64 - y) % 2 ^ 64))) >>> 63 = bit (x < y) := by
  have k := Nat.xor_lt_two_pow hx hy
  have h3 : (2 ^ 64 - 1 - (x ^^^ y)) / 2 ^ 63 = 1 - (x ^^^ y) / 2 ^ 63 := by omega
  have h4 : (2 ^ 64 - 1 - x) / 2 ^ 63 = 1 - x / 2 ^ 63 := by omega
  rw [Nat.shiftRight_eq_div_pow, Nat.or_div_two_pow, Nat.and_div_two_pow, Nat.and_div_two_pow, h3, h4, Nat.xor_div_two_pow]
  clear h3 h4 k
  generalize hd : (x + 2 ^ 64 - y) % 2 ^ 64 / 2 ^ 63 = d
  generalize hp : x / 2 ^ 63 = p
  generalize hq : y / 2 ^ 63 = q
  have : (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) ∧ (d = 0 ∨ d = 1) := by omega
  unfold bit
  rcases this with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> split <;> first | rfl | omega
theorem differ_val (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : ((x ^^^ y) ||| ((2 ^ 64 - (x ^^^ y)) % 2 ^ 64)) >>> 63 = bit (x ≠ y) := by
  have k := Nat.xor_lt_two_pow hx hy
  have e : bit (x ≠ y) = bit (x ^^^ y ≠ 0) := bit_congr (not_congr xor_eq_zero).symm
  rw [e, Nat.shiftRight_eq_div_pow, Nat.or_div_two_pow]
  clear e
  generalize x ^^^ y = z at k ⊢
  generalize hp : z / 2 ^ 63 = p
  generalize hq : (2 ^ 64 - z) % 2 ^ 64 / 2 ^ 63 = q
  have : (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) := by omega
  unfold bit
  rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> split <;> first | rfl | omega
theorem A.below (ha : A s a .u64 x) (hb : A s b .u64 y) : A s (below.app [a, b]) .u8 (bit (x < y)) :=
  ha.two hb fun ha hb => (((ha.not nofun).and hb (.inr nofun)).or (((ha.xor hb (.inl nofun)).not nofun).and
    (ha.bin hb (o := .wsub) (.inl nofun) (by decide) rfl (Nat.mod_lt _ (by decide))) (.inl nofun)) (.inl nofun)).top nofun
    (below_val ha.lt hb.lt) bit_le
theorem A.differ (ha : A s a .u64 x) (hb : A s b .u64 y) : A s (differ.app [a, b]) .u8 (bit (x ≠ y)) :=
  ha.two hb fun ha hb => ((ha.xor hb (.inl nofun)).or ((ha.xor hb (.inl nofun)).neg nofun (by decide)) (.inl nofun)).top nofun
    (differ_val ha.lt hb.lt) bit_le
theorem A.flip {p q : Prop} [Decidable p] [Decidable q] (h : A s e .u8 (bit p)) (k : e.ty ≠ none) (l : q ↔ ¬p) :
    A s (.bin .xor (.lit 1 none) e) .u8 (bit q) :=
  ((A.lit (.inl rfl) (by decide) (by decide)).xor h (.inr k)).cast' ((Nat.xor_comm ..).trans (C.bit_not l))
theorem A.compare {op : Op} (ha : A s a (.of w) x) (hb : A s b (.of w) y) (hc : op.isCmp = true) (hv : op.eval w x y = some v) :
    A s ((compare op w).app [a, b]) .u8 v := by
  have up : ∀ {s n k x}, A s (.var n (.of w) k) (.of w) x → A s (.into (.var n (.of w) k)) .u64 x := fun h => h.into nofun (widens_64 w)
  cases op <;> first | (exact absurd hc (by decide)) | (cases hv)
  · exact ha.two hb fun ha hb => ((up ha).below (up hb)).hide
  · exact ha.two hb fun ha hb => (((up hb).below (up ha)).flip nofun Nat.not_lt.symm).hide
  · exact ha.two hb fun ha hb => (((up ha).differ (up hb)).flip nofun Classical.not_not.symm).hide
  · exact ha.two hb fun ha hb => ((up ha).differ (up hb)).hide
theorem A.select (hc : A s c u z) (k : c.ty ≠ none) (hu : widens u .u64) (ha : A s a (.of w) x) (hb : A s b (.of w) y) (hz : z ≤ 1) :
    A s ((select w).app [c, a, b]) (.of w) (if z = 1 then x else y) := by
  have l1 : 1 < (Ty.of w).lim := by cases w <;> decide
  refine A.app (f := Rust.select w) (vs := [z, x, y]) (pass_any hc k hu (pass_cons ha.ev (pass_cons hb.ev pass_nil))) ?_
  have a : A ⟨[z, x, y].toArray, #[]⟩ (.var "a" (.of w) 1) (.of w) x := .var rfl ha.lt
  have b : A ⟨[z, x, y].toArray, #[]⟩ (.var "b" (.of w) 2) (.of w) y := .var rfl hb.lt
  have c : A ⟨[z, x, y].toArray, #[]⟩ (.var "c" .u64 0) .u64 z := .var rfl (Nat.lt_of_le_of_lt hz (by decide))
  refine A.assert (c.cmp (o := .le) (y := 1) (.lit (.inl rfl) (by decide) (by decide)) (.inl nofun) rfl (congrArg some (bit_pos hz)) (Nat.le_refl _)) ?_
  exact (b.xor (((c.keep (q := false) nofun (of_ne w) (Nat.lt_of_le_of_lt hz l1)).neg nofun (of_ne w)).hide.and (a.xor b (.inl nofun)) (.inl nofun))
    (.inl nofun)).cast' (C.pick (k := (Ty.of w).bits) hz ha.lt hb.lt (by rw [Nat.zero_add]; rfl) l1)
theorem A.mulhi (ha : A s a (.of w) x) (hb : A s b (.of w) y) : A s ((mulhi w).app [a, b]) (.of w) (x * y / w.lim) := by
  have e : (wide w).lim = (Ty.of w).lim * (Ty.of w).lim ∧ (Ty.of w).bits < (wide w).bits ∧ wide w ≠ .bool ∧ (Ty.of w).lim ≤ (wide w).lim ∧
      (Ty.of w).bits < Ty.u32.lim := by cases w <;> decide
  have hp : x * y < (wide w).lim := e.1 ▸ Nat.mul_lt_mul'' ha.lt hb.lt
  refine ha.two hb fun ha hb => A.keep (u := wide w) ?_ nofun (of_ne w) (of_lim w ▸ Nat.div_lt_of_lt_mul (e.1 ▸ hp))
  refine (((ha.keep (q := true) nofun e.2.2.1 (Nat.lt_of_lt_of_le ha.lt e.2.2.2.1)).bin
    (hb.keep (q := true) nofun e.2.2.1 (Nat.lt_of_lt_of_le hb.lt e.2.2.2.1)) (o := .mul) (.inl nofun) (by decide)
    ((if_neg e.2.2.1).trans (given_pos hp)) hp).shr nofun e.2.2.1 (y := (Ty.of w).bits) ?_ e.2.1).cast' ?_
  · rw [E.eval]; exact given_pos rfl
  · rw [Nat.shiftRight_eq_div_pow, ← of_lim]; rfl
theorem A.fit (h : A s e u x) (k : e.ty ≠ none) (hu : widens u .u64) (l : x < w.lim) : A s ((fit w).app [e]) (.of w) x := by
  have l' : x < (Ty.of w).lim := of_lim w ▸ l
  have l2 := widens_lim (widens_64 w)
  refine A.app (f := Rust.fit w) (vs := [x]) (pass_any h k hu pass_nil) ?_
  have c : A ⟨[x].toArray, #[]⟩ (.var "x" .u64 0) .u64 x := .var rfl (Nat.lt_of_lt_of_le l' l2)
  have m : A ⟨[x].toArray, #[]⟩ (.max (.of w)) (.of w) ((Ty.of w).lim - 1) := ⟨by rw [E.eval]; exact given_pos rfl, by omega, same rfl⟩
  exact A.assert (c.cmp (o := .le) (m.keep (q := true) nofun (by decide) (by omega)) (.inl nofun) rfl
    (congrArg some (bit_pos (by omega))) (Nat.le_refl _)) (c.keep nofun (of_ne w) l')

end Threshold.Lang.Rust
