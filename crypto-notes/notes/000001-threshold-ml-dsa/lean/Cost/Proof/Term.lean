import Cost.Proof.Table
/-! # Closure instances for pure terms

Each instance reads the head of a term and gives its code and its steps from those of the parts. An operation on Fin n
or ZMod n is read as a term on natural numbers, so it names no code of its own. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

theorem Ev.mono {e : α} {r r' : Rep α} (h : Ev E v e r c m) (hr : ∀ w, r e w → r' e w) (hm : m ≤ n) : Ev E v e r' c n :=
  let ⟨w, j, h1, h2, h3⟩ := h.out; ⟨w, j, h1, hr w h2, h3.trans hm⟩
theorem Ev.le {e : α} {r : Rep α} (h : Ev E v e r c m) (hm : m ≤ n) : Ev E v e r c n := h.mono (fun _ => id) hm
/-- Another term, held by the same value. -/
theorem Ev.as {e : α} {e' : β} {r : Rep α} {r' : Rep β} (h : Ev E v e r c m) (hr : ∀ w, r e w → r' e' w) :
    Ev E v e' r' c m := let ⟨w, j, h1, h2, h3⟩ := h.out; ⟨w, j, h1, hr w h2, h3⟩
/-- Runs c, and then c' on its result. -/
theorem Ev.comp {e : α} {e' : β} {r : Rep α} {r' : Rep β} (h : Ev E v e r c m) (h' : ∀ w, r e w → Ev E w e' r' c' m') :
    Ev E v e' r' (.comp c' c) (m + m' + 1) := by
  obtain ⟨w, j, h1, h2, h3⟩ := h.out; obtain ⟨w', j', h1', h2', h3'⟩ := (h' w h2).out
  exact ⟨w', j + j' + 1, by simp only [run, h1]; show (run E c' w).bind _ = _; rw [h1']; rfl, h2', by omega⟩
theorem Ev.two {x : α} {y : β} {r : Rep α} {r' : Rep β} (h : Ev E v x r c m) (h' : Ev E v y r' c' m') :
    Ev E v (x, y) (fun z w => ∃ u u', w = pair u u' ∧ r z.1 u ∧ r' z.2 u') (.pair c c') (m + m' + 1) := by
  obtain ⟨w, j, h1, h2, h3⟩ := h.out; obtain ⟨w', j', h1', h2', h3'⟩ := h'.out
  exact ⟨pair w w', j + j' + 1, by simp only [run, h1]; show (run E c' v).bind _ = _; rw [h1']; rfl,
    ⟨w, w', rfl, h2, h2'⟩, by omega⟩
abbrev ap (o : Op) (c c' : Code) : Code := .comp (.op o) (.pair c c')
/-- An operation on two parts. -/
theorem Ev.op {γ : Type} (o : Op) {x : α} {y : β} {z : γ} {r : Rep α} {r' : Rep β} {r'' : Rep γ} (h : Ev E v x r c m)
    (h' : Ev E v y r' c' m') (hz : ∀ u u', r x u → r' y u' → r'' z (o.run u u').1 ∧ (o.run u u').2 ≤ k) :
    Ev E v z r'' (ap o c c') (m + m' + 1 + k + 1) :=
  (h.two h').comp fun _ ⟨u, u', e, hu, hu'⟩ => ⟨_, _, rfl, by subst e; exact (hz u u' hu hu').1, by subst e; exact (hz u u' hu hu').2⟩

/-! ## Variables, constants and pairs -/
/-- x is a variable, held at a place of the nested pair v. -/
class Var (v : Val) (x : α) (r : outParam (Rep α)) (c : outParam Code) (n : outParam ℕ) : Prop where
  out : ∀ E, Ev E v x r c n
instance (priority := 900) {x : α} {r} [h : Has r x v] : Var v x r .id 1 := ⟨fun _ => ⟨v, 1, rfl, h.out, le_rfl⟩⟩
instance {x : α} {r} [h : Has r x w] : Var (pair v w) x r .snd 1 := ⟨fun _ => ⟨w, 1, rfl, h.out, le_rfl⟩⟩
instance (priority := 950) {x : α} {r} [h : Var v x r c n] : Var (pair v w) x r (.comp c .fst) (n + 2) :=
  ⟨fun E => (Ev.comp (e := ()) (r := fun _ u => u = v) ⟨v, 1, rfl, rfl, le_rfl⟩ fun _ e => e ▸ h.out E).le (by omega)⟩
instance (priority := 500) {x : α} {r} [h : Var v x r c n] : Ev E v x r c n := h.out E
/-- The bits of the code of n. Instance search must not compute it. -/
@[irreducible] def wd (n : ℕ) : ℕ := n.size + 1
theorem wd_eq (n : ℕ) : wd n = n.size + 1 := by unfold wd; rfl
/-- f is a variable or an application, and so may be held as a table. A rule that reads f x asks for this first. It keeps
out constants such as Fin.val, which a search would write into a table again and again. -/
class Source (v : Val) (f : α) : Prop where
instance {f : α} {r} [Var v f r c n] : Source v f := ⟨⟩
instance {ι : Type} {δ : ι → Type} {g : (i : ι) → δ i} {i : ι} [Source v g] : Source v (g i) := ⟨⟩
instance {g : β → α} {x : β} : Source v (g x) := ⟨⟩
/-- A type other than ℕ. A function into it may be a source by any rule. A function into ℕ that a proof holds by a local
fact of Ev needs a local fact of Source too. -/
class Other (β : Type) : Prop where
instance : Other (α × β) := ⟨⟩
instance : Other (α ⊕ β) := ⟨⟩
instance : Other (α → β) := ⟨⟩
instance : Other (Option α) := ⟨⟩
instance : Other (List α) := ⟨⟩
instance : Other (Fin n) := ⟨⟩
instance : Other (ZMod n) := ⟨⟩
instance : Other ℤ := ⟨⟩
instance : Other Bool := ⟨⟩
instance : Other Prop := ⟨⟩
instance (priority := 500) {f : α → β} {r} [Other β] [Ev E v f r c n] : Source v f := ⟨⟩
/-- n is e. A class with no input value gives its numbers by this last premise, so that search can solve it twice. -/
class Is (e : ℕ) (n : outParam ℕ) : Prop where out : e = n
instance : Is n n := ⟨rfl⟩
/-- A value that the code holds as a constant. -/
def lit (x : α) : α := x
instance [Data α] {x : α} : Ev E v (lit x) (sized (code x).size) (quote (code x)) (code x).size :=
  ⟨_, _, run_quote E v _, ⟨rfl, le_rfl⟩, le_rfl⟩
instance : Ev E v (lit n) (sized (wd n)) (.num n) (wd n) := ⟨_, _, rfl, ⟨rfl, (wd_eq n).ge⟩, (wd_eq n).ge⟩
/-- A number that is fixed before the code, such as a cap. The code holds it as a constant. -/
class Fixed (n : ℕ) : Prop where
instance (priority := 350) evFixed [Fixed n] : Ev E v n (sized (wd n)) (.num n) (wd n) := ⟨_, _, rfl, ⟨rfl, (wd_eq n).ge⟩, (wd_eq n).ge⟩
/-- n is written as a numeral. The wrapped instance keeps the pattern from unfolding, so it fits no other term. -/
class Numeral (n : ℕ) : Prop where
instance {i : PLift (OfNat ℕ n)} : Numeral (no_index (@OfNat.ofNat ℕ n i.down)) := ⟨⟩
instance [Numeral n] : Fixed n := ⟨⟩
instance (priority := 600) [Numeral n] : Ev E v n (sized (wd n)) (.num n) (wd n) := evFixed
instance : Ev E v (0 : ℕ) (sized 1) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
instance : Ev E v (1 : ℕ) (sized 2) (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, by decide⟩, by decide⟩
instance {x : α} {y : β} {r r'} [h : Ev E v x r c m] [h' : Ev E v y r' c' m'] :
    Ev E v (x, y) (both r r') (.pair c c') (m + m' + 1) := (h.two h').as fun _ ⟨_, _, e, hu, hu'⟩ => e ▸ ⟨hu, hu'⟩
instance {x : α × β} {r r'} [h : Ev E v x (both r r') c m] : Ev E v x.1 r (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ hw => ⟨_, _, rfl, hw.1, le_rfl⟩
instance {x : α × β} {r r'} [h : Ev E v x (both r r') c m] : Ev E v x.2 r' (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ hw => ⟨_, _, rfl, hw.2, le_rfl⟩

/-! ## Natural numbers -/
theorem sized_num {x : ℕ} : sized b x w ↔ w = num x ∧ x.size + 1 ≤ b := 
  ⟨fun ⟨e, h⟩ => by subst e; exact ⟨rfl, h⟩, fun ⟨e, h⟩ => by subst e; exact ⟨rfl, h⟩⟩
theorem Ev.nat (o : Op) {x y z : ℕ} {d : ℕ} (h : Ev E v x (sized a) c m) (h' : Ev E v y (sized b) c' m')
    (hz : x.size < a → y.size < b → (o.run (num x) (num y)).1 = num z ∧ z.size < d ∧ (o.run (num x) (num y)).2 ≤ k) :
    Ev E v z (sized d) (ap o c c') (m + m' + 1 + k + 1) := h.op o h' fun u u' hu hu' => by
  obtain ⟨rfl, g⟩ := sized_num.1 hu; obtain ⟨rfl, g'⟩ := sized_num.1 hu'
  obtain ⟨e, e', e''⟩ := hz g g'; exact ⟨sized_num.2 ⟨e, e'⟩, e''⟩
theorem size_lt {x d : ℕ} : x.size < d + 1 ↔ x < 2 ^ d := by rw [Nat.lt_succ_iff, Nat.size_le]
theorem lt_pow {x d : ℕ} (h : x.size < d) : x < 2 ^ (d - 1) := Nat.size_le.1 (by omega)
variable {x y : ℕ}
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x + y) (sized (max a b + 1)) (ap .add c c') (m + m' + 1 + (a + b) + 1) := h.nat .add h' fun p p' =>
  ⟨rfl, size_lt.2 (by
    have := (lt_pow p).trans_le (Nat.pow_le_pow_right two_pos (show a - 1 ≤ max a b - 1 by omega))
    have := (lt_pow p').trans_le (Nat.pow_le_pow_right two_pos (show b - 1 ≤ max a b - 1 by omega))
    rw [show max a b = max a b - 1 + 1 by omega, pow_succ]; omega), by simp [Op.run, nat]; omega⟩
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x - y) (sized a) (ap .sub c c') (m + m' + 1 + (a + b) + 1) := h.nat .sub h' fun p p' =>
  ⟨rfl, (Nat.size_le_size (Nat.sub_le x y)).trans_lt p, by simp [Op.run, nat]; omega⟩
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x * y) (sized (a + b)) (ap .mul c c') (m + m' + 1 + a * b + 1) := h.nat .mul h' fun p p' =>
  ⟨rfl, (show (x * y).size < a - 1 + (b - 1) + 1 from size_lt.2 (by
    rw [pow_add]; exact Nat.mul_lt_mul'' (lt_pow p) (lt_pow p'))).trans_le (by omega), Nat.mul_le_mul p p'⟩
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x / y) (sized a) (ap .div c c') (m + m' + 1 + a * b + 1) := h.nat .div h' fun p p' =>
  ⟨rfl, (Nat.size_le_size (Nat.div_le_self x y)).trans_lt p, Nat.mul_le_mul p p'⟩
instance [h : Ev E v x (sized a) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x % y) (sized a) (ap .mod c c') (m + m' + 1 + a * b + 1) := h.nat .mod h' fun p p' =>
  ⟨rfl, (Nat.size_le_size (Nat.mod_le x y)).trans_lt p, Nat.mul_le_mul p p'⟩
instance [NeZero n] [h : Ev E v x (sized a) c m] :
    Ev E v (x % lit n) (sized (wd n)) (ap .mod c (.num n)) (m + wd n + 1 + a * wd n + 1) :=
  h.nat .mod (y := lit n) inferInstance fun p p' =>
    ⟨rfl, wd_eq n ▸ Nat.lt_succ_of_le (Nat.size_le_size (Nat.mod_lt x (NeZero.pos n)).le), Nat.mul_le_mul p p'⟩

/-! ## Tests and branches -/
/-- v, with a mention of x. Search solves a goal twice if it names no variable of an enclosing binder, the second time
against the count that it found, and that fails once the count is a numeral. So a premise names all such variables. -/
@[reducible] def under {X : Type} (_ : X) (v : Val) : Val := v
instance [Data α] : Join (sized a : Rep α) (sized b) (sized (max a b)) :=
  ⟨fun _ _ h => ⟨h.1, h.2.trans (le_max_left ..)⟩, fun _ _ h => ⟨h.1, h.2.trans (le_max_right ..)⟩⟩
theorem Ev.branch {p : Prop} {e : α} {r : Rep α} {t : β} {rt : Rep β} (h : Ev E v t rt c m) (ht : ∀ w, rt t w → (w = num 0 ↔ ¬ p))
    (h' : p → Ev E v e r c' m') (h'' : ¬ p → Ev E v e r c'' m'') : Ev E v e r (.ite c c' c'') (m + max m' m'' + 1) := by
  obtain ⟨w, j, h1, h2, h3⟩ := h.out
  by_cases hp : p
  · obtain ⟨w', j', h1', h2', h3'⟩ := (h' hp).out
    refine ⟨w', j + j' + 1, ?_, h2', by omega⟩
    simp only [run, h1]; show (if w = num 0 then run E c'' v else run E c' v).bind _ = _
    rw [if_neg fun e => (ht w h2).1 e hp, h1']; rfl
  · obtain ⟨w', j', h1', h2', h3'⟩ := (h'' hp).out
    refine ⟨w', j + j' + 1, ?_, h2', by omega⟩
    simp only [run, h1]; show (if w = num 0 then run E c'' v else run E c' v).bind _ = _
    rw [if_pos ((ht w h2).2 hp), h1']; rfl
theorem test_zero {p : Prop} (h : sized k p w) : w = num 0 ↔ ¬ p := by
  rw [h.1]; by_cases hp : p <;> simp [code, hp]
/-- The test's instance is wrapped, so that search takes the one in the term and puts none of its own there. -/
instance {p : Prop} {d : PLift (Decidable p)} {s t : α} {r₁ r₂ r} [h : Ev E v p (sized k) c m] [h' : Ev E v s r₁ c' m']
    [h'' : Ev E v t r₂ c'' m''] [j : Join r₁ r₂ r] : Ev E v (@ite α p d.down s t) r (.ite c c' c'') (m + max m' m'' + 1) :=
  h.branch (fun _ => test_zero) (fun hp => h'.as fun w u => by rw [if_pos hp]; exact j.left _ w u)
    fun hp => h''.as fun w u => by rw [if_neg hp]; exact j.right _ w u
instance {p : Prop} {d : PLift (Decidable p)} {s : p → α} {t : ¬ p → α} {r₁ r₂ r} {f : PLift p → Rep α} {g : PLift (¬ p) → Rep α}
    [h : Ev E v p (sized k) c m] [h' : ∀ z : PLift p, Ev E (under z v) (s z.down) (f z) c' m'] [e : Const f r₁]
    [h'' : ∀ z : PLift (¬ p), Ev E (under z v) (t z.down) (g z) c'' m''] [e' : Const g r₂] [j : Join r₁ r₂ r] :
    Ev E v (@dite α p d.down s t) r (.ite c c' c'') (m + max m' m'' + 1) := by
  obtain rfl := e.out; obtain rfl := e'.out
  exact h.branch (fun _ => test_zero) (fun hp => (h' ⟨hp⟩).as fun w u => by rw [dif_pos hp]; exact j.left _ w u)
    fun hp => (h'' ⟨hp⟩).as fun w u => by rw [dif_neg hp]; exact j.right _ w u
theorem ev_true {p : Prop} (hp : p) : Ev E v p (sized 2) (.num 1) 2 := ⟨_, _, rfl, ⟨by simp [code, hp], by decide⟩, by decide⟩
theorem ev_false {p : Prop} (hp : ¬ p) : Ev E v p (sized 2) (.num 0) 1 := ⟨_, _, rfl, ⟨by simp [code, hp], by decide⟩, by decide⟩
instance [h : Ev E v (x - y) (sized a) c m] : Ev E v (x ≤ y) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  h.branch (p := ¬ x ≤ y) (fun _ u => by rw [(sized_num.1 u).1]; simp; omega) ev_false fun hp => ev_true (not_not.1 hp)
instance [h : Ev E v (y - x) (sized a) c m] : Ev E v (x < y) (sized 2) (.ite c (.num 1) (.num 0)) (m + max 2 1 + 1) :=
  h.branch (fun _ u => by rw [(sized_num.1 u).1]; simp; omega) ev_true ev_false
instance : Inj ℕ := ⟨fun _ _ h => Val.num.inj h⟩
instance : Inj (Fin n) := ⟨fun _ _ h => Fin.ext (Val.num.inj h)⟩
instance [Data α] [i : Inj α] {s t : α} [h : Ev E v s (sized a) c m] [h' : Ev E v t (sized b) c' m'] :
    Ev E v (s = t) (sized 2) (ap .eq c c') (m + m' + 1 + (a + b) + 1) := h.op .eq h' fun u u' hu hu' =>
  ⟨⟨by simp [Op.run, hu.1, hu'.1, code, i.out.eq_iff], by simp only [Op.run]; split_ifs <;> decide⟩, Nat.add_le_add hu.2 hu'.2⟩

/-! ## Counters -/
instance (priority := 450) {N : ℕ} [h : Ev E v x (upto N) c m] : Ev E v x (sized (wd N)) c m :=
  h.as fun _ g => sized_num.2 ⟨g.1, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size g.2)⟩
instance (priority := 900) {N N' : ℕ} [h : Ev E v x (upto N) c m] [h' : Ev E v y (upto N') c' m'] :
    Ev E v (x + y) (upto (N + N')) (ap .add c c') (m + m' + 1 + (wd N + wd N') + 1) := h.op .add h' fun _ _ g g' => by
  obtain ⟨rfl, g⟩ := g; obtain ⟨rfl, g'⟩ := g'
  have := Nat.size_le_size g; have := Nat.size_le_size g'
  exact ⟨⟨rfl, Nat.add_le_add g g'⟩, by simp [Op.run, Val.nat, wd_eq]; omega⟩
instance (priority := 900) {N : ℕ} [h : Ev E v x (upto N) c m] [h' : Ev E v y (sized b) c' m'] :
    Ev E v (x - y) (upto N) (ap .sub c c') (m + m' + 1 + (wd N + b) + 1) := h.op .sub h' fun _ _ g g' => by
  obtain ⟨rfl, g⟩ := g; obtain ⟨rfl, g'⟩ := (sized_num (x := y)).1 g'
  have := Nat.size_le_size g
  exact ⟨⟨rfl, (Nat.sub_le ..).trans g⟩, by simp [Op.run, Val.nat, wd_eq]; omega⟩
instance (priority := 900) : Ev E v (0 : ℕ) (upto 0) (.num 0) 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
instance (priority := 900) : Ev E v (1 : ℕ) (upto 1) (.num 1) 2 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide⟩
instance (priority := 480) evFixedUpto [Fixed n] : Ev E v n (upto n) (.num n) (wd n) := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, (wd_eq n).ge⟩
instance {N N' : ℕ} : Join (upto N) (upto N') (upto (max N N')) :=
  ⟨fun _ _ g => ⟨g.1, g.2.trans (le_max_left ..)⟩, fun _ _ g => ⟨g.1, g.2.trans (le_max_right ..)⟩⟩
instance {N : ℕ} : Sub (upto N) (sized (wd N)) := ⟨fun _ _ g => sized_num.2 ⟨g.1, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size g.2)⟩⟩

/-- The code c gives n, which is at most N. A rule asks for this class where it needs a bound on a value. -/
class Up (E : Library) (v : Val) (n : ℕ) (N : outParam ℕ) (c : outParam Code) (m : outParam ℕ) : Prop where
  ev : Ev E v n (upto N) c m
instance {N : ℕ} [h : Ev E v n (upto N) c m] : Up E v n N c m := ⟨h⟩
instance [Fixed a] [Fixed b] : Fixed (a * b) := ⟨⟩
instance [Fixed a] [Fixed b] : Fixed (a + b) := ⟨⟩
instance [Fixed a] [Fixed b] : Fixed (a ^ b) := ⟨⟩
end Cost
