import Cost.Proof.Term
/-! # Closure instances for Fin n, ZMod n, tables and loops -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val Finset
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

/-! ## Fin n and ZMod n, as terms on natural numbers -/
instance {i : Fin n} [h : Ev E v i (sized b) c m] : Ev E v i.val (sized b) c m := h.as fun _ => id
instance {i : ZMod n} [h : Ev E v i (sized b) c m] : Ev E v i.val (sized b) c m := h.as fun _ => id
theorem Ev.fin {x : ℕ} {i : Fin n} (h : Ev E v x (sized b) c m) (e : i.val = x) : Ev E v i (sized b) c m :=
  h.as fun _ u => by subst e; exact u
theorem Ev.zmod {x : ℕ} {i : ZMod n} (h : Ev E v x (sized b) c m) (e : i.val = x) : Ev E v i (sized b) c m :=
  h.as fun _ u => by subst e; exact u
section
variable {i j : Fin n}
instance [h : Ev E v (i.val ≤ j.val) (sized b) c m] : Ev E v (i ≤ j) (sized b) c m := h
instance [h : Ev E v (i.val < j.val) (sized b) c m] : Ev E v (i < j) (sized b) c m := h
instance [NeZero n] [h : Ev E v ((lit n - j.val + i.val) % lit n) (sized b) c m] : Ev E v (i - j) (sized b) c m :=
  h.fin (Fin.val_sub ..)
instance [NeZero n] [h : Ev E v ((i.val + j.val) % lit n) (sized b) c m] : Ev E v (i + j) (sized b) c m :=
  h.fin (Fin.val_add ..)
end
instance {i : Fin (k * n)} [h : Ev E v (i.val / lit n) (sized b) c m] : Ev E v i.divNat (sized b) c m := h.fin rfl
instance {i : Fin (k * n)} [h : Ev E v (i.val % lit n) (sized b) c m] : Ev E v i.modNat (sized b) c m := h.fin rfl
instance {i : Fin k} {j : Fin n} [h : Ev E v (j.val + lit n * i.val) (sized b) c m] :
    Ev E v (finProdFinEquiv (i, j)) (sized b) c m := h.fin rfl
section
variable [NeZero n] {x y : ZMod n}
instance [h : Ev E v ((x.val + y.val) % lit n) (sized b) c m] : Ev E v (x + y) (sized b) c m := h.zmod (ZMod.val_add ..)
instance [h : Ev E v (x.val * y.val % lit n) (sized b) c m] : Ev E v (x * y) (sized b) c m := h.zmod (ZMod.val_mul ..)
instance [h : Ev E v ((lit n - x.val) % lit n) (sized b) c m] : Ev E v (-x) (sized b) c m := h.zmod (ZMod.neg_val' ..)
instance [h : Ev E v (x + -y) (sized b) c m] : Ev E v (x - y) (sized b) c m := (sub_eq_add_neg x y).symm ▸ h
instance : Ev E v (0 : ZMod n) (sized 1) (.num 0) 1 := Ev.zmod (x := 0) ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ ZMod.val_zero
instance : Inj (ZMod n) := ⟨fun _ _ h => ZMod.val_injective n (Val.num.inj h)⟩
end
/-- Each value of the type has a code of at most b bits. -/
class Small (α : Type) [Data α] (b : outParam ℕ) : Prop where out : ∀ x : α, (code x).size ≤ b
instance [NeZero n] : Small (ZMod n) (wd n) := ⟨fun x => wd_eq n ▸ Nat.succ_le_succ (Nat.size_le_size (ZMod.val_lt x).le)⟩
instance : Small (Fin n) (wd n) := ⟨fun x => wd_eq n ▸ Nat.succ_le_succ (Nat.size_le_size x.isLt.le)⟩

/-! ## Tables -/
instance (priority := 400) {_ : Data α} {f : α → β} {x : α} {r} [Source v f] [h : Ev E v f (table r) c m]
    [h' : Ev E v x (sized b) c' m'] :
    Ev E v (f x) r (ap .get c c') (m + m' + 1 + 2 * b + 1) := h.op .get h' fun _ _ hu hu' =>
  ⟨hu'.1 ▸ hu x, Nat.mul_le_mul_left 2 hu'.2⟩
instance {_ : Data α} [i : Inj α] {d : ∀ a b : α, PLift (Decidable (a = b))} {f : α → β} {x : α} {y : β} {r r' r''} [h : Ev E v f (table r) c m]
    [h' : Ev E v x (sized b) c' m'] [h'' : Ev E v y r' c'' m''] [j : Join r r' r''] :
    Ev E v (@Function.update α _ (fun a b => (d a b).down) f x y) (table r'') (ap .put c (.pair c' c'')) (m + (m' + m'' + 1) + 1 + 2 * b + 1) :=
  h.op .put (h'.two h'') fun t _ ht ⟨u, u', e, hu, hu'⟩ => by
    let _ : DecidableEq α := fun a b => (d a b).down
    subst e; refine ⟨fun z => ?_, Nat.mul_le_mul_left 2 hu.2⟩
    show r'' _ ((t.put u.path u').get _)
    rw [hu.1, get_put]
    by_cases e : z = x
    · subst e; rw [if_pos rfl, Function.update_self]; exact j.right _ _ hu'
    · rw [if_neg fun e' => e (i.out e'), Function.update_of_ne e]; exact j.left _ _ (ht z)
/-- The empty table. -/
instance {_ : Data α} {r : Rep β} : Ev E v (fun _ : α => (none : Option β)) (table (maybe r)) (.num 0) 1 :=
  ⟨_, _, rfl, fun _ => get_zero _, le_rfl⟩

/-! ## Loops -/
/-- One round on the state ((v, i), s): it keeps v, adds 1 to i and runs c. -/
abbrev round (c : Code) : Code :=
  .pair (.num 1) (.pair (.pair (.comp .fst .fst) (ap .add (.comp .snd .fst) (.num 1))) c)
/-- As many rounds of c as d gives, from the state that c' gives. -/
abbrev upToBy (d c' c : Code) : Code := .comp .snd (.comp (.loop (round c)) (.pair d (.pair (.pair .id (.num 0)) c')))
abbrev upTo (n : ℕ) (c' c : Code) : Code := upToBy (.num n) c' c
theorem again_round (I : ℕ → Val → Prop) (step : ∀ i < n, ∀ s, I i s →
      Ev E (pair (pair v (num i)) s) () (fun _ => I (i + 1)) c m) : ∀ k i s, i + k = n → I i s →
    ∃ s' j, again (run E (round c)) k (pair (pair v (num i)) s) = pure (pair (pair v (num n)) s', j) ∧ I n s' ∧
      j ≤ k * (m + 2 * n.size + 17) + 1
  | 0, i, s, e, h => ⟨s, 1, by subst e; rfl, by subst e; exact h, by omega⟩
  | k + 1, i, s, e, h => by
    obtain ⟨s₁, j₁, h1, h2, h3⟩ := (step i (by omega) s h).out
    obtain ⟨s', j, h4, h5, h6⟩ := again_round I step k (i + 1) s₁ (by omega) h2
    have e1 : run E (round c) (pair (pair v (num i)) s) =
        pure (pair (num 1) (pair (pair v (num (i + 1))) s₁), 17 + i.size + j₁) := by
      simp only [run, h1]
      show Prog.ret (_, Nat.size 1 + 1 + (1 + 1 + 1 + (1 + 1 + 1 + (Nat.size 1 + 1) + 1 + (i.size + Nat.size 1 + 1) + 1) + 1 + j₁ + 1) + 1) =
        Prog.ret _
      exact congrArg Prog.ret (Prod.ext rfl (by simp only [Nat.size_one]; omega))
    refine ⟨s', 17 + i.size + j₁ + j + (k + 1).size, ?_, h5, ?_⟩
    · rw [again, e1]; show (if num 1 = num 0 then _ else again _ k (pair (pair v (num (i + 1))) s₁)).bind _ = _
      rw [if_neg (by simp), h4]; rfl
    · have := Nat.size_le_size (show i ≤ n by omega); have := Nat.size_le_size (show k + 1 ≤ n by omega)
      rw [Nat.add_mul]; omega
/-- The loop rule, for a number of rounds n up to N that the code reads. I i holds the state after i rounds. -/
theorem Ev.upToBy {x : α} {e : β} {r : Rep α} {r' : Rep β} {N : ℕ} (I : ℕ → Val → Prop) (hn : Ev E v n (upto N) c'' m'')
    (h : Ev E v x r c' m') (start : ∀ s, r x s → I 0 s)
    (step : ∀ i < n, ∀ s, I i s → Ev E (pair (pair v (num i)) s) () (fun _ => I (i + 1)) c m) (stop : ∀ s, I n s → r' e s) :
    Ev E v e r' (upToBy c'' c' c) (N * (m + 2 * N.size + 17) + m' + m'' + 9) := by
  obtain ⟨s, j, h1, h2, h3⟩ := h.out; obtain ⟨_, i, g1, ⟨rfl, g2⟩, g3⟩ := hn.out
  obtain ⟨s', j', h4, h5, h6⟩ := again_round I step n 0 s (by omega) (start s h2)
  have := Nat.mul_le_mul g2 (show m + 2 * n.size + 17 ≤ m + 2 * N.size + 17 by have := Nat.size_le_size g2; omega)
  refine ⟨s', i + (1 + 1 + 1 + j + 1) + 1 + j' + 1 + 1 + 1, ?_, stop s' h5, by omega⟩
  simp only [run, h1, g1]
  show ((again (run E (round c)) n (pair (pair v (num 0)) s)).bind _).bind _ = _
  rw [h4]; rfl
theorem Ev.upTo {x : α} {e : β} {r : Rep α} {r' : Rep β} (I : ℕ → Val → Prop) (h : Ev E v x r c' m') (start : ∀ s, r x s → I 0 s)
    (step : ∀ i < n, ∀ s, I i s → Ev E (pair (pair v (num i)) s) () (fun _ => I (i + 1)) c m) (stop : ∀ s, I n s → r' e s) :
    Ev E v e r' (upTo n c' c) (n * (m + 2 * n.size + 17) + m' + n.size + 10) :=
  (Ev.upToBy (N := n) (m'' := n.size + 1) I ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩ h start step stop).le (by omega)
theorem Ev.most {N : ℕ} (h : Ev E v n (upto N) c m) : n ≤ N := let ⟨_, _, _, g, _⟩ := h.out; g.2
/-- The index of a round, held. -/
def index {N : ℕ} (i : Fin n) (h : n ≤ N) : Held (sized (wd N) : Rep (Fin n)) :=
  ⟨i, num i, rfl, wd_eq N ▸ Nat.succ_le_succ (Nat.size_le_size (i.isLt.le.trans h))⟩
instance evSum [NeZero k] {f : Fin n → ZMod k} {N : ℕ} [hn : Up E v n N c' m']
    [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (sized b) c m] :
    Ev E v (∑ i, f i) (sized (wd k)) (upToBy c' (.num 0) (ap .mod (ap .add .snd (.comp c .fst)) (.num k)))
      (N * (1 + (1 + m + 1) + 1 + (wd k + b) + 1 + wd k + 1 + (max (wd k) b + 1) * wd k + 1 + 2 * N.size + 17) + 1 + m' + 9) :=
  let g (j : ℕ) : ZMod k := if e : j < n then f ⟨j, e⟩ else 0
  Ev.upToBy (x := (0 : ZMod k)) (fun i s => s = code (∑ j ∈ range i, g j)) hn.ev inferInstance (fun _ u => u.1)
    (fun i e s u => by
      have h1 : Ev E (pair (pair v (num i)) s) (∑ j ∈ range i, g j).val (sized (wd k)) .snd 1 :=
        ⟨_, _, rfl, ⟨u, u ▸ Small.out _⟩, le_rfl⟩
      have h2 : Ev E (pair (pair v (num i)) s) (f ⟨i, e⟩).val (sized b) (.comp c .fst) (1 + m + 1) :=
        Ev.comp (e := ()) (r := fun _ t => t = pair v (num i)) ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ t =>
          t ▸ (h (index ⟨i, e⟩ hn.ev.most)).as fun _ => id
      exact (inferInstance : Ev E _ (((∑ j ∈ range i, g j).val + (f ⟨i, e⟩).val) % lit k) _ _ _).as fun _ u' => by
        rw [u'.1, sum_range_succ]; simp [g, e, code, lit, ZMod.val_add])
    fun s u => ⟨by rw [u, sum_range]; simp [g], u ▸ Small.out _⟩
/-- A rule on fun i => asIs (f i) fits a term that is written with fun, and no variable. -/
@[reducible] def asIs (x : α) : α := x
/-- A function on Fin n is written into a table, point by point. -/
instance (priority := 300) evTable {f : Fin n → β} {r} {N : ℕ} [hn : Up E v n N c' m'] {s : Held (sized (wd N) : Rep (Fin n)) → Rep β}
    [h : ∀ i : Held (sized (wd N) : Rep (Fin n)), Ev E (pair v i.w) (f i.a) (s i) c m] [e₀ : Const s r] :
    Ev E v (fun i => asIs (f i)) (table r) (upToBy c' (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp c .fst))))
      (N * (m + 2 * N.size + 11 + 2 * N.size + 17) + 1 + m' + 9) :=
  Ev.upToBy (x := ()) (r := fun _ _ => True) (fun i s => ∀ j : Fin n, j.val < i → r (f j) (s.get (code j).path)) hn.ev
    ⟨_, _, rfl, trivial, le_rfl⟩ (fun _ _ _ e => absurd e (Nat.not_lt_zero _)) (fun i e s u => by
      obtain ⟨w, j, h1, h2, h3⟩ := (h (index ⟨i, e⟩ hn.ev.most)).out
      rw [e₀.out] at h2
      have := Nat.size_le_size (e.le.trans hn.ev.most)
      refine ⟨s.put (num i).path w, 1 + (3 + (1 + j + 1) + 1) + 1 + 2 * (i.size + 1) + 1, ?_, fun z hz => ?_, by omega⟩
      · simp only [run]; show ((((run E c (pair v (num i))).bind _).bind _).bind _).bind _ = _
        rw [show run E c (pair v (num i)) = _ from h1]; rfl
      · rw [get_put]; split_ifs with e'
        · rw [show z = ⟨i, e⟩ from Fin.ext (Val.num.inj e')]; exact h2
        · exact u z (lt_of_le_of_ne (by omega) fun e'' => e' (congrArg num e'')))
    fun _ u j => u j j.isLt
end Cost
