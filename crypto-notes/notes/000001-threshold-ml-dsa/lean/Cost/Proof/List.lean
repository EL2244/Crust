import Cost.Proof.Loop
/-! # Integers, sums of vectors, and the change between lists and tables

The trusted code of a function on Fin n is a list. A reduction loads it into a table once, and stores a table as a list. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val Finset
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n : ℕ}

/-! ## Integers -/
instance {z : ℤ} [h : Ev E v z (sized b) c m] : Ev E v z.natAbs (sized b) (.comp .snd c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, by obtain ⟨rfl, u⟩ := u; exact ⟨rfl, le_trans (by simp [code, snd, Val.size]; omega) u⟩, le_rfl⟩
instance {z : ℤ} [h : Ev E v z (sized b) c m] : Ev E v (z < 0) (sized 2) (.comp .fst c) (m + 1 + 1) :=
  h.comp fun _ u => ⟨_, _, rfl, by
    obtain ⟨rfl, -⟩ := u; exact ⟨by simp [code, fst], by simp only [code, fst]; split_ifs <;> decide⟩, le_rfl⟩
instance [NeZero n] {x : ℕ} [h : Ev E v (x % lit n) (sized b) c m] : Ev E v (x : ZMod n) (sized b) c m :=
  h.zmod (ZMod.val_natCast ..)
instance [NeZero n] {z : ℤ} [h : Ev E v (if z < 0 then -(z.natAbs : ZMod n) else z.natAbs) (sized b) c m] :
    Ev E v (z : ZMod n) (sized b) c m := h.as fun _ u => by
  have : (if z < 0 then -(z.natAbs : ZMod n) else z.natAbs) = z := by
    split_ifs with e
    · rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos e.le]; simp
    · rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.1 e)]
  exact this ▸ u

/-! ## A weaker way to hold a value, and parts that are computed once -/
instance [Data α] [h : Small α b] : Sub (sized a : Rep α) (sized b) := ⟨fun x _ u => ⟨u.1, u.1 ▸ h.out x⟩⟩
instance {_ : Data α} {r r' : Rep β} [h : Sub r r'] : Sub (table r : Rep (α → β)) (table r') := ⟨fun _ _ u x => h.out _ _ (u x)⟩
/-- x is computed once, and the rest reads it. -/
theorem Ev.once {x : α} {f : α → β} {r r'} (h : Ev E v x r c m) (h' : ∀ z : Held r, Ev E z.w (f z.a) r' c' m') :
    Ev E v (f x) r' (.comp c' c) (m + m' + 1) := h.comp fun w u => h' ⟨x, w, u⟩
instance [Add β] {f g : Fin n → β} {r₁ r₂ r'} [h : Ev E v (f, g) (both (table r₁) (table r₂)) c m]
    {s : Held (both (table r₁ : Rep (Fin n → β)) (table r₂)) → Rep β}
    [h' : ∀ z, Ev E (under v z.w) (fun i => z.a.1 i + z.a.2 i) (table (s z)) c' m'] [e : Const s r'] :
    Ev E v (f + g) (table r') (.comp c' c) (m + m' + 1) := by
  obtain rfl := e.out; exact h.once (f := fun z => fun i => z.1 i + z.2 i) h'

/-! ## Lists and tables -/
/-- A list of at most k values, held cell by cell. -/
def many (r : Rep α) (k : ℕ) : Rep (List α) := fun l w => l.length ≤ k ∧ w.rounds = l.length ∧
  List.rec (motive := fun _ => Val → Prop) (fun _ => True) (fun a _ ih w => r a w.fst ∧ ih w.snd ∧ w = pair w.fst w.snd) l w
/-- A refusal or a value. -/
def outcome (re : Rep α) (r : Rep β) : Rep (Except α β)
  | .error e, w => w.fst = num 0 ∧ re e w.snd | .ok a, w => w.fst = num 1 ∧ r a w.snd
def spine : List Val → Val := List.foldr pair (num 0)
/-- A function on Fin n, held as the list of its values. -/
def listed (r : Rep β) : Rep (Fin n → β) := fun f w => ∃ g : Fin n → Val, w = spine (List.ofFn g) ∧ ∀ i, r (f i) (g i)
theorem code_listed [Data β] (f : Fin n → β) : code f = spine (List.ofFn fun i => code (f i)) := by
  show List.foldr _ _ _ = List.foldr _ _ (List.ofFn (code ∘ f)); rw [← List.map_ofFn, List.foldr_map]
theorem spine_drop (g : Fin n → Val) {i : ℕ} (e : i < n) :
    spine ((List.ofFn g).drop i) = pair (g ⟨i, e⟩) (spine ((List.ofFn g).drop (i + 1))) := by
  rw [List.drop_eq_getElem_cons (by simpa using e), List.getElem_ofFn]; rfl
/-- One round of loading, on the state ((v, i), (rest, table)). -/
abbrev loadRound (c : Code) : Code := .pair (.comp .snd (.comp .fst .snd))
  (ap .put (.comp .snd .snd) (.pair (.comp .snd .fst) (.comp c (.comp .fst (.comp .fst .snd)))))
theorem Ev.load {f : Fin n → β} {r r' : Rep β} {N : ℕ} (h : Ev E v f (listed r) c m) [hn : Up E v n N c'' m'']
    (h' : ∀ z : Held r, Ev E z.w z.a r' c' m') : Ev E v f (table r') (.comp .snd (Cost.upToBy c'' (.pair c (.num 0)) (loadRound c')))
      (N * (m' + 2 * N.size + 23 + 2 * N.size + 17) + (m + 1 + 1) + m'' + 9 + 1 + 1) := by
  obtain ⟨w, j, h1, ⟨g, rfl, hg⟩, h3⟩ := h.out
  have h0 : Ev E v () (fun _ s => s = pair (spine (List.ofFn g)) (num 0)) (.pair c (.num 0)) (m + 1 + 1) :=
    ⟨_, j + 1 + 1, by simp only [run, h1]; rfl, rfl, by omega⟩
  refine Ev.comp (m' := 1) (e := ()) (r := fun _ s => table r' f s.snd) (Ev.upToBy (fun i s => ∃ t, s = pair (spine ((List.ofFn g).drop i)) t ∧
    ∀ z : Fin n, z.val < i → r' (f z) (t.get (code z).path)) hn.ev h0 (fun _ u => ⟨_, u, fun _ e => absurd e (Nat.not_lt_zero _)⟩)
    (fun i e s ⟨t, u, ht⟩ => ?_) fun _ ⟨t, u, ht⟩ z => by subst u; exact ht z z.isLt) fun _ u => ⟨_, _, rfl, u, le_rfl⟩
  obtain ⟨x, j', h4, h5, h6⟩ := (h' ⟨f ⟨i, e⟩, g ⟨i, e⟩, hg _⟩).out
  have := Nat.size_le_size (e.le.trans hn.ev.most)
  rw [spine_drop g e] at u; subst u
  refine ⟨pair _ (t.put (num i).path x), 5 + (3 + (3 + (5 + j' + 1) + 1) + 1 + 2 * (i.size + 1) + 1) + 1, ?_,
    ⟨_, rfl, fun z hz => ?_⟩, by omega⟩
  · simp only [run]; show (((((run E c' (g ⟨i, e⟩)).bind _).bind _).bind _).bind _).bind _ = _; rw [h4]; rfl
  · rw [get_put]; split_ifs with e'
    · rw [show z = ⟨i, e⟩ from Fin.ext (Val.num.inj e')]; exact h5
    · exact ht z (lt_of_le_of_ne (by omega) fun e'' => e' (congrArg num e''))
/-- One round of storing, on the state (((table, n), i), list). It puts the value at n - 1 - i in front. -/
abbrev storeRound : Code := .pair (ap .get (.comp .fst (.comp .fst .fst))
  (ap .sub (ap .sub (.comp .snd (.comp .fst .fst)) (.num 1)) (.comp .snd .fst))) .snd
/-- The values of a table, as a list. -/
theorem Ev.unload {f : Fin n → β} {r : Rep β} {N : ℕ} (h : Ev E v f (table r) c m) [hn : Up E v n N c' m'] :
    Ev E v f (listed r) (.comp (Cost.upToBy .snd (.num 0) storeRound) (.pair c c'))
      (m + m' + 1 + (N * (5 * N.size + 30 + 2 * N.size + 17) + 1 + 1 + 9) + 1) :=
  (h.two hn.ev).comp fun _ ⟨t, _, e₀, ht, e₁, hN⟩ => by
    subst e₀; subst e₁
    let g (z : Fin n) := t.get (code z).path
    refine Ev.upToBy (m := 5 * N.size + 30) (m' := 1) (m'' := 1) (x := ()) (r := fun _ s => s = num 0) (fun i s => s = spine ((List.ofFn g).drop (n - i)))
      (⟨_, _, rfl, ⟨rfl, hN⟩, le_rfl⟩ : Ev E (pair t (num n)) n (upto N) .snd 1) ⟨_, _, rfl, rfl, le_rfl⟩
      (fun _ u => by rw [u, List.drop_eq_nil_of_le (by simp)]; rfl) (fun i e s u => ?_)
      fun _ u => ⟨g, by rw [u, Nat.sub_self, List.drop_zero], ht⟩
    have e' : n - (i + 1) < n := by omega
    have hN : n ≤ N := hN
    have := Nat.size_le_size (e.le.trans hN); have := Nat.size_le_size (e'.le.trans hN)
    have := Nat.size_le_size ((Nat.sub_le n 1).trans hN); have := Nat.size_le_size hN
    refine ⟨pair (t.get (num (n - 1 - i)).path) s, 5 + (5 + (Nat.size 1 + 1) + 1 + (n.size + Nat.size 1 + 1) + 1 + 3 + 1 +
      ((n - 1).size + i.size + 1) + 1) + 1 + 2 * ((n - 1 - i).size + 1) + 1 + 1 + 1, rfl, ?_,
      by rw [show n - 1 - i = n - (i + 1) by omega, Nat.size_one]; omega⟩
    rw [spine_drop _ e', show n - (i + 1) + 1 = n - i by omega, ← u, show n - 1 - i = n - (i + 1) by omega]; rfl
theorem listed_sized [Data β] {f : Fin n → β} (h : listed (sized b) f w) : w = code f := by
  obtain ⟨g, rfl, h⟩ := h; rw [code_listed, show g = fun i => code (f i) from funext fun i => (h i).1]
theorem Ev.store [Data β] {f : Fin n → β} {N : ℕ} (h : Ev E v f (table (sized b)) c m) [hn : Up E v n N c' m'] :
    Ev E v f (fun f w => w = code f) (.comp (Cost.upToBy .snd (.num 0) storeRound) (.pair c c'))
      (m + m' + 1 + (N * (5 * N.size + 30 + 2 * N.size + 17) + 1 + 1 + 9) + 1) := h.unload.as fun _ => listed_sized
end Cost
