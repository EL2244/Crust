import Cost.Proof.ShapePick
import Cost.Proof.LogicOption
/-! # Functions on Fin n as lists and tables, and code chosen by a number

The trusted code of a function on Fin n is the list of its values. It is read at a place by a walk, or loaded into a
table once. switch picks one of N + 1 pieces of code by a number, so that number is fixed inside each piece. -/
noncomputable section
set_option synthInstance.checkSynthOrder false
namespace Cost
open Classical Common Val
open Data (code)
variable {α β : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b k m m' m'' n N : ℕ}

/-! ## Codes of lists and functions -/
section
variable [Data α]
instance injList [i : Inj α] : Inj (List α) := ⟨fun x => by
  induction x with
  | nil => rintro (_ | _) h; exacts [rfl, (nomatch h)]
  | cons a x ih =>
    rintro (_ | ⟨b, y⟩) h
    · cases h
    · rw [i.out (Val.pair.inj h).1, ih (Val.pair.inj h).2]⟩
instance (priority := 900) [Inj α] : Inj (Fin n → α) := ⟨fun _ _ h => List.ofFn_injective (Inj.out (α := List α) h)⟩
theorem many_code {r : Rep α} : ∀ {l : List α}, (∀ x ∈ l, r x (code x)) → many r l.length l (code l)
  | [], _ => many_nil.2 rfl
  | _ :: _, h => many.cons (h _ (by simp)) (many_code fun x e => h x (by simp [e]))
instance (priority := 900) [h : Small α b] [e : Is (n * (b + 1) + 1) a] : Small (Fin n → α) a := ⟨fun f => by
  rw [← e.out]
  change (code (List.ofFn f)).size ≤ _
  simpa using (code_of_many (many_code (l := List.ofFn f) (r := sized b) fun x _ => ⟨rfl, h.out x⟩)).2⟩
theorem part_le : ∀ {l : List α} {x : α}, x ∈ l → (code x).size ≤ (code l).size
  | y :: l, x, h => by
    change _ ≤ (code y).size + (code l).size + 1
    rcases List.mem_cons.1 h with rfl | h
    exacts [by omega, by have := part_le h; omega]
theorem encodesMany {r : Rep α} [s : Encodes r b c m] : Encodes (many r k) (k * (b + 1) + 1)
    (walk (walk .id (.num 0) (.pair (atCell (.comp c .snd)) (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst)))
    (1 + 1 + k * (5 + (1 + m + 1) + 1 + 3 + 1 + k.size + 23) + 16 + 1 + k * (5 + k.size + 23) + 16) := ⟨fun E z => by
  have := (ev_id (E := E) z.ok).revMap (f := id) fun y => (ev_snd y.ok).encoded
  simpa using (inferInstance : Ev E z.w (z.a.map id).reverse.reverse _ _ _).coded⟩
instance {r : Rep α} {j : ℕ} [Encodes r b c m] [e : Is (k * (b + 1) + 1) a]
    [e' : Is (1 + 1 + k * (5 + (1 + m + 1) + 1 + 3 + 1 + k.size + 23) + 16 + 1 + k * (5 + k.size + 23) + 16) j] : Encodes (many r k) a
    (walk (walk .id (.num 0) (.pair (atCell (.comp c .snd)) (.comp .snd .fst))) (.num 0) (.pair .snd (.comp .snd .fst))) j :=
  e.out ▸ e'.out ▸ encodesMany
variable {f : Fin n → α}
instance (priority := 950) [h : Ev E v f (sized a) c m] : Ev E v (List.ofFn f) (sized a) c m := h.as fun _ => id
theorem Ev.cells (h : Ev E v f (sized a) c m) {r : Rep α} (e : ∀ x, (code x).size ≤ a → r x (code x)) (hn : n ≤ N) :
    Ev E v (List.ofFn f) (many r N) c m := h.as fun _ ⟨g, g'⟩ => g ▸
  (many_code fun x hx => e x ((part_le hx).trans (g ▸ g'))).le (by simpa using hn)
instance (priority := 960) [h : Ev E v f (sized a) c m] [hn : Up E v n N c' m'] : Ev E v (List.ofFn f) (many (sized a) N) c m :=
  h.cells (fun _ e => ⟨rfl, e⟩) hn.ev.most
instance (priority := 970) [s : Small α b] [h : Ev E v f (sized a) c m] [hn : Up E v n N c' m'] :
    Ev E v (List.ofFn f) (many (sized b) N) c m := h.cells (fun x _ => ⟨rfl, s.out x⟩) hn.ev.most
/-- A function's code, read at a place. -/
instance (priority := 380) {i : Fin n} {r : Rep α} [Source v f] [Ev E v f (sized a) c'' m'']
    [h : Ev E v ((List.ofFn f).drop i.val) (many r k) c m] : Ev E v (f i) r (.comp .fst c) (m + 1 + 1) :=
  h.comp fun u g => by
    rw [List.drop_eq_getElem_cons (by simp), List.getElem_ofFn] at g
    obtain ⟨_, _, rfl, g, -⟩ := g.split; exact ⟨_, _, rfl, g, le_rfl⟩
theorem listed_of_code {r : Rep α} (h : sized a f w) (e : ∀ x, (code x).size ≤ a → r x (code x)) : listed r f w :=
  ⟨_, h.1.trans (code_listed f), fun i => e _ ((part_le (l := List.ofFn f) (by simp)).trans (h.1 ▸ h.2))⟩
/-- A function's code, loaded into a table. -/
instance (priority := 340) [h : Ev E v f (sized a) c m] [hn : Up E v n N c'' m''] :
    Ev E v f (table (sized a)) (.comp .snd (upToBy c'' (.pair c (.num 0)) (loadRound .id)))
      (N * (1 + 2 * N.size + 23 + 2 * N.size + 17) + (m + 1 + 1) + m'' + 9 + 1 + 1) :=
  (h.as fun _ g => listed_of_code g fun _ e => ⟨rfl, e⟩).load fun z => ev_id z.ok
instance (priority := 345) [s : Small α b] [h : Ev E v f (sized a) c m] [hn : Up E v n N c'' m''] :
    Ev E v f (table (sized b)) (.comp .snd (upToBy c'' (.pair c (.num 0)) (loadRound .id)))
      (N * (1 + 2 * N.size + 23 + 2 * N.size + 17) + (m + 1 + 1) + m'' + 9 + 1 + 1) :=
  (h.as fun _ g => listed_of_code g fun x _ => ⟨rfl, s.out x⟩).load fun z => ev_id z.ok
/-- A table, written out as the function's code. No instance turns a table into a code by itself, since loading goes the
other way and the search would not end. -/
theorem Ev.written {r : Rep α} {d d' : Code} {j j' : ℕ} (h : Ev E v f (table r) c m) [hn : Up E v n N d j]
    [s : Encodes (many r N) b d' j'] : Ev E v f (sized b) (.comp d' (.comp (Cost.upToBy .snd (.num 0) storeRound) (.pair c d)))
      (m + j + 1 + (N * (5 * N.size + 30 + 2 * N.size + 17) + 1 + 1 + 9) + 1 + j' + 1) :=
  (Ev.encoded (h.unload.as fun _ g => many_spine g hn.ev.most : Ev E v (List.ofFn f) (many r N) _ _)).as fun _ => id
instance (priority := 900) {r : Rep α} {d' : Code} {j' : ℕ} [Fixed n] [s : Encodes (many r n) b d' j'] :
    Encodes (table r : Rep (Fin n → α)) b (.comp d' (.comp (upToBy .snd (.num 0) storeRound) (.pair .id (.num n))))
      (1 + wd n + 1 + (n * (5 * n.size + 30 + 2 * n.size + 17) + 1 + 1 + 9) + 1 + j' + 1) :=
  ⟨fun _ z => (ev_id z.ok).written (hn := ⟨evFixedUpto⟩)⟩
/-- Equality of values that are held in parts. -/
instance (priority := 900) [i : Inj α] {x y : α} {r r' : Rep α} {d d' : Code} {j j' : ℕ} [h : Ev E v x r c m] [Encodes r a d j]
    [h' : Ev E v y r' c' m'] [Encodes r' b d' j'] :
    Ev E v (x = y) (sized 2) (ap .eq (.comp d c) (.comp d' c')) (m + j + 1 + (m' + j' + 1) + 1 + (a + b) + 1) :=
  have := h.encoded; have := h'.encoded; inferInstance
end

/-! ## Vectors -/
variable {f g : Fin n → β} {r₁ r₂ r : Rep β}
instance [_root_.Sub β] [h : Ev E v (f, g) (both (table r₁) (table r₂)) c m]
    {s : Held (both (table r₁ : Rep (Fin n → β)) (table r₂)) → Rep β}
    [h' : ∀ z, Ev E (under v z.w) (fun i => z.a.1 i - z.a.2 i) (table (s z)) c' m'] [e : Const s r] :
    Ev E v (f - g) (table r) (.comp c' c) (m + m' + 1) := by
  obtain rfl := e.out; exact h.once (f := fun z => fun i => z.1 i - z.2 i) h'
instance [Neg β] [h : Ev E v f (table r₁) c m]
    {s : Held (table r₁ : Rep (Fin n → β)) → Rep β} [h' : ∀ z, Ev E (under v z.w) (fun i => -z.a i) (table (s z)) c' m'] [e : Const s r] :
    Ev E v (-f) (table r) (.comp c' c) (m + m' + 1) := by
  obtain rfl := e.out; exact h.once (f := fun z => fun i => -z i) h'
instance [Zero β] [h : Ev E v (fun _ : Fin n => (0 : β)) (table r) c m] : Ev E v (0 : Fin n → β) (table r) c m := h

/-! ## Code chosen by a number -/
/-- On (t, v), runs f t on v, for t up to N. -/
def switch (f : ℕ → Code) : ℕ → Code
  | 0 => .comp (f 0) .snd | N + 1 => .ite (ap .eq .fst (.num (N + 1))) (.comp (f (N + 1)) .snd) (switch f N)
theorem size_switch {f : ℕ → Code} {s : ℕ} : ∀ N, (∀ t ≤ N, (f t).size ≤ s) → (switch f N).size ≤ (N + 1) * (s + wd N + 7)
  | 0, h => by have := h 0 le_rfl; simp [switch, Code.size]; omega
  | N + 1, h => by
    have h1 := size_switch N fun t e => h t (by omega); have h2 := h _ le_rfl
    have h3 := Nat.mul_le_mul_left (N + 1) (show s + wd N + 7 ≤ s + wd (N + 1) + 7 by
      have := Nat.size_le_size (Nat.le_add_right N 1); simp only [wd_eq]; omega)
    simp only [switch, Code.size, Nat.succ_mul (N + 1), wd_eq] at *; omega
theorem later (p : Run (Val × ℕ)) {g g' : ℕ → ℕ} (h : ∀ j, g j = g' j) :
    (p.bind fun y => .ret (y.1, g y.2)) = p.bind fun y => .ret (y.1, g' y.2) := by rw [funext h]
theorem later_later (p : Run (Val × ℕ)) (g g' : ℕ → ℕ) :
    ((p.bind fun y => .ret (y.1, g y.2)).bind fun y => .ret (y.1, g' y.2)) = p.bind fun y => .ret (y.1, g' (g y.2)) := by
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg _ (funext ih)
  | ask _ _ ih => exact congrArg _ (funext ih)
theorem run_switch {f : ℕ → Code} {t : ℕ} : ∀ N, t ≤ N → ∃ d ≤ (N + 1) * (3 * wd N + 5),
    run E (switch f N) (pair (num t) v) = (run E (f t) v).bind fun y => .ret (y.1, y.2 + d)
  | 0, h => ⟨2, by simp, by
    obtain rfl := Nat.le_zero.1 h
    exact later (run E (f 0) v) (g := fun j => 1 + j + 1) (g' := (· + 2)) fun _ => by omega⟩
  | N + 1, h => by
    have hs := Nat.size_le_size h
    have h3 := Nat.mul_le_mul_left (N + 1) (show 3 * wd N + 5 ≤ 3 * wd (N + 1) + 5 by
      have := Nat.size_le_size (Nat.le_add_right N 1); simp only [wd_eq]; omega)
    let x := 1 + ((N + 1).size + 1) + 1 + (t.size + 1 + ((N + 1).size + 1)) + 1
    have top : run E (switch f (N + 1)) (pair (num t) v) = (if num (if num t = num (N + 1) then 1 else 0) = num 0 then
      run E (switch f N) (pair (num t) v) else (run E (f (N + 1)) v).bind fun y => .ret (y.1, 1 + y.2 + 1)).bind
        fun y => .ret (y.1, x + y.2 + 1) := rfl
    by_cases e : t = N + 1
    · refine ⟨x + 3, by simp only [x, Nat.succ_mul (N + 1), Nat.succ_mul N, wd_eq] at *; omega, ?_⟩
      rw [top, if_neg (by simp [e]), e, later_later _ (fun j => 1 + j + 1) (fun j => x + j + 1)]
      exact later _ (g := fun j => x + (1 + j + 1) + 1) (g' := (· + (x + 3))) fun _ => by omega
    · obtain ⟨d, h1, h2⟩ := run_switch N (show t ≤ N by omega)
      refine ⟨d + x + 1, by simp only [x, Nat.succ_mul (N + 1), wd_eq] at *; omega, ?_⟩
      rw [top, if_pos (by simp [e]), h2, later_later _ (· + d) (fun j => x + j + 1)]
      exact later _ (g := fun j => x + (j + d) + 1) (g' := (· + (d + x + 1))) fun _ => by omega
theorem Ev.switch {f : ℕ → Code} {t : ℕ} {e : β} (h : Ev E v e r (f t) m) (ht : t ≤ N) :
    Ev E (pair (num t) v) e r (Cost.switch f N) (m + (N + 1) * (3 * wd N + 5)) := by
  obtain ⟨w, j, h1, h2, h3⟩ := h.out; obtain ⟨d, h4, h5⟩ := run_switch (E := E) (v := v) (f := f) N ht
  exact ⟨w, j + d, by rw [h5, h1]; rfl, h2, by omega⟩
end Cost
