import MoulinHelped.Counted.Proof.Programs.AlgShort
import MoulinHelped.Counted.Proof.Programs.SeatRead
open Common Cost MoulinMajority
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ δ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β β' π : ℕ}

local instance : Data Val := ⟨id⟩
local instance : Inj Val := ⟨fun _ _ h => h⟩
theorem code_val (w : Val) : code w = w := rfl
def offList (x : γ) (g : γ → δ) (f : Party G → γ) : List (Party G × δ) :=
  ((univ.filter fun j => f j ≠ x).sort (· ≤ ·)).map fun j => (j, g (f j))
def rowKey (f : ℕ → ℕ → Bool) (g : ℕ) : Val := canon (2 ^ 28) (f g)
def auxParts (l : List ℕ) : Bytes × Option Bytes := if h : ∃ x : Bytes × Option Bytes, l = auxOf x.1 x.2 then h.choose else ([], none)
def commonKey (r : Broadcast G) : Val := code (canon long r.sum, canon long r.word, offList 0 (canon long) r.list,
  offList (.inr 0) id r.nonces, r.sid, r.audited, rowKey r.rows 0, rowKey r.rows 1, r.request,
  auxParts r.aux, r.fast)
def Heldable (r : Broadcast G) : Prop := ∃ β w, common β r w

theorem offList_inj {x : γ} {g : γ → δ} {f f' : Party G → γ} (h : ∀ j, g (f j) = g (f' j) → f j = f' j)
    (e : offList x g f = offList x g f') : f = f' := by
  have key : ∀ {f f' : Party G → γ}, offList x g f = offList x g f' → ∀ j, f j ≠ x → f' j ≠ x ∧ g (f j) = g (f' j) := fun {f f'} e j u => by
    have : (j, g (f j)) ∈ offList x g f' := e ▸ List.mem_map.2 ⟨j, by simpa using u, rfl⟩
    obtain ⟨i, p, q⟩ := List.mem_map.1 this
    obtain ⟨rfl, q⟩ := Prod.mk.inj q
    exact ⟨by simpa using p, q.symm⟩
  funext j
  by_cases u : f j = x
  · by_contra u'; exact (key e.symm j fun q => u' (u.trans q.symm)).1 u
  · exact h j (key e j u).2
theorem canon_vals {x y : Vals} {u : Val} (h : vals x u) (h' : vals y w) (e : canon long x = canon long y) : x = y :=
  (exact_inj ⟨rfl, h.2⟩ ⟨rfl, h'.2⟩).1 e
theorem rows_inj {f g : ℕ → ℕ → Bool} {u : Val} (h : rows f u) (h' : rows g w) (e : canon (2 ^ 28) (f 0) = canon (2 ^ 28) (g 0))
    (e' : canon (2 ^ 28) (f 1) = canon (2 ^ 28) (g 1)) : f = g := by
  obtain ⟨-, s, -, -, -, h1, h2⟩ := h; obtain ⟨-, s', -, -, -, g1, g2⟩ := h'
  have e0 : f 0 = g 0 := funext fun i => (lt_or_ge i (2 ^ 28)).elim (canon_inj.1 e i) fun l => by rw [h1 i l, g1 i l]
  have e1 : ∀ i, f 0 (s + i) = f 0 (s' + i) := fun i => (lt_or_ge i (2 ^ 28)).elim
    (fun l => by have := canon_inj.1 e' i l; rwa [h2 1, g2 1, ← e0, mul_one, mul_one] at this)
    fun l => by rw [h1 _ (by omega), h1 _ (by omega)]
  have e2 : ∀ x i, f 0 (s * x + i) = f 0 (s' * x + i) := fun x => by
    induction x with
    | zero => simp
    | succ x ih => intro i; rw [show s * (x + 1) + i = s + (s * x + i) by ring, e1, show s' + (s * x + i) = s * x + (s' + i) by ring, ih]; exact congrArg (f 0) (by ring)
  funext x i; rw [h2, g2, ← e0, e2]
theorem auxOf_inj : ∀ {y y' : Bytes} {p p' : Option Bytes}, auxOf y p = auxOf y' p' → (y, p) = (y', p')
  | [], [], p, p', e => by
    cases p <;> cases p' <;> simp [auxOf] at e ⊢
    exact List.map_injective_iff.2 Fin.val_injective e
  | [], z :: _, p, _, e => by cases p <;> simp [auxOf] at e; have := z.isLt; omega
  | z :: _, [], _, p, e => by cases p <;> simp [auxOf] at e; have := z.isLt; omega
  | z :: y, z' :: y', p, p', e => by
    simp only [auxOf, List.map_cons, List.cons_append, List.cons.injEq] at e
    have := auxOf_inj (y := y) (y' := y') e.2
    simp only [Prod.mk.injEq] at this ⊢; exact ⟨by rw [Fin.ext e.1, this.1], this.2⟩
theorem aux_parts (y : Bytes) (p : Option Bytes) : auxParts (auxOf y p) = (y, p) :=
  have h : ∃ x : Bytes × Option Bytes, auxOf y p = auxOf x.1 x.2 := ⟨(y, p), rfl⟩
  (dif_pos h).trans (auxOf_inj h.choose_spec).symm
theorem commonKey_inj {r r' : Broadcast G} (h : Heldable r) (h' : Heldable r') (e : commonKey r = commonKey r') : r = r' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, h1, h2, ⟨-, _, -, h3, -⟩, -, -, -, h4, -, y, p, h5, -⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, -, g1, g2, ⟨-, _, -, g3, -⟩, -, -, -, g4, -, y', p', g5, -⟩ := h'
  have := Inj.out (α := Val × Val × List (Party G × Val) × List (Party G × (ℕ ⊕ ℕ)) × Dig × Finset ℕ × Val × Val × (List ℕ × Bytes) × (Bytes × Option Bytes) × Bool) e
  simp only [Prod.mk.injEq, h5, g5, aux_parts] at this
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := this
  cases r; cases r'
  simp only [Broadcast.mk.injEq]
  exact ⟨canon_vals h1 g1 e1, canon_vals h2 g2 e2, offList_inj (fun j => canon_vals (h3 j) (g3 j)) e3, offList_inj (fun _ => id) e4,
    e5, e6, rows_inj h4 g4 e7 e8, e9, e11, h5.trans (e10.1 ▸ e10.2 ▸ g5.symm)⟩

variable [Fair G]
theorem offList_eq {x : γ} {g : γ → δ} {f : Party G → γ} {S : Finset (Party G)} (h : ∀ j ∉ S, f j = x) :
    offList x g f = (S.sort (· ≤ ·)).filterMap fun j => (if f j = x then none else some (g (f j))).map (j, ·) := by
  have : (univ.filter fun j => f j ≠ x).sort (· ≤ ·) = (S.sort (· ≤ ·)).filter fun j => decide (f j ≠ x) :=
    sort_eq_of ((sortedLT_sort S).pairwise.filter _) fun j => by simpa using fun u => by_contra fun p => u (h j p)
  rw [offList, this, ← List.filterMap_eq_filter, List.map_filterMap]
  exact List.filterMap_congr fun j _ => by by_cases u : f j = x <;> simp [u, Option.guard]
omit [Fair G] in
theorem offCell {x : γ} {g : γ → δ} {f : Party G → γ} {r : _root_.Cost.Rep γ} [Data δ] {u : Val} (h : table r f u.snd)
    (H : ∀ z : Held r, Ev E z.w (if z.a = x then none else some (g z.a)) (maybe (sized b)) c m) (z : Held (seat (G := G))) :
    Ev E (pair u z.w) (if f z.a = x then none else some (g (f z.a))) (maybe (sized b)) (.comp c (ap .get (.comp .snd .fst) .snd)) (m + 521) :=
  ((Ev.op (k := 514) (x := ()) (y := ()) (z := f z.a) (r := fun _ a => a = u.snd) (r' := fun _ a => a = z.w) (r'' := r) .get
    ⟨_, 3, rfl, rfl, le_rfl⟩ ⟨_, 1, rfl, rfl, le_rfl⟩ fun _ _ e e' => by
      subst e e'; exact ⟨z.ok.1 ▸ h z.a, Nat.mul_le_mul_left 2 z.ok.2⟩).comp fun a p => H ⟨_, a, p⟩).le (by omega)
omit [Fair G] in
instance {x : Vals} [h : Ev E v x vals c m] : Ev E v (canon long x) (sized 696254465) (.comp exact_made.code c) (m + 2 ^ 30 + 1) :=
  h.exact.as fun _ u => ⟨u.1.trans (code_val _).symm, u.1 ▸ (size_laid' (N := long) (k := 24) (s := 70) (by decide +kernel) le_rfl
    fun _ _ => size_twin _).trans (by decide)⟩
omit [Fair G] in
theorem entryKey_made : Made (2 ^ 10) fun c => ∀ E (z : Held vals),
    Ev E z.w (if z.a = 0 then none else some (canon long z.a)) (maybe (sized 696254465)) c (9 * 2 ^ 29) :=
  ⟨_, fun E z => by
    have e : z.a = 0 ↔ canon long z.a = canon long (0 : Vals) := ⟨fun e => by rw [e], canon_vals z.ok Blank.out⟩
    simp only [e]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
omit [Fair G] in
instance : Encodes nonce (2 ^ 21 + 4) (.ite .fst (.pair (.num 0) .snd) (.pair (.num 1) .id)) 6 := ⟨fun E ⟨x, w, h⟩ => by
  cases x with
  | inl i =>
    obtain ⟨rfl, h⟩ := h
    exact ⟨_, _, run_then (m := 1) (n := 3) rfl (by simp [Val.fst]) rfl, ⟨rfl, by
      have := Nat.size_le.2 h; change 1 + (i.size + 1) + 1 ≤ _; omega⟩, by omega⟩
  | inr i =>
    obtain ⟨rfl, h⟩ := h
    exact ⟨_, _, run_else (m := 1) (n := 4) rfl rfl, ⟨rfl, by change Nat.size 1 + 1 + (i.size + 1) + 1 ≤ _; simp; omega⟩, le_rfl⟩⟩
omit [Fair G] in
instance : InParts nonce := ⟨⟩
omit [Fair G] in
theorem nonceKey_made : Made (2 ^ 8) fun c => ∀ E (z : Held nonce),
    Ev E z.w (@ite _ (z.a = .inr 0) (propDecidable _) none (some (id z.a))) (maybe (sized (2 ^ 21 + 4))) c (2 ^ 22) :=
  ⟨_, fun E z => by simp only [id]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem offList_made (c : Code) (s : ℕ) [Sized c s] : Made (s + 256) fun d => ∀ (G : Setup) [Fair G] (γ δ : Type) [Data δ] E (x : γ) (g : γ → δ)
    (r : _root_.Cost.Rep γ) b m, (∀ z : Held r, Ev E z.w (if z.a = x then none else some (g z.a)) (maybe (sized b)) c m) →
    ∀ z : Held (sparse (G := G) x r), Ev E z.w (offList x g z.a) (sized (256 * (b + 259) + 1)) d (256 * m + 2 ^ 18) :=
  ⟨_, fun G _ γ δ _ E x g r b m H ⟨f, u, _, S, h1, h2, h3⟩ => by
    have : Ev E u S seatSet .fst 1 := ⟨_, _, rfl, h1, le_rfl⟩
    have := offCell h2 H
    rw [offList_eq h3]
    exact (Ev.coded (b := 257 + b + 1) (k := 256) Ev.want).mono (fun _ => sized_le (by omega)) (by simp only [sizes]; omega),
    Sized.out.trans (by simp only [sizes]; omega)⟩
omit [Fair G] in
instance (priority := 410) evRows {f : ℕ → ℕ → Bool} {g i : ℕ} [Source v f] [h : Ev E v f rows c m] [h' : Ev E v g (sized a) c' m']
    [h'' : Ev E v i (sized b) c'' m''] : Ev E v (f g i) (sized 2) (ap .get (.comp .snd c) (ap .add (ap .mul (.comp .fst c) c') c''))
      (2 * m + m' + m'' + 22 * a + 3 * b + 128) := by
  obtain ⟨w, j, h1, ⟨-, s, hs, e1, e2, -, e4⟩, h3⟩ := h.out
  have A : Ev E v () (fun _ u => u = w) c m := ⟨w, j, h1, rfl, h3⟩
  have A1 : Ev E v s (sized 19) (.comp .fst c) (m + 1 + 1) :=
    A.comp fun _ e => ⟨_, _, rfl, e ▸ ⟨e1, e1 ▸ size_le_of_lt (d := 18) (by omega)⟩, le_rfl⟩
  have A2 : Ev E v (f 0) (table (sized 2)) (.comp .snd c) (m + 1 + 1) := A.comp fun _ e => ⟨_, _, rfl, e ▸ e2, le_rfl⟩
  rw [e4]
  exact (A2.op .get (inferInstance : Ev E v (s * g + i) (sized _) _ _) fun _ _ u u' => ⟨u'.1 ▸ u _, Nat.mul_le_mul_left 2 u'.2⟩).le (by omega)
omit [Fair G] in
theorem rowKey_made : Made 256 fun c => ∀ E (z : Held (_root_.Cost.both rows (sized (α := ℕ) 2))),
    Ev E z.w (rowKey z.a.1 z.a.2) (sized (135 * 2 ^ 28)) c (2 ^ 38) :=
  ⟨_, fun E z => ((ev_fill (N := 2 ^ 28) (f := z.a.1 z.a.2) (r := sized 2) (d := .num (2 ^ 28)) (j := 30)
    ⟨_, _, rfl, ⟨rfl, le_rfl⟩, by decide +kernel⟩ fun i _ => evRows (h'' := ev_snd (r := sized 30) (sized_le (by decide +kernel) (upto_sized i.ok)))).as fun _ ⟨g, e, u⟩ => by
      have e' := e.trans (laid_congr fun i l => (u i l).1)
      exact ⟨e'.trans (code_val _).symm, e' ▸ (size_canon (n := 2 ^ 28) (k := 33) (s := 2) (z.a.1 z.a.2)).trans (by decide +kernel)⟩).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
omit [Fair G] in
theorem commonKey_made : Made (2 ^ 13) fun c => ∀ (G : Setup) [Fair G] E β (z : Held (common (G := G) β)),
    Ev E z.w (commonKey z.a) (sized (236 * 2 ^ 30 + 2 * β)) c (2 ^ 41) :=
  ⟨_, fun G _ E β z => by
    have h1 := (inferInstance : Ev E z.w z.a.list _ _ _).once ((offList_made entryKey_made.code _).spec G _ _ E 0 (canon long) vals _ _ (entryKey_made.spec E))
    have h2 := (inferInstance : Ev E z.w z.a.nonces _ _ _).once ((offList_made nonceKey_made.code _).spec G _ _ E (.inr 0) id nonce _ _ (nonceKey_made.spec E))
    have h3 := call2 (f := rowKey) (rowKey_made.spec E) (inferInstance : Ev E z.w z.a.rows _ _ _)
      (inferInstance : Ev E z.w 0 (sized _) _ _)
    have h4 := call2 (f := rowKey) (rowKey_made.spec E) (inferInstance : Ev E z.w z.a.rows _ _ _)
      (inferInstance : Ev E z.w 1 (sized _) _ _)
    have h5 : Ev E z.w (auxParts z.a.aux) (sized (β + (2 ^ 21 + 16) + 1)) _ _ :=
      (inferInstance : Ev E z.w z.a.aux _ _ _).as fun w ⟨y, p, e, u⟩ => by
        rw [e, aux_parts]
        refine ⟨?_, Narrow'.out _ _ u⟩
        cases w with
        | num n => exact (bytes_ne y u.1.1.symm).elim
        | pair a b => exact congrArg₂ pair u.1.1 u.2.1
    exact (Ev.wantCode (e := (canon long z.a.sum, canon long z.a.word, offList 0 (canon long) z.a.list,
      offList (.inr 0) id z.a.nonces, z.a.sid, z.a.audited, rowKey z.a.rows 0, rowKey z.a.rows 1, z.a.request,
      auxParts z.a.aux, z.a.fast))).as (e' := commonKey z.a) (r' := sized (236 * 2 ^ 30 + 2 * β))
      (fun _ u => ⟨u.1.trans (code_val _).symm, u.2.trans (by omega)⟩) |>.le (by omega), Sized.out.trans (by decide +kernel)⟩
omit [Fair G] in
theorem commonKey_exists (G : Setup) : ∃ f : Broadcast G → Val, Made (2 ^ 14) fun c => Fair G →
    (∀ β β' r r' w w', common β r w → common β' r' w' → f r = f r' → r = r') ∧
    ∀ E β r w, common β r w → Ev E w r (fun x u => u = f x ∧ u.size ≤ 236 * 2 ^ 30 + 2 * β) c (2 ^ 41) :=
  ⟨commonKey, commonKey_made.code, fun _ => ⟨fun β β' _ _ w w' h h' => commonKey_inj ⟨β, w, h⟩ ⟨β', w', h'⟩, fun E β r w h =>
    ((commonKey_made.spec G E β ⟨r, w, h⟩).as fun _ u => ⟨u.1, u.2.trans (by omega)⟩).le (by omega)⟩, Sized.out.trans (by decide)⟩
end MoulinHelped.Counted.Programs
