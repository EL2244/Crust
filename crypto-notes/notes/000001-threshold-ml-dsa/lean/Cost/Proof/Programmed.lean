import Cost.Statement.Programmed
import Cost.Proof.Mldsa.Verify
import Cost.Proof.Circuit.Paid
import Cost.Proof.Circuit.Walks
import Cost.Proof.Circuit.Bound
import Cost.Proof.Kept
import Common.Ladder.Statement.Stock
/-! # The routine that answers from a table of written points -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 7000
namespace Cost.Ladder
open Classical Common Common.Ladder Val Circuit Shape Cost.Mldsa
open Data (code)
variable {O : Oracles} {v tbl rest : Val} {c c' : Code} {m m' n b : ℕ} {T : Written}

/-- The hash as the adversary sees it. It is overlay ν T x for each ν, by rfl. -/
def Oracles.overlay (O : Oracles) (T : Written) (x : Bytes) : Prog O.Q O.R Out := (T.lookup x).elim (O.hash x) fun e => pure e.1
theorem overlay_eq (ν : (z : O.Z) → PMF (O.V z)) (T : Written) (x : Bytes) : overlay ν T x = O.overlay T x := rfl
/-- The answer to a query. -/
def Oracles.look (O : Oracles) (T : Written) : (y : O.Q) → Prog O.Q O.R (O.R y)
  | .inl x => O.overlay T x | .inr z => call (R := O.R) (.inr z)
/-- The table holds the newest value at each written point, and at most n cells were written. -/
def Tbl (n : ℕ) : Rep Written := fun T tbl =>
  (∀ x : Bytes, maybe out256 ((T.lookup x).map (·.1)) (tbl.get (code x).path)) ∧ (∀ e ∈ T, e.1.length = 832) ∧
  (∀ k : Val, slot.Holds (tbl.get k.path)) ∧ (Shape.table (num 0) slot).Writes keyBits (num 0) tbl (n * cellBits)
/-- The table after a write of o at x. -/
def written (tbl : Val) (x : Bytes) (o : Out) : Val := tbl.put (code x).path (pair (num 1) (code o))
theorem apart_self (s : Val) : apart s s = 0 := by cases s <;> simp [apart]
theorem apart_put (x : Val) : ∀ (p : List Bool) (t : Val), apart t (t.put p x) ≤ p.length + apart (t.get p) x
  | [], t => by simp [Val.put, Val.get]
  | false :: p, t => by
    have := apart_put x p t.fst; have := apart_self t.snd
    simp only [Val.put, Val.get, Bool.false_eq_true, if_false, if_true, apart, List.length_cons] at *; split_ifs <;> omega
  | true :: p, t => by
    have := apart_put x p t.snd; have := apart_self t.fst
    simp only [Val.put, Val.get, Bool.false_eq_true, if_false, if_true, apart, List.length_cons] at *; split_ifs <;> omega
theorem filled_put (x : Val) : ∀ (p : List Bool) (t : Val), Walks.filled (t.put p x) ≤ Walks.filled t + p.length + Walks.filled x
  | [], t => by simp [Val.put]
  | false :: p, t => by
    have := filled_put x p t.fst; have := Walks.parts_le t
    simp only [Val.put, Bool.false_eq_true, if_false, if_true, Walks.filled, List.length_cons] at *; omega
  | true :: p, t => by
    have := filled_put x p t.snd; have := Walks.parts_le t
    simp only [Val.put, Bool.false_eq_true, if_false, if_true, Walks.filled, List.length_cons] at *; omega
theorem apart_cell (u : Val) (k : ℕ) : apart u (pair (num 1) (num k)) ≤ 3 := by simp only [apart]; split_ifs <;> omega
theorem slot_whole : slot.whole = 2059 := by decide +kernel
theorem point_size {x : Bytes} (hx : x.length = 832) : (code x).size = 6658 ∧ (code x).path.length ≤ 13316 := by
  have := bytes_size x; have := (code x).length_path; omega
theorem get_written (x : Bytes) (o : Out) (k : Val) :
    (written tbl x o).get k.path = if k = code x then pair (num 1) (code o) else tbl.get k.path := get_put ..
/-- One write takes in a key, a slot and the walk to it. -/
theorem writes_one {x : Bytes} (hx : x.length = 832) (o : Out) :
    (Shape.table (num 0) slot).Writes keyBits tbl (written tbl x o) 28694 := by
  refine ⟨{code x}, fun k hk _ => by rw [get_written, if_neg (by simpa using hk)], ?_⟩
  have := apart_put (pair (num 1) (code o)) (code x).path tbl
  have := apart_cell (tbl.get (code x).path) (pack (List.ofFn o)); have := point_size hx
  rw [Finset.sum_singleton, slot_whole]
  change apart tbl (tbl.put (code x).path (pair (num 1) (num (pack (List.ofFn o))))) + _ ≤ _
  change apart tbl (tbl.put (code x).path (pair (num 1) (num (pack (List.ofFn o))))) ≤ _ + apart _ (pair (num 1) (num (pack (List.ofFn o)))) at *
  omega
theorem Tbl.blank : Tbl 0 [] (num 0) :=
  ⟨fun _ => get_zero _, nofun, fun k => by rw [get_zero]; exact Nat.zero_le _, ∅, fun _ _ _ => rfl, by simp [apart]⟩
theorem Tbl.mono (h : Tbl n T tbl) {n' : ℕ} (e : n ≤ n') : Tbl n' T tbl :=
  let ⟨a, b, c, K, d, f⟩ := h; ⟨a, b, c, K, d, f.trans (Nat.mul_le_mul_right _ e)⟩
theorem Tbl.put (h : Tbl n T tbl) {x : Bytes} (hx : x.length = 832) (o : Out) (s : Sig) :
    Tbl (n + 1) ((x, o, s) :: T) (written tbl x o) := by
  obtain ⟨h1, h2, h3, K, h4, h5⟩ := h
  refine ⟨fun y => ?_, List.forall_mem_cons.2 ⟨hx, h2⟩, fun k => ?_, insert (code x) K, fun k hk e => ?_, ?_⟩
  · rw [get_written]
    by_cases e : y = x
    · subst e; rw [if_pos rfl, List.lookup_cons_self]; exact ⟨rfl, rfl, (out_size o).le⟩
    · rw [if_neg fun u => e (code_inj u), List.lookup_cons, beq_false_of_ne e]; exact h1 y
  · rw [get_written]
    split_ifs
    · exact ⟨rfl, Nat.le_of_succ_le_succ (out_size o).le⟩
    · exact h3 k
  · rw [get_written, if_neg fun u : k = code x => hk (u ▸ Finset.mem_insert_self _ _)]
    exact h4 k (fun u => hk (Finset.mem_insert_of_mem u)) e
  · have s : ∑ k ∈ insert (code x) K, (2 * k.size + slot.whole) ≤ 2 * (code x).size + slot.whole + ∑ k ∈ K, (2 * k.size + slot.whole) := by
      by_cases e : code x ∈ K
      · rw [Finset.insert_eq_of_mem e]; omega
      · rw [Finset.sum_insert e]
    have f := filled_put (pair (num 1) (code o)) (code x).path tbl
    have c : Walks.filled (pair (num 1) (code o)) ≤ 3 := Walks.first_write _ ▸ apart_cell (num 0) _
    have := point_size hx; have := slot_whole
    rw [Walks.first_write] at h5 ⊢
    unfold written; rw [Nat.succ_mul, show cellBits = 32768 from rfl] at *; omega
/-- The write, from Ev facts for the table, the point and the value. -/
theorem ev_written {E : Library} {x : Bytes} {o : Out} {c'' : Code} {m'' a : ℕ} (h : Ev E v () (fun _ w => w = tbl) c m)
    (h' : Ev E v x (sized b) c' m') (h'' : Ev E v o (sized a) c'' m'') :
    Ev E v () (fun _ w => w = written tbl x o) (ap .put c (.pair c' (.pair (.num 1) c''))) (m + m' + m'' + 2 * b + 6) := by
  obtain ⟨_, i, e, rfl, l⟩ := h.out; obtain ⟨_, j, e', ⟨rfl, p⟩, l'⟩ := h'.out; obtain ⟨_, k, e'', ⟨rfl, -⟩, l''⟩ := h''.out
  refine ⟨_, i + (j + (Nat.size 1 + 1 + k + 1) + 1) + 1 + 2 * (code x).size + 1, by simp only [run, e, e', e'']; rfl, rfl, ?_⟩
  rw [Nat.size_one]; omega
/-- On (a string's code, the table): the cell of the string, or 0 if the string is longer than any written point. -/
def cellCode : Code := .ite (ap .shr .fst (.num 6657)) (.num 0) (ap .get .snd (ap .low .fst (.num 6657)))
/-- On (the call below, the cell): the written value, or else the call. -/
def pickCode : Code := .ite .snd (.comp .snd .snd) (.comp .ask .fst)
/-- On (a string's code, the table). -/
def overlayCode : Code := .comp pickCode (.pair (.pair (.num 0) .fst) cellCode)
/-- The routine ans, on (the code of .inl y, (the table, the rest of the state)). -/
def lookCode : Code := .ite (.comp .fst (.comp .snd .fst)) (.comp .ask (.comp .snd .fst))
  (.comp overlayCode (.pair (.comp .snd (.comp .snd .fst)) (.comp .fst .snd)))
instance : Sized overlayCode 64 := ⟨by decide +kernel⟩
instance : Sized lookCode 96 := ⟨by decide +kernel⟩
theorem cell_ev (E : Library) (h : Tbl n T tbl) (x : Bytes) :
    Ev E (pair (code x) tbl) ((T.lookup x).map (·.1)) (maybe out256) cellCode (2 * (code x).size + 13400) := by
  have s : Nat.size 6657 = 13 := by decide +kernel
  have e : run E cellCode (pair (num (pack x)) tbl) = (if num (pack x / 2 ^ 6657) = num 0 then
      run E (ap .get .snd (ap .low .fst (.num 6657))) (pair (num (pack x)) tbl) else run E (.num 0) (pair (num (pack x)) tbl)).bind
      fun y => .ret (y.1, 1 + (Nat.size 6657 + 1) + 1 + ((pack x).size + Nat.size 6657 + 1) + 1 + y.2 + 1) := rfl
  have z : (code x).size = (pack x).size + 1 := rfl
  by_cases l : pack x < 2 ^ 6657
  · rw [if_pos (congrArg num (Nat.div_eq_of_lt l))] at e
    have := Nat.size_le.2 l
    refine ⟨tbl.get (num (pack x % 2 ^ 6657)).path, _, e, by rw [Nat.mod_eq_of_lt l]; exact h.1 x, ?_⟩
    simp only [Op.run, Val.fst, Val.snd, Val.nat, Val.size, Nat.mod_eq_of_lt l, s, z]; omega
  · rw [if_neg fun u => l ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 (num.inj u))] at e
    refine ⟨num 0, _, e, ?_, by simp only [s, z, Nat.size_zero]; omega⟩
    cases u : T.lookup x with
    | none => rfl
    | some y =>
      obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 u
      have : x.length = 832 := h.2.1 (x, y) (by simp [e'])
      exact absurd (Nat.size_le.1 (by rw [size_pack, this])) l
section
variable {Q α : Type} {R : Q → Type} {E : Library} {J : Port Q R} {p : Prog Q R α} {r : Rep α} {t e : Code} {w : Val} {k : ℕ}
theorem ex_zero (h : run E c v = pure (num 0, k)) (h' : Ex E 0 J v p r e n) : Ex E 0 J v p r (.ite c t e) (k + n + 1) := ⟨by
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if num 0 = num 0 then _ else _) _)
  rw [if_pos rfl]; exact h'.out.right _ fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩⟩
theorem ex_pos (h : run E c v = pure (w, k)) (hw : w ≠ num 0) (h' : Ex E 0 J v p r t n) : Ex E 0 J v p r (.ite c t e) (k + n + 1) := ⟨by
  rw [run, h]
  change Sim _ _ _ _ (Prog.bind (if w = num 0 then _ else _) _)
  rw [if_neg hw]; exact h'.out.right _ fun _ _ _ ⟨a, b⟩ => ⟨a, by simp only; omega⟩⟩
end
theorem ask_ex (y : O.Q) : Ex O.library 0 O.port (code y) (call (R := O.R) y) (fun r w => w = code r) .ask
    ((code y).size + O.toll (code y).size) :=
  ⟨Sim.ask (J := O.port) (x := y) rfl fun r u hu => Sim.ret ⟨hu, by change (code y).size + (0 + O.toll (code y).size) ≤ _; omega⟩⟩
theorem overlay_toll (h : Tbl n T tbl) (x : Bytes) : Ex O.library 0 O.port (pair (code x) tbl) (O.overlay T x) out256 overlayCode
    (3 * (code x).size + O.toll ((code x).size + 2) + 13420) := by
  obtain ⟨u, k, e, p, l⟩ := (cell_ev O.library h x).out
  have e' : run O.library (.pair (.pair (.num 0) .fst) cellCode) (pair (code x) tbl) =
      pure (pair (pair (num 0) (code x)) u, Nat.size 0 + 1 + 1 + 1 + k + 1) := by
    rw [run]; change Prog.bind (run _ cellCode _) _ = _; rw [e]; rfl
  have key : Ex O.library 0 O.port (pair (pair (num 0) (code x)) u) (O.overlay T x) out256 pickCode
      ((code x).size + O.toll ((code x).size + 2) + 8) := by
    unfold Oracles.overlay
    cases w : T.lookup x with
    | none =>
      rw [w] at p; obtain rfl : u = num 0 := p
      have z : (code (.inl x : O.Q)).size = (code x).size + 2 := show 1 + (code x).size + 1 = _ by omega
      exact (ex_zero (k := 1) rfl ((ask_ex (.inl x)).after (c' := .fst) (k := 1) rfl)).mono
        (fun o u hu => ⟨hu, by rw [show u = code (α := Out) o from hu]; exact (out_size o).le⟩) (by rw [z]; omega)
    | some y =>
      rw [w] at p
      have p : u.fst = num 1 ∧ out256 y.1 u.snd := p
      exact (ex_pos (w := u) (k := 1) rfl (fun e => by rw [e] at p; exact absurd (num.inj p.1) (by decide))
        (Ex.pure (h := (⟨_, _, rfl, p.2, le_rfl⟩ : Ev _ (pair (pair (num 0) (code x)) u) y.1 out256 (.comp .snd .snd) 3)))).mono (fun _ _ => id) (by omega)
  exact (key.after e').mono (fun _ _ => id) (by rw [Nat.size_zero]; omega)
instance overlay_ex {x : Bytes} [h : Ev O.library v x (sized b) c m] [h' : Ev O.library v T (Tbl n) c' m'] :
    Ex O.library 0 O.port v (O.overlay T x) out256 (.comp overlayCode (.pair c c'))
      (m + m' + 3 * b + O.fix + O.slope * b + 2 * O.slope + 2 ^ 14) :=
  (Ex.from (h.two h') (n' := 3 * b + O.fix + O.slope * b + 2 * O.slope + 13420) fun _ ⟨_, _, e, ⟨p, l⟩, p'⟩ => by
    subst e p
    have l : (code x).size ≤ b := l
    have := O.toll_le ((code x).size + 2); have := Nat.mul_le_mul_left O.slope l
    exact (overlay_toll p' x).mono (fun _ _ => id) (by rw [Nat.mul_add] at *; omega)).mono (fun _ _ => id) (by omega)
theorem Oracles.toll_mono (O : Oracles) {a b : ℕ} (h : a ≤ b) : O.toll a ≤ O.toll b :=
  Nat.mul_le_mul_left _ (by have := Nat.div_le_div_right (c := 1088) h; omega)
/-- lookCode plays the two oracle cases of the simulator's host. -/
theorem look_ex (h : Tbl n T tbl) (y : O.Q) : Ex O.library 0 O.port (pair (code (.inl y : O.Call)) (pair tbl rest)) (O.look T y)
    (sized O.ρ) lookCode (O.toll (code (.inl y : O.Call)).size + 4 * (code (.inl y : O.Call)).size + 2 ^ 15) := by
  have z : (code (.inl y : O.Call)).size = (code y).size + 2 := show 1 + (code y).size + 1 = _ by omega
  have := O.toll_mono (show (code y).size ≤ (code y).size + 2 by omega)
  rw [z]
  obtain x | y := y
  · have z' : (code (.inl x : O.Q)).size = (code x).size + 2 := show 1 + (code x).size + 1 = _ by omega
    have e : run O.library (.pair (.comp .snd (.comp .snd .fst)) (.comp .fst .snd)) (pair (code (.inl (.inl x) : O.Call)) (pair tbl rest)) =
      pure (pair (code x) tbl, 9) := rfl
    rw [z'] at *
    have := O.toll_mono (show (code x).size + 2 ≤ (code x).size + 2 + 2 by omega)
    exact (ex_zero (k := 5) rfl ((overlay_toll h x).after e)).mono (fun _ _ p => ⟨p.1, p.2.trans O.hash_fits⟩) (by omega)
  · exact (ex_pos (w := num 1) (k := 5) rfl (by simp) ((ask_ex (.inr y)).after (c' := .comp .snd .fst) (k := 3) rfl)).mono
      (fun r u hu => ⟨hu, by rw [show u = code (α := O.V y) r from hu]; exact O.fits y r⟩) (by omega)
instance look_plain : Plain anyCall lookCode 1 :=
  Plain.mono (by unfold lookCode overlayCode pickCode cellCode; infer_instance) (by decide)
theorem grounded (O : Oracles) : Grounded O.library O.R O.ρ O.port := fun x _ e =>
  ⟨e ▸ le_rfl, .inl ⟨x, e, fun r _ => ⟨r, rfl⟩⟩⟩
/-! ## The routine as a circuit -/
section
variable {L : Lent} {a g w : ℕ}
theorem lays_free {c c' : Code} {t u u' : Shape} {K K' : Need → Need} {N : Need → ℕ} (h : Lays L a g c' t u m (fun _ => 0) K)
    (h' : Lays L a g c u u' m' N K') : Lays L a g (.comp c c') t u' (m + m' + 1) N fun _ => .all :=
  h.comp (N := fun _ => 0) h' fun _ _ _ => ⟨le_rfl, Need.sub_all _⟩
theorem cut_trim (d : Need) : ((reg 2049).trim d).cut 2050 ≤ max 1 (d.cut 2050) := by
  cases d <;> simp only [Shape.trim, Need.cut] <;> omega
theorem reads_known (v : Val) (d : Need) : (known v).reads d = 0 := by cases d <;> rfl
theorem reads_cell (w : ℕ) (x y : Shape) (d : Need) : (Shape.cell w x y).reads d ≤ d.cut (w + 1) + x.reads d.fst + y.reads d.snd + 1 := by
  cases d <;> first | exact Nat.zero_le _ | exact le_rfl
theorem reads_reg (d : Need) : (reg 2049).reads d ≤ d.cut 2050 + 1 := by
  simpa only [reads_known] using reads_cell 2049 (known (num 0)) (known (num 0)) d
theorem reads_slot (d : Need) : slot.reads d ≤ d.snd.cut 2050 + 3 := by
  have h := reads_cell 0 (known (num 1)) (reg 2049) d
  have := reads_reg d.snd
  have : d.cut (0 + 1) ≤ 1 := (Need.sub_all d).cut
  rw [reads_known] at h
  exact le_trans h (by omega)
theorem trim_slot (d : Need) : (slot.trim d).snd.cut 2050 ≤ max 1 (d.snd.cut 2050) := by
  have := cut_trim d.snd
  cases d <;> first | exact Nat.zero_le _ | exact this
theorem cell_lays (T : Val) : Lays L a g cellCode (node (reg (w + 1)) (Shape.table T slot)) slot (w / 2 ^ 62 + 64)
    (fun d => (min w 6656 + d.snd.cut 2050 + 2 * a + 10) * a + (w - 6656) + d.snd.cut 2050 + 5) fun _ => .all := by
  have s : Nat.size 6657 = 13 := by decide +kernel
  have key : min (w + 1) 6657 = min w 6656 + 1 := by omega
  have test := lays_free (L := L) (a := a) (g := g) ((lays_fst (x := reg (w + 1)) (y := Shape.table T slot)).pair (lays_num (k := 6657))) lays_shr
  have low := lays_free (L := L) (a := a) (g := g) ((lays_fst (x := reg (w + 1)) (y := Shape.table T slot)).pair (lays_num (k := 6657))) lays_low
  rw [key] at low
  have read := lays_free (lays_snd.pair low) (lays_get (w := min w 6656 + 1) (by unfold keyBits; omega))
  rcases le_or_gt w 6656 with l | l
  · rw [show w + 1 - 6657 = 0 by omega] at test
    refine (test.zero read).mono (by omega) (fun d => ?_) fun _ => trivial
    have := reads_slot d
    exact (Nat.mul_le_mul_right a (by omega)).trans (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _)))
  · obtain ⟨j, rfl⟩ : ∃ j, w = 6657 + j := ⟨w - 6657, by omega⟩
    rw [show 6657 + j + 1 - 6657 = j + 1 by omega] at test
    have e : (known (num 0)).join slot = slot := by simp [Shape.join, Shape.orVal, Shape.orNum, slot, Shape.width, Shape.left, Shape.right]
    have h := Lays.test (w := j + 1) test (lays_num (k := 0)) read
    rw [e] at h
    refine h.mono (by rw [show slot.text = 6 by decide +kernel]; simp only [Shape.text, Val.size, Nat.size_zero]; omega) (fun d => ?_)
      fun _ => Need.sub_all _
    have := reads_slot d; have := reads_slot (slot.trim d); have := trim_slot d
    have := Nat.mul_le_mul_right a (show min (6657 + j) 6656 + 1 + (min (6657 + j) 6656 + 1) / 2 ^ 64 + 5 + slot.reads (slot.trim d) + 2 * a ≤
      min (6657 + j) 6656 + d.snd.cut 2050 + 2 * a + 10 by omega)
    omega
theorem pick_lays : Lays hashLent a g pickCode (node (node (known (num 0)) (reg (w + 1))) slot) (reg 2049) 24
    (fun d => g * perms w (d.cut 2050) + w + w / 2 ^ 63 + 2 * d.cut 2050 + 16)
    fun d => .part 1 .all (.part 1 .none ((reg 2049).trim d)) := by
  have inner : Lays hashLent a g .snd slot (reg 2049) 4 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 3) (k := fun d => (0, .part 1 .none d)) (by
      simp [lay, slot, Shape.part, Shape.right, Shape.orNum, Shape.bits, Shape.width, Shape.left, Shape.text, Val.size]) le_rfl
      fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := node (known (num 0)) (reg (w + 1)))).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner
    fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := hashLent) (a := a) (g := g) (x := node (known (num 0)) (reg (w + 1))) (y := slot)).comp (N := fun _ => 0)
    (M := fun _ => .part 1 .all .none) (lays_ask (u := reg 2049) rfl) fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : (reg 2049).join (reg 2049) = reg 2049 := by simp [Shape.join, Shape.orVal, Shape.orNum, Shape.width, Shape.left, Shape.right]
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  refine h.mono (by simp only [Shape.text, Val.size, Nat.size_zero]; omega) (fun d => ?_) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩
      (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  have := cut_trim d; have := reads_reg d
  have := Nat.mul_le_mul_left g (show ((node (known (num 0)) (reg (w + 1))).size - 1) / 1088 +
      max 1 ((((reg 2049).trim d).cut 2050 + 1086) / 1088) ≤ perms w (d.cut 2050) by
    simp only [Shape.size, Val.size, Nat.size_zero, perms]; omega)
  simp only [hashLent, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero] at *
  omega
end
theorem wired_hash {M : Reduction} (e : M.ans = lookCode) (h : Tbl n T tbl) (a g ℓ : ℕ) :
    Wired hashLent a g M form (hashQuery ℓ) (fun d => lookUnits a g ℓ (d.cut 2050)) (pair tbl rest) := by
  refine ⟨⟨⟨rfl, h.2.2.1⟩, rfl⟩, ?_⟩
  rw [e]
  have first := (lays_num (L := hashLent) (a := a) (g := g) (k := 0)).pair (lays_fst (x := reg (ℓ + 1)) (y := Shape.table tbl slot))
  have both := (first.pair (cell_lays tbl)).comp (M := fun _ => .all)
    (N := fun d => (min ℓ 6656 + d.cut 2050 + 2 * a + 11) * a + (ℓ - 6656) + d.cut 2050 + 6) pick_lays fun d e h => ⟨by
      have := (h.parts.2.parts.2.cut (k := 2050)).trans (cut_trim d)
      have := Nat.mul_le_mul_right a (show min ℓ 6656 + e.snd.snd.cut 2050 + 2 * a + 10 ≤ min ℓ 6656 + d.cut 2050 + 2 * a + 11 by omega)
      omega, Need.sub_all _⟩
  have call := lays_free (L := hashLent) (a := a) (g := g) (lays_fst (x := hashQuery ℓ) (y := node (Shape.table tbl slot) (known rest))) lays_snd
  obtain ⟨z, h1, -, h2, h3⟩ := (lays_free call lays_fst).zero (c := .comp .ask (.comp .snd .fst))
    (lays_free ((lays_free call lays_snd).pair (lays_free lays_snd lays_fst)) both)
  refine ⟨z, h1, fun d => ?_⟩
  have := (h3 d).1
  have := Nat.mul_le_mul_right a (show min ℓ 6656 + d.cut 2050 + 2 * a + 11 ≤ min ℓ 6656 + d.cut 2050 + 2 * a + 12 by omega)
  unfold lookUnits; beta_reduce at *; omega
theorem wired_other {M : Reduction} (e : M.ans = lookCode) (h : Tbl n T tbl) (L : Lent) (a g : ℕ) (t : Shape) (x : Laid)
    (hx : x ∈ called L g none (node (known (num 1)) t)) :
    Wired L a g M form (otherQuery t) (fun d => (x.back d).1 + 12) (pair tbl rest) := by
  refine ⟨⟨⟨rfl, h.2.2.1⟩, rfl⟩, ?_⟩
  have pre : x.pre = 1 := by
    obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 hx
    cases e; rfl
  have hx : called L g none (node (known (num 1)) t) = some x := hx
  rw [e]
  simp only [lookCode, form, otherQuery, lay, laid, Shape.fill, Shape.part, Shape.left, Shape.right, Option.bind_eq_bind,
    Option.bind_some, Option.mem_def, hx]
  refine ⟨_, rfl, fun d => ?_⟩
  simp only [pre, Shape.value]
  repeat' split
  all_goals simp only [Nat.le_add_left]; try omega
/-! ## Kept states -/
section
variable {L : Lent} {a g w k : ℕ} {t u : Shape} {N N' : Need → ℕ} {K K' : Need → Need} {e : Code}
theorem lays_known (o : Op) (x y : Val) : Lays L a g (.op o) (known (pair x y)) (known (o.run x y).1) ((o.run x y).2 + 1) (fun _ => 0) fun _ => .none :=
  ⟨_, rfl, rfl, le_rfl, fun _ => ⟨le_rfl, trivial⟩⟩
theorem lays_up : Lays L a g (.op .shl) (node (reg w) (known (num k))) (bits (w + k))
    (k.size + (w + k.size + (w + k)) / 2 ^ 64 + 1) (fun _ => 0) fun _ => .all :=
  lays_of rfl le_rfl fun d _ => ⟨by dsimp only; split <;> exact le_rfl, Need.sub_all _⟩
theorem lays_sum {x : Shape} (hx : Shape.both x (reg w) = node x (reg w)) : Lays L a g (.op .add) (Shape.both x (reg w)) (bits (max x.width w + 1))
    ((x.width + w + (max x.width w + 1)) / 2 ^ 64 + 1) (fun _ => x.width + w) fun _ => .all := by
  rw [hx]
  refine lays_of (k := fun d => let n := d.cut (max x.width w + 1 + 1)
    if n ≤ 1 then (0, .none) else (min n x.width + min n w, .part 0 (.low n) (.low n))) (i := 0 + (x.width + w + (max x.width w + 1)) / 2 ^ 64) ?_
    (by omega) fun d _ => ⟨by dsimp only; split <;> simp only <;> omega, Need.sub_all _⟩
  cases x <;> rfl
theorem lays_out {c : Code} {u' : Shape} (h : Lays L a g c t u m N K) (e : u = u') : Lays L a g c t u' m N K := e ▸ h
theorem bits_pos (h : 0 < w) : bits w = reg w := by cases w; exacts [absurd h (by decide), rfl]
theorem Lays.nonzero {c b : Code} {i : ℕ} (h : Lays L a g b t (known (num (i + 1))) m N K) (h' : Lays L a g c t u m' N' K') :
    Lays L a g (.ite b c e) t u (m + m' + 1) N' K' := by
  obtain ⟨⟨_, j, f⟩, h1, rfl, h3, h4⟩ := h; obtain ⟨z', h5, rfl, h7, h8⟩ := h'
  exact lays_of (by simp only [lay, h1, h5, Option.bind_eq_bind, Option.bind_some]; rfl) (by simp only at h3; omega) fun d _ => h8 d
theorem pick_resumed (hw : w ≤ 1080) : Lays hashLent.resumed a g pickCode (node (node (known (num 0)) (reg (w + 1))) slot) (reg 2049) 24
    (fun d => g * max 1 ((d.cut 2050 + 1086) / 1088) + w + 2 * d.cut 2050 + 1616)
    fun d => .part 1 .all (.part 1 .none ((reg 2049).trim d)) := by
  have inner : Lays hashLent.resumed a g .snd slot (reg 2049) 4 (fun _ => 0) fun d => .part 1 .none d :=
    lays_of (i := 3) (k := fun d => (0, .part 1 .none d)) (by
      simp [lay, slot, Shape.part, Shape.right, Shape.orNum, Shape.bits, Shape.width, Shape.left, Shape.text, Val.size]) le_rfl
      fun _ _ => ⟨le_rfl, .refl _⟩
  have x := (lays_snd (x := node (known (num 0)) (reg (w + 1)))).comp (N := fun _ => 0) (M := fun d => .part 1 .none (.part 1 .none d)) inner
    fun _ _ h => ⟨le_rfl, le_rfl, trivial, h⟩
  have y := (lays_fst (L := hashLent.resumed) (a := a) (g := g) (x := node (known (num 0)) (reg (w + 1))) (y := slot)).comp (N := fun _ => 0)
    (M := fun _ => .part 1 .all .none) (lays_ask (u := reg 2049) rfl) fun _ _ _ => ⟨le_rfl, le_rfl, Need.sub_all _, trivial⟩
  have e : (reg 2049).join (reg 2049) = reg 2049 := by simp [Shape.join, Shape.orVal, Shape.orNum, Shape.width, Shape.left, Shape.right]
  have h := Lays.test (w := 0) lays_snd x y
  rw [e] at h
  refine h.mono (by simp only [Shape.text, Val.size, Nat.size_zero]; omega) (fun d => ?_) fun d =>
    Need.union_sub ⟨le_rfl, trivial, le_rfl, trivial, Need.none_sub _⟩
      (Need.union_sub ⟨le_rfl, trivial, .refl _⟩ ⟨le_rfl, trivial, trivial⟩)
  have := cut_trim d; have := reads_reg d
  have := Nat.mul_le_mul_left g (show ((node (known (num 0)) (reg (w + 1))).size - 1) / 1088 +
      max 1 ((((reg 2049).trim d).cut 2050 + 1086) / 1088) ≤ max 1 ((d.cut 2050 + 1086) / 1088) by
    simp only [Shape.size, Val.size, Nat.size_zero]; omega)
  simp only [hashLent, Lent.resumed, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero] at *
  omega
/-- The shape of the carry after m blocks. -/
def carried (m : ℕ) : Shape := if m = 0 ∨ 6 < m then known (num 0) else reg (1088 * m + 1)
theorem step_lays (tb : Code) (m : ℕ) : ∃ z ∈ lay silent a g (tableChain tb).step (node (node (known (num m)) (bits 1088)) (carried m)),
    z.out = carried (m + 1) ∧ z.pre + (z.back .all).1 + z.out.whole + 2688 + g ≤ stepUnits g m := by
  have M := lays_free (L := silent) (a := a) (g := g) (lays_fst (x := node (known (num m)) (reg 1088)) (y := carried m)) lays_fst
  have B := lays_free (L := silent) (a := a) (g := g) (lays_fst (x := node (known (num m)) (reg 1088)) (y := carried m)) lays_snd
  have test := lays_free ((lays_num (k := 6)).pair M) (lays_known .sub (num 6) (num m))
  have s6 : Nat.size 6 = 3 := by decide
  rcases lt_or_ge m 6 with l | l
  · have up := lays_free (B.pair (lays_free ((lays_num (k := 1088)).pair M) (lays_known .mul (num 1088) (num m)))) (lays_up (k := 1088 * m))
    have sum := lays_free (lays_snd.pair (lays_out up (bits_pos (by omega)))) (lays_sum (x := carried m) (w := 1088 + 1088 * m) (by unfold carried; split <;> rfl))
    obtain ⟨i, hi⟩ : ∃ i, 6 - m = i + 1 := ⟨5 - m, by omega⟩
    have t := lays_out test (congrArg (fun j => known (num j)) hi)
    obtain ⟨z, h1, h2, h3, h4⟩ := Lays.nonzero (e := .num 0) t sum
    have wd : (carried m).width ≤ 1088 * m + 1 := by unfold carried; split <;> simp [Shape.width, Val.nat]
    have e : max (carried m).width (1088 + 1088 * m) + 1 = 1088 * (m + 1) + 1 := by omega
    have out : z.out = reg (1088 * (m + 1) + 1) := by rw [h2, e]; rfl
    refine ⟨z, h1, out.trans (if_neg (by omega)).symm, ?_⟩
    have := (h4 .all).1
    have a1 : m.size ≤ 3 := Nat.size_le.2 (by omega)
    have a2 : (1088 * m).size ≤ 13 := Nat.size_le.2 (by omega)
    have a3 : (Nat.size 1088 + 1) * (m.size + 1) ≤ 12 * 4 := Nat.mul_le_mul (by decide +kernel) (by omega)
    rw [out, stepUnits, if_pos l]
    simp only [Op.run, Val.nat, s6, Shape.whole, Shape.reads, Shape.text, Need.cut, Need.fst, Need.snd, Val.size, Nat.size_zero] at *
    omega
  · have t := lays_out test (congrArg (fun j => known (num j)) (Nat.sub_eq_zero_of_le l))
    obtain ⟨z, h1, h2, h3, h4⟩ := Lays.zero (c := ap .add .snd (ap .shl (.comp .snd .fst) (ap .mul (.num 1088) (.comp .fst .fst)))) t (lays_num (k := 0))
    refine ⟨z, h1, h2.trans (if_pos (.inr (by omega))).symm, ?_⟩
    have := (h4 .all).1
    rw [h2, stepUnits, if_neg (by omega)]
    simp only [Op.run, Val.nat, s6, Shape.whole, Shape.reads, Shape.text, Val.size, Nat.size_zero] at *
    omega
theorem fin_lays {tb : Code} {σ : Shape} (ht : Lays hashLent.resumed a g tb σ (Shape.table tbl slot) 8 (fun _ => 0) K) (m : ℕ) (hw : w ≤ 1080) :
    ∃ z ∈ lay hashLent.resumed a g (tableChain tb).fin (node (node (known (num m)) (bits (w + 1))) (node (carried m) σ)),
      ∀ d, z.pre + (z.back d).1 ≤ endUnits a g m (w + 1) (d.cut 2050) := by
  have M := lays_free (L := hashLent.resumed) (a := a) (g := g) (lays_fst (x := node (known (num m)) (reg (w + 1))) (y := node (carried m) σ)) lays_fst
  have B := lays_free (L := hashLent.resumed) (a := a) (g := g) (lays_fst (x := node (known (num m)) (reg (w + 1))) (y := node (carried m) σ)) lays_snd
  have test := lays_free (M.pair (lays_num (k := 6))) (lays_known .eq (num m) (num 6))
  have s6 : Nat.size 6 = 3 := by decide
  have tagged := (lays_num (k := 0)).pair B
  by_cases l : m = 6
  · subst l
    have s : Nat.size 6528 = 13 := by decide +kernel
    have key := lays_free ((lays_free lays_snd lays_fst).pair (lays_out (lays_free (B.pair (lays_num (k := 6528))) lays_up) (bits_pos (by omega))))
      (lays_sum (x := carried 6) (w := w + 1 + 6528) rfl)
    have wd : (carried 6).width = 6529 := by decide +kernel
    rw [wd, show max 6529 (w + 1 + 6528) + 1 = w + 6529 + 1 by clear * -; omega] at key
    replace key := lays_out key (bits_pos (by omega))
    have cell := (key.pair (lays_free (lays_free lays_snd lays_snd) ht)).comp (M := fun _ => .all) (N := fun _ => 6529 + (w + 1 + 6528))
      (cell_lays (w := w + 6529) tbl) fun _ _ _ => ⟨by beta_reduce; omega, Need.sub_all _⟩
    have all := (tagged.pair cell).comp (M := fun _ => .all)
      (N := fun d => (6656 + d.cut 2050 + 2 * a + 11) * a + d.cut 2050 + 15100) (pick_resumed hw) fun d e h => ⟨by
        have := (h.parts.2.parts.2.cut (k := 2050)).trans (cut_trim d)
        have := Nat.mul_le_mul_right a (show min (w + 6529) 6656 + e.snd.snd.cut 2050 + 2 * a + 10 ≤ 6656 + d.cut 2050 + 2 * a + 11 by omega)
        omega, Need.sub_all _⟩
    obtain ⟨z, h1, -, h2, h3⟩ := Lays.nonzero (i := 0) (e := .comp .ask (.pair (.num 0) (.comp .snd .fst)))
      (lays_out test (congrArg (fun j => known (num j)) (if_pos rfl))) all
    refine ⟨z, h1, fun d => ?_⟩
    have := (h3 d).1
    have := Nat.mul_le_mul_right a (show 6656 + d.cut 2050 + 2 * a + 11 ≤ 6656 + d.cut 2050 + 2 * a + 12 by omega)
    rw [endUnits, if_pos rfl]
    simp only [Op.run, Val.size, s6, s] at *
    omega
  · have t := lays_out test (congrArg (fun j => known (num j)) (if_neg fun q => l (num.inj q) : (if num m = num 6 then 1 else 0) = 0))
    obtain ⟨z, h1, -, h2, h3⟩ := Lays.zero (c := match (tableChain tb).fin with | .ite _ x _ => x | x => x) t
      (lays_free tagged (lays_ask (u := reg 2049) rfl))
    refine ⟨z, h1, fun d => ?_⟩
    have := (h3 d).1
    have z0 : ((Shape.both (known (num 0)) (reg (w + 1))).size - 1) / 1088 = 0 := by
      change ((node (known (num 0)) (reg (w + 1))).size - 1) / 1088 = 0
      simp only [Shape.size, Val.size, Nat.size_zero]; omega
    simp only [z0, Nat.zero_add] at this
    rw [endUnits, if_neg l]
    simp only [Op.run, s6, Shape.both, hashLent, Lent.resumed, Shape.whole, Shape.reads, Shape.text, Need.fst, Need.snd, Need.cut, Val.size, Nat.size_zero] at *
    omega
end
section
variable {E : Library} {f : Val → Option Val}
theorem value_pick (x u : Val) : value E f pickCode (pair x u) = if u = num 0 then f x else some u.snd := by
  rw [pickCode, value_ite (u := u) rfl, value_comp (u := x) rfl, value_ask, value_pure (u := u.snd) rfl]
theorem carry_table (tb : Code) (y : ℕ) : ∀ m, (tableChain tb).carry E y m = some (num (if m ≤ 6 then y % 2 ^ (1088 * m) else 0))
  | 0 => by simp [Chain.carry, Nat.mod_one]
  | m + 1 => by
    rw [Chain.carry, carry_table tb y m, Option.bind_some]
    refine (value_ite (u := num (6 - m)) rfl).trans ?_
    by_cases l : m < 6
    · rw [if_neg fun q => by have := num.inj q; omega, if_pos l.le, if_pos (show m + 1 ≤ 6 from l)]
      refine (value_pure rfl).trans (congrArg (fun n => some (num n)) ?_)
      change y % 2 ^ (1088 * m) + y / 2 ^ (1088 * m) % 2 ^ 1088 * 2 ^ (1088 * m) = _
      rw [Nat.mul_succ, pow_add, Nat.mod_mul, mul_comm (2 ^ (1088 * m))]
    · rw [if_pos (congrArg num (by omega)), if_neg (show ¬ m + 1 ≤ 6 from l)]; rfl
theorem rejoined {tb cell : Code} {s u m : Val} {i j k lo hi : ℕ} (h : run E tb s = pure (tbl, j)) (h' : run E cell (pair (num (lo + hi * 2 ^ i)) tbl) = pure (u, k)) :
    ∃ c', run E (.pair (.pair (.num 0) (.comp .snd .fst)) (.comp cell (.pair (ap .add (.comp .fst .snd) (ap .shl (.comp .snd .fst) (.num i)))
      (.comp tb (.comp .snd .snd))))) (pair (pair m (num hi)) (pair (num lo) s)) = pure (pair (pair (num 0) (num hi)) u, c') := by
  refine ⟨?_, ?_⟩
  rotate_left
  simp only [run]
  change Prog.bind (Prog.bind (Prog.bind (Prog.bind (run E tb s) _) _) _) _ = _
  rw [h]
  change Prog.bind (Prog.bind (run E cell (pair (num (lo + hi * 2 ^ i)) tbl)) _) _ = _
  rw [h']; rfl
theorem fin_value (tb : Code) (v : Val) : value E f (tableChain tb).fin v = if num (if v.fst.fst = num 6 then 1 else 0) = num 0 then
    value E f (.comp .ask (.pair (.num 0) (.comp .snd .fst))) v else value E f (.comp pickCode (.pair (.pair (.num 0) (.comp .snd .fst)) (.comp cellCode
      (.pair (ap .add (.comp .fst .snd) (ap .shl (.comp .snd .fst) (.num 6528))) (.comp tb (.comp .snd .snd)))))) v := value_ite rfl
theorem kept_table {M : Reduction} {φ : Shape} {tb : Code} {q : Bytes → Val} {s : Val} {g j : ℕ} (h : Tbl n T tbl) (hs : (φ.fill s).Holds s)
    (run_tb : run E tb s = pure (tbl, j)) (lay_tb : ∀ a, ∃ K, Lays hashLent.resumed a g tb (φ.fill s) (Shape.table tbl slot) 8 (fun _ => 0) K)
    (ans : ∀ f x, value E f M.ans (pair (q x) s) = value E f overlayCode (pair (code x) tbl)) : KeptTable E g M φ tb q s := fun a => by
  refine ⟨hs, carried, rfl, fun m => ⟨step_lays tb m, fun k hk => ?_⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by have := (Finset.mem_Icc.1 hk).1; omega⟩
  have l := (Finset.mem_Icc.1 hk).2
  obtain ⟨K, hK⟩ := lay_tb a
  refine ⟨fin_lays hK m (by omega), fun w x lo hi => ⟨_, carry_table tb _ m, ?_⟩⟩
  suffices h : value E (resume m (code x).nat (w ·)) (tableChain tb).fin (pair (pair (num m) (num ((code x).nat / 2 ^ (1088 * m))))
      (pair (num (if m ≤ 6 then (code x).nat % 2 ^ (1088 * m) else 0)) s)) = value E (w ·) M.ans (pair (q x) s) ∧
      ∃ r, value E (w ·) M.ans (pair (q x) s) = some r from let ⟨e, r, e'⟩ := h; ⟨r, e', e.trans e'⟩
  obtain ⟨u, c, e, p, -⟩ := (cell_ev E h x).out
  have e' : run E (.pair (.pair (.num 0) .fst) cellCode) (pair (code x) tbl) = pure (pair (pair (num 0) (code x)) u, Nat.size 0 + 1 + 1 + 1 + c + 1) := by
    rw [run]; change Prog.bind (run _ cellCode _) _ = _; rw [e]; rfl
  rw [ans, overlayCode, value_comp e', value_pick]
  refine ⟨?_, by split_ifs <;> exact ⟨_, rfl⟩⟩
  rw [fin_value]
  change (if num (if num m = num 6 then 1 else 0) = num 0 then _ else _) = _
  by_cases six : m = 6
  · subst six
    have key : (code x).nat % 2 ^ (1088 * 6) + (code x).nat / 2 ^ (1088 * 6) * 2 ^ 6528 = (code x).nat := Nat.mod_add_div' ..
    rw [if_pos rfl, if_neg (by simp), if_pos le_rfl]
    generalize hy : (code x).nat % 2 ^ (1088 * 6) = lo' at key
    generalize hz : (code x).nat / 2 ^ (1088 * 6) = hi' at key
    have r := rejoined (E := E) (i := 6528) (m := num 6) (lo := lo') (hi := hi') run_tb (show run E cellCode (pair (num (lo' + hi' * 2 ^ 6528)) tbl) = pure (u, c) by
      rw [key]; exact e)
    obtain ⟨c', r⟩ := r
    rw [value_comp r, value_pick, ← hz, resumed_at lo]; rfl
  · have z : u = num 0 := by
      cases q : T.lookup x with
      | none => rw [q] at p; exact p
      | some y =>
        obtain ⟨l₁, l₂, e', -⟩ := List.lookup_eq_some_iff.1 q
        have len : x.length = 832 := h.2.1 (x, y) (by simp [e'])
        have : (code x).nat.size = 8 * x.length + 1 := size_pack x
        omega
    rw [if_neg fun q => six (num.inj q), if_pos rfl, if_pos z, value_comp (u := pair (num 0) (num ((code x).nat / 2 ^ (1088 * m)))) rfl, value_ask,
      resumed_at lo]
    rfl
theorem kept_form {M : Reduction} {q : Bytes → Val} {g : ℕ} (h : Tbl n T tbl)
    (ans : ∀ f x, value E f M.ans (pair (q x) (pair tbl rest)) = value E f overlayCode (pair (code x) tbl)) :
    KeptTable E g M form .fst q (pair tbl rest) :=
  kept_table h ⟨⟨rfl, h.2.2.1⟩, rfl⟩ rfl (fun _ => ⟨_, lays_fst.mono (by decide) (fun _ => le_rfl) fun _ => .refl _⟩) ans
end
theorem factorKept : FactorKept := by
  refine ⟨fun m hm => ?_, by decide +kernel⟩
  have : m.size ≤ 64 := Nat.size_le.2 hm
  have : (m + 1).size ≤ 65 := Nat.size_le.2 (by omega)
  refine ⟨by unfold stepUnits; split <;> omega, fun k hk r hr => ?_⟩
  simp only [endUnits, stepUnits]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩ <;> split_ifs <;> omega
theorem programs_of {M : Reduction} (e : M.ans = lookCode) (h : Tbl n T tbl) (host : ∀ x : Bytes,
    Gives O.R O.library O.ρ M.host (pair (code (.inr x : O.Call)) (pair tbl rest)) fun w => ∃ tbl' rest', w.snd = pair tbl' rest' ∧
      (tbl' = tbl ∨ ∃ (x : Bytes) (o : Out), x.length = 832 ∧ tbl' = written tbl x o)) : O.Programs M n (pair tbl rest) := by
  refine ⟨?_, fun a => wired_hash e h a _, fun L a => wired_other e h L a _, kept_form h fun f x => by
    rw [e, lookCode, value_ite (u := num 0) rfl, if_pos rfl, value_comp (u := pair (code x) tbl) rfl], ⟨n * cellBits, ?_, h.2.2.2, trivial⟩, ?_⟩
  · rintro (y | y) hy
    · rw [e]
      exact ((look_ex (rest := rest) h y).out.ends (grounded O) _).mono fun r k ⟨a, g, ⟨p, l⟩, l'⟩ => ⟨by clear * - l l'; beta_reduce; omega, ⟨a, p.1.symm⟩, p.2⟩
    · cases hy
  · rw [Nat.succ_mul]; exact Nat.lt_add_of_pos_right (by decide)
  · rintro (y | y) hy
    · cases hy
    · refine ends_mono ?_ (host y)
      rintro r - ⟨tbl', rest', e', rfl | ⟨x, o, hx, rfl⟩⟩ <;> rw [e']
      · exact ⟨0, show 0 < cellBits by decide, ⟨∅, fun _ _ _ => rfl, by simp [Val.fst, apart_self]⟩, trivial⟩
      · exact ⟨28694, show 28694 < cellBits by decide, writes_one hx o, trivial⟩
theorem pointwise_look {I α I' α' : Type} [Data I] [Nonempty I] [Data α] [Data I'] [Data α'] [Nonempty α'] {M : Reduction}
    (e : M.ans = lookCode) :
    Law.Pointwise Sum.isLeft Sum.isLeft 1 (M.layer O.library Sum.isLeft : Layer I O.Reply α I' O.R α').host :=
  M.pointwise_below Sum.isLeft (m := anyCall) (e ▸ look_plain) (e ▸ by decide)
theorem factor : Factor := by
  refine ⟨fun n r h => ?_, by decide +kernel⟩
  simp only [lookUnits, perms]
  omega
theorem shapes : Shapes := fun O => by
  refine ⟨fun t u e x hx r => ?_, fun x ℓ h => ⟨rfl, rfl, ?_⟩, fun z t h => ⟨rfl, rfl, h⟩⟩
  · have l := (Shape.sides (p := (code x).fst) (q := (code x).snd) (by cases x <;> exact hx)).1
    change (match (none : Option ℕ), t.left with | none, known (.num 0) => some (bits 2049) | _, _ => none) = some u at e
    split at e
    · rename_i e' _
      cases e; rw [‹t.left = _›] at l
      obtain x | x := x
      · exact Nat.le_of_succ_le_succ (out_size r).le
      · exact absurd (num.inj l) (by decide)
    · cases e
  · change (pack x).size ≤ ℓ + 1
    rw [size_pack]; omega
end Cost.Ladder
