import ExactSeeds.Prep.Statement.Design
/-! # What the openings and outputs in bits read

The tops, the digits that open, the sums `ϑ` and the outputs in bits are functions of the request and of the entered bits. They read
no residue, no matrix and no carried part, and no bit that is out of use. The tops read the bits of nonce lines alone. -/
noncomputable section
namespace ExactSeeds.Prep.Proof.Table
open Classical Finset Function Batch Lines
open Common hiding shown
open scoped BigOperators

section Runs
variable {N : ℕ} {G : Batch.Program N} {x x' : Run G}

theorem pick_lt {n t l : ℕ} {keep : ℕ → Prop} (h : pick n keep t = some l) : l < n :=
  List.mem_range.1 (List.mem_of_mem_filter (List.mem_of_getElem? h))
theorem lineAt_lt {r : BatchReq N} {top : ℕ → ℕ} {P i t l} (h : lineAt G r top P i t = some l) : l < G.lines r := by
  unfold lineAt at h
  split_ifs at h
  exact pick_lt h
theorem digitAt_lt {r : BatchReq N} {shown : Use → ℕ → Option ℕ} {u i j l} (h : digitAt G r shown u i j = some l) :
    i < made r u.1 ∧ l < G.digits r u := by
  unfold digitAt at h
  split_ifs at h with a
  exact ⟨a.1, pick_lt h⟩

theorem gives_congr {o o' : Opened} (top : o'.top = o.top) (digit : o'.digit = o.digit) (b : ℕ) (r : BatchReq N) :
    o'.Gives G b r = o.Gives G b r := by
  obtain ⟨t, _, d, _, _⟩ := o
  obtain ⟨t', _, d', _, _⟩ := o'
  cases (top : t' = t)
  cases (digit : d' = d)
  rfl

/-- The two runs have one request and the same entries on the nonce lines in use. -/
structure Early (x x' : Run G) : Prop where
  r : x'.r = x.r
  nonce : ∀ l < G.lines x.r, x'.T.nonce l = x.T.nonce l
/-- They have the same entries on all lines in use. -/
structure Late (x x' : Run G) : Prop extends Early x x' where
  round : ∀ a < x.r.attempts.length, ∀ k, x'.T.round a k = x.T.round a k
  digit : ∀ u, ∀ l < G.digits x.r u, x'.T.digit u l = x.T.digit u l
  mask : ∀ P, ∀ i < made x.r P, ∀ j < (G.lay P).slots, x'.T.mask i P j = x.T.mask i P j

theorem Early.top (h : Early x x') : x'.top = x.top := funext fun l => by
  unfold Run.top
  rw [h.r]
  split_ifs with a
  exacts [by rw [h.nonce l a], rfl]
theorem Early.part (h : Early x x') {α : Type} [Zero α] (g : Sorter.Row → α) (P : Part) (i : ℕ) :
    x'.part (fun l => g (x'.digits l)) P i = x.part (fun l => g (x.digits l)) P i := funext fun t => by
  unfold Run.part Run.digits
  rw [h.r, h.top]
  cases e : lineAt G x.r x.top P i t with
  | none => rfl
  | some l => simp only [Option.elim_some, h.nonce l (lineAt_lt e)]

namespace Late
variable (h : Late x x')
include h
theorem mid {a : ℕ} (ha : a < x.r.attempts.length) : x'.mid a = x.mid a := funext fun k => by
  unfold Run.mid
  rw [h.round a ha]
theorem flag {P : Part} {i : ℕ} (hi : i < made x.r P) : x'.flag P i = x.flag P i := by
  cases P
  · simp only [Run.flag, h.mid hi]
  all_goals exact h.part (agree · 9 19) _ i
theorem pay {P : Part} {i : ℕ} (hi : i < made x.r P) : x'.pay P i = x.pay P i := by
  cases P
  · simp only [Run.pay, h.mid hi]
  all_goals exact h.part noncePay _ i
theorem ten {u : Use} {l : ℕ} (hl : l < G.digits x.r u) : x'.ten u l = x.ten u l := by
  unfold Run.ten
  rw [h.digit u l hl]
theorem shown : x'.shown = x.shown := funext₂ fun u l => by
  unfold Run.shown
  rw [h.r]
  split_ifs with a
  exacts [by rw [h.ten a], rfl]
theorem link {u : Use} {i l : ℕ} (j : ℕ) (hi : i < made x.r u.1) (hl : l < G.digits x.r u) : x'.link u i j l = x.link u i j l := by
  unfold Run.link
  rw [h.flag hi, h.ten hl]
theorem theta : x'.opened.theta = x.opened.theta := by
  funext u i j
  change (digitAt G x'.r x'.shown u i j).map (x'.link u i j) = (digitAt G x.r x.shown u i j).map (x.link u i j)
  rw [h.r, h.shown]
  cases e : digitAt G x.r x.shown u i j with
  | none => rw [Option.map_none, Option.map_none]
  | some l => rw [Option.map_some, Option.map_some, h.link j (digitAt_lt e).1 (digitAt_lt e).2]
theorem gives (b : ℕ) (r : BatchReq N) : x'.opened.Gives G b r = x.opened.Gives G b r := gives_congr h.top h.shown b r
theorem number {P : Part} {i j : ℕ} (hi : i < made x.r P) (hj : j < (G.lay P).slots) : x'.number P i j = x.number P i j := by
  simp only [Run.number, h.flag hi, h.pay hi, h.mask P i hi j hj]
theorem w1 {a : ℕ} (ha : a < x.r.attempts.length) : x'.w1 a = x.w1 a := by
  unfold Run.w1
  rw [h.mid ha]
/-- The wires in bits of parts and attempts that give output. -/
theorem cut (b : ℕ) : let y (z : Run G) := (computed z).cut G x.r (x.opened.Gives G b x.r)
    (y x').w1 = (y x).w1 ∧ ∀ i P j, ((y x').slot i P j).A = ((y x).slot i P j).A ∧ ((y x').slot i P j).B = ((y x).slot i P j).B ∧
      ((y x').slot i P j).lam = ((y x).slot i P j).lam := by
  refine ⟨funext fun a => ?_, fun i P j => ?_⟩ <;> simp only [Handed.cut, computed] <;> split_ifs with g
  · exact h.w1 g.1.1
  · rfl
  · simp only [Run.slot, h.flag g.1.1.1, h.pay g.1.1.1, h.number g.1.1.1 g.2, and_self]
  · exact ⟨rfl, rfl, rfl⟩
end Late
end Runs

theorem bits_congr {ι : Type} {n : ℕ} {v v' : ι → ℕ → Bit} (h : ∀ d, ∀ i < n, v' d i = v d i) (c : Chain ι) :
    c.bits n v' = c.bits n v := by
  induction c with
  | col d =>
    funext i
    simp only [Chain.bits, below]
    split_ifs with a
    exacts [h d i a, rfl]
  | add a b ha hb => simp only [Chain.bits, ha, hb]
  | neg a ha => simp only [Chain.bits, ha]
  | two a ha => simp only [Chain.bits, ha]

variable {N : ℕ} (D : Design N)
/-- The bit is entered. -/
def Entered (r : BatchReq N) (x : In D.n D.ι) : Prop := D.Used r x.1 ∧ x.2.val < x.1.1.width
variable {D} {r : BatchReq N} {v v' : In D.n D.ι → Bit}
theorem line_congr {s : Stock} (h : ∀ x, x.1.1 = s → Entered D r x → v' x = v x) {l : ℕ} (hl : l < D.count r s) :
    D.line v' s l = D.line v s l := by
  unfold Design.line
  rw [bits_congr fun d i hi => ?_]
  unfold Design.at'
  split_ifs with a b
  exacts [h _ rfl ⟨(Nat.mul_div_le ..).trans_lt hl, hi⟩, rfl, rfl]

variable {s s' : Start D.batch} {ξ ξ' : Residues}
theorem early (hr : s'.r = s.r) (h : ∀ x, x.1.1 = .nonce → Entered D s.r x → v' x = v x) :
    Early (⟨s, ξ, D.entries v⟩ : Run D.batch) ⟨s', ξ', D.entries v'⟩ := ⟨hr, fun _ hl => line_congr h hl⟩
theorem late (hr : s'.r = s.r) (h : ∀ x, Entered D s.r x → v' x = v x) :
    Late (⟨s, ξ, D.entries v⟩ : Run D.batch) ⟨s', ξ', D.entries v'⟩ where
  toEarly := early hr fun x _ => h x
  round a ha k := line_congr (fun x _ => h x) (by
    have := k.2
    show 1536 * a + k.val < 1536 * s.r.attempts.length
    change a < s.r.attempts.length at ha
    omega)
  digit _ _ hl := line_congr (fun x _ => h x) hl
  mask P i hi j hj := line_congr (fun x _ => h x)
    ((Nat.add_lt_add_left hj _).trans_le ((Nat.mul_succ ..).symm.le.trans (Nat.mul_le_mul_left _ hi)))

variable {x x' : Run D.batch}
theorem Early.opened (h : Early x x') (l e) : D.opened x'.opened (.top l e) = D.opened x.opened (.top l e) := by
  simp only [Design.opened, Run.opened, h.top]
theorem Late.opened (h : Late x x') (y) : D.opened x'.opened y = D.opened x.opened y := by
  cases y
  · exact h.toEarly.opened ..
  · simp only [Design.opened, Run.opened, h.shown]
  · simp only [Design.opened, Run.opened, h.shown]
  · simp only [Design.opened, h.theta]
theorem value_congr {z z' : Handed} (a : z'.w1 = z.w1) (b : ∀ i P j, (z'.slot i P j).A = (z.slot i P j).A ∧
    (z'.slot i P j).B = (z.slot i P j).B ∧ (z'.slot i P j).lam = (z.slot i P j).lam) (y) : D.value z' .bit y = D.value z .bit y := by
  cases y
  case w1 l e => exact congrArg (fun w : ℕ → Tops => bit (w (l / 1536) ⟨l % 1536, Nat.mod_lt _ (by decide)⟩).val e) a
  case table P l high k =>
    cases high
    exacts [congrFun (b ..).2.1 k, congrFun (b ..).1 k]
  case lam => exact (b ..).2.2
  all_goals rfl
theorem Late.value (h : Late x x') (y) : D.value ((computed x').cut D.batch x'.r (x'.opened.Gives D.batch 0 x'.r)) .bit y =
    D.value ((computed x).cut D.batch x.r (x.opened.Gives D.batch 0 x.r)) .bit y := by
  rw [h.gives, h.r]
  exact value_congr (h.cut 0).1 (h.cut 0).2 y
end ExactSeeds.Prep.Proof.Table
