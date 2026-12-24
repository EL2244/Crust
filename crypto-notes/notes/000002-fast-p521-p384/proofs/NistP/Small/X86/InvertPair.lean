import NistP.Small.X86.Invert52
/-! # DIVIDE, PAIR and two INVERTs at once in machine_x86_64.S -/
namespace NistP.Small.X86.Inv52
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word NistP.Inversion NistP.Small.Inv
open Invert (at_ len_ then_eval)
set_option exponentiation.threshold 700
set_option maxRecDepth 8000

def pick (l : List ℕ) (y : List W) : List W := l.map (y.getD · 0)
def doubled (m : ℕ) : List W := (modulus m).flatMap fun w => [w, w]

def Form.Good (o : Form) : Prop := o = ⟨true, false⟩ ∨ o = ⟨false, false⟩ ∨ o = ⟨false, true⟩

theorem At.back {F : Calls} {o : Form} (g : o.Good) {m c X i y} (h : At F m c X i y o.short) : At F m c X i (pick o.back y) o.short := by
  rcases g with rfl | rfl | rfl
  · rwa [show pick (Form.back ⟨true, false⟩) y = (List.range 71).map (y.getD · 0) by kernel_rfl, Cert.Inv.range_map_getD h.1]
  · exact (show pick (Form.back ⟨false, false⟩) y = (List.range 71).map fun k => y.getD (Inv52.fold k) 0 by kernel_rfl) ▸ h.fold
  have k := h.fold
  obtain ⟨l, -, _, _, _, _, _, -, -, ⟨la, lb, ld, le⟩, -⟩ := h
  have z : y.getD 999 0 = 0 := List.getD_eq_default _ _ (by omega)
  convert k using 1
  simp only [pick, Form.back, List.map_map]
  refine List.map_congr_left fun k hk => ?_
  have := List.mem_range.1 hk
  interval_cases k <;> first | rfl | exact z.trans (by first | exact la.2.1.symm | exact la.2.2.1.symm | exact la.2.2.2.symm | exact lb.2.1.symm | exact lb.2.2.1.symm | exact lb.2.2.2.symm | exact ld.2.1.symm | exact ld.2.2.1.symm | exact ld.2.2.2.symm | exact le.2.1.symm | exact le.2.2.1.symm | exact le.2.2.2.symm)

/-- A pass as both halves make it -/
def Form.next (F : Calls) (o : Form) (m : ℕ) (y : List W) : List W := (List.range 71).map ((F.fn o.pass (pick o.back y ++ doubled m)).getD · 0)

/-- The code on two states makes a pass on each. -/
theorem both_pass {F : Calls} {o : Form} (g : o.Good) (h : ∀ x, o.spreadIn.eval F x = o.spreadOut.eval F x) (l : ∀ x, (F.fn 50 x).length = 2 * o.size) {m m' y z} (ly : y.length = 71) (lz : z.length = 71) (c : W) :
    F.fn 50 (pick o.spread y ++ pick o.spread z ++ doubled m ++ doubled m' ++ [c]) = pick o.spread (o.next F m y) ++ pick o.spread (o.next F m' z) := by
  have mm (m) : (List.range 12).map ((modulus m).getD · 0) = modulus m := by kernel_rfl
  have a (y z w w' : ℕ → W) : let two (w : ℕ → W) := ((List.range 12).map w).flatMap fun w => [w, w]; let (y, z) := ((List.range 71).map y, (List.range 71).map z); let x := y ++ z ++ two w ++ two w' ++ [c]
      o.spreadIn.eval F x = (List.range (2 * o.size)).map ((F.fn 50 (pick o.spread y ++ pick o.spread z ++ two w ++ two w' ++ [c])).getD · 0) ∧
      o.spreadOut.eval F x = pick o.spread ((List.range 71).map ((F.fn o.pass (pick o.back y ++ two w)).getD · 0)) ++ pick o.spread ((List.range 71).map ((F.fn o.pass (pick o.back z ++ two w')).getD · 0)) := by
    rcases g with rfl | rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩
  have := a (y.getD · 0) (z.getD · 0) ((modulus m).getD · 0) ((modulus m').getD · 0)
  simp only [mm, h, Cert.Inv.range_map_getD (l _), Cert.Inv.range_map_getD ly, Cert.Inv.range_map_getD lz] at this
  exact this.1.symm.trans this.2

theorem rounds_keep {F : Calls} {σ : ℕ → W} {w m m' N} (R : ℕ → List W → Prop) (l : ∀ x, (F.fn 50 x).length = w)
    (step : ∀ i x c, i < N → R i x → R (i + 1) (F.fn 50 (x ++ doubled m ++ doubled m' ++ [c]))) :
    ∀ n i s, i + n = N → Sat F σ (s + w) (pairRounds w m m' n s) → R i (seg σ s w) → R N (seg σ (s + n * w) w)
  | 0, i, s, e, _, r => by simpa [← e] using r
  | n + 1, i, s, e, h, r => by
    have two (m) : (twice m).map (·.eval σ) = doubled m := by simp [twice, doubled, List.map_flatMap, Atom.eval]
    have := rounds_keep R l step n (i + 1) (s + w) (by omega) h.2 (by
      have k := h.1
      simp only [Stmt.Sat, List.map_append, nodes_eval, two, List.map_cons, List.map_nil] at k
      exact seg_of k (l _) ▸ step _ _ _ (by omega) r)
    rwa [show s + (n + 1) * w = s + w + n * w by ring]

variable {C : Curve} {R : C.S} {N s : ℕ} {t : Table}

/-- What a table that begins as `table` has -/
def Has (C : Curve) (N s : ℕ) (t : Table) : Prop :=
  tableOk t ∧ ∀ (i : ℕ) f, (parts ++ partsOf false N 28 C.p 1 ++ partsOf false N 35 C.n s ++ more C.p)[i]? = some f → t[i]? = some (some f)

theorem Has.fixed (T : Has C N s t) : Fixed (meaning t) := fun i f h => at_ T.1 (T.2 i f (by rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]))

/-- A division begins with a multiple of the dividend and ends with the quotient. -/
theorem Has.division (T : Has C N s t) (op : numbersOk C.p 1 N) (sh : shaped C.p) {a b : List W} (la : a.length = 9) (lb : b.length = 9) (ha : number a < C.p) (hb : number b < C.p) :
    ∃ c : ℤ, Begun (meaning t) C.p c (number a) ((meaning t).fn 43 (a ++ b)) ∧ ∀ y, Ends C.p c (number a) (N - 1) y → number ((meaning t).fn 32 y) = ((number b : C.F) / number a).val := by
  haveI : _root_.Fact C.p.Prime := ⟨C.p_prime⟩
  obtain ⟨c, l, c0, c2, d⟩ := raise_spec (F := meaning t) sh lb hb
  have e (a b : ℕ → W) : (opening C.p).eval (meaning t) ((List.range 9).map a ++ (List.range 9).map b) = begun (meaning t) C.p ((List.range 9).map a) (((meaning t).fn 42 ((List.range 9).map b)).getD · 0) := by kernel_rfl
  have n1 := op.1.2.2.2.2.1
  refine ⟨c, ?_, fun y r => ?_⟩
  · have := e (a.getD · 0) (b.getD · 0)
    rw [Cert.Inv.range_map_getD la, Cert.Inv.range_map_getD lb] at this
    rw [at_ T.1 (T.2 43 _ rfl), this, at_ T.1 (T.2 42 _ rfl)]
    exact begun_spec T.fixed op la ha l c0 c2
  · rw [at_ T.1 (T.2 32 _ rfl)]
    exact tail_of T.fixed op d (at_ T.1 (T.2 28 _ rfl)) ha (by omega) r (.inl rfl)

theorem has_table (ok : tableOk (table false N C.p C.n s ++ t)) : Has C N s (table false N C.p C.n s ++ t) := ⟨ok, fun i f h => by
  have : (table false N C.p C.n s)[i]? = some (some f) := by rw [table, List.getElem?_map, h]; rfl
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, this]⟩

theorem words_cut {n} (x : List W) (l : List ℕ) (h : l.all (· < n)) : words (x.take n) l = words x l := List.map_congr_left fun i hi => by simp [List.getD_eq_getElem?_getD, of_decide_eq_true (List.all_eq_true.1 h i hi)]

theorem fn_divide [Routines] (a b) : (ideal C R).fn "divide" [[a], [b]] = [[((b : C.F) / a).val]] := by kernel_rfl
theorem fn_pair [Routines] (a b k) : (ideal C R).fn "pair" [[a], [b], [k]] = [[((b : C.F) / a).val], [(R / 2 / (k : C.S)).val]] := by kernel_rfl
theorem fn_inverse [Routines] (m a) : (ideal C R).fn "inverse" [[m], [a]] = [[if m = C.n then (R / 2 / (a : C.S)).val else ((a : C.F)⁻¹).val]] := by kernel_rfl
theorem data_out {q} {X : Format q} {y vs} {r : ℕ → List ℕ} {pos j} (h : r j = [number (words y pos)]) : Out.Holds X y vs r (.data 0 pos j) := by simpa only [Out.Holds, Format.has, ite_true] using h

theorem divide_ready [Routines] {X : Format C.p} {env p k} {x : Inverts} (hl : Loaded env p) (ok : tableOk (table false N C.p C.n s)) (op : numbersOk C.p 1 N) (sh : shaped C.p)
    (hk : passOk p false (table false N C.p C.n s) k) (h : divideOk p (table false N C.p C.n s) C.toParams k x) : (divideReady x).Ok X (ideal C R) env p := by
  have T : Has C N s (table false N C.p C.n s) := by simpa using has_table (C := C) (N := N) (s := s) (t := []) (by simpa using ok)
  generalize table false N C.p C.n s = t at *
  obtain ⟨⟨_, _⟩, _⟩ := x
  obtain ⟨_, ⟨_, f⟩, e, q⟩ := along_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨⟨rfl, a⟩, n⟩, q⟩ := q
  have ev (x : List W) : divideFn.eval (meaning t) x = (List.range 9).map (((meaning t).fn 44 (words x (List.range 9) ++ words x (List.range' 10 9))).getD · 0) := by kernel_rfl
  have l44 (y) : ((meaning t).fn 44 y).length = 9 := len_ ok (T.2 44 _ rfl) y
  refine ⟨divideFn.eval (meaning t), (check_sound hl e (List.forall_mem_singleton.2 (along_use hl ok (T.2 19 _ rfl) hk))).mono (fun x _ s hs => ?_) fun x _ => ?_, fun x L hL => ?_⟩
  · have := List.all_eq_true.1 a s hs
    cases s <;> first | trivial | exact (meaning_ok ok).2 _ _ | cases this
  · rw [sameFn_sound (fun i g e x => at_ ok (pick_get _ _ _ _ _ e).2 x) q]
    simp only [divideReady, ev, words_cut x _ (show (List.range 9).all (· < 19) by decide), words_cut x _ (show (List.range' 10 9).all (· < 19) by decide)]
  cases List.mem_singleton.1 hL
  refine Lane.named (by decide) ?_
  rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
  have h1 : _ = [number (words x (List.range 9))] := h1
  have h2 : _ = [number (words x (List.range' 10 9))] := h2
  simp only [List.map, h1, h2, ideal, asks] at pre
  obtain ⟨c, ⟨r, -⟩, fin⟩ := T.division op sh (by simp [words]) (by simp [words]) pre.1.2 pre.2
  have z := repeat_keeps (F := meaning t) (f := 30) (t := N) (At (meaning t) C.p c (number (words x (List.range 9)))) (fun _ _ h => h.1)
    (fun i y hi r => at_ ok (T.2 30 _ rfl) y ▸ passIn_spec T.fixed op (by omega) (by omega) (by have := op.1.2.2.2.1; omega) r) r
  rw [← at_ ok (T.2 31 _ rfl)] at z
  have l32 (y) : ((meaning t).fn 32 y).length = 9 := (len_ ok (T.2 32 _ rfl) y).trans (by kernel_rfl)
  have lg : (divideFn.eval (meaning t) x).length = 9 := by simp [ev]
  refine data_out ?_
  rw [show (divideReady _).nOut = 9 from rfl, Cert.Inv.range_map_getD lg, show words (divideFn.eval (meaning t) x) (List.range 9) = _ from Cert.Inv.range_map_getD lg]
  simp only [List.map, h1, h2, fn_divide, List.getD_cons_zero]
  rw [ev, Cert.Inv.range_map_getD (l44 _), at_ ok (T.2 44 _ rfl), then_eval (b := 9) (by simp [words]) r.1 (len_ ok (T.2 33 _ rfl)), at_ ok (T.2 33 _ rfl), then_eval r.1 z.1 l32, fin _ (At.ends (by rwa [Nat.sub_add_cancel op.1.2.2.2.2.1]))]

/-- The quotient, or the inverse as INVERT gives it -/
noncomputable def inverse (R : C.S) (m a : ℕ) : ℕ := if m = C.n then (R / 2 / (a : C.S)).val else ((a : C.F)⁻¹).val
def Halves (R : C.S) (div : Bool) (m m' : ℕ) (x y : List W) : Prop :=
  let (a, a', b) := (number (words x (List.range 9)), number (words x (List.range' 10 9)), number (words x (List.range' 21 9)))
  y.length = 18 ∧ (a < m → (div → b < m) → number (words y (List.range 9)) = if div then ((b : C.F) / a).val else inverse R m a) ∧ (a' < m' → number (words y (List.range' 9 9)) = inverse R m' a')

theorem pairFn_pre {F : Calls} (hp : ∀ i x, F.pre i x) {o : Form} (g : o.Good) {div b b' m m'} {z : List W} (h : decide (z.getD 20 0 &&& 128 = 0) = !o.wide) : Fn.Pre F { pairFn o div b b' m m' with outs := [] } z := by
  have S := (pairFn o div b b' m m').nodes_sat F z (by rcases g with rfl | rfl | rfl <;> cases div <;> kernel_rfl)
  have i := (pairFn o div b b' m m').nodes_in F z 20 (by cases div; exacts [show 20 < 21 by decide, show 20 < 30 by decide])
  show (pairFn o div b b' m m').Pre F z
  unfold Fn.Pre
  generalize Fn.nodes _ _ _ = σ at *
  simp only [pairFn] at S ⊢
  generalize hf : Cert.Inv.Neon.mk _ _ = f at S ⊢
  have calls : f.body.all (· matches .app ..) := by subst hf; rcases g with rfl | rfl | rfl <;> cases div <;> kernel_rfl
  have last : ∀ (l : List Stmt) n r, Sat F σ n (l ++ r) → Sat F σ (n + (l.map (·.width)).sum) r := fun l => by
    induction l with
    | nil => exact fun _ _ => id
    | cons a l ih => exact fun n r h => by simpa [Nat.add_assoc] using ih _ _ h.2
  obtain ⟨a, b, c, d, -⟩ := last _ _ _ S
  refine List.forall_mem_append.2 ⟨fun s hs => ?_, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, List.forall_mem_singleton.2 ?_⟩⟩⟩⟩⟩
  · have := List.all_eq_true.1 calls s hs
    cases s <;> first | exact hp _ _ | cases this
  · generalize f.nIn + _ = e at *
    simp only [Stmt.Sat, Stmt.width, Atom.eval, Nat.add_assoc, Nat.reduceAdd] at a b c d
    cases w : o.wide <;> simp_all [Stmt.Ok, Atom.eval, Op.eval, W.ofBool]

theorem pairFn_eval (F : Calls) {o : Form} (g : o.Good) (div b b' m m') (x : List W) : (pairFn o div b b' m m').eval F x =
    let whole (y : List W) := (List.range 71).map (y.getD · 0)
    let first (y : List W) := if o.short then whole (F.fn 47 (whole y)) else whole y
    let s := (List.range (2 * o.size)).map ((F.fn 51 (pick o.spread (first (if div then F.fn 43 (words x (List.range 9) ++ words x (List.range' 21 9)) else F.fn (b + 1) (words x (List.range 9)))) ++
      pick o.spread (first (F.fn (b' + 1) (words x (List.range' 10 9)))))).getD · 0)
    let last (h b m : ℕ) := let v := pick (o.gather.map (h + ·)) s; let u := whole (F.fn o.pass (v ++ doubled m))
      (List.range 9).map ((F.fn (b + 4) (if o.wide then u else whole (F.fn (if o.short then 49 else 48) (v ++ u)))).getD · 0)
    last 0 b m ++ last o.size b' m' := by
  rcases g with rfl | rfl | rfl <;> cases div <;> kernel_rfl

theorem gathered {o : Form} (g : o.Good) {y z : List W} (ly : y.length = 71) (lz : z.length = 71) :
    pick (o.gather.map (0 + ·)) (pick o.spread y ++ pick o.spread z) = pick o.back y ∧ pick (o.gather.map (o.size + ·)) (pick o.spread y ++ pick o.spread z) = pick o.back z := by
  rw [← Cert.Inv.range_map_getD ly, ← Cert.Inv.range_map_getD lz]
  rcases g with rfl | rfl | rfl <;> exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem eval_take {F : Calls} {n} (g : Fn) (h : g.nIn = n) (x : List W) : g.eval F (x.take n) = g.eval F x := by
  rw [eval_cut, eval_cut g x, words_cut x _ (by simp [h])]

theorem pair_width {env p wide k o} (eo : Form.of C.toParams wide = o) {consts w w' c} (hl : Loaded env p) (op : numbersOk C.p 1 N) (oq : numbersOk C.n s N) (sh : shaped C.p) (hs : (s : C.S) = R / 2) (hk : pairPassOk p o (table false N C.p C.n s) k)
    {div m m'} (em : (if div then C.p else X86.modulus consts w) = m) (em' : X86.modulus consts w' = m') (a1 : div = false → agrees C.toParams N consts w) (a2 : agrees C.toParams N consts w') (pub : c.pub = [20])
    (ok : tableOk (table false N C.p C.n s ++ [some k.2, some (pairPasses (2 * o.size) m m' (N - 1))]))
    (h : along p (pairJob p C.toParams consts w w') [wide] none (us := [o.use k.1]) fun r => { r.1 with post := c.post } == c && r.1.coarser c.post &&
      let (t, g) := (but (table false N C.p C.n s ++ [some k.2, some (pairPasses (2 * o.size) m m' (N - 1))]) [o.use k.1], pairFn o div (if div then 28 else base w) (base w') m m')
      alike t 8 g r.2 && covers t 8 { g with outs := [] } { r.2 with outs := [] }) :
    ∃ G : List W → List W, Valid env p c (fun x => G (x.take (if div then 30 else 21))) (fun x => decide (x.getD 20 0 &&& 128 = 0) = !wide) ∧ ∀ x, Halves R div m m' x (G x) := by
  have good : o.Good ∧ o.wide = wide ∧ (o.short → C.p < 2 ^ 384) := by
    subst eo; unfold Form.of Form.Good; cases wide <;> by_cases c : C.p < 2 ^ 384 <;> simp [c, -Nat.reducePow]
  simp only [pairPassOk, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨-, len⟩, n1⟩, n2⟩, same⟩, hk⟩ := hk
  have T := has_table ok
  generalize table false N C.p C.n s = u at *
  have sub (i : ℕ) (f) (h : (u ++ [some k.2])[i]? = some f) : (u ++ [some k.2, some (pairPasses (2 * o.size) m m' (N - 1))])[i]? = some f := by
    rw [show u ++ [some k.2, some (pairPasses (2 * o.size) m m' (N - 1))] = (u ++ [some k.2]) ++ [some (pairPasses (2 * o.size) m m' (N - 1))] by simp, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
  have t50 := sub 50 (some k.2) (by simp [← len])
  have t51 : (u ++ [some k.2, some (pairPasses (2 * o.size) m m' (N - 1))])[51]? = some (some (pairPasses (2 * o.size) m m' (N - 1))) := by rw [List.getElem?_append_right (by omega), len]; rfl
  generalize u ++ [some k.2, some (pairPasses (2 * o.size) m m' (N - 1))] = t at *
  have I := T.fixed
  have l50 (x) : ((meaning t).fn 50 x).length = 2 * o.size := (len_ ok t50 x).trans n2
  have two := fun x => alike_sound (F := meaning t) (fun i g e x => at_ ok (sub i _ (pick_get _ _ _ _ _ e).2) x) same x
  -- what the table has for a modulus
  have one {m v} (e : X86.modulus consts v = m) (a : agrees C.toParams N consts v) : ∃ sc, numbersOk m sc N ∧ m ≤ C.p ∧ (∀ y, ((meaning t).fn (base v + 4) y).length = 9) ∧ ∀ a : List W, a.length = 9 → number a < m →
      ∃ c, Begun (meaning t) m c (number a) ((meaning t).fn (base v + 1) a) ∧ ∀ y, Ends m c (number a) (N - 1) y → number ((meaning t).fn (base v + 4) y) = inverse R m (number a) := by
    simp only [agrees, Bool.and_eq_true, beq_iff_eq, e] at a
    have n1 := op.1.2.2.2.2.1
    unfold base inverse
    by_cases b : (decode v).b = 0 <;> simp only [b, if_true, if_false] at a ⊢ <;> obtain ⟨rfl, -⟩ := a
    · haveI : _root_.Fact C.p.Prime := ⟨C.p_prime⟩
      refine ⟨1, op, le_rfl, fun y => (len_ ok (T.2 32 _ rfl) y).trans (by kernel_rfl), fun a l lt => ⟨_, at_ ok (T.2 29 _ rfl) a ▸ start_begun I op l lt, fun y r => ?_⟩⟩
      rw [if_neg C.n_lt_p.ne', at_ ok (T.2 32 _ rfl), tail_of I op (s := 1) (by push_cast; exact Int.dvd_self_sub_emod) (at_ ok (T.2 28 _ rfl)) lt (by omega) r (.inl rfl)]; simp
    · haveI : _root_.Fact C.n.Prime := ⟨C.n_prime⟩
      refine ⟨s, oq, C.n_lt_p.le, fun y => (len_ ok (T.2 39 _ rfl) y).trans (by kernel_rfl), fun a l lt => ⟨_, at_ ok (T.2 36 _ rfl) a ▸ start_begun I oq l lt, fun y r => ?_⟩⟩
      rw [if_pos rfl, at_ ok (T.2 39 _ rfl), tail_of I oq (s := s) (by push_cast; exact Int.dvd_self_sub_emod) (at_ ok (T.2 35 _ rfl)) lt (by omega) r (.inl rfl), ← hs]
  obtain ⟨sc', ok', le', l2, f2⟩ := one em' a2
  generalize hb : (if div then 28 else base w) = b at *
  let first (x : List W) := if div then (meaning t).fn 43 (words x (List.range 9) ++ words x (List.range' 21 9)) else (meaning t).fn (b + 1) (words x (List.range 9))
  obtain ⟨sc, ok1, le, l1, f1⟩ : ∃ sc, numbersOk m sc N ∧ m ≤ C.p ∧ (∀ y, ((meaning t).fn (b + 4) y).length = 9) ∧ ∀ x : List W, number (words x (List.range 9)) < m → (div → number (words x (List.range' 21 9)) < m) →
      ∃ c, Begun (meaning t) m c (number (words x (List.range 9))) (first x) ∧ ∀ y, Ends m c (number (words x (List.range 9))) (N - 1) y →
        number ((meaning t).fn (b + 4) y) = if div then ((number (words x (List.range' 21 9)) : C.F) / number (words x (List.range 9))).val else inverse R m (number (words x (List.range 9))) := by
    cases div <;> simp only [first, ite_true, ite_false, Bool.false_eq_true] at em hb ⊢ <;> subst hb
    · obtain ⟨sc, o, le, l, f⟩ := one em (a1 rfl)
      exact ⟨sc, o, le, l, fun x lt _ => f _ (by simp [words]) lt⟩
    · subst em
      exact ⟨1, op, le_rfl, fun y => (len_ ok (T.2 32 _ rfl) y).trans (by kernel_rfl), fun x lt lt' => T.division op sh (by simp [words]) (by simp [words]) lt (lt' trivial)⟩
  -- the code
  obtain ⟨_, ⟨_, g⟩, e, q⟩ := along_some hk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q
  obtain ⟨rfl, rfl⟩ := q
  have hu : Use.Valid env p (meaning t) (o.use k.1) := by
    unfold Form.use
    exact n1 ▸ check_use hl e nofun (at_ ok t50) fun x _ => ((meaning_ok ok).1 50 _ t50 x).2.1 ((meaning_ok ok).2 _ _)
  obtain ⟨_, y, e, q⟩ := along_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at q
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := q
  have cv := covers_sound (F := meaning t) (fun i g e => ⟨fun x => ((meaning_ok ok).1 i g (pick_get _ _ _ _ _ e).2 x).1, fun x => ((meaning_ok ok).1 i g (pick_get _ _ _ _ _ e).2 x).2.1⟩) e4
  refine ⟨(pairFn o div b (base w') m m').eval (meaning t), e1 ▸ ((check_sound hl e (List.forall_mem_singleton.2 hu)).weaken e2).mono (fun z hz => (cv z).2 (pairFn_pre (meaning_ok ok).2 good.1 (good.2.1 ▸ hz))) fun z _ => ?_, fun x => ?_⟩
  · rw [← alike_sound (fun i g e x => at_ ok (pick_get _ _ _ _ _ e).2 x) e3]
    exact eval_take _ (by cases div <;> rfl) z
  -- each half goes its own way
  have n1 := op.1.2.2.2.2.1
  have n28 := op.1.2.2.2.1
  let whole (y : List W) := (List.range 71).map (y.getD · 0)
  let start (y : List W) := if o.short then whole ((meaning t).fn 47 (whole y)) else whole y
  have started {m c X y} (le : m ≤ C.p) (a : Begun (meaning t) m c X y) : At (meaning t) m c X 0 (start y) o.short := by
    simp only [start, whole, Cert.Inv.range_map_getD a.1.1]
    cases c : o.short
    · exact a.1
    · have := a.2 (le.trans_lt (good.2.2 c))
      rwa [if_pos rfl, at_ ok (T.2 47 _ rfl), Cert.Inv.range_map_getD this.1]
  have step {m sc c i} {X : ℕ} {y} (k : numbersOk m sc N) (le : m ≤ C.p) (lt : X < m) (hi : i < 28) (a : At (meaning t) m c X i y o.short) :
      At (meaning t) m c X (i + 1) (whole ((meaning t).fn o.pass (y ++ doubled m))) o.short := by
    have : At (meaning t) m c X (i + 1) ((meaning t).fn o.pass (y ++ doubled m)) o.short := by
      unfold Form.pass
      rw [← Cert.Inv.range_map_getD a.1]
      cases s : o.short <;> rw [s] at a <;> simp only [Bool.false_eq_true, ite_false, ite_true, doubled]
      · rw [I 19 _ rfl]; exact pass_by I (short := false) (I 16 _ rfl) nofun k (by omega) (by omega) hi a
      · rw [at_ ok (T.2 46 _ rfl)]; exact pass_by I (short := true) (at_ ok (T.2 45 _ rfl)) (fun _ => le.trans_lt (good.2.2 s)) k (by omega) (by omega) hi a
    rwa [show whole _ = _ from Cert.Inv.range_map_getD this.1]
  have close {m sc c} {X : ℕ} {y} (k : numbersOk m sc N) (le : m ≤ C.p) (lt : X < m) (a : At (meaning t) m c X (N - 1) y o.short) : let u := whole ((meaning t).fn o.pass (y ++ doubled m))
      Ends m c X (N - 1) (if o.wide then u else whole ((meaning t).fn (if o.short then 49 else 48) (y ++ u))) := by
    have b := step k le lt (by omega) a
    have e := a.closes b
    have l : ((closing o.short).eval (meaning t) (y ++ whole ((meaning t).fn o.pass (y ++ doubled m)))).length = 71 := by cases o.short <;> kernel_rfl
    have t (x) : (meaning t).fn (if o.short then 49 else 48) x = (closing o.short).eval (meaning t) x := by cases o.short; exacts [at_ ok (T.2 48 _ rfl) x, at_ ok (T.2 49 _ rfl) x]
    intro u
    split
    · rcases good.1 with rfl | rfl | rfl <;> first | exact b.ends | contradiction
    · rwa [t, show whole _ = _ from Cert.Inv.range_map_getD l]
  have ls (y) : (start y).length = 71 := by simp only [start]; split <;> simp [whole]
  obtain ⟨σ, sat, ex, ez⟩ := opened (F := meaning t) (pairPasses (2 * o.size) m m' (N - 1)) (pick o.spread (start (first x)) ++ pick o.spread (start ((meaning t).fn (base w' + 1) (words x (List.range' 10 9)))))
    (wfTable_get t 0 (by simp only [tableOk, Bool.and_eq_true] at ok; exact ok.1.1) 51 _ t51).1 (by simp [pick, pairPasses, Form.size, two_mul])
  obtain ⟨y, z, ly, lz, r, hy, hz⟩ := rounds_keep (F := meaning t) (σ := σ) (m := m) (m' := m') (N := N - 1) (fun i v => ∃ y z, y.length = 71 ∧ z.length = 71 ∧ v = pick o.spread y ++ pick o.spread z ∧
      (∀ c (X : ℕ), X < m → Begun (meaning t) m c X (first x) → At (meaning t) m c X i y o.short) ∧
      ∀ c (X : ℕ), X < m' → Begun (meaning t) m' c X ((meaning t).fn (base w' + 1) (words x (List.range' 10 9))) → At (meaning t) m' c X i z o.short) l50
    (fun i v c hi ⟨y, z, ly, lz, r, hy, hz⟩ => ⟨o.next _ m y, o.next _ m' z, by simp [Form.next], by simp [Form.next], by rw [r]; exact both_pass good.1 two l50 ly lz c,
      fun c X lt a => step ok1 le lt (by omega) ((hy c X lt a).back good.1), fun c X lt a => step ok' le' lt (by omega) ((hz c X lt a).back good.1)⟩)
    (N - 1) 0 0 (by omega) (by rw [Nat.zero_add]; exact sat) ⟨_, _, ls _, ls _, ex.symm, fun _ _ _ => started le, fun _ _ _ => started le'⟩
  have el : (List.range (2 * o.size)).map (((meaning t).fn 51 (pick o.spread (start (first x)) ++ pick o.spread (start ((meaning t).fn (base w' + 1) (words x (List.range' 10 9)))))).getD · 0) = pick o.spread y ++ pick o.spread z := by
    rw [Cert.Inv.range_map_getD ((len_ ok t51 _).trans (by simp [pairPasses, nodes])), at_ ok t51, ez, ← r]
    simp only [pairPasses, nodes_eval, Nat.zero_add]
  have split {u v : List W} (lu : u.length = 9) (lv : v.length = 9) : words (u ++ v) (List.range 9) = u ∧ words (u ++ v) (List.range' 9 9) = v := by
    rw [← Cert.Inv.range_map_getD lu, ← Cert.Inv.range_map_getD lv]; exact ⟨by kernel_rfl, by kernel_rfl⟩
  have ev := pairFn_eval (meaning t) good.1 div b (base w') m m' x
  simp only [start, whole, first] at el
  simp only [el, gathered good.1 ly lz, Cert.Inv.range_map_getD (l1 _), Cert.Inv.range_map_getD (l2 _)] at ev
  simp only [Halves, ev, split (l1 _) (l2 _)]
  refine ⟨by simp [l1, l2], fun lt lt' => ?_, fun lt => ?_⟩
  · obtain ⟨c, a, f⟩ := f1 x lt lt'
    exact f _ (close ok1 le lt ((hy c _ lt a).back good.1))
  · obtain ⟨c, a, f⟩ := f2 _ (by simp [words]) lt
    exact f _ (close ok' le' lt ((hz c _ lt a).back good.1))

theorem pair_ready [Routines] {X : Format C.p} {env p} {k : Bool → Contract × Fn} {x : Pair} (hl : Loaded env p) (op : numbersOk C.p 1 N) (oq : numbersOk C.n s N) (sh : shaped C.p) (hs : (s : C.S) = R / 2)
    (hk : ∀ wide, pairPassOk p (.of C.toParams wide) (table false N C.p C.n s) (k wide)) (h : pairOk p (table false N C.p C.n s) C.toParams N k x) : x.ready.Ok X (ideal C R) env p := by
  obtain ⟨⟨consts, w, w'⟩, c⟩ := x
  simp only [pairOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨a1, a2⟩, pub⟩, h⟩ := h
  choose G v g using fun wide => pair_width (R := R) rfl hl op oq sh hs (hk wide) rfl rfl (fun e => by simpa only [e, Bool.false_eq_true, if_false] using a1) a2 pub (h wide (by cases wide <;> simp)).1 (h wide (by cases wide <;> simp)).2
  have H (x) := g (!decide (x.getD 20 0 &&& 128 = 0)) x
  have V : Valid env p c (fun x => (fun x => G (!decide (x.getD 20 0 &&& 128 = 0)) x) (x.take (if divides w then 30 else 21))) fun _ => True := Valid.cases (fun y => decide (y.getD 0 0 &&& 128 = 0)) fun b =>
    (v (!b)).mono (fun z hz => by simpa [pub] using hz.2) fun z hz => by
      have : (z.take (if divides w then 30 else 21)).getD 20 0 = z.getD 20 0 := by split <;> simp [List.getD_eq_getElem?_getD]
      simp only [this, show decide (z.getD 20 0 &&& 128 = 0) = b by simpa [pub] using hz.2]
  have out (x) (pos) : words ((List.range 18).map ((G (!decide (x.getD 20 0 &&& 128 = 0)) x).getD · 0)) pos = words (G (!decide (x.getD 20 0 &&& 128 = 0)) x) pos := by rw [Cert.Inv.range_map_getD (H x).1]
  unfold Pair.ready
  by_cases d : divides w <;> simp only [d, if_true, if_false, Bool.false_eq_true, Halves, forall_const, IsEmpty.forall_iff] at V H a1 ⊢ <;>
    refine ⟨fun x => G (!decide (x.getD 20 0 &&& 128 = 0)) x, V, fun x L hL => ?_⟩
  · cases List.mem_singleton.1 hL
    refine Lane.named (by decide) ?_
    rintro _ (_ | ⟨h1, _ | ⟨h2, _ | ⟨h3, ⟨⟩⟩⟩⟩) pre
    have h1 : _ = [number (words x (List.range 9))] := h1
    have h2 : _ = [number (words x (List.range' 21 9))] := h2
    have h3 : _ = [number (words x (List.range' 10 9))] := h3
    have n : X86.modulus consts w' = C.n := by simp only [agrees, Bool.and_eq_true, beq_iff_eq, if_neg (bne_iff_ne.1 a1)] at a2; exact a2.1
    simp only [List.map, h1, h2, h3, ideal, asks] at pre
    rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> refine data_out ?_ <;> rw [out] <;> simp only [List.map, h1, h2, h3, fn_pair, List.getD_cons_zero, List.getD_cons_succ]
    · rw [(H x).2.1 pre.1.2 pre.2.1]
    · rw [(H x).2.2 (n ▸ pre.2.2.2), inverse, if_pos n]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl <;> refine Lane.named (by decide) ?_ <;> rintro _ (_ | ⟨h1, _ | ⟨h2, ⟨⟩⟩⟩) pre _ (_ | ⟨_, ⟨⟩⟩)
    · have h1 : _ = [X86.modulus consts w] := h1
      have h2 : _ = [number (words x (List.range 9))] := h2
      simp only [List.map, h1, h2, ideal, asks] at pre
      refine data_out ?_
      simp only [List.map, h1, h2, fn_inverse, List.getD_cons_zero]
      rw [out, (H x).2.1 pre.2, inverse]
    · have h1 : _ = [X86.modulus consts w'] := h1
      have h2 : _ = [number (words x (List.range' 10 9))] := h2
      simp only [List.map, h1, h2, ideal, asks] at pre
      refine data_out ?_
      simp only [List.map, h1, h2, fn_inverse, List.getD_cons_zero]
      rw [out, (H x).2.2 pre.2, inverse]

/-- STATUS: if the checks pass, DIVIDE for P-384 is a unit that means its lane. -/
theorem divide384 [Routines] {env p k x} {X : Format P384.p} (hl : Loaded env p) (hk : passOk p false (table384 false) k) (h : divideOk p (table384 false) params384 k x) : (divideReady x).Ok X (ideal P384 (2 ^ 384)) env p :=
  divide_ready (C := P384) (s := 2 ^ 383) hl (by decide +kernel) (by decide +kernel) (by decide +kernel) hk h

/-- STATUS: the same for P-521. -/
theorem divide521 [Routines] {env p k x} {X : Format P521.p} (hl : Loaded env p) (hk : passOk p false (table521 false) k) (h : divideOk p (table521 false) params521 k x) : (divideReady x).Ok X (ideal P521 (2 ^ 576)) env p :=
  divide_ready (C := P521) (s := 2 ^ 575) hl (by decide +kernel) (by decide +kernel) (by decide +kernel) hk h

/-- STATUS: if the checks pass, PAIR and two INVERTs at once for P-384 are units that mean their lanes, in either width. -/
theorem pair384 [Routines] {env p k} {x : Pair} {X : Format P384.p} (hl : Loaded env p) (hk : ∀ wide, pairPassOk p (.of params384 wide) (table384 false) (k wide)) (h : pairOk p (table384 false) params384 21 k x) : x.ready.Ok X (ideal P384 (2 ^ 384)) env p :=
  pair_ready (C := P384) (s := 2 ^ 383) hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) hk h

/-- STATUS: the same for P-521. -/
theorem pair521 [Routines] {env p k} {x : Pair} {X : Format P521.p} (hl : Loaded env p) (hk : ∀ wide, pairPassOk p (.of params521 wide) (table521 false) (k wide)) (h : pairOk p (table521 false) params521 28 k x) : x.ready.Ok X (ideal P521 (2 ^ 576)) env p :=
  pair_ready (C := P521) (s := 2 ^ 575) hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [eq_div_iff two_ne, Nat.cast_pow, Nat.cast_two, ← pow_succ]) hk h

end NistP.Small.X86.Inv52
