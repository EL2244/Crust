import NistP.Small.Text.Survey
import NistP.Small.Check.Needs
import NistP.Small.Text.Time
/-! # Soundness of the checks on detection -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.SmallBase.Words

/-- What control can reach from the entry, whatever the branches do; a return goes behind a call. -/
inductive Reached (code : Array Isa.Core.Instr) (entry : ℕ) : ℕ → Prop
  | entry : Reached code entry entry
  | step {i j} : Reached code entry i → j ∈ after code i → Reached code entry j

/-- All that can be reached are instructions that need no more than l. -/
def Within (p : Isa.Core.Program) (entry : ℕ) (l : List Isa.Feature) : Prop :=
  ∀ i, Reached p.code.toArray entry i → ∃ x k, p.code[i]? = some x ∧ Isa.needs x = some k ∧ ∀ f ∈ k, f ∈ l

theorem needs_sound {p entry l s} (h : needsBy p entry l s = true) : Within p entry l := by
  simp only [needsBy, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at h
  have get {i} (e : s.testBit i = true) : ∃ x, p.code[i]? = some x ∧ (∀ j ∈ next x i, s.testBit j = true) ∧ ∃ k, Isa.needs x = some k ∧ ∀ f ∈ k, l.contains f = true := by
    have lt : i < p.code.length := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit e).trans_lt h.1.2)
    exact ⟨_, List.getElem?_eq_getElem lt, (h.2 (_, i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt))).resolve_left (by simp [e])⟩
  have all i (r : Reached p.code.toArray entry i) : s.testBit i = true := by
    induction r with
    | entry => exact h.1.1
    | step _ m ih => obtain ⟨x, e, k, -⟩ := get ih; exact k _ (by simpa [after, e] using m)
  intro i r
  obtain ⟨x, e, -, k, n, q⟩ := get (all i r)
  exact ⟨x, k, e, n, fun f hf => by simpa using q f hf⟩

def Covers (s : Array Few) (σ : ℕ → W) : Prop := ∀ i l, s.getD i none = some l → σ i ∈ l
variable {s : Array Few} {σ : ℕ → W} {F : Calls}

theorem atom_sound (h : Covers s σ) {a l} (e : atom s a = some l) : a.eval σ ∈ l := by
  cases a with
  | c v => cases e; simp [Atom.eval]
  | n i => exact h i l e
theorem few_sound {l k : List W} {w} (e : few l = some k) (m : w ∈ l) : w ∈ k := by
  unfold few at e; split at e <;> cases e; simpa using m
theorem slices_sound (h : Covers s σ) : ∀ {l k}, slices s l = some k → catNat σ l ∈ k
  | [], _, e => by cases e; simp [catNat]
  | x :: r, _, e => by
    simp only [slices, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
    obtain ⟨a, ea, b, eb, -, -, rfl⟩ := e
    refine List.mem_flatMap.2 ⟨(x.src.eval σ).toNat >>> x.lo % 2 ^ x.len, ?_, List.mem_map.2 ⟨_, slices_sound h eb, rfl⟩⟩
    unfold slice at ea
    split at ea
    · cases ea; exact List.mem_eraseDups.2 (List.mem_map.2 ⟨_, atom_sound h ‹_›, rfl⟩)
    · split at ea <;> cases ea; exact List.mem_range.2 (Nat.mod_lt _ (by positivity))
theorem values_sound (h : Covers s σ) {x i l} (e : values s x = some l) (S : x.Sat F σ i) : σ i ∈ l := by
  have bit {o : Isa.Op} {a b c} (c' : o = .eqz ∨ o = .ltu) : o.eval a b c ∈ [(0 : W), 1] := by
    rcases c' with rfl | rfl <;> simp only [Isa.Op.eval, W.ofBool] <;> split <;> simp
  cases x with
  | op o a b c =>
    rw [show σ i = _ from S]
    simp only [values] at e
    split at e
    · exact few_sound e (List.mem_flatMap.2 ⟨_, atom_sound h ‹_›, List.mem_flatMap.2 ⟨_, atom_sound h ‹_›, List.mem_map.2 ⟨_, atom_sound h ‹_›, rfl⟩⟩⟩)
    · rename_i hb hc _
      split at e
      · subst o; refine few_sound e ?_
        simp only [Isa.Op.eval]; split
        exacts [List.mem_append_right _ (atom_sound h hc), List.mem_append_left _ (atom_sound h hb)]
      · split at e <;> cases e; exact bit ‹_›
    · split at e <;> cases e; exact bit ‹_›
  | cat k =>
    rw [show σ i = _ from S]
    obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    exact few_sound e2 (List.mem_map.2 ⟨_, slices_sound h e1, rfl⟩)
  | _ => cases e
theorem fold_sound : ∀ (l : List Stmt) (s : Array Few), l.all (·.width == 1) → Covers s σ → Sat F σ s.size l →
    Covers (l.foldl (fun s x => s ++ Array.replicate x.width (values s x)) s) σ
  | [], _, _, h, _ => h
  | x :: r, s, w, h, S => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at w
    refine fold_sound r _ w.2 (fun i l e => ?_) (by simpa using S.2)
    simp only [w.1] at e
    rcases lt_trichotomy i s.size with c | rfl | c
    · exact h i l (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt c, c] using e)
    · exact values_sound h (by simpa using e) S.1
    · simp [Array.getD, show ¬ i < s.size + 1 by omega] at e

def none' : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
def On (π : List Bool) (y : List W) : Prop := ∀ z ∈ y.zip π, (z.1 ≠ 0 ↔ z.2 = true)
def Case.Holds (c : Case) (x y : List W) : Prop := (x.getD c.i 0).toNat >>> c.lo % 2 ^ c.len = c.v → y.getD c.j 0 &&& c.mask = 0

theorem Case.sound {c : Case} {π h x} (k : c.ok π h = true) (on : On π (h.eval none' x)) : c.Holds x ((h.eval none' x).drop π.length) := fun hx => by
  simp only [Case.ok, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true (l := _ )] at k
  obtain ⟨hl, g, e, ⟨wf, w⟩, k⟩ := k
  rw [← fix_sound (F := none') e hl hx] at on ⊢
  have C : Covers (sets g) (g.nodes none'.fn x) := fold_sound (F := none') g.body _ (List.all_eq_true.2 w) (fun i l e => by simp [Array.getD] at e) (by simpa using g.nodes_sat none' x wf)
  rcases k with ⟨z, m, l, el, q⟩ | ⟨l, el, q⟩
  · have a := q _ (atom_sound C el)
    have b := on (z.1.eval (g.nodes none'.fn x), z.2) (by rw [Fn.eval, List.zip_map_left]; exact List.mem_map.2 ⟨z, m, rfl⟩)
    cases t : z.2 <;> simp_all
  · obtain ⟨a, ea, el⟩ := Option.bind_eq_some_iff.1 el
    have := q _ (atom_sound C el)
    simpa [Fn.eval, ea] using this

def Sets.Holds (c : Sets) (x y : List W) : Prop := (∀ e ∈ c.fixed, (x.getD e.1 0).toNat >>> e.2.2.2 % 2 ^ e.2.1 = e.2.2.1) → y.getD 1 0 &&& c.mask = c.want

theorem fixAll_sound {x : List W} : ∀ {l h g}, fixAll l h = some g → (∀ e ∈ l, (x.getD e.1 0).toNat >>> e.2.2.2 % 2 ^ e.2.1 = e.2.2.1) → g.eval none' x = h.eval none' x
  | [], _, _, e, _ => by cases e; rfl
  | c :: r, _, _, e, hx => by
    unfold fixAll at e
    split at e <;> [skip; cases e]
    obtain ⟨f, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    rw [fixAll_sound e2 fun z m => hx z (List.mem_cons_of_mem _ m), fix_sound e1 ‹_› (hx c List.mem_cons_self)]

theorem Sets.sound {c : Sets} {π h x} (k : c.ok π h = true) (on : On π (h.eval none' x)) : c.Holds x ((h.eval none' x).drop π.length) := fun hx => by
  simp only [Sets.ok, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true (l := _ )] at k
  obtain ⟨g, e, ⟨wf, w⟩, k⟩ := k
  rw [← fixAll_sound e hx] at on ⊢
  have C : Covers (sets g) (g.nodes none'.fn x) := fold_sound (F := none') g.body _ (List.all_eq_true.2 w) (fun i l e => by simp [Array.getD] at e) (by simpa using g.nodes_sat none' x wf)
  rcases k with ⟨z, m, l, el, q⟩ | ⟨l, el, q⟩
  · have a := q _ (atom_sound C el)
    have b := on (z.1.eval (g.nodes none'.fn x), z.2) (by rw [Fn.eval, List.zip_map_left]; exact List.mem_map.2 ⟨z, m, rfl⟩)
    cases t : z.2 <;> simp_all
  · obtain ⟨a, ea, el⟩ := Option.bind_eq_some_iff.1 el
    have := q _ (atom_sound C el)
    simpa [Fn.eval, ea] using this

/-- Nothing faulted, and the value is as the case says. -/
def Other.Holds (c : Other) (x y : List W) : Prop := (∀ e ∈ c.fixed, (x.getD e.1 0).toNat >>> e.2.2.2 % 2 ^ e.2.1 = e.2.2.1) → (∀ a ∈ c.apart, (x.getD a.1 0 &&& a.2.1) >>> a.2.2.2 ≠ a.2.2.1) →
  (c.safe → y.getD 0 0 = 0) ∧ y.getD 1 0 &&& c.mask = c.want

theorem sat_at : ∀ {l : List Stmt} {k i} {x : Stmt}, l.all (·.width == 1) → Sat F σ k l → l[i]? = some x → x.Sat F σ (k + i)
  | _ :: _, _, 0, _, _, S, e => by cases e; exact S.1
  | y :: r, k, i + 1, _, w, S, e => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at w
    have := sat_at (i := i) w.2 S.2 e
    rwa [w.1, Nat.add_assoc, Nat.add_comm 1] at this
theorem lowCat_sound {g : Fn} (w : g.body.all (·.width == 1)) (S : Sat F σ g.nIn g.body) {a b} (e : lowCat g a = some b) : (a.eval σ).toNat.testBit 0 = b := by
  unfold lowCat at e
  split at e <;> [skip; cases e]
  split at e <;> [skip; cases e]
  split at e <;> cases e
  have := sat_at w S ‹_›
  rw [Nat.add_sub_cancel' ‹_›] at this
  rw [Atom.eval, show σ _ = _ from this, catEval, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, catNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)), if_pos (Nat.succ_pos _), Nat.testBit_mod_two_pow]
  simp [Atom.eval]
theorem lowBit_sound {g : Fn} (w : g.body.all (·.width == 1)) (S : Sat F σ g.nIn g.body) {j b} (e : lowBit g j = some b) : (σ j).toNat.testBit 0 = b := by
  unfold lowBit at e
  split at e <;> [skip; cases e]
  split at e <;> [skip; cases e]
  have := sat_at w S ‹_›
  rw [Nat.add_sub_cancel' ‹_›] at this
  rw [show σ j = _ from this, Isa.Op.eval, BitVec.toNat_and, Nat.testBit_and]
  split at e
  · cases e
    rcases Bool.or_eq_true_iff.1 ‹_› with q | q <;> rw [lowCat_sound w S (beq_iff_eq.1 q)] <;> simp
  · split at e <;> cases e
    have q := Bool.and_eq_true_iff.1 ‹_›
    rw [lowCat_sound w S (beq_iff_eq.1 q.1), lowCat_sound w S (beq_iff_eq.1 q.2)]; rfl
theorem settle_sound {low : ℕ → Option Bool} (hl : ∀ j b, low j = some b → (σ j).toNat.testBit 0 = b) : ∀ l, catNat σ (l.map (settle low)) = catNat σ l
  | [] => rfl
  | x :: r => by
    rw [List.map, catNat, catNat, settle_sound hl r]
    unfold settle
    split <;> [skip; rfl]
    split <;> [skip; rfl]
    have := hl _ _ ‹_›
    rename_i b _
    cases b <;> simp_all [Atom.eval, Nat.testBit_zero]

theorem valuesBut_sound (h : Covers s σ) {low : ℕ → Option Bool} (hl : ∀ j b, low j = some b → (σ j).toNat.testBit 0 = b) {z : List ℕ} (hz : ∀ j ∈ z, σ j ≠ 0) {x i l}
    (e : valuesBut low z s x = some l) (S : x.Sat F σ i) : σ i ∈ l := by
  unfold valuesBut at e
  split at e
  · exact values_sound (F := F) h e (show σ i = catEval σ _ by rw [catEval, settle_sound hl]; exact S)
  · split at e <;> [skip; exact values_sound h e S]
    cases e; rw [show σ i = _ from S]
    have : ¬ σ _ = 0#64 := hz _ (List.contains_iff_mem.1 ‹_›)
    simp [Isa.Op.eval, W.ofBool, Atom.eval, this]
  · split at e <;> [skip; exact values_sound h e S]
    rw [show σ i = _ from S]
    have : ¬ σ _ = 0#64 := hz _ (List.contains_iff_mem.1 ‹_›)
    simpa [Isa.Op.eval, Atom.eval, this] using atom_sound h e
  · exact values_sound h e S
theorem foldBut_sound {low : ℕ → Option Bool} (hl : ∀ j b, low j = some b → (σ j).toNat.testBit 0 = b) {z : List ℕ} (hz : ∀ j ∈ z, σ j ≠ 0) : ∀ (l : List Stmt) (s : Array Few), l.all (·.width == 1) → Covers s σ → Sat F σ s.size l →
    Covers (l.foldl (fun s x => s ++ Array.replicate x.width (valuesBut low z s x)) s) σ
  | [], _, _, h, _ => h
  | x :: r, s, w, h, S => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at w
    refine foldBut_sound hl hz r _ w.2 (fun i l e => ?_) (by simpa using S.2)
    simp only [w.1] at e
    rcases lt_trichotomy i s.size with c | rfl | c
    · exact h i l (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt c, c] using e)
    · exact valuesBut_sound h hl hz (by simpa using e) S.1
    · simp [Array.getD, show ¬ i < s.size + 1 by omega] at e

theorem differences_sound {g : Fn} {apart x} (h : ∀ a ∈ apart, (x.getD a.1 0 &&& a.2.1) >>> a.2.2.2 ≠ a.2.2.1) : ∀ j ∈ differences g apart, g.nodes none'.fn x j ≠ 0 := fun j m => by
  obtain ⟨y, -, e⟩ := List.mem_filterMap.1 m
  split at e <;> [skip; cases e]
  split at e <;> cases e
  obtain ⟨a, ha, q⟩ := List.any_eq_true.1 ‹_›
  simp only [Bool.and_eq_true, decide_eq_true_eq] at q
  have e := Word.sameFn_sound (F := none') (fun _ _ h => by simp at h) q.2 x
  have v : (apartFn a).eval none' x = [((x.getD a.1 0 &&& a.2.1) >>> a.2.2.2) ^^^ a.2.2.1] := by
    obtain ⟨i, m, v, n⟩ := a; have := q.1.1.2; have hn := q.1.2; simp only at this hn
    have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
    have : (apartFn (i, m, v, n)).eval none' x = [Isa.Op.shr.eval (x.getD i 0 &&& m) (.ofNat 64 n) 0 ^^^ v] := by interval_cases i <;> rfl
    rw [this, Isa.Op.eval, e, if_pos hn]
  rw [v] at e
  simp only [Fn.eval, List.map, Atom.eval, List.cons.injEq, and_true] at e
  exact fun z => h a ha (BitVec.xor_eq_zero_iff.1 (e.symm.trans z))

theorem Other.sound {c : Other} {π h x} (k : c.ok π h = true) (on : On π (h.eval none' x)) : c.Holds x ((h.eval none' x).drop π.length) := fun hx ha => by
  simp only [Other.ok, Bool.and_eq_true, Option.any_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true (l := _ )] at k
  obtain ⟨g, e, ⟨wf, w⟩, k⟩ := k
  rw [← fixAll_sound e hx] at on ⊢
  have Z := differences_sound (g := g) ha
  have C := foldBut_sound (F := none') (fun _ _ => lowBit_sound (List.all_eq_true.2 w) (g.nodes_sat none' x wf)) Z g.body (Array.replicate g.nIn none) (List.all_eq_true.2 w) (fun i l e => by simp [Array.getD] at e) (by simpa using g.nodes_sat none' x wf)
  rcases k with ⟨z, m, q⟩ | ⟨k, l', el', q'⟩
  · have b := on (z.1.eval (g.nodes none'.fn x), z.2) (by rw [Fn.eval, List.zip_map_left]; exact List.mem_map.2 ⟨z, m, rfl⟩)
    rcases q with ⟨l, el, q⟩ | ⟨f, j, hj, e⟩
    · have a := q _ (atom_sound C el)
      cases t : z.2 <;> simp_all
    · rw [beq_iff_eq.1 e] at b
      have := b.1 (Z j hj)
      simp_all
  · obtain ⟨a', ea', el'⟩ := Option.bind_eq_some_iff.1 el'
    have p' := q' _ (atom_sound C el')
    refine ⟨fun safe => ?_, by simpa [Fn.eval, ea'] using p'⟩
    obtain ⟨l, el, q⟩ := k.resolve_left (by simp [safe])
    obtain ⟨a, ea, el⟩ := Option.bind_eq_some_iff.1 el
    have p := q _ (atom_sound C el)
    simpa [Fn.eval, ea] using p

theorem leaves_sound {P u} (x : List W) : ∀ {n π l}, leaves P u n π = some l → l ≠ [] ∧ (∀ y ∈ l, π <+: y.1 ∧ pathFn (pathEnv P Text.rules [] u y.1) u 1000000 = some y.2) ∧
    ((∀ y ∈ l, On π (y.2.eval none' x)) → ∃ y ∈ l, On y.1 (y.2.eval none' x))
  | 0, _, _, e => by cases e
  | n + 1, π, l, e => by
    unfold leaves at e
    split at e
    · cases e; simp_all
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, guard] at e
    obtain ⟨a, ea, b, eb, _, g, rfl⟩ := e
    split at g <;> [skip; cases g]
    clear g; rename_i g
    obtain ⟨a1, a2, a3⟩ := leaves_sound x ea
    obtain ⟨b1, b2, b3⟩ := leaves_sound x eb
    refine ⟨by simp [a1], fun y hy => (List.mem_append.1 hy).elim (fun m => ⟨(List.prefix_append ..).trans (a2 y m).1, (a2 y m).2⟩) fun m => ⟨(List.prefix_append ..).trans (b2 y m).1, (b2 y m).2⟩, fun on => ?_⟩
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at g
    generalize (a ++ b).headD default = h at g
    have more (t : Bool) (c : (h.2.outs.getD π.length (.c 0)).eval (h.2.nodes none'.fn x) ≠ 0 ↔ t = true) (y) (m : y ∈ a ++ b) : On (π ++ [t]) (y.2.eval none' x) := fun z hz => by
      have e := Word.sameFn_sound (F := none') (fun _ _ h => by simp at h) (g y m).2 x
      simp only [Fn.eval, List.map, List.cons.injEq, and_true] at e
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      simp only [List.length_zip, List.length_append, List.length_singleton, lt_min_iff] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi.2 with c' | rfl
      · exact on y m _ (List.mem_iff_getElem?.2 ⟨i, by simp [List.getElem?_zip_eq_some, hi.1, c', List.getElem_append_left c']⟩)
      · have l := (g y m).1
        simp only [List.getElem_zip, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, Fn.eval, List.getElem_map]
        rw [← c, ← show _ = (h.2.outs.getD π.length (.c 0)).eval (h.2.nodes none'.fn x) from e, List.getD_eq_getElem _ _ l]; rfl
    by_cases c : (h.2.outs.getD π.length (.c 0)).eval (h.2.nodes none'.fn x) ≠ 0
    · obtain ⟨y, m, o⟩ := a3 fun y m => more true (by simpa using c) y (List.mem_append_left _ m); exact ⟨y, List.mem_append_left _ m, o⟩
    · obtain ⟨y, m, o⟩ := b3 fun y m => more false (by simpa using c) y (List.mem_append_right _ m); exact ⟨y, List.mem_append_right _ m, o⟩

theorem acts {P u π h} {R : List W → List W → Prop} {X m args x} (e : pathFn (pathEnv P Text.rules [] u π) u 1000000 = some h) (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args x)
    (pw : (u.params.zip args).Pairwise (PairOk u)) (on : On π (h.eval none' x)) (r : R x ((h.eval none' x).drop π.length)) :
    Edge.Call P X u.name args m fun v m' => m'.size = m.size ∧ Frame m m' (Outside' u args) ∧ ∃ y, R x (y ++ if u.ret then [BitVec.ofNat 64 (v.nat.getD 0)] else []) ∧
      Sym.Ins m' u.objs (writtenVals u.params args).1 (writtenVals u.params args).2 y ∧ (if u.ret then ∃ w : W, v = .int w.toNat else v = .unset) :=
  (pathFn_sound (F := none') (fun _ _ => trivial) Text.rules_ok (by simp) e ld I pw on).mono fun _ _ ⟨a, b, y, ey, q⟩ => ⟨a, b, y, ey ▸ r, q⟩

theorem cases_sound {P u cases} (c : casesOk P u cases = true) : Acts P u fun x y => ∀ k ∈ cases, k.Holds x y := by
  simp only [casesOk, Option.any_eq_true, List.all_eq_true] at c
  obtain ⟨l, e, c⟩ := c
  intro X m args x ld I pw _
  obtain ⟨-, a, b⟩ := leaves_sound x e
  obtain ⟨y, hy, on⟩ := b fun _ _ _ h => by simp at h
  exact acts (R := fun x y => ∀ k ∈ cases, k.Holds x y) (a y hy).2 ld I pw on fun k hk => Case.sound (c y hy k hk) on

theorem sets_sound {P u cases} (c : setsOk P u cases = true) : Acts P u fun x y => ∀ k ∈ cases, k.Holds x y := by
  simp only [setsOk, Option.any_eq_true, List.all_eq_true] at c
  obtain ⟨l, e, c⟩ := c
  intro X m args x ld I pw _
  obtain ⟨-, a, b⟩ := leaves_sound x e
  obtain ⟨y, hy, on⟩ := b fun _ _ _ h => by simp at h
  exact acts (R := fun x y => ∀ k ∈ cases, k.Holds x y) (a y hy).2 ld I pw on fun k hk => Sets.sound (c y hy k hk) on

theorem equals_sound {P u g} (c : equals P u g = true) : Acts P u fun x y => y = g.eval none' x := by
  simp only [equals, Option.any_eq_true] at c
  obtain ⟨h, e, c⟩ := c
  intro X m args x ld I pw _
  exact acts (R := fun x y => y = g.eval none' x) e ld I pw (fun _ h => by simp at h) (Word.sameFn_sound (fun _ _ h => by simp at h) c x)

/-- On every path the results are as R says. -/
theorem acts_ways {P u more} (c : Walks P Text.rules [] u (fans 0 0 (fun _ => true) more)) {R : List W → List W → Prop}
    (h : ∀ w : Way, more w = true → ∀ x, On w.π (w.fn.eval none' x) → R x ((w.fn.eval none' x).drop w.π.length)) : Acts P u R := fun X m args x ld I pw _ => by
  obtain ⟨y, call, r⟩ := Text.fans_call (F := none') (Y := X) (fun _ _ => trivial) (by simp) c (R := R) (fun w k x o => h w k x fun z hz => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
    obtain ⟨p, q⟩ := List.getElem?_zip_eq_some.1 hi
    simpa [List.getD_eq_getElem?_getD, p] using o i _ q) m args x ld I pw
  exact call.mono fun _ _ ⟨a, b, y, ey, q⟩ => ⟨a, b, y, ey ▸ r, q⟩
/-- What is asked of each way is checked apart from the tree. -/
@[kernel_rule] theorem fans_rule {k first but more} {ws : List Way} {h} (a : ws.all more = true) (b : (fanned (ws.map fun w => (w, taint k w.base w.rev)) k first but (fun _ => true) h []).isSome = true) :
    fans k first but more ws h = true := by
  have e (h π) : fanned (ws.map fun w => (w, taint k w.base w.rev)) k first but more h π = fanned (ws.map fun w => (w, taint k w.base w.rev)) k first but (fun _ => true) h π := by
    induction h generalizing π with
    | leaf n =>
      simp only [fanned, List.getElem?_map]
      cases q : ws[n]? with
      | none => rfl
      | some w => simp [Option.filter, List.all_eq_true.1 a w (List.mem_of_getElem? q)]
    | fork i j s t p q => simp only [fanned, p, q]
  rwa [fans, e]
theorem cases_ways {P u} {cases : List Case} (c : Walks P Text.rules [] u (fans 0 0 (fun _ => true) fun w => cases.all (·.ok w.π w.fn))) : Acts P u fun x y => ∀ k ∈ cases, k.Holds x y :=
  acts_ways c fun _ k _ on q hq => Case.sound (List.all_eq_true.1 k q hq) on
theorem sets_ways {P u} {cases : List Sets} (c : Walks P Text.rules [] u (fans 0 0 (fun _ => true) fun w => cases.all (·.ok w.π w.fn))) : Acts P u fun x y => ∀ k ∈ cases, k.Holds x y :=
  acts_ways c fun _ k _ on q hq => Sets.sound (List.all_eq_true.1 k q hq) on
theorem others_ways {P u} {cases : List Other} (c : Walks P Text.rules [] u (fans 0 0 (fun _ => true) fun w => cases.all (·.ok w.π w.fn))) : Acts P u fun x y => ∀ k ∈ cases, k.Holds x y :=
  acts_ways c fun _ k _ on q hq => Other.sound (List.all_eq_true.1 k q hq) on
theorem equals_ways {P u g} (c : Walks P Text.rules [] u (fans 0 0 (fun _ => true) fun w => w.π.isEmpty && Word.sameFn .nil 0 w.fn g)) : Acts P u fun x y => y = g.eval none' x :=
  acts_ways c fun w k x _ => by
    rw [Bool.and_eq_true, List.isEmpty_iff] at k
    rw [k.1]; exact Word.sameFn_sound (fun _ _ h => by simp at h) k.2 x

end NistP.Small.Cpu
