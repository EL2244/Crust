import NistP.Cores.Glue.Check
import NistP.Arith.NetSound
import NistP.Arith.DoubleTheory
import NistP.Word.OutlineSound
/-! # Soundness of `Glue.check` -/
set_option linter.unusedSectionVars false

namespace NistP.Arith.Glue
open Isa Isa.Sym NistP.Word
open NistP.Arith.Net hiding subLin isLin areLin Agree need learn learnWords learnSums learnRels learnRels_ok learnDvds learnDvds_ok run check St Inv need_sound learn_sound learnWords_ok learnSums_ok run_sound check_sound subLin_val isLin_val areLin_val

/-- The result is the alternative chosen by bits `lo .. lo+len-1` of the first argument. -/
def Pick {m : Nat} (lo len : Nat) (a b : List (ZMod m)) : Prop :=
  b = [a.tail.getD (((a.headD 0).val >>> lo) % 2 ^ len) 0]

/-- The relations of the stages, and of selections. -/
def withPick {m : Nat} (R : Nat → List (ZMod m) → List (ZMod m) → Prop) (id : Nat) : List (ZMod m) → List (ZMod m) → Prop :=
  if id < 2 ^ 20 then R id else Pick ((id - 2 ^ 20) / 128) ((id - 2 ^ 20) % 128)

theorem withPick_pick {m R lo len} (h : len < 128) : withPick (m := m) R (pickId lo len) = Pick lo len := by
  unfold withPick pickId
  have a : (2 ^ 20 + 128 * lo + len - 2 ^ 20) / 128 = lo := by omega
  have b : (2 ^ 20 + 128 * lo + len - 2 ^ 20) % 128 = len := by omega
  rw [ite_eq_right (by omega), a, b]

def Src.fn (F : Calls) : Src → List W → List W
  | .call f => F.fn f
  | .part h => h.eval F

/-- The numbers from `vbase` on name views of words as doubles. -/
def Views (σ : Nat → W) : Prop := vext σ = σ

theorem views_vext (σ : Nat → W) : Views (vext σ) := by
  funext n
  have : n % vbase < vbase := Nat.mod_lt _ (by decide)
  by_cases h : n < vbase <;> simp [vext, h, this]

theorem Views.ge {σ : Nat → W} (h : Views σ) {n : Nat} (hn : vbase ≤ n) : σ n = f2i (n / vbase - 1) (σ (n % vbase)) := by
  rw [← vext_ge (Nat.not_lt.2 hn), h]

theorem Views.list {σ : Nat → W} (hv : Views σ) (l : List Atom) (i : Nat) (a : Atom) (h : listAt l i = some a) :
    a.eval σ = vword (l.map (·.eval σ)) i := by rw [listAt_eval h, hv]

theorem atom_vext (σ : Nat → W) {a : Atom} {k : Nat} (h : a.lt k = true) (hk : k ≤ vbase) : a.eval (vext σ) = a.eval σ := by
  cases a with
  | c v => rfl
  | n n => simp only [Atom.lt, decide_eq_true_eq] at h; exact vext_lt (by omega)

theorem le_lastNode : ∀ (l : List Stmt) (i : Nat), i ≤ lastNode i l
  | [], _ => le_refl _
  | s :: r, i => le_trans (Nat.le_add_right _ _) (le_lastNode r (i + s.width))

theorem cat_congr {σ τ : Nat → W} : ∀ {l : List Slice}, (∀ s ∈ l, s.src.eval σ = s.src.eval τ) → catNat σ l = catNat τ l
  | [], _ => rfl
  | s :: r, h => by
    simp only [catNat]
    rw [h s (by simp), cat_congr fun t ht => h t (by simp [ht])]

theorem sat_vext (F : Calls) (σ : Nat → W) : ∀ (l : List Stmt) (i : Nat), wfBody i l = true → lastNode i l ≤ vbase →
    Sat F σ i l → Sat F (vext σ) i l
  | [], _, _, _, h => h
  | s :: r, i, hw, he, h => by
    simp only [wfBody, Bool.and_eq_true, List.all_eq_true] at hw
    have hi : i + s.width ≤ vbase := le_trans (le_lastNode r _) he
    have ha : ∀ a ∈ s.atoms, a.eval (vext σ) = a.eval σ := fun a h => atom_vext σ (hw.1 a h) (by omega)
    have hn : ∀ j, j < s.width → vext σ (i + j) = σ (i + j) := fun j hj => vext_lt (by omega)
    refine ⟨?_, sat_vext F σ r _ hw.2 he h.2⟩
    have h := h.1
    cases s with
    | op o a b c =>
      simp only [Stmt.Sat] at h ⊢
      rw [ha a (by simp [Stmt.atoms]), ha b (by simp [Stmt.atoms]), ha c (by simp [Stmt.atoms]), ← h]
      exact hn 0 (by simp [Stmt.width])
    | cat l =>
      simp only [Stmt.Sat, catEval] at h ⊢
      rw [cat_congr (τ := σ) fun t ht => ha _ (List.mem_map_of_mem ht), ← h]
      exact hn 0 (by simp [Stmt.width])
    | sel x alts =>
      simp only [Stmt.Sat] at h ⊢
      rw [ha x (by simp [Stmt.atoms])]
      have : (alts.getD (x.eval σ).toNat (.c 0)).eval (vext σ) = (alts.getD (x.eval σ).toNat (.c 0)).eval σ := by
        rw [List.getD_eq_getElem?_getD]
        cases e : alts[(x.eval σ).toNat]? with
        | none => rfl
        | some a => exact ha a (by simp [Stmt.atoms, List.mem_of_getElem? e])
      rw [this, ← h]
      exact hn 0 (by simp [Stmt.width])
    | app f args k =>
      simp only [Stmt.Sat] at h ⊢
      intro j hj
      rw [List.map_congr_left (g := (·.eval σ)) ha, ← h j hj]
      exact hn j hj
    | assert a => trivial

variable {σ : Nat → W} [hv : Fact (Views σ)]

structure Form.Is (σ : Nat → W) (f : Form) (w : W) : Prop where
  cong : (2 ^ 64 : Int) ∣ f.a.val σ - w.toNat
  lo : f.r.lo ≤ f.a.val σ
  hi : f.a.val σ ≤ f.r.hi

def FormsOk (σ : Nat → W) (t : Trie Form) : Prop := ∀ k f, t.get k = some f → f.Is σ (σ k)

structure Inv (F : Calls) (σ : Nat → W) (s : St) : Prop where
  sat : Sat F σ s.cur s.body
  form : FormsOk σ s.form
  idx : ∀ k x, s.idx.get k = some x → (σ k).toNat = x.val σ
  rev : ∀ k x, s.rev.get k = some x → (σ x.2).toNat = x.1.val σ
  sel : ∀ k i lo fs, s.sel.get k = some (i, lo, fs) → ∃ a, fs[i.val σ]? = some a ∧ dec lo (σ k) = a.val σ
  sums : ∀ e ∈ s.sums, e.2.lo ≤ e.1.val σ ∧ e.1.val σ ≤ e.2.hi
  dvds : ∀ e ∈ s.dvds, e.2 ∣ e.1.val σ
  rels : ∀ e ∈ s.rels, e.2.lo ≤ e.1.val σ ∧ e.1.val σ ≤ e.2.hi
  lt : ∀ i b, s.vars.get i = some b → i < s.nV

theorem NF.addMul_val (a : NF) (c : Int) (b : NF) : (NF.addMul a c b).val σ = a.val σ + c * b.val σ := by
  simp only [NF.addMul, NF.val, addTerms_val]; ring

def Agree {m : Nat} (σ : Nat → W) (vars : Trie NF) (v : Nat → ZMod m) : Prop :=
  ∀ i b, vars.get i = some b → v i = (b.val σ : Int)

/-- The elements known before are kept. -/
def Keeps (s s' : St) : Prop := ∀ i b, s.vars.get i = some b → s'.vars.get i = some b

theorem Agree.of {m : Nat} {s s' : St} {v : Nat → ZMod m} (h : Agree σ s'.vars v) (k : Keeps s s') : Agree σ s.vars v :=
  fun i b hb => h i b (k i b hb)

theorem setList_keeps {t : Trie NF} {n : Nat} (h : ∀ i b, t.get i = some b → i < n) (l : List NF) :
    (∀ i b, t.get i = some b → (t.setList n l).get i = some b) ∧
    ∀ i b, (t.setList n l).get i = some b → i < n + l.length := by
  refine ⟨fun i b hb => ?_, fun i b hb => ?_⟩
  · have := h i b hb
    rw [Trie.get_setList, ite_eq_right (by omega), hb]
  · rw [Trie.get_setList] at hb
    split at hb
    · omega
    · have := h i b hb; omega

theorem Agree.new {m : Nat} {t : Trie NF} {n : Nat} {l : List NF} {v : Nat → ZMod m} (h : Agree σ (t.setList n l) v) :
    (List.range' n l.length).map v = (l.map (·.val σ)).map Int.cast := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul]
  exact h _ _ (by rw [Trie.get_setList, ite_eq_left (by omega)]; simp [h1])

theorem subLin_val {m : Nat} {vars} {v : Nat → ZMod m} (hv : Agree σ vars v) : ∀ {l a d}, subLin vars l a = some d →
    ((d.val σ : Int) : ZMod m) = (a.val σ : Int) - linSum v l
  | [], a, d, h => by cases h; simp [linSum]
  | (i, c) :: r, a, d, h => by
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    rw [subLin_val hv h, linSum, hv i b hb, NF.addMul_val]; push_cast; ring

theorem isLin_val {m : Nat} {vars} {v : Nat → ZMod m} (hv : Agree σ vars v) {a l} (h : isLin m vars a l = true) :
    ((a.val σ : Int) : ZMod m) = l.eval v := by
  unfold isLin at h
  split at h
  · cases h
  · rename_i d hd
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have e := subLin_val hv hd
    have hc : ((d.c : Int) : ZMod m) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero h.1)
    simp only [NF.val, addTerms_val, termsVal] at e ⊢
    push_cast at e ⊢
    rw [terms_zero h.2, hc] at e
    rw [Lin.eval]; linear_combination -e

theorem areLin_val {m : Nat} {vars} {v : Nat → ZMod m} (hv : Agree σ vars v) : ∀ {a : List NF} {l : List Lin},
    areLin m vars a l = true → (a.map (·.val σ)).map (Int.cast : Int → ZMod m) = l.map (·.eval v)
  | [], [], _ => rfl
  | a :: r, l :: s, h => by
    simp only [areLin, Bool.and_eq_true] at h
    simp only [List.map_cons, isLin_val hv h.1, areLin_val hv h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem atom_is {k r} (h : dec r.lo (σ k) ≤ r.hi) : (Form.atom k r).Is σ (σ k) := by
  have e : (Form.atom k r).a.val σ = dec r.lo (σ k) := by simp [Form.atom, NF.val, termsVal]
  refine ⟨?_, ?_, ?_⟩ <;> rw [e]
  · unfold dec; omega
  · exact le_dec _ _
  · exact h

theorem const_val (c : Int) : (Form.const c).a.val σ = c := by simp [Form.const, NF.val, termsVal]

theorem const_is {c : Int} {w : W} (h : (2 ^ 64 : Int) ∣ c - w.toNat) : (Form.const c).Is σ w :=
  ⟨by rwa [const_val], by rw [const_val]; exact le_refl _, by rw [const_val]; exact le_refl _⟩

theorem addMul_rng {x y : Form} {c : Int} (h1 : x.r.lo ≤ x.a.val σ) (h2 : x.a.val σ ≤ x.r.hi)
    (h3 : y.r.lo ≤ y.a.val σ) (h4 : y.a.val σ ≤ y.r.hi) :
    (x.addMul c y).r.lo ≤ (x.addMul c y).a.val σ ∧ (x.addMul c y).a.val σ ≤ (x.addMul c y).r.hi := by
  simp only [Form.addMul, NF.addMul_val]
  split <;> constructor <;> nlinarith

theorem addMul_is {x y : Form} {c : Int} {a b w : W} (hx : x.Is σ a) (hy : y.Is σ b)
    (h : (2 ^ 64 : Int) ∣ a.toNat + c * b.toNat - w.toNat) : (x.addMul c y).Is σ w := by
  refine ⟨?_, (addMul_rng hx.lo hx.hi hy.lo hy.hi).1, (addMul_rng hx.lo hx.hi hy.lo hy.hi).2⟩
  have := (hx.cong.add (hy.cong.mul_left c)).add h
  simp only [Form.addMul, NF.addMul_val]
  convert this using 1; ring

theorem formOf_is {t} (ht : FormsOk σ t) : ∀ a : Atom, (formOf t a).Is σ (a.eval σ)
  | .c v => const_is (by
      have := v.isLt
      simp only [Atom.eval, BitVec.toInt_eq_toNat_cond]; split <;> omega)
  | .n k => by
    show Form.Is σ ((t.get k).getD (.atom k Rng.full)) (σ k)
    cases h : t.get k with
    | none => exact atom_is (r := Rng.full) (by have := (σ k).isLt; simp only [Rng.full, dec]; omega)
    | some f => exact ht k f h

theorem view_val {t lo a f} (ht : FormsOk σ t) (h : view t lo a = some f) :
    f.a.val σ = dec lo (a.eval σ) ∧ f.r.lo ≤ f.a.val σ ∧ f.a.val σ ≤ f.r.hi := by
  cases a with
  | c v => cases h; rw [const_val]; exact ⟨rfl, le_refl _, le_refl _⟩
  | n k =>
    simp only [view] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨a, b, c⟩ := formOf_is ht (.n k)
      refine ⟨?_, b, c⟩
      unfold dec; omega
    · cases h

theorem int_at {at' : List Atom} {rs : Ranges} {j : Nat} {a : Atom} (h : listAt at' j = some a) :
    rs.int (at'.map (·.eval σ)) j = dec (rs.get j).lo (a.eval σ) := by
  rw [Ranges.int, hv.out.list at' j a h]

theorem viewAt_val {t at' rs j f} (ht : FormsOk σ t) (h : viewAt t at' rs j = some f) :
    f.a.val σ = rs.int (at'.map (·.eval σ)) j ∧ f.r.lo ≤ f.a.val σ ∧ f.a.val σ ≤ f.r.hi := by
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  rw [int_at ha]; exact view_val ht h

theorem le_highest : ∀ (l : List Form) (x : Int), x ≤ highest l x ∧ ∀ f ∈ l, f.r.hi ≤ highest l x
  | [], x => by simp [highest]
  | g :: r, x => by
    have := le_highest r (max x g.r.hi)
    refine ⟨(le_max_left _ _).trans this.1, fun f hf => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · exact (le_max_right _ _).trans this.1
    · exact this.2 f hf

theorem feForm_val {t at' rs} (ht : FormsOk σ t) : ∀ {e : Fe} {f}, feForm t at' rs e = some f →
    f.a.val σ = e.val rs (at'.map (·.eval σ)) ∧ f.r.lo ≤ f.a.val σ ∧ f.a.val σ ≤ f.r.hi
  | [], f, h => by cases h; rw [const_val]; exact ⟨rfl, le_refl _, le_refl _⟩
  | (j, w) :: r, f, h => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨a1, a2, a3⟩ := viewAt_val ht hx
    obtain ⟨b1, b2, b3⟩ := feForm_val ht hg
    refine ⟨?_, addMul_rng b2 b3 a2 a3⟩
    simp only [Form.addMul, NF.addMul_val, Fe.val, a1, b1]; ring

theorem feForms_val {t at' rs} (ht : FormsOk σ t) : ∀ {e : List Fe} {l}, feForms t at' rs e = some l →
    l.map (·.val σ) = e.map (·.val rs (at'.map (·.eval σ)))
  | [], a, h => by cases h; rfl
  | e :: r, a, h => by
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [(feForm_val ht hx).1, feForms_val ht hg]

theorem terms_zero' : ∀ {l : List (Nat × Int × Int)}, l.all (·.2.2 == 0) = true → termsVal σ l = 0
  | [], _ => rfl
  | (k, lo, w) :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [termsVal, h.1, terms_zero' h.2]

theorem same_val {a b : NF} (h : NF.same a b = true) : a.val σ = b.val σ := by
  simp only [NF.same, Bool.and_eq_true, beq_iff_eq] at h
  have e := NF.addMul_val (σ := σ) (NF.addMul ⟨[], 0⟩ 1 a) (-1) b
  rw [NF.val, terms_zero' h.2, h.1, NF.addMul_val] at e
  simp only [NF.val, termsVal] at e ⊢; omega

theorem exprNF_val {t at' rs} (ht : FormsOk σ t) : ∀ {e : Expr} {a}, exprNF t at' rs e = some a →
    a.val σ = relVal (rs.int (at'.map (·.eval σ))) e := by
  intro e
  induction e with
  | var j =>
    intro a h; obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [(viewAt_val ht hx).1, relVal]
  | const c => intro a h; cases h; simp [NF.val, termsVal, relVal]
  | add a b iha ihb | sub a b iha ihb =>
    intro r h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [NF.addMul_val, relVal, iha hx, ihb hy]; ring
  | neg a iha | smul c a iha =>
    intro r h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [NF.addMul_val, relVal, iha hx]; simp [NF.val, termsVal]
  | mul a b | sq a => intro r h; cases h

theorem exprRE_val {t at' rs} (ht : FormsOk σ t) : ∀ {e : Expr} {a}, exprRE t at' rs e = some a →
    a.val σ = relVal (rs.int (at'.map (·.eval σ))) e := by
  intro e
  induction e with
  | var j =>
    intro a h; obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [RE.val, (viewAt_val ht hx).1, relVal]
  | const c => intro a h; cases h; simp [RE.val, NF.val, termsVal, relVal]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro r h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [RE.val, RE.scale, NF.val, termsVal, relVal, iha hx, ihb hy, sub_eq_add_neg]
  | neg a iha | smul c a iha | sq a iha =>
    intro r h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [RE.val, RE.scale, NF.val, termsVal, relVal, iha hx]

theorem learnRels_ok {t at' rs} (ht : FormsOk σ t) : ∀ {l : List (Expr × Rng)},
    (∀ e ∈ l, e.2.lo ≤ relVal (rs.int (at'.map (·.eval σ))) e.1 ∧ relVal (rs.int (at'.map (·.eval σ))) e.1 ≤ e.2.hi) →
    ∀ e ∈ learnRels t at' rs l, e.2.lo ≤ e.1.val σ ∧ e.1.val σ ≤ e.2.hi
  | [], _ => by simp [learnRels]
  | (e, r) :: l, h => by
    unfold learnRels
    have ih := learnRels_ok ht fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i a ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [exprRE_val ht ha]; exact h _ (List.mem_cons_self ..)
      · exact ih x hx
    · exact ih

theorem dvd_val {d : Int} {a : NF} (h : NF.dvd d a = true) : d ∣ a.val σ := by
  simp only [NF.dvd, Bool.and_eq_true, beq_iff_eq] at h
  refine Int.dvd_add ?_ (Int.dvd_of_emod_eq_zero h.1)
  have : ∀ l : List (Nat × Int × Int), l.all (·.2.2 % d == 0) = true → d ∣ termsVal σ l := by
    intro l
    induction l with
    | nil => intro _; exact Int.dvd_zero _
    | cons t r ih =>
      intro e
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at e
      exact Int.dvd_add ((Int.dvd_of_emod_eq_zero e.1).mul_right _) (ih e.2)
  exact this _ h.2

theorem learnDvds_ok {t at' rs} (ht : FormsOk σ t) : ∀ {l : List (Expr × Int)},
    (∀ e ∈ l, e.2 ∣ relVal (rs.int (at'.map (·.eval σ))) e.1) → ∀ e ∈ learnDvds t at' rs l, e.2 ∣ e.1.val σ
  | [], _ => by simp [learnDvds]
  | (e, r) :: l, h => by
    unfold learnDvds
    have ih := learnDvds_ok ht fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i a ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [exprNF_val ht ha]; exact h _ (List.mem_cons_self ..)
      · exact ih x hx
    · exact ih

theorem need_sound {F} {m : Nat} {s d at' args} {v : Nat → ZMod m} (hs : Inv F σ s) (h : need m s d at' args = true) :
    d.InRange (at'.map (·.eval σ)) ∧ (Agree σ s.vars v → d.res m (at'.map (·.eval σ)) = args.map (·.eval v)) := by
  simp only [need, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hr⟩, hr'⟩, h3⟩ := h
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩, fun hv => ?_⟩
  · have := h1 e he
    split at this
    · rename_i f hf
      obtain ⟨a, _, c⟩ := viewAt_val hs.form hf
      rw [← a]; exact c.trans (by simpa using this)
    · cases this
  · have := h2 e he
    split at this
    · rename_i f hf
      obtain ⟨a, b, c⟩ := feForm_val hs.form hf
      rw [← a]
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
      rcases this with this | ⟨x, hx, ⟨h3, h4⟩, h5⟩
      · omega
      · have : x.2.lo ≤ x.1.val σ ∧ x.1.val σ ≤ x.2.hi := by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨le_refl _, le_refl _⟩
          · exact hs.sums x hx
        rw [same_val h3] at this; omega
    · cases this
  · have := hr e he
    split at this
    · rename_i a ha
      rw [← exprRE_val hs.form ha]
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      obtain ⟨x, hx, ⟨rfl, h4⟩, h5⟩ := this
      have := hs.rels x hx; omega
    · cases this
  · have := hr' e he
    split at this
    · rename_i a ha
      rw [← exprNF_val hs.form ha]
      have z : (⟨[], 0⟩ : NF).val σ = 0 := rfl
      simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with this | ⟨x, hx, h4, h5⟩
      · simpa [NF.addMul_val, z] using dvd_val (σ := σ) this
      · have := (dvd_val (σ := σ) h5).add ((Int.dvd_of_emod_eq_zero h4).trans (hs.dvds x hx))
        simpa [NF.addMul_val, z] using this
    · cases this
  · split at h3
    · rename_i l hl
      rw [Side.res, Side.vals, ← feForms_val hs.form hl]; exact areLin_val hv h3
    · cases h3

theorem FormsOk.set {t k f} (ht : FormsOk σ t) (h : Form.Is σ f (σ k)) : FormsOk σ (t.set k f) := fun j g hg => by
  rw [Trie.get_set] at hg
  split at hg
  · cases hg; subst_vars; exact h
  · exact ht j g hg

theorem learnWords_ok {at' : List Atom} {rs : Ranges} : ∀ {l : Ranges} {t}, FormsOk σ t →
    (∀ e ∈ l, rs.int (at'.map (·.eval σ)) e.1 ≤ (rs.get e.1).hi) → FormsOk σ (learnWords at' rs l t)
  | [], t, ht, _ => ht
  | (j, _) :: r, t, ht, h => by
    unfold learnWords
    have hr := fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i k hk
      have := h _ (List.mem_cons_self ..)
      rw [int_at hk] at this
      exact learnWords_ok (ht.set (atom_is this)) hr
    · exact learnWords_ok ht hr

theorem learnSums_ok {t at' rs} (ht : FormsOk σ t) : ∀ {l : List (Fe × Rng)},
    (∀ e ∈ l, e.2.lo ≤ e.1.val rs (at'.map (·.eval σ)) ∧ e.1.val rs (at'.map (·.eval σ)) ≤ e.2.hi) →
    ∀ e ∈ learnSums t at' rs l, e.2.lo ≤ e.1.val σ ∧ e.1.val σ ≤ e.2.hi
  | [], _ => by simp [learnSums]
  | (e, r) :: l, h => by
    unfold learnSums
    have ih := learnSums_ok ht fun e he => h e (List.mem_cons_of_mem _ he)
    split
    · rename_i a ha
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [(feForm_val ht ha).1]; exact h _ (List.mem_cons_self ..)
      · exact ih x hx
    · exact ih

theorem learn_sound {F s s' d at'} (hs : Inv F σ s) (hd : d.InRange (at'.map (·.eval σ))) (h : learn s d at' = some s') :
    Inv F σ s' ∧ Keeps s s' ∧
      ∃ l, s'.vars = s.vars.setList s.nV l ∧ l.map (·.val σ) = d.vals (at'.map (·.eval σ)) := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  have ht := learnWords_ok hs.form hd.1
  refine ⟨⟨hs.sat, ht, hs.idx, hs.rev, hs.sel, fun e he => ?_, fun e he => ?_, fun e he => ?_, (setList_keeps hs.lt l).2⟩, (setList_keeps hs.lt l).1, l, rfl,
    feForms_val ht hl⟩
  · rcases List.mem_append.1 he with he | he
    · exact learnSums_ok ht hd.2.1 e he
    · exact hs.sums e he
  · rcases List.mem_append.1 he with he | he
    · exact learnDvds_ok ht hd.2.2.2 e he
    · exact hs.dvds e he
  · rcases List.mem_append.1 he with he | he
    · exact learnRels_ok ht hd.2.2.1 e he
    · exact hs.rels e he

theorem isMask_val {t a k} (ht : FormsOk σ t) (h : isMask t a = some k) : a = .n k ∧
    ((σ k = 0 ∧ (formOf t a).a.val σ = 0) ∨ (σ k = BitVec.allOnes 64 ∧ (formOf t a).a.val σ = -1)) := by
  cases a with
  | c v => cases h
  | n j =>
    simp only [isMask] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨a, b, c⟩ := formOf_is ht (.n k)
      have := (σ k).isLt
      simp only [Atom.eval] at a
      refine ⟨rfl, ?_⟩
      by_cases e : (formOf t (.n k)).a.val σ = 0
      · exact .inl ⟨BitVec.eq_of_toNat_eq (by show _ = 0; omega), e⟩
      · exact .inr ⟨BitVec.eq_of_toNat_eq (by show _ = 2 ^ 64 - 1; omega), by omega⟩
    · cases h

theorem idxOf_val {F s x i n} (hs : Inv F σ s) (h : idxOf s x = some (i, n)) :
    (x.eval σ).toNat = i.val σ ∧ i.val σ < n := by
  cases x with
  | c v => cases h
  | n k =>
    simp only [idxOf] at h
    split at h
    · rename_i y hy
      split at h <;> cases h
      · rename_i hc
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hc.1
        obtain ⟨e0, hm⟩ := isMask_val hs.form hj
        cases e0
        refine ⟨(hs.idx k _ hy).trans ?_, Nat.mod_lt _ Nat.two_pos⟩
        have ones : ∀ l, l < 64 → ((2 ^ 64 - 1) >>> l) % 2 ^ 1 = 1 := by decide
        simp only [Idx.val, hc.2.1]
        rcases hm with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
        · simp
        · exact (ones _ hc.2.2).trans (ones 0 (by decide)).symm
      · exact ⟨hs.idx k _ hy, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    · obtain ⟨f, hf, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      obtain ⟨a, _, c⟩ := view_val hs.form hf
      have := (σ k).isLt
      simp only [Atom.eval, dec, Idx.val, Nat.shiftRight_zero] at *
      omega

/-- What a change of the knowledge about nodes leaves alone. -/
def Same (s s' : St) : Prop := s'.cur = s.cur ∧ s'.nV = s.nV ∧ s'.vars = s.vars

theorem choose_sound {F s i fs} (hs : Inv F σ s) (h : ∃ f, fs[i.val σ]? = some f ∧ f.Is σ (σ s.cur)) :
    Inv F σ (choose s i fs) ∧ Same s (choose s i fs) := by
  unfold choose
  simp only
  split
  · rename_i hc
    obtain ⟨f, hf, a, b, c⟩ := h
    have hm := List.mem_of_getElem? hf
    have := List.all_eq_true.1 hc f hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    have e : dec (lowest fs) (σ s.cur) = f.a.val σ := by unfold dec; omega
    refine ⟨⟨hs.sat, hs.form.set (atom_is ?_), hs.idx, hs.rev, fun k j lo gs hk => ?_, hs.sums, hs.dvds, hs.rels, hs.lt⟩, rfl, rfl, rfl⟩
    · exact (e ▸ c).trans ((le_highest fs _).2 f hm)
    · simp only [Trie.get_set] at hk
      split at hk
      · cases hk; subst_vars; exact ⟨f.a, by simp [hf], e⟩
      · exact hs.sel k j lo gs hk
  · exact ⟨hs, rfl, rfl, rfl⟩

theorem put_sound {F s f} (hs : Inv F σ s) (h : Form.Is σ f (σ s.cur)) : Inv F σ (s.put f) ∧ Same s (s.put f) :=
  ⟨⟨hs.sat, hs.form.set h, hs.idx, hs.rev, hs.sel, hs.sums, hs.dvds, hs.rels, hs.lt⟩, rfl, rfl, rfl⟩

theorem noteSel_sound {F s x alts} (hs : Inv F σ s)
    (h : ∀ a, alts[(x.eval σ).toNat]? = some a → σ s.cur = a.eval σ) :
    Inv F σ (noteSel s x alts) ∧ Same s (noteSel s x alts) := by
  unfold noteSel
  split
  · rename_i i hi
    obtain ⟨e, hn⟩ := idxOf_val hs hi
    split
    · rename_i a r
      refine put_sound hs ?_
      rw [h a (by rw [e, show i.val σ = 0 by omega]; rfl)]
      exact formOf_is hs.form _
    · exact ⟨hs, rfl, rfl, rfl⟩
  · rename_i i n _ hi
    obtain ⟨e, hn⟩ := idxOf_val hs hi
    split
    · rename_i hl
      have h1 : i.val σ < alts.length := by omega
      refine choose_sound hs ⟨formOf s.form alts[i.val σ], by simp [hn, h1], ?_⟩
      rw [h alts[i.val σ] (by rw [e]; exact List.getElem?_eq_getElem h1)]
      exact formOf_is hs.form _
    · exact ⟨hs, rfl, rfl, rfl⟩
  · exact ⟨hs, rfl, rfl, rfl⟩

theorem tern_bit (i : Nat) (a b c : W) (j : Nat) (hj : j < 64) : (Op.eval (.tern i) a b c)[j] = tbit i a[j] b[j] c[j] := by
  have t : ∀ (k : Nat) (m : W), (ternBit i k m)[j] = (i.testBit k && m[j]) := by
    intro k m; unfold ternBit; split <;> simp_all
  simp only [Op.eval, BitVec.getElem_or, t, BitVec.getElem_and, BitVec.getElem_not, tbit]
  cases a[j] <;> cases b[j] <;> cases c[j] <;> simp

theorem always_eq {g h} (e : always g h = true) (y z : Bool) : g y z = h y z := by
  simp only [always, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at e
  cases y <;> cases z <;> simp [e]

theorem not_is {f : Form} {y : W} (h : f.Is σ y) : f.not.Is σ (~~~y) :=
  addMul_is (a := BitVec.allOnes 64) (const_is (by decide)) h (by
    have := y.isLt
    have e : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := rfl
    rw [BitVec.toNat_not, e]; omega)

theorem bitwise_is {g fy fz f} {y z w : W} (hy : Form.Is σ fy y) (hz : Form.Is σ fz z) (h : bitwise g fy fz = some f)
    (hw : ∀ j (hj : j < 64), w[j] = g y[j] z[j]) : f.Is σ w := by
  have key : ∀ {t} (u : W), always g t = true → (∀ j (hj : j < 64), u[j] = t y[j] z[j]) → w = u := fun u e hu => by
    ext j hj; rw [hw j hj, always_eq e, hu j hj]
  unfold bitwise at h
  split at h
  · cases h; rw [key 0 ‹_› (by simp)]; exact const_is (by decide)
  split at h
  · cases h; rw [key (BitVec.allOnes 64) ‹_› (fun j hj => BitVec.getElem_allOnes j hj)]; exact const_is (by decide)
  split at h
  · cases h; rw [key y ‹_› (by simp)]; exact hy
  split at h
  · cases h; rw [key z ‹_› (by simp)]; exact hz
  split at h
  · cases h; rw [key (~~~y) ‹_› (by simp)]; exact not_is hy
  split at h
  · cases h; rw [key (~~~z) ‹_› (by simp)]; exact not_is hz
  · cases h

theorem byMask_sound {F s a g y z s'} (hs : Inv F σ s) (h : (isMask s.form a).bind (byMask s · g y z) = some s')
    (hw : ∀ j (hj : j < 64), (σ s.cur)[j] = g (a.eval σ)[j] (y.eval σ)[j] (z.eval σ)[j]) : Inv F σ s' ∧ Same s s' := by
  obtain ⟨k, hk, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f, hf, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f', hf', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, hm⟩ := isMask_val hs.form hk
  refine choose_sound hs ?_
  rcases hm with ⟨e, _⟩ | ⟨e, _⟩
  · refine ⟨f, by simp [Idx.val, e], bitwise_is (formOf_is hs.form y) (formOf_is hs.form z) hf fun j hj => ?_⟩
    rw [hw j hj]; simp [Atom.eval, e]
  · refine ⟨f', by simp [Idx.val, e], bitwise_is (formOf_is hs.form y) (formOf_is hs.form z) hf' fun j hj => ?_⟩
    rw [hw j hj, show (Atom.n k).eval σ = BitVec.allOnes 64 from e, BitVec.getElem_allOnes]

theorem noteTern_sound {F s imm a b c} (hs : Inv F σ s)
    (hw : ∀ j (hj : j < 64), (σ s.cur)[j] = tbit imm (a.eval σ)[j] (b.eval σ)[j] (c.eval σ)[j]) :
    Inv F σ (noteTern s imm a b c) ∧ Same s (noteTern s imm a b c) := by
  unfold noteTern
  split
  · exact byMask_sound hs ‹_› hw
  split
  · rename_i h; exact byMask_sound hs h hw
  cases h : (isMask s.form c).bind (byMask s · (fun m y z => tbit imm y z m) a b) with
  | none => exact ⟨hs, rfl, rfl, rfl⟩
  | some s' => exact byMask_sound hs h hw

theorem zero_is : (Form.const 0).Is σ 0 := const_is (by simp)

theorem small_eq {f : Form} {w : W} {n : Nat} (h : f.Is σ w) (hn : n ≤ 64) (h0 : 0 ≤ f.r.lo) (h1 : f.r.hi < 2 ^ n) :
    w.toNat < 2 ^ n := by
  obtain ⟨a, b, c⟩ := h
  have : (2 : Int) ^ n ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) hn
  have := w.isLt
  have e : (w.toNat : Int) < 2 ^ n := by omega
  exact_mod_cast e

theorem noteShift_sound {F s x y} (hs : Inv F σ s) (h : σ s.cur = catEval σ [x, y]) :
    Inv F σ (noteShift s x y) ∧ Same s (noteShift s x y) := by
  unfold noteShift
  simp only
  split
  · rename_i hc
    obtain ⟨hx, hy, hc⟩ := hc
    have hf := formOf_is hs.form y.src
    refine put_sound hs (addMul_is zero_is hf ?_)
    have hb := fun (c : y.len ≤ 64 ∧ _ ∧ _) => small_eq hf c.1 c.2.1 c.2.2
    rw [h]
    simp only [catEval, catNat, hx, hy, show (Atom.c 0).eval σ = 0 from rfl, BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.mul_zero, Nat.add_zero]
    generalize (y.src.eval σ).toNat = b at *
    have key : (2 ^ x.len * b) % 2 ^ 64 = (2 ^ x.len * (b % 2 ^ y.len)) % 2 ^ 64 := by
      rcases hc with hc | hc
      · rw [← hc, Nat.pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
      · rw [Nat.mod_eq_of_lt (hb hc)]
    have z : (0 : W).toNat = 0 := rfl
    rw [z, Nat.zero_shiftRight, Nat.zero_mod, Nat.zero_add, ← key]
    have : (2 : Int) ^ x.len * b = ((2 ^ x.len * b : Nat) : Int) := by push_cast; rfl
    rw [this]
    omega
  · split
    · exact ⟨hs, rfl, rfl, rfl⟩
    rename_i k hk
    split
    · rename_i i j hr
      split
      · rename_i hc
        refine put_sound hs (addMul_is zero_is (formOf_is hs.form (.n j)) ?_)
        have e := hs.rev k _ hr
        simp only [hc.2, Idx.val] at e
        rw [h]
        simp only [catEval, catNat, hc.1, hk, show (Atom.c 0).eval σ = 0 from rfl, show ∀ q, (Atom.n q).eval σ = σ q from fun _ => rfl,
          BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero, ← e]
        have z : (0 : W).toNat = 0 := rfl
        rw [z, Nat.zero_shiftRight, Nat.zero_mod, Nat.zero_add]
        have : (2 : Int) ^ x.len * (σ j).toNat = ((2 ^ x.len * (σ j).toNat : Nat) : Int) := by push_cast; rfl
        rw [this]
        omega
      · exact ⟨hs, rfl, rfl, rfl⟩
    · exact ⟨hs, rfl, rfl, rfl⟩

theorem noteSlice_sound {F s x} (hs : Inv F σ s) (h : σ s.cur = catEval σ [x]) :
    Inv F σ (noteSlice s x) ∧ Same s (noteSlice s x) := by
  unfold noteSlice
  split
  · exact ⟨hs, rfl, rfl, rfl⟩
  rename_i k hk
  simp only
  split
  · exact ⟨hs, rfl, rfl, rfl⟩
  rename_i hl
  have hp : 2 ^ x.len ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm := Nat.mod_lt ((σ k).toNat >>> x.lo) (Nat.two_pow_pos x.len)
  have e : (σ s.cur).toNat = ((σ k).toNat >>> x.lo) % 2 ^ x.len := by
    rw [h]; simp only [catEval, catNat, hk, Atom.eval, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  have hs' : Inv F σ { s with idx := s.idx.set s.cur ⟨k, x.lo, x.len⟩, rev := s.rev.set k (⟨k, x.lo, x.len⟩, s.cur) } :=
    ⟨hs.sat, hs.form, fun j y hy => by
      simp only [Trie.get_set] at hy
      split at hy
      · cases hy; subst_vars; exact e
      · exact hs.idx j y hy, fun j y hy => by
      simp only [Trie.get_set] at hy
      split at hy
      · cases hy; exact e
      · exact hs.rev j y hy, hs.sel, hs.sums, hs.dvds, hs.rels, hs.lt⟩
  split
  · rename_i hc
    have hf := formOf_is hs.form (.n k)
    have := small_eq hf (by omega) hc.2.1 hc.2.2
    refine put_sound hs' ?_
    have : σ s.cur = σ k := BitVec.eq_of_toNat_eq (by
      rw [e, hc.1, Nat.shiftRight_zero]; exact Nat.mod_eq_of_lt this)
    rw [this]; exact hf
  split
  · rename_i hc
    have := small_eq (formOf_is hs.form (.n k)) hc.1 hc.2.1 hc.2.2
    refine put_sound hs (const_is ?_)
    rw [e, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (show (σ k).toNat < _ from this)]; simp
  · refine put_sound hs' (atom_is ?_)
    have : (((2 ^ x.len : Nat)) : Int) = 2 ^ x.len := by push_cast; rfl
    simp only [dec]; omega

theorem sval_eq {f : Form} {x : W} {w : Nat} (h : f.Is σ x)
    (hc : 0 < w ∧ w ≤ 64 ∧ -(2 ^ (w - 1) : Int) ≤ f.r.lo ∧ f.r.hi < 2 ^ (w - 1)) : x.sval w = f.a.val σ := by
  obtain ⟨a, b, c⟩ := h
  obtain ⟨h0, h1, h2, h3⟩ := hc
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 h3
  have d : (2 : Int) ^ (u + 1) ∣ f.a.val σ - x.toNat := (pow_dvd_pow 2 h1).trans a
  have d2 : (2 : Int) ^ (u + 1) ∣ x.toNat - (x.toNat % 2 ^ (u + 1) : Nat) := by
    push_cast; exact Int.dvd_self_sub_emod
  obtain ⟨q, hq⟩ := d.add d2
  have hm := Nat.mod_lt x.toNat (Nat.two_pow_pos (u + 1))
  have hp : (0 : Int) < 2 ^ u := by positivity
  simp only [W.sval]
  generalize x.toNat % 2 ^ (u + 1) = r at *
  have e : ((2 ^ (u + 1) : Nat) : Int) = 2 * 2 ^ u := by push_cast; ring
  have hm' : (r : Int) < 2 * 2 ^ u := by rw [← e]; exact_mod_cast hm
  rw [pow_succ] at hq
  have q1 : q ≤ 0 := by by_contra hh; nlinarith
  have q2 : -1 ≤ q := by by_contra hh; nlinarith
  split
  · rename_i hs
    have : 2 * (r : Int) < 2 * 2 ^ u := by rw [← e]; exact_mod_cast hs
    have : q = 0 := by by_contra hh; have : q = -1 := by omega
                       subst this; omega
    subst this; omega
  · rename_i hs
    have : 2 * 2 ^ u ≤ 2 * (r : Int) := by rw [← e]; exact_mod_cast Nat.le_of_not_lt hs
    have : q = -1 := by by_contra hh; have : q = 0 := by omega
                        subst this; omega
    subst this; rw [e]; omega

theorem note_sound {F s t} (hs : Inv F σ s) (h : t.Sat F σ s.cur) : Inv F σ (note s t) ∧ Same s (note s t) := by
  unfold note
  split
  · refine put_sound hs (addMul_is (formOf_is hs.form _) (formOf_is hs.form _) ?_)
    rw [h]; simp only [Op.eval, BitVec.toNat_add]; omega
  · refine put_sound hs (addMul_is (formOf_is hs.form _) (formOf_is hs.form _) ?_)
    rename_i a b _
    have := (b.eval σ).isLt
    rw [h]; simp only [Op.eval, BitVec.toNat_sub]; omega
  · refine put_sound hs (addMul_is zero_is (formOf_is hs.form _) ?_)
    rename_i a v _
    rw [h]; simp only [Op.eval, BitVec.toNat_mul, show (Atom.c v).eval σ = v from rfl]
    have : (v.toNat : Int) * (a.eval σ).toNat = (((a.eval σ).toNat * v.toNat : Nat) : Int) := by push_cast; ring
    rw [this]
    have z : ((0 : W).toNat : Int) = 0 := rfl
    omega
  · rename_i w a _ _
    simp only
    split
    · rename_i hc
      have hf := formOf_is hs.form a
      refine put_sound hs ⟨?_, hf.lo, hf.hi⟩
      rw [h, Op.eval, sval_eq hf hc, BitVec.toNat_ofInt]
      omega
    · exact ⟨hs, rfl, rfl, rfl⟩
  · rename_i x a b
    refine noteSel_sound hs fun c hc => ?_
    rw [h]; simp only [Op.eval]
    split
    · rename_i e; rw [e] at hc; simp at hc; rw [hc]
    · rename_i e
      have : (x.eval σ).toNat ≠ 0 := fun z => e (BitVec.eq_of_toNat_eq z)
      rcases hx : (x.eval σ).toNat with _ | _ | n
      · exact absurd hx this
      · rw [hx] at hc; simp at hc; rw [hc]
      · rw [hx] at hc; simp at hc
  · exact noteTern_sound hs fun j hj => by rw [h, tern_bit]
  · refine noteTern_sound hs fun j hj => ?_
    rename_i a b _
    rw [h]; simp only [Op.eval, BitVec.getElem_and, show (Atom.c 0).eval σ = 0 from rfl]
    cases (a.eval σ)[j] <;> cases (b.eval σ)[j] <;> simp [tbit] <;> decide
  · refine noteTern_sound hs fun j hj => ?_
    rename_i a b _
    rw [h]; simp only [Op.eval, BitVec.getElem_xor, show (Atom.c 0).eval σ = 0 from rfl]
    cases (a.eval σ)[j] <;> cases (b.eval σ)[j] <;> simp [tbit] <;> decide
  · refine noteSel_sound hs fun c hc => ?_
    rw [h, List.getD_eq_getElem?_getD, hc]; rfl
  · exact noteShift_sound hs h
  · exact noteSlice_sound hs h
  · exact ⟨hs, rfl, rfl, rfl⟩

theorem vAtom_eval {i a b} (hi : vbase ≤ i) (h : vAtom i a = some b) : b.eval σ = f2i (i / vbase - 1) (a.eval σ) := by
  have := hv.out.list [a] (i / vbase * vbase) b (by
    have e : i / vbase * vbase % vbase = 0 := Nat.mul_mod_left ..
    have e2 : i / vbase * vbase / vbase = i / vbase := Nat.mul_div_cancel _ (by decide)
    have e3 : ¬ i / vbase * vbase < vbase := by unfold vbase at *; omega
    rw [listAt, e, ← h]
    cases a <;> simp [vAtom, e2, e3, Nat.not_lt.2 hi])
  rw [this, vword, vext, ite_eq_right (by unfold vbase at *; omega), Nat.mul_div_cancel _ (by decide), Nat.mul_mod_left]
  rfl

theorem viewsOf_get {i : Nat} : ∀ {l as : List Atom}, viewsOf i l = some as → ∀ (j : Nat) b, as[j]? = some b →
    ∃ a, l[j]? = some a ∧ vAtom i a = some b
  | [], _, h, j, b, e => by cases h; simp at e
  | a :: r, _, h, j, b, e => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨as, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    cases j with
    | zero => cases e; exact ⟨a, rfl, hc⟩
    | succ j => exact viewsOf_get ha j b e

theorem selAt_sound {F s x alts} {w : W} (hs : Inv F σ s) (hi : vbase ≤ s.cur) (hw : σ s.cur = f2i (s.cur / vbase - 1) w)
    (h : ∀ a, alts[(x.eval σ).toNat]? = some a → w = a.eval σ) :
    Inv F σ (((viewsOf s.cur alts).map (noteSel s x)).getD s) ∧ Same s (((viewsOf s.cur alts).map (noteSel s x)).getD s) := by
  cases e : viewsOf s.cur alts with
  | none => exact ⟨hs, rfl, rfl, rfl⟩
  | some as =>
    refine noteSel_sound hs fun b hb => ?_
    obtain ⟨a, ha, hb⟩ := viewsOf_get e _ b hb
    rw [hw, vAtom_eval hi hb, h a ha]

omit hv in
theorem xor_top (w : W) : w ^^^ 0x8000000000000000 = w + 0x8000000000000000 := by
  apply BitVec.eq_of_toNat_eq
  have h1 := Nat.div_add_mod (w.toNat ^^^ 2 ^ 63) (2 ^ 63)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero, Nat.div_self (by decide)] at h1
  have := w.isLt
  have h2 : w.toNat / 2 ^ 63 = 0 ∨ w.toNat / 2 ^ 63 = 1 := by omega
  rw [BitVec.toNat_xor, BitVec.toNat_add]
  show w.toNat ^^^ 2 ^ 63 = (w.toNat + 2 ^ 63) % 2 ^ 64
  rcases h2 with h | h <;> rw [h] at h1 <;> simp only [Nat.zero_xor, Nat.xor_self] at h1 <;> omega

theorem view_isF {f : Form} {k : Nat} {w u : W} (h : f.Is σ u) (e : u = f2i k w) (c1 : -2 ^ 62 < f.r.lo) (c2 : f.r.hi < 2 ^ 62) :
    IsF k w (f.a.val σ) := by
  have l1 := h.lo
  have l2 := h.hi
  refine isF_of_f2i ?_ (by omega)
  rw [← e]
  apply BitVec.eq_of_toNat_eq
  have := h.cong
  have := u.isLt
  have := ofInt_toNat (f.a.val σ)
  omega

theorem firstView_is {t n} (ht : FormsOk σ t) (hn : n < vbase) : ∀ {l k f}, firstView t n l = some (k, f) →
    IsF k (σ n) (f.a.val σ) ∧ f.r.lo ≤ f.a.val σ ∧ f.a.val σ ≤ f.r.hi
  | [], _, _, h => by cases h
  | g :: r, k, f, h => by
    unfold firstView at h
    split at h
    · rename_i f' hf
      split at h
      · rename_i hc
        cases h
        have hi : vbase ≤ g * vbase + n := by have := Nat.mul_le_mul_right vbase hc.1; omega
        have a := ht _ _ hf
        refine ⟨view_isF a ?_ hc.2.1 hc.2.2, a.lo, a.hi⟩
        rw [hv.out.ge hi, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hn, Nat.add_comm,
          Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hn), Nat.div_eq_of_lt hn, Nat.zero_add]
      · exact firstView_is ht hn h
    · exact firstView_is ht hn h

theorem asDouble_is {F s a k f} (hs : Inv F σ s) (h : asDouble s a = some (k, f)) :
    IsF k (a.eval σ) (f.a.val σ) ∧ f.r.lo ≤ f.a.val σ ∧ f.a.val σ ≤ f.r.hi := by
  cases a with
  | c v =>
    simp only [asDouble] at h
    split at h
    · rename_i hc
      cases h
      rw [const_val]
      exact ⟨⟨hc.1, (Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hc.2)).symm⟩, le_refl _, le_refl _⟩
    · cases h
  | n n =>
    simp only [asDouble] at h
    split at h
    · rw [evalN]; exact firstView_is hs.form ‹_› h
    · cases h

theorem noteFma_sound {F s np nc v b c} {w : W} (hs : Inv F σ s) (hw : σ s.cur = f2i (s.cur / vbase - 1) w)
    (h : ∀ k X, F64.expo v ≠ 2047 → F64.expo (b.eval σ) ≠ 2047 → F64.expo (c.eval σ) ≠ 2047 →
      fmaVal np nc v (b.eval σ) (c.eval σ) = X * 2 ^ (k + 1074) → X.natAbs ≤ 2 ^ 53 → k ≤ 2040 → IsF k w X) :
    Inv F σ (noteFma s np nc v b c) ∧ Same s (noteFma s np nc v b c) := by
  unfold noteFma
  split
  · rename_i ka x kb y kc z hx hy hz
    simp only
    split
    · rename_i hc
      obtain ⟨-, c1, c2, c3, c4, c5⟩ := hc
      have ex : x.a.val σ = x.a.c := by
        simp only [asDouble] at hx
        split at hx
        · cases hx; rw [const_val]; rfl
        · cases hx
      obtain ⟨a1, -, -⟩ := asDouble_is hs hx
      obtain ⟨b1, b2, b3⟩ := asDouble_is hs hy
      obtain ⟨d1, d2, d3⟩ := asDouble_is hs hz
      generalize s.cur / vbase - 1 = k at *
      have z0 : (Form.const 0).a.val σ = 0 := const_val 0
      have r1 := addMul_rng (x := Form.const 0) (c := sgn np * x.a.c * 2 ^ (ka + kb - (k + 1074)))
        (by rw [z0]; exact le_refl _) (by rw [z0]; exact le_refl _) b2 b3
      have r2 := addMul_rng (c := sgn nc * 2 ^ (kc - k)) r1.1 r1.2 d2 d3
      generalize hf : ((Form.const 0).addMul (sgn np * x.a.c * 2 ^ (ka + kb - (k + 1074))) y).addMul
        (sgn nc * 2 ^ (kc - k)) z = f at *
      have ef : f.a.val σ = sgn np * x.a.c * 2 ^ (ka + kb - (k + 1074)) * y.a.val σ +
          sgn nc * 2 ^ (kc - k) * z.a.val σ := by
        rw [← hf]; simp only [Form.addMul, NF.addMul_val]; rw [z0]; ring
      have e1 : (2 : Int) ^ ka * 2 ^ kb = 2 ^ (ka + kb - (k + 1074)) * 2 ^ (k + 1074) := by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel c1]
      have e2 : (2 : Int) ^ kc * 2 ^ 1074 = 2 ^ (kc - k) * 2 ^ (k + 1074) := by
        rw [← pow_add, ← pow_add, ← Nat.add_assoc, Nat.sub_add_cancel c2]
      have r := h k (f.a.val σ) a1.1 b1.1 d1.1 (by
        have a2 : F64.val v = x.a.c * 2 ^ ka := ex ▸ a1.2
        rw [fmaVal, a2, b1.2, d1.2, ef]
        generalize (2 : Int) ^ (k + 1074) = t at *
        generalize (2 : Int) ^ 1074 = u at *
        cases np <;> cases nc <;> simp only [sgn, Bool.false_eq_true, ↓reduceIte]
        · linear_combination (x.a.c * y.a.val σ) * e1 + z.a.val σ * e2
        · linear_combination (x.a.c * y.a.val σ) * e1 - z.a.val σ * e2
        · linear_combination -(x.a.c * y.a.val σ) * e1 + z.a.val σ * e2
        · linear_combination -(x.a.c * y.a.val σ) * e1 - z.a.val σ * e2) (by omega) c3
      refine put_sound hs ⟨?_, r2.1, r2.2⟩
      rw [hw, r.f2i (by omega)]
      have := ofInt_toNat (f.a.val σ)
      omega
    · exact ⟨hs, rfl, rfl, rfl⟩
  · exact ⟨hs, rfl, rfl, rfl⟩

theorem noteAt_sound {F s t n} (hs : Inv F σ s) (hi : vbase ≤ s.cur) (hw : σ s.cur = f2i (s.cur / vbase - 1) (σ n))
    (h : t.Sat F σ n) : Inv F σ (noteAt s t) ∧ Same s (noteAt s t) := by
  unfold noteAt
  split
  · exact selAt_sound hs hi hw fun c hc => by rw [h, List.getD_eq_getElem?_getD, hc]; rfl
  · rename_i x a b
    refine selAt_sound hs hi hw fun c hc => ?_
    rw [h]; simp only [Op.eval]
    split
    · rename_i e; rw [e] at hc; simp at hc; rw [hc]
    · rename_i e
      have : (x.eval σ).toNat ≠ 0 := fun z => e (BitVec.eq_of_toNat_eq z)
      rcases hx : (x.eval σ).toNat with _ | _ | n
      · exact absurd hx this
      · rw [hx] at hc; simp at hc; rw [hc]
      · rw [hx] at hc; simp at hc
  · rename_i a v _
    split
    · rename_i b hb
      simp only
      split
      · rename_i hc
        obtain ⟨rfl, c1, c2⟩ := hc
        have hf := formOf_is hs.form b
        generalize formOf s.form b = f at *
        have l1 := hf.lo
        have l2 := hf.hi
        have e : f2i (s.cur / vbase - 1) (a.eval σ) = BitVec.ofInt 64 (f.a.val σ) := by
          rw [← vAtom_eval hi hb]
          apply BitVec.eq_of_toNat_eq
          have := hf.cong
          have := (b.eval σ).isLt
          have := ofInt_toNat (f.a.val σ)
          omega
        have e2 := (isF_of_f2i e (by omega)).flip.f2i (by omega)
        refine put_sound hs (addMul_is zero_is hf ?_)
        rw [hw, h]; simp only [Op.eval, show (Atom.c 0x8000000000000000).eval σ = 0x8000000000000000 from rfl]
        rw [xor_top, e2]
        have := hf.cong
        have := ofInt_toNat (-f.a.val σ)
        have z : ((0 : W).toNat : Int) = 0 := rfl
        omega
      · exact ⟨hs, rfl, rfl, rfl⟩
    · exact ⟨hs, rfl, rfl, rfl⟩
  · exact noteFma_sound hs hw fun k X a b c e x y => by rw [h]; exact fma_exact_le a b c e x y
  · refine noteFma_sound hs hw fun k X a b c e x y => ?_
    rw [h]
    exact fma_exact_le b a c (by rw [← e, fmaVal, fmaVal, mul_comm (F64.val _)]) x y
  · exact ⟨hs, rfl, rfl, rfl⟩

theorem noteViews_sound {F t} : ∀ (l : List Nat) {s}, Inv F σ s → t.Sat F σ s.cur →
    Inv F σ (noteViews t l s) ∧ Same s (noteViews t l s)
  | [], s, hs, _ => ⟨hs, rfl, rfl, rfl⟩
  | g :: r, s, hs, h => by
    unfold noteViews
    split
    · rename_i hc
      have hi : vbase ≤ g * vbase + s.cur := by have := Nat.mul_le_mul_right vbase hc.1; omega
      obtain ⟨a, b⟩ := noteAt_sound (F := F) (s := { s with cur := g * vbase + s.cur, body := [] }) (n := s.cur)
        ⟨trivial, hs.form, hs.idx, hs.rev, hs.sel, hs.sums, hs.dvds, hs.rels, hs.lt⟩ hi
        (by rw [hv.out.ge hi, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc.2]) h
      obtain ⟨c, d⟩ := noteViews_sound r (s := { noteAt { s with cur := g * vbase + s.cur, body := [] } t with cur := s.cur, body := s.body })
        ⟨hs.sat, a.form, a.idx, a.rev, a.sel, a.sums, a.dvds, a.rels, a.lt⟩ h
      exact ⟨c, d.1, d.2.1.trans b.2.1, d.2.2.trans b.2.2⟩
    · exact noteViews_sound r hs h

theorem walk_sound {F} : ∀ (n : Nat) {s}, Inv F σ s → Inv F σ (walk n s) ∧ (walk n s).vars = s.vars
  | 0, s, hs => ⟨hs, rfl⟩
  | n + 1, s, hs => by
    unfold walk
    split
    · exact ⟨hs, rfl⟩
    · rename_i t r hb
      have hsat := hs.sat
      rw [hb] at hsat
      have : Inv F σ (if (s.form.get s.cur).isSome then { note s t with form := s.form, idx := s.idx } else note s t) ∧
          Same s (if (s.form.get s.cur).isSome then { note s t with form := s.form, idx := s.idx } else note s t) := by
        obtain ⟨a, b⟩ := note_sound hs hsat.1
        split
        · exact ⟨⟨a.sat, hs.form, hs.idx, a.rev, a.sel, a.sums, a.dvds, a.rels, a.lt⟩, b⟩
        · exact ⟨a, b⟩
      generalize (if (s.form.get s.cur).isSome then { note s t with form := s.form, idx := s.idx } else note s t) = s1 at this ⊢
      obtain ⟨c, d⟩ := noteViews_sound (t := t) s.grids this.1 (this.2.1 ▸ hsat.1)
      obtain ⟨a, b⟩ := walk_sound n (s := { noteViews t s.grids s1 with cur := s.cur + t.width, body := r })
        ⟨hsat.2, c.form, c.idx, c.rev, c.sel, c.sums, c.dvds, c.rels, c.lt⟩
      exact ⟨a, b.trans (d.2.2.trans this.2.2.2)⟩

theorem gather_sound {F s x n} (hs : Inv F σ s) : ∀ {l a as}, gather s x n l = some (a, as) →
    as.length = n ∧ (l ≠ [] → x.val σ < n) ∧ (x.val σ < n → ∃ b, as[x.val σ]? = some b ∧ a.val σ = b.val σ)
  | [], a, as, h => by
    cases h
    exact ⟨by simp, by simp, fun hn => ⟨⟨[], 0⟩, by simp [hn], rfl⟩⟩
  | (k, w) :: r, a, as, h => by
    unfold gather at h
    split at h
    · rename_i i lo fs a' as' hk hr
      split at h
      · rename_i hc
        cases h
        obtain ⟨rfl, hl⟩ := hc
        obtain ⟨c, hc1, hc2⟩ := hs.sel k _ lo fs hk
        have hn : i.val σ < n := hl ▸ (List.getElem?_eq_some_iff.1 hc1).1
        obtain ⟨g1, _, g3⟩ := gather_sound hs hr
        obtain ⟨b, hb1, hb2⟩ := g3 hn
        have z : a'.c = 0 := by
          cases r with
          | nil => cases hr; rfl
          | cons y r =>
            unfold gather at hr
            split at hr
            · split at hr <;> cases hr; rfl
            · cases hr
        refine ⟨by simp [g1, hl], fun _ => hn, fun _ => ⟨NF.addMul b w c, by simp [List.getElem?_zipWith, hb1, hc1], ?_⟩⟩
        rw [NF.addMul_val, ← hb2, ← hc2]
        simp only [NF.val, termsVal, z]; ring
      · cases h
    · cases h

theorem stage_sound {F} {m : Nat} {s s' g f ins outs} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (hs : Inv F σ s) (h : stage m s g f ins outs = some s')
    (hm : g.i.InRange (ins.map (·.eval σ)) → g.o.InRange (outs.map (·.eval σ)) ∧
      R f.id (g.i.res m (ins.map (·.eval σ))) (g.o.res m (outs.map (·.eval σ)))) :
    Inv F σ s' ∧ Keeps s s' ∧ ∀ v, Agree σ s'.vars v → f.Holds (withPick R) v := by
  unfold stage at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨m1, m2⟩ := hm (need_sound (v := fun _ => 0) hs hc.1.1.2).1
    obtain ⟨a, kp, l, hl, hl2⟩ := learn_sound hs m1 h
    refine ⟨a, kp, fun v hv => ?_⟩
    have hv0 := hv.of kp
    rw [hl] at hv
    have hlen : l.length = g.o.elems.length := by simpa [Side.vals] using congrArg List.length hl2
    rw [FStep.Holds, withPick, ite_eq_left hc.1.1.1, ← (need_sound hs hc.1.1.2).2 hv0, hc.1.2, hc.2, ← hlen, hv.new, hl2]
    exact m2
  · cases h

theorem idxForm_val {F} {m : Nat} {s i a} (hs : Inv F σ s) (h : idxForm m s i = some a) :
    (((a.val σ : Int) : ZMod m).val >>> i.lo) % 2 ^ i.len = i.val σ := by
  unfold idxForm at h
  split at h
  · rename_i k hk
    split at h
    · rename_i hc; cases h
      obtain ⟨e0, hm⟩ := isMask_val hs.form hk
      cases e0
      have : Fact (1 < m) := ⟨hc.2.2⟩
      rw [NF.addMul_val, Idx.val, hc.1, hc.2.1]
      rcases hm with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> simp [NF.val, termsVal, ZMod.val_one]
    · cases h
  · obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      obtain ⟨v1, _, v3⟩ := view_val hs.form hg
      have hlt := (σ i.src).isLt
      have e1 : g.a.val σ = ((σ i.src).toNat : Int) := by rw [v1]; simp only [Atom.eval, dec]; omega
      rw [e1, Int.cast_natCast, ZMod.val_cast_of_lt (by omega)]; rfl
    · cases h

theorem step_sound {F} {m : Nat} {gs fn s s' c} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (hm : ∀ id g, gs[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id)) (hf : ∀ x t, Trie.get fn x = some t → Stmt.Sat F σ x t)
    (hs : Inv F σ s) (h : step m gs fn s c = some s') :
    Inv F σ s' ∧ Keeps s s' ∧ ∀ v, Agree σ s'.vars v → ∀ f, c.fact = some f → f.Holds (withPick R) v := by
  cases c with
  | walk n =>
    cases h
    exact ⟨(walk_sound n hs).1, fun i b e => (walk_sound n hs).2 ▸ e, fun v _ f e => by cases e⟩
  | call f =>
    simp only [step] at h
    split at h
    · rename_i c args k r g hb hg
      split at h
      · rename_i c' hc'
        split at h
        · rename_i hc
          obtain ⟨s1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have hsat := hs.sat
          rw [hb] at hsat
          obtain ⟨a, b, d⟩ := stage_sound (R := R) hs h1 fun hi => by
            have := hm _ g hg _ hi
            rw [hc', ← hc.1] at this
            have e := side_congr hc.2 (x := F.fn c (args.map (·.eval σ)))
              (y := ((List.range k).map fun j => Atom.n (s.cur + j)).map (·.eval σ)) (fun j hj => by
                simp [List.getD_eq_getElem?_getD, hj, Atom.eval, hsat.1 j hj]) m
            exact ⟨e.1 this.1, e.2 ▸ this.2⟩
          exact ⟨⟨hsat.2, a.form, a.idx, a.rev, a.sel, a.sums, a.dvds, a.rels, a.lt⟩, b, fun v hv f e => by cases e; exact d v hv⟩
        · cases h
      · cases h
    · cases h
  | part f p =>
    simp only [step] at h
    split at h
    · rename_i g hg
      split at h
      · rename_i h' hh
        split at h
        · rename_i hc
          obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
          have e : x.2.2.map (·.eval σ) = h'.eval F (x.2.1.map (·.eval σ)) := by
            unfold siteOf at hx
            split at hx
            · cases hx
            rename_i u hu
            have : u = h' := by simpa using List.mem_of_getElem? hu
            subst this
            dsimp only at hx
            rw [Bool.cond_eq_ite] at hx
            split at hx <;> cases hx
            have := u.eval_of_sat hc (occurs_sat hf _ _ _ ‹_›)
            simp only [List.map_map, Function.comp_def, ren_eval]
            exact this.symm
          obtain ⟨a, b, d⟩ := stage_sound (R := R) hs h fun hi => by
            have := hm _ g hg _ hi
            rw [hh, Src.fn, ← e] at this
            exact this
          exact ⟨a, b, fun v hv f e => by cases e; exact d v hv⟩
        · cases h
      · cases h
    · cases h
  | pick f nodes =>
    simp only [step] at h
    split at h
    · rename_i k w rest x alts hargs
      split at h
      · cases h
      rename_i i _ hk
      split at h
      · rename_i a as g hg hv
        split at h
        · rename_i hc
          cases h
          obtain ⟨c1, c2, c3, c4, c6, c7⟩ := hc
          have kp := setList_keeps hs.lt [a]
          refine ⟨⟨hs.sat, hs.form, hs.idx, hs.rev, hs.sel, hs.sums, hs.dvds, hs.rels, kp.2⟩, kp.1, fun v hv' f' e => ?_⟩
          cases e
          obtain ⟨g1, g2, g3⟩ := gather_sound hs hg
          obtain ⟨b, b1, b2⟩ := g3 (g2 (by simp))
          have hv0 : Agree σ s.vars v := fun i b e => hv' i b (kp.1 i b e)
          have hx := isLin_val hv0 c6
          have ha := areLin_val hv0 c7
          rw [FStep.Holds, c1, withPick_pick c2, hargs, c3, c4, Pick]
          have := hv'.new
          simp only [List.length_singleton] at this
          rw [this]
          simp only [List.map_cons, List.map_nil, List.tail_cons, List.headD_cons, ← hx, idxForm_val hs hv, ← ha, b2]
          simp [List.getD_eq_getElem?_getD, b1]
        · cases h
      · cases h
    · cases h

theorem run_sound {F} {m : Nat} {gs fn} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (hm : ∀ id g, gs[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id)) (hf : ∀ x t, Trie.get fn x = some t → Stmt.Sat F σ x t) :
    ∀ {cert s s'}, Inv F σ s → run m gs fn cert s = some s' →
      Inv F σ s' ∧ Keeps s s' ∧
        ∀ v, Agree σ s'.vars v → ∀ f ∈ cert.filterMap Cmd.fact, f.Holds (withPick R) v
  | [], s, s', hs, h => by cases h; exact ⟨hs, fun _ _ e => e, by simp⟩
  | c :: r, s, s', hs, h => by
    obtain ⟨s1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a1, b1, c1⟩ := step_sound hm hf hs h1
    obtain ⟨a2, b2, c2⟩ := run_sound hm hf a1 h
    refine ⟨a2, fun i b e => b2 i b (b1 i b e), fun v hv f hf' => ?_⟩
    obtain ⟨d, hd, e⟩ := List.mem_filterMap.1 hf'
    rcases List.mem_cons.1 hd with rfl | hd
    · exact c1 v (hv.of b2) f e
    · exact c2 v hv f (List.mem_filterMap.2 ⟨d, hd, e⟩)

omit hv in
/-- STATUS: a word function that passes `Glue.check` (calls and embedded parts that meet their relations on residues,
sums of limbs and selections between them) meets the relation that the listed steps define. -/
theorem check_sound {m : Nat} {gs i o fn cert res} {F : Calls} {R : Nat → List (ZMod m) → List (ZMod m) → Prop}
    (h : check m gs i o fn cert res = true)
    (hm : ∀ id g, gs[id]? = some g → Meets m g.i g.o (g.src.fn F) (R id)) :
    Meets m i o (fn.eval F) (Rel (withPick R) (cert.filterMap Cmd.fact) res) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, he⟩, ho⟩, hi⟩, h⟩ := h
  have he := of_decide_eq_true he
  split at h
  · rename_i s hs
    obtain ⟨s0, h0, hs⟩ := Option.bind_eq_some_iff.1 hs
    intro x hx
    have hsat := sat_vext F _ _ _ hw he (fn.nodes_sat F x hw)
    have : Fact (Views (vext (fn.nodes F.fn x))) := ⟨views_vext _⟩
    have hb := le_trans (le_lastNode _ _) he
    have hin := side_congr hi (x := x) (y := (ins fn).map (·.eval (vext (fn.nodes F.fn x)))) (fun j hj => by
      simp [ins, List.getD_eq_getElem?_getD, hj, Atom.eval, fn.nodes_in F x j hj, vext, show j < vbase by omega]) m
    have i0 : Inv F (vext (fn.nodes F.fn x)) ⟨fn.nIn, fn.body, .nil, .nil, .nil, .nil, [], [], [], .nil, 0, gridsOf gs i⟩ :=
      ⟨hsat, fun _ _ e => by simp at e, fun _ _ e => by simp at e, fun _ _ e => by simp at e,
        fun _ _ _ _ e => by simp at e, by simp, by simp, by simp,
        fun _ _ e => by simp at e⟩
    obtain ⟨i1, _, l, hl, hl2⟩ := learn_sound i0 (hin.1 hx) h0
    obtain ⟨i2, kp, hh⟩ := run_sound hm (stmtTrie_sat _ _ _ hsat fun _ _ e => by simp at e) i1 hs
    let v : Nat → ZMod m := fun k => (((s.vars.get k).getD default).val (vext (fn.nodes F.fn x)) : Int)
    have hv : Agree (vext (fn.nodes F.fn x)) s.vars v := fun k b hb => by simp [v, hb]
    obtain ⟨n1, n2⟩ := need_sound (v := v) i2 h
    rw [List.map_congr_left (g := (·.eval (fn.nodes F.fn x))) fun a h => atom_vext _ (List.all_eq_true.1 ho a h) (le_refl _)] at n1 n2
    refine ⟨n1, v, ?_, hh v hv, n2 hv⟩
    have hv0 := hv.of kp
    rw [hl] at hv0
    have hlen : l.length = i.elems.length := by simpa [Side.vals] using congrArg List.length hl2
    rw [Side.length_res, hin.2, Side.res, ← hl2, ← hv0.new, ← hlen, List.range_eq_range']
  · cases h

end NistP.Arith.Glue
