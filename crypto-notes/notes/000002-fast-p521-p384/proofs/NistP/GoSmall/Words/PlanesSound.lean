import NistP.GoSmall.Check.WordsFill
import NistP.GoSmall.Words.Sides
/-! # The checks of `Check/WordsFill` are sound -/
namespace NistP.GoSmall.Words
open Isa Isa.Sym NistP.Word

def Bounded (σ : Nat → W) (t : Trie Nat) : Prop := ∀ i v, t.get i = some v → (σ i).toNat ≤ v

theorem Bounded.atom {σ t} (h : Bounded σ t) (a : Atom) : (a.eval σ).toNat ≤ bound t a := by
  cases a with
  | c v => exact Nat.le_refl _
  | n i =>
    simp only [bound, Atom.eval]
    cases e : t.get i with
    | none => exact (σ i).isLt.le
    | some v => exact h i v e

theorem Bounded.set {σ t i v} (h : Bounded σ t) (k : (σ i).toNat ≤ v) : Bounded σ (t.set i v) := fun j u e => by
  rw [Trie.get_set] at e
  split at e
  · cases e; subst j; exact k
  · exact h j u e

theorem bounds_sound {F σ} : ∀ l i t, Sat F σ i l → Bounded σ t → Bounded σ (bounds l i t)
  | [], _, _, _, h => h
  | s :: r, i, t, hs, h => by
    refine bounds_sound r _ _ hs.2 ?_
    have e := hs.1
    split
    · rename_i a len
      refine h.set ?_
      have := h.atom a
      simp only [Stmt.Sat, catEval, catNat, Nat.mul_zero, Nat.add_zero] at e
      rw [e, BitVec.toNat_ofNat]
      exact (Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans (by rw [Nat.shiftRight_one]; omega))
    · rename_i v a c
      split
      · refine h.set ?_
        have := h.atom a
        rw [show σ i = W.ofBool (decide (v.toNat < (a.eval σ).toNat)) from e, decide_eq_false (by omega)]; rfl
      · exact h
    · rename_i a b c
      split
      · rename_i z
        refine h.set ?_
        have ha := h.atom a; have hb := h.atom b
        simp only [Stmt.Sat, Op.eval] at e
        rw [e, BitVec.toNat_or, show (a.eval σ).toNat = 0 by omega, show (b.eval σ).toNat = 0 by omega]; rfl
      · exact h
    · exact h

theorem noFault_sound {f first k most} (c : noFault f first k most = true) (F : Calls) {x : List W}
    (hx : ∀ j, j < k → (x.getD (first + j) 0).toNat ≤ most) : (f.eval F x).headD 0 = 0 := by
  simp only [noFault, Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨w, le⟩, c⟩ := c
  split at c
  case h_2 => cases c
  rename_i a e
  have start : ∀ l : List Nat, (∀ j ∈ l, j < k) → Bounded (f.nodes F.fn x) (l.foldr (fun j t => t.set (first + j) most) .nil) := fun l => by
    induction l with
    | nil => exact fun _ _ _ e => by simp at e
    | cons j l ih => exact fun h => (ih fun i hi => h i (by simp [hi])).set (by
        have := h j (by simp)
        rw [f.nodes_in F x _ (by omega)]; exact hx j this)
  have := (bounds_sound _ _ _ (f.nodes_sat F x w) (start _ fun j hj => List.mem_range.1 hj)).atom a
  rw [Fn.eval, e]
  exact BitVec.eq_of_toNat_eq (by simp only [beq_iff_eq] at c; show (a.eval _).toNat = 0; omega)

theorem move_eval (ρ σ a) : (move ρ a).eval σ = a.eval (σ ∘ ρ) := by cases a <;> rfl

theorem sat_move {F σ ρ n} (h : ∀ i, n ≤ i → ρ i = ρ n + (i - n)) : ∀ l i, n ≤ i → Sat F σ (ρ i) (l.map (moveStmt ρ)) → Sat F (σ ∘ ρ) i l
  | [], _, _, _ => trivial
  | s :: r, i, hi, ⟨a, b⟩ => by
    have next : ∀ j, ρ (i + j) = ρ i + j := fun j => by rw [h i hi, h _ (by omega)]; omega
    refine ⟨?_, sat_move h r _ (by omega) (by rw [next]; cases s <;> exact b)⟩
    cases s with
    | op => simpa [moveStmt, Stmt.Sat, move_eval] using a
    | cat l =>
      have : ∀ l : List Slice, catNat σ (l.map fun s => ⟨move ρ s.src, s.lo, s.len⟩) = catNat (σ ∘ ρ) l := fun l => by
        induction l with
        | nil => rfl
        | cons s l ih => simp only [List.map_cons, catNat, move_eval, ih]
      simpa [moveStmt, Stmt.Sat, catEval, this] using a
    | sel x l =>
      have : ∀ j, ((l.map (move ρ)).getD j (.c 0)).eval σ = (l.getD j (.c 0)).eval (σ ∘ ρ) := fun j => by
        rw [← move_eval, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[j]? <;> rfl
      simp only [moveStmt, Stmt.Sat, move_eval, this] at a; exact a
    | app f l k => intro j hj; simpa [next, Function.comp_def, move_eval] using a j hj
    | assert => trivial

/-- A function without calls. -/
theorem eval_flat {f : Fn} (h : callsBelow 0 f.body = true) (F G : Calls) (x : List W) : f.eval F x = f.eval G x := by
  have : ∀ (l : List Stmt) v, callsBelow 0 l = true → l.foldl (Stmt.exec F.fn) v = l.foldl (Stmt.exec G.fn) v := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons s l ih =>
      intro v c
      simp only [callsBelow, List.all_cons, Bool.and_eq_true] at c
      rw [List.foldl_cons, List.foldl_cons, ih _ c.2]
      cases s <;> first | rfl | simp at c
  simp only [Fn.eval, Fn.nodes, this _ _ h]

theorem sat_sels {F σ} {f : Nat → Stmt} (h : ∀ j, (f j).width = 1) : ∀ (k s b : Nat), Sat F σ b ((List.range' s k).map f) → ∀ j, j < k → (f (s + j)).Sat F σ (b + j)
  | _ + 1, _, _, c, 0, _ => c.1
  | k + 1, s, b, c, j + 1, hj => by
    have := sat_sels h k (s + 1) (b + 1) (by simpa [h] using c.2) j (by omega)
    rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1] at this

theorem pickFn_eval {id l n} (c : n ≤ 2 ^ 15) (F : Calls) {x : List W} (hx : Digit l n x) (hl : ∀ y, (F.fn id y).length = l) :
    let d := (x.getD (2 * l * n) 0).toNat
    let e := x.drop (2 * l * (d / 2))
    (pickFn id l n).eval F x = e.take l ++ F.fn id ((e.drop l).take l ++ [if d % 2 = 1 then -1 else 0]) := by
  obtain ⟨len, hd⟩ := hx
  intro d e
  have wd : ∀ (f : Nat → Stmt) (l : List Nat), (∀ j, (f j).width = 1) → widths (l.map f) = l.length := fun f l h => by
    induction l <;> simp_all [widths, Nat.add_comm]
  have w : wfBody (2 * l * n + 1) (pickFn id l n).body = true := by
    have a : ∀ (s : List Nat) (b : Nat) (r : List Stmt), 2 * l * n + 1 < b → (∀ j ∈ s, j < 2 * l) → wfBody (b + s.length) r = true →
        wfBody b (s.map (fun j => .sel (.n (2 * l * n + 1)) ((List.range n).map fun i => .n (2 * l * i + j))) ++ r) = true := fun s => by
      induction s with
      | nil => exact fun _ _ _ _ h => h
      | cons j s ih =>
        intro b r hb hs h
        simp only [List.map_cons, List.cons_append, wfBody, Stmt.width, Bool.and_eq_true]
        refine ⟨?_, ih _ _ (by omega) (fun i hi => hs i (by simp [hi])) (by rw [Nat.add_assoc, Nat.add_comm 1]; exact h)⟩
        have := hs j (by simp)
        simp only [Stmt.atoms, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true, List.mem_range, Function.comp, Atom.lt, decide_eq_true_eq]
        exact ⟨hb, fun i hi => by have : 2 * l * (i + 1) ≤ 2 * l * n := Nat.mul_le_mul_left _ hi; rw [Nat.mul_succ] at this; omega⟩
    simp only [pickFn, List.append_assoc, List.cons_append, List.nil_append, wfBody, Stmt.width, Bool.and_eq_true]
    refine ⟨by simp [Stmt.atoms, Atom.lt], by simp [Stmt.atoms, Atom.lt]; try omega, by simp [Stmt.atoms, Atom.lt], a _ _ _ (by omega) (by simp) ?_⟩
    simp [wfBody, Stmt.atoms, Atom.lt]; constructor <;> intros <;> omega
  have s := (pickFn id l n).nodes_sat F x w
  have i1 := (pickFn id l n).nodes_in F x
  rw [Fn.eval]
  generalize (pickFn id l n).nodes F.fn x = σ at *
  simp only [pickFn, List.append_assoc, List.cons_append, List.nil_append, Sat, Stmt.width, sat_append] at s i1
  rw [wd _ _ fun _ => rfl, List.length_range] at s
  obtain ⟨s1, s2, s3, s4, s5, -⟩ := s
  have hk := i1 (2 * l * n) (by omega)
  have index : (σ (2 * l * n + 1)).toNat = d / 2 := by
    simp only [Stmt.Sat, catEval, catNat, Atom.eval, hk] at s1
    rw [s1, BitVec.toNat_ofNat, Nat.shiftRight_one]; show (d / 2 % _ + _) % _ = _; change d < _ at hd; omega
  have mask : σ (2 * l * n + 3) = if d % 2 = 1 then -1 else 0 := by
    simp only [Stmt.Sat, catEval, catNat, Atom.eval, hk, Op.eval] at s2 s3
    rw [s3, s2]; show 0 - BitVec.ofNat 64 (d % 2 ^ 1 + _) = _
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]
  have top : 2 * l * (d / 2) + 2 * l ≤ 2 * l * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by change d < _ at hd; omega)
  have part : ∀ o, o + l ≤ 2 * l → ((List.range l).map fun j => Atom.n (2 * l * n + 4 + o + j)).map (·.eval σ) = (e.drop o).take l := fun o ho => by
    apply List.ext_getElem (by simp [e]; omega)
    intro i h1 h2
    have hi : i < l := by simpa using h1
    have := sat_sels (fun _ => rfl) (2 * l) 0 _ (by rw [← List.range_eq_range']; exact s4) (o + i) (by omega)
    simp only [Stmt.Sat, Atom.eval, index, Nat.zero_add] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by change d < _ at hd; omega)] at this
    simp only [List.getElem_map, List.getElem_range, Atom.eval, Nat.add_assoc (2 * l * n + 4)]
    rw [show 2 * l * n + 4 = 2 * l * n + 1 + 1 + 1 + 1 from rfl, this, Option.map_some, Option.getD_some]
    dsimp only
    rw [i1 _ (by omega)]
    simp [e, List.getElem?_eq_getElem (show 2 * l * (d / 2) + (o + i) < x.length by omega), Nat.add_assoc]
  simp only [pickFn, List.map_append]
  congr 1
  · exact part 0 (by omega)
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have := s5 i (by simpa using h1)
  rw [List.map_append, part l (by omega), List.getD_eq_getElem?_getD] at this
  simp only [List.map_cons, List.map_nil, Atom.eval, mask] at this
  rw [List.getElem?_eq_getElem h2] at this
  simpa [Atom.eval] using this

theorem picks_sound {g id l n t} (c : picks g id l n t = true) (F : Calls) {x : List W} (hx : Digit l n x)
    (hl : ∀ y, (F.fn id y).length = l) (ht : Inlines F t := by exact NistP.Word.Inlines.nil _) :
    let d := (x.getD (2 * l * n) 0).toNat
    let e := x.drop (2 * l * (d / 2))
    g.eval F x = e.take l ++ F.fn id ((e.drop l).take l ++ [if d % 2 = 1 then -1 else 0]) := by
  simp only [picks, Bool.and_eq_true, decide_eq_true_eq] at c
  intro d e
  rw [sameFn_sound ht c.2]
  exact pickFn_eval c.1 F hx hl

def Seen.Holds (place : Nat → Nat → Nat) (σ : Nat → W) (i : W) (x : W) : Seen → Prop
  | .less c => x = i - c
  | .zero v => x = 0 ↔ i = v
  | .bit v => x = if i = v then 1 else 0
  | .mask v => x = if i = v then -1 else 0
  | .part j s => x = if s.testBit i.toNat then σ (place i.toNat j) else 0

section
variable {k : Nat} {place : Nat → Nat → Nat} {column : Nat → Nat} {F : Calls} {σ : Nat → W}
def Sees (place : Nat → Nat → Nat) (σ : Nat → W) (k : Nat) (t : Trie Seen) : Prop := ∀ i s, t.get i = some s → s.Holds place σ (σ k) (σ i)

theorem Sees.at {t a s} (h : Sees place σ k t) (e : seenAt k t a = some s) : s.Holds place σ (σ k) (a.eval σ) := by
  cases a with
  | c => cases e
  | n i =>
    simp only [seenAt] at e
    split at e
    · cases e; subst i; simp [Seen.Holds, Atom.eval]
    · exact h i s e

theorem xor_zero (a b : W) : a ^^^ b = 0 ↔ a = b := BitVec.xor_eq_zero_iff
theorem borrow_one (a : W) : W.ofBool (decide (a.toNat % 2 ^ 64 < (1 : W).toNat % 2 ^ 64 + (0 : W).toNat % 2)) = if a = 0 then 1 else 0 := by
  simp only [W.ofBool, decide_eq_true_eq]; exact if_congr (by constructor <;> intro <;> bv_omega) rfl rfl

theorem seenOf_sound {t s x i} (h : Sees place σ k t) (e : seenOf k place column t s = some x) (c : s.Sat F σ i) : x.Holds place σ (σ k) (σ i) := by
  unfold seenOf at e
  split at e <;> (try split at e) <;> (try split at e) <;> cases e <;> simp only [Stmt.Sat, Op.eval] at c <;> rw [Seen.Holds, c]
  · have := h.at ‹_›; rw [Seen.Holds] at this; rw [this]; split <;> simp [Atom.eval]
  · have := h.at ‹_›; rw [Seen.Holds] at this; rw [this]; simp only [Atom.eval]; bv_omega
  · have := h.at ‹_›; rw [Seen.Holds] at this; rw [this]; exact (xor_zero _ _).trans (by simp only [Atom.eval]; constructor <;> intro <;> bv_omega)
  · have := h.at ‹_›; rw [Seen.Holds] at this; rw [this]; exact (borrow_one _).trans (if_congr (by constructor <;> intro <;> bv_omega) rfl rfl)
  · have := h.at ‹_›; rw [Seen.Holds] at this; exact (borrow_one _).trans (if_congr this rfl rfl)
  · rename_i p
    have := h.at ‹_›; rw [Seen.Holds] at this; rw [this, Nat.testBit_two_pow]
    by_cases q : σ k = ‹W›
    · simp only [q, p.2, Atom.eval, if_true, decide_true]; exact BitVec.and_allOnes
    · rw [if_neg q, if_neg (by simpa using fun e => q (BitVec.eq_of_toNat_eq e.symm))]; simp
  · subst_vars
    rename_i p q
    have a := h.at p; have b := h.at q; rw [Seen.Holds] at a b; rw [a, b, Nat.testBit_or]
    cases Nat.testBit _ _ <;> cases Nat.testBit _ _ <;> simp

theorem seens_sound : ∀ l i t, Sat F σ i l → Sees place σ k t → Sees place σ k (seens k place column l i t)
  | [], _, _, _, h => h
  | s :: r, i, t, hs, h => by
    refine seens_sound r _ _ hs.2 ?_
    split
    · rename_i e
      intro j y c
      rw [Trie.get_set] at c
      split at c
      · cases c; subst j; exact seenOf_sound h e hs.1
      · exact h j y c
    · exact h
end

theorem scans_sound {g k n l place column} (c : scans g k n l place column = true) (F : Calls) {t : List W} {i : W} (ht : t.length = k) (hi : i.toNat < n)
    (hp : ∀ j, j < l → place i.toNat j < k) : g.eval F (t ++ [i]) = ((List.range l).map (place i.toNat)).map (t.getD · 0) := by
  simp only [scans, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at c
  obtain ⟨⟨⟨hn, w⟩, hl⟩, c⟩ := c
  have s := seens_sound (k := k) (place := place) (column := column) _ _ .nil (g.nodes_sat F (t ++ [i]) w) fun _ _ e => by simp at e
  have i1 := g.nodes_in F (t ++ [i])
  rw [Fn.eval]
  generalize g.nodes F.fn (t ++ [i]) = σ at *
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  have hj : j < g.outs.length := by simpa using h1
  have c := c (g.outs[j], j) (List.mem_zipIdx_iff_getElem?.2 (by simp [hj]))
  split at c
  case h_2 => cases c
  rename_i j' b e
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  have := s.at e
  have hk : σ k = i := by rw [i1 k (by omega), ← ht]; simp
  have bit : b.testBit i.toNat = true := by have := congrArg (·.testBit i.toNat) c.2; simpa [Nat.testBit_mod_two_pow, hi] using this
  have hp := hp j (hl ▸ hj)
  rw [Seen.Holds, hk, if_pos bit, c.1, i1 _ (by omega)] at this
  simpa [List.getElem?_append_left (ht ▸ hp)] using this

end NistP.GoSmall.Words
