import Proof.Top.Check
/-! # The checker for trees is sound -/
namespace PQ.Top
open NistP.Edge Isa.Sym
open Spec.Keccak (little)

/-- The meaning of a scheme's terms: what they say of an atom, given all atoms. -/
structure Sem (N : Type) where
  below : N → Nat → Bool
  Sat : N → List Bytes → Bytes → Prop
  le : ∀ {n k k'}, k ≤ k' → below n k = true → below n k' = true
  mono : ∀ {n τ} ρ b, below n τ.length = true → (Sat n (τ ++ ρ) b ↔ Sat n τ b)

variable {N L : Type} (D : Sem N) {τ ρ σ : List Bytes}

def Cond.Holds (τ : List Bytes) : Cond N → Prop
  | .tt => True
  | .zero x => x.nat τ = 0
  | .same x y => x.bytes τ = y.bytes τ
  | .lt x y => x.nat τ < y.nat τ
  | .eq x y => x.nat τ = y.nat τ
  | .sat n => D.Sat n τ []
  | .not c => ¬c.Holds τ
  | .and c d => c.Holds τ ∧ d.Holds τ

def Node.below : Node N → Nat → Bool
  | .free, _ => true
  | .bin _ _ a b, k => a.below k && b.below k
  | .cast _ _ a, k => a.below k
  | .ext n, k => D.below n k

def Node.Sat (τ : List Bytes) (x : Bytes) : Node N → Prop
  | .free => True
  | .bin o t a b => ∃ r, o.eval t (a.nat τ) (b.nat τ) = some r ∧ x = word r
  | .cast s t a => x = word (t.pat (s.val (a.nat τ)))
  | .ext n => D.Sat n τ x

/-- The number is zero if and only if the condition holds; if the flag is set, it is 0 or 1. -/
def Zero (τ : List Bytes) (z : Cond N × Bool) (x : Nat) : Prop :=
  z.1.under D.below τ.length = true ∧ (x = 0 ↔ z.1.Holds D τ) ∧ (z.2 = true → x ≤ 1)

structure Entry.Ok (τ : List Bytes) (x : Bytes) (e : Entry N) : Prop where
  below : e.node.below D τ.length = true
  sat : e.node.Sat D τ x
  word : ∀ z, e.word = some z → x.length = 8 ∧ Zero D τ z (little x)

def Known (τ : List Bytes) (k : List (Cond N × Bool)) : Prop :=
  ∀ e ∈ k, e.1.under D.below τ.length = true ∧ (e.1.Holds D τ ↔ e.2 = true)

structure Inv (τ : List Bytes) (S : St N) : Prop where
  n : S.n = τ.length
  tab : ∀ a e, S.tab.get a = some e → a < τ.length ∧ e.Ok D τ (τ.getD a [])
  known : Known D τ S.known

variable {D}

theorem Cond.le {k k'} (h : k ≤ k') : ∀ {c : Cond N}, c.under D.below k = true → c.under D.below k' = true
  | .tt, _ => rfl
  | .zero _, b => Str.below_le h b
  | .same .., b | .lt .., b | .eq .., b => by
    simp only [under, Bool.and_eq_true] at b ⊢; exact ⟨Str.below_le h b.1, Str.below_le h b.2⟩
  | .sat _, b => D.le h b
  | .not c, b => le (c := c) h b
  | .and .., b => by simp only [under, Bool.and_eq_true] at b ⊢; exact ⟨le h b.1, le h b.2⟩

theorem Cond.mono (ρ) : ∀ {c : Cond N}, c.under D.below τ.length = true → (c.Holds D (τ ++ ρ) ↔ c.Holds D τ)
  | .tt, _ => .rfl
  | .zero _, b => by simp only [Holds, Str.nat_mono b]
  | .same .., b => by simp only [under, Bool.and_eq_true] at b; simp only [Holds, Str.bytes_mono b.1, Str.bytes_mono b.2]
  | .lt .., b | .eq .., b => by simp only [under, Bool.and_eq_true] at b; simp only [Holds, Str.nat_mono b.1, Str.nat_mono b.2]
  | .sat _, b => D.mono _ _ b
  | .not c, b => not_congr (mono (c := c) ρ b)
  | .and .., b => by simp only [under, Bool.and_eq_true] at b; exact and_congr (mono ρ b.1) (mono ρ b.2)

theorem Zero.mono {z : Cond N × Bool} {x} (h : Zero D τ z x) (ρ) : Zero D (τ ++ ρ) z x :=
  ⟨Cond.le (by simp) h.1, h.2.1.trans (Cond.mono ρ h.1).symm, h.2.2⟩

theorem Entry.Ok.mono {e : Entry N} {x} (h : e.Ok D τ x) (ρ) : e.Ok D (τ ++ ρ) x := by
  obtain ⟨node, w⟩ := e
  have le : τ.length ≤ (τ ++ ρ).length := by simp
  have b := h.below
  have s := h.sat
  refine ⟨?_, ?_, fun z e => ⟨(h.word z e).1, (h.word z e).2.mono ρ⟩⟩ <;> cases node <;>
    simp only [Node.below, Node.Sat, Bool.and_eq_true] at b s ⊢
  · exact ⟨Str.below_le le b.1, Str.below_le le b.2⟩
  · exact Str.below_le le b
  · exact D.le le b
  · rwa [Str.nat_mono b.1, Str.nat_mono b.2]
  · rwa [Str.nat_mono b]
  · exact (D.mono ρ x b).2 s

theorem Known.mono {k} (h : Known D τ k) (ρ) : Known D (τ ++ ρ) k := fun e he =>
  ⟨Cond.le (by simp) (h e he).1, (Cond.mono ρ (h e he).1).trans (h e he).2⟩

theorem getD_old {a : Nat} (h : a < τ.length) (ρ) : (τ ++ ρ).getD a [] = τ.getD a [] := by simp [List.getElem?_append_left h]
theorem getD_new (x : Bytes) : (τ ++ [x]).getD τ.length [] = x := by simp

theorem Inv.push {S : St N} {e x} (h : Inv D τ S) (ok : e.Ok D τ x) : Inv D (τ ++ [x]) (S.push e) := by
  refine ⟨by simp [St.push, h.n], fun a d hd => ?_, h.known.mono _⟩
  simp only [St.push, Trie.get_set] at hd
  split at hd
  · rename_i c; cases hd; rw [c, h.n, getD_new]; exact ⟨by simp, ok.mono _⟩
  · obtain ⟨l, k⟩ := h.tab a d hd
    rw [getD_old l]; exact ⟨by simp; omega, k.mono _⟩

theorem Mt.new {x : Bytes} {k} (h : x.length = k) : Mt (τ ++ [x]) (atom τ.length k) x := by
  have := Mt.seg (τ := τ ++ [x]) (a := τ.length) (n := k) (by simp) (by rw [getD_new, h])
  rwa [getD_new] at this

theorem Inv.ext {S : St N} (h : Inv D τ S) {a n} (e : S.ext a = some n) :
    a < τ.length ∧ D.below n τ.length = true ∧ D.Sat n τ (τ.getD a []) := by
  unfold St.ext at e
  split at e
  · cases e; obtain ⟨l, k⟩ := h.tab _ _ ‹_›; exact ⟨l, k.below, k.sat⟩
  · cases e

variable [DecidableEq N]

theorem Inv.internAfter {S : St N} {e x lo} (h : Inv D τ S) (ok : e.Ok D τ x) (one : ∀ y, e.node.Sat D τ y → y = x) :
    ∃ ρ, Inv D (τ ++ ρ) (S.internAfter lo e).2 ∧ (S.internAfter lo e).1 < (τ ++ ρ).length ∧ (τ ++ ρ).getD (S.internAfter lo e).1 [] = x := by
  unfold St.internAfter
  split
  · rename_i a ha
    obtain ⟨_, ha⟩ := Option.filter_eq_some_iff.1 ha
    obtain ⟨d, hd, same⟩ := (Option.any_eq_true ..).1 ha
    obtain ⟨l, k⟩ := h.tab a d hd
    exact ⟨[], by simpa using h, by simpa using l, by simpa using one _ (of_decide_eq_true same ▸ k.sat)⟩
  · exact ⟨[x], h.push ok, by simp [h.n], by rw [h.n, getD_new]⟩

theorem Inv.intern {S : St N} {e x} (h : Inv D τ S) (ok : e.Ok D τ x) (one : ∀ y, e.node.Sat D τ y → y = x) :
    ∃ ρ, Inv D (τ ++ ρ) (S.intern e).2 ∧ (S.intern e).1 < (τ ++ ρ).length ∧ (τ ++ ρ).getD (S.intern e).1 [] = x := h.internAfter ok one

theorem Inv.internMt {S : St N} {e x k} (h : Inv D τ S) (ok : e.Ok D τ x) (one : ∀ y, e.node.Sat D τ y → y = x) (hk : x.length = k) :
    ∃ ρ, Inv D (τ ++ ρ) (S.intern e).2 ∧ Mt (τ ++ ρ) (atom (S.intern e).1 k) x := by
  obtain ⟨ρ, a, b, c⟩ := h.intern ok one
  exact ⟨ρ, a, c ▸ Mt.seg b (c ▸ hk)⟩

/-! ## Conditions -/

theorem Cond.both_ok : ∀ (c d : Cond N), (∀ k, (c.both d).under D.below k = (c.under D.below k && d.under D.below k)) ∧
    ((c.both d).Holds D τ ↔ c.Holds D τ ∧ d.Holds D τ)
  | .tt, d => by simp [both, under, Holds]
  | .and a b, d => by simp [both, under, Holds, (both_ok b d).1, (both_ok b d).2, Bool.and_assoc, and_assoc]
  | .zero _, d | .same .., d | .lt .., d | .eq .., d | .sat _, d | .not _, d => by
    simp only [both]; split
    · subst d; simp [under, Holds]
    · simp [under, Holds]

omit [DecidableEq N] in
theorem Cond.neg_ok (c : Cond N) : (∀ k, c.neg.under D.below k = c.under D.below k) ∧ (c.neg.Holds D τ ↔ ¬c.Holds D τ) := by
  cases c <;> simp [neg, under, Holds]

omit [DecidableEq N] in
theorem Known.assume : ∀ {c : Cond N} {v k}, Known D τ k → c.under D.below τ.length = true → (c.Holds D τ ↔ v = true) →
    Known D τ (assume c v k)
  | .not c, v, k, h, b, e => assume (c := c) h b (by cases v <;> simpa [Cond.Holds] using e)
  | .and c d, true, k, h, b, e => by
    simp only [Cond.under, Bool.and_eq_true, Cond.Holds, iff_true] at b e
    exact assume (c := c) (v := true) (assume (c := d) (v := true) h b.2 (by simp [e.2])) b.1 (by simp [e.1])
  | .and .., false, k, h, b, e | .tt, _, k, h, b, e | .zero _, _, k, h, b, e | .same .., _, k, h, b, e
  | .lt .., _, k, h, b, e | .eq .., _, k, h, b, e | .sat _, _, k, h, b, e => fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, e⟩
    · exact h x hx

theorem Known.look {c : Cond N} {v} : ∀ {k}, Known D τ k → look c k = some v → (c.Holds D τ ↔ v = true)
  | e :: r, h, x => by
    rw [Top.look] at x; split at x
    · cases x; subst c; exact (h e (List.mem_cons_self ..)).2
    · exact look (fun y hy => h y (List.mem_cons_of_mem _ hy)) x

theorem Known.value {k} (h : Known D τ k) : ∀ {c : Cond N} {v}, c.value k = some v → (c.Holds D τ ↔ v = true)
  | .tt, _, e => by cases e; simp [Cond.Holds]
  | .not c, v, e => by
    obtain ⟨w, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    have := h.value (c := c) e0
    cases w <;> simp_all [Cond.Holds]
  | .and c d, v, e => by
    rw [Cond.value] at e
    split at e <;> cases e
    · exact h.look ‹_›
    · have := h.value ‹c.value k = _›; simp_all [Cond.Holds]
    · have := h.value ‹d.value k = _›; simp_all [Cond.Holds]
    · have := h.value ‹c.value k = _›; have := h.value ‹d.value k = _›; simp_all [Cond.Holds]
  | .zero _, _, e | .same .., _, e | .lt .., _, e | .eq .., _, e | .sat _, _, e => h.look e

theorem little_range (v n : Nat) : little ((List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))) = v % 256 ^ n := by
  induction n generalizing v with
  | zero => simp [little, Nat.mod_one]
  | succ n ih =>
    have := ih (v >>> 8)
    simp only [← Nat.shiftRight_add, little] at this
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, little, List.foldr_cons, Nat.pow_succ', Nat.mod_mul, ← Nat.shiftRight_eq_div_pow v 8, ← this]
    simp [Function.comp_def, Nat.mul_add, Nat.add_comm]

theorem nat_const (v n : Nat) : Str.nat τ [.const v n] = v % 256 ^ n := by
  rw [Str.nat, ← (Mt.const v n).eq rfl, little_range]

theorem little_of_word {r : Nat} (h : r < 2 ^ 64) : little (word r) = r := by
  rw [word, little_range]; exact Nat.mod_eq_of_lt h

omit [DecidableEq N] in
theorem Inv.zero {S : St N} (h : Inv D τ S) {x : Str} (b : x.below τ.length = true) : Zero D τ (S.zero x) (x.nat τ) := by
  unfold St.zero
  split
  · rw [nat_const]
    refine ⟨by split <;> rfl, by split <;> simp [Cond.Holds, *], by simp⟩
  · rename_i a
    cases e : (S.tab.get a).bind (·.word) with
    | none => exact ⟨b, .rfl, by simp⟩
    | some z =>
      obtain ⟨d, hd, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨l, k⟩ := h.tab a d hd
      obtain ⟨l8, z⟩ := k.word z e
      rw [Str.nat, ← (Mt.seg l l8).eq rfl]; exact z
  · exact ⟨b, .rfl, by simp⟩

theorem Inv.value {S : St N} (h : Inv D τ S) {x : Str} (b : x.below τ.length = true) {v} (e : S.value x = some v) : x.nat τ = v := by
  have z := h.zero b
  unfold St.value at e
  split at e
  · cases e; exact z.2.1.2 ((h.known.value ‹_›).2 rfl)
  · split at e <;> cases e
    have := z.2.2 ‹_›
    have : ¬x.nat τ = 0 := fun c => Bool.noConfusion ((h.known.value ‹_›).1 (z.2.1.1 c))
    omega
  · cases e

theorem Inv.binWord {S : St N} (h : Inv D τ S) {o t a b r z} (ha : a.below τ.length = true) (hb : b.below τ.length = true)
    (e : o.eval t (a.nat τ) (b.nat τ) = some r) (hz : binWord S o t a b = some z) : Zero D τ z r := by
  have x := h.zero ha
  have y := h.zero hb
  unfold Top.binWord at hz
  generalize S.zero a = za at *
  generalize S.zero b = zb at *
  cases o <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.ite_none_left_eq_some, Option.some.injEq, Op.eval] at hz e
  case or =>
    subst z r
    refine ⟨by simp [(Cond.both_ok (τ := τ) ..).1, x.1, y.1], by rw [(Cond.both_ok ..).2, ← x.2.1, ← y.2.1, Nat.or_eq_zero_iff], fun c => ?_⟩
    simp only [Bool.and_eq_true] at c
    exact Nat.le_of_lt_succ (Nat.or_lt_two_pow (n := 1) (Nat.lt_succ_of_le (x.2.2 c.1)) (Nat.lt_succ_of_le (y.2.2 c.2)))
  case and =>
    obtain ⟨c, rfl⟩ := hz
    subst r
    simp only [Bool.and_eq_true] at c
    have := x.2.2 c.1
    have := y.2.2 c.2
    refine ⟨by simp [(Cond.both_ok (τ := τ) ..).1, (Cond.neg_ok (τ := τ) _).1, x.1, y.1], ?_, fun _ => Nat.le_trans Nat.and_le_left ‹_›⟩
    rw [(Cond.neg_ok _).2, (Cond.both_ok ..).2, (Cond.neg_ok _).2, (Cond.neg_ok _).2, ← x.2.1, ← y.2.1]
    generalize a.nat τ = u at *
    generalize b.nat τ = v at *
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
    all_goals obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    all_goals decide
  case lt =>
    obtain ⟨c, rfl⟩ := hz
    subst r
    refine ⟨by simp [Cond.under, ha, hb], by simp [Cond.Holds, Ty.val, c], fun _ => Bool.toNat_le _⟩
  case eq =>
    subst z r
    refine ⟨?_, ?_, fun _ => Bool.toNat_le _⟩ <;> split
    · simp [(Cond.neg_ok (τ := τ) _).1, x.1]
    · simp [Cond.under, ha, hb]
    · rw [(Cond.neg_ok _).2, ← x.2.1, y.2.1.2 (‹zb.1 = _› ▸ trivial)]; simp
    · simp [Cond.Holds]
  case ne =>
    subst z r
    refine ⟨?_, ?_, fun _ => Bool.toNat_le _⟩ <;> split
    · exact x.1
    · simp [Cond.under, ha, hb]
    · rw [← x.2.1, y.2.1.2 (‹zb.1 = _› ▸ trivial)]; simp
    · simp [Cond.Holds]

omit [DecidableEq N] in
theorem Inv.castWord {S : St N} (h : Inv D τ S) {s t a z} (ha : a.below τ.length = true) (hz : castWord S s t a = some z) :
    Zero D τ z (little (word (t.pat (s.val (a.nat τ))))) := by
  have x := h.zero ha
  simp only [Top.castWord, Option.ite_none_right_eq_some, Bool.and_eq_true, Nat.ble_eq, Option.some.injEq] at hz
  obtain ⟨⟨⟨c, s2⟩, t1⟩, rfl⟩ := hz
  have u := x.2.2 c
  have p4 : 2 ^ 2 ≤ 2 ^ s.bits := Nat.pow_le_pow_right (by decide) s2
  have p2 : 2 ^ 1 ≤ 2 ^ t.bits := Nat.pow_le_pow_right (by decide) t1
  have : t.pat (s.val (a.nat τ)) = a.nat τ := by
    rw [Ty.val, ite_eq_right (by omega), Ty.pat, Int.emod_eq_of_lt (by omega) (by norm_cast; omega)]; rfl
  rw [this, little_of_word (by omega)]; exact x

/-! ## Strings of the execution -/

structure Named (τ σ : List Bytes) (E : Names) : Prop where
  m : E.m = σ.length
  strs : ∀ a l, E.strs.get a = some l → a < σ.length ∧ Mt τ l (σ.getD a [])
  whole : ∀ a b, E.whole.get a = some b → a < σ.length ∧ b < τ.length ∧ σ.getD a [] = τ.getD b []

theorem Named.mono {E} (h : Named τ σ E) (ρ) : Named (τ ++ ρ) σ E :=
  ⟨h.m, fun a l e => ⟨(h.strs a l e).1, (h.strs a l e).2.mono ρ⟩, fun a b e =>
    let ⟨x, y, z⟩ := h.whole a b e; ⟨x, by simp; omega, by rw [getD_old y, z]⟩⟩

theorem Named.push : ∀ {l v σ E}, Named τ σ E → Mts τ l v → Named τ (σ ++ v) (E.push l)
  | [], [], _, _, h, _ => by simpa [Names.push] using h
  | l :: r, x :: v, σ, E, h, k => by
    rw [Names.push, show σ ++ x :: v = (σ ++ [x]) ++ v by simp]
    refine Named.push ⟨by simp [h.m], fun a l' e => ?_, fun a b e => ?_⟩ k.2
    · simp only [Trie.get_set] at e
      split at e
      · rename_i c; cases e; rw [c, h.m, getD_new]; exact ⟨by simp, k.1⟩
      · obtain ⟨p, q⟩ := h.strs a l' e; rw [getD_old p]; exact ⟨by simp; omega, q⟩
    · obtain ⟨p, q⟩ := h.whole a b e; rw [getD_old p]; exact ⟨by simp; omega, q⟩

theorem Fit.split {o o' b} (h : Fit (o ++ o') b) : Fit o (b.take o.length) ∧ Fit o' (b.drop o.length) :=
  ⟨by simpa using h.take o.length, by simpa using h.drop o.length⟩

theorem Named.raw {E} (h : Named τ σ E) : ∀ {l l' b}, E.raw l = some l' → Fit (l.opt σ) b → Mt τ l' b
  | [], _, b, e, f => by cases e; obtain rfl : b = [] := List.length_eq_zero_iff.1 f.1; exact .nil
  | p :: r, l', b, e, f => by
    obtain ⟨f1, f2⟩ := Fit.split f
    rw [← List.take_append_drop (p.opt σ).length b]
    have junk : (E.raw r).map (.junk p.len :: ·) = some l' → Mt τ l' (b.take (p.opt σ).length ++ b.drop (p.opt σ).length) := fun e => by
      obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
      exact (Mt.junk (by simpa using f1.1)).append (h.raw e0 f2)
    cases p with
    | const v n =>
      obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
      exact Mt.append (l := [.const v n]) ⟨rfl, by rw [Str.opt_cons, Str.opt_nil, List.append_nil]; exact f1⟩ (h.raw e0 f2)
    | seg s =>
      obtain ⟨l, hl, e⟩ := Option.bind_eq_some_iff.1 e
      split at e
      · obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
        have m := (h.strs _ _ hl).2
        have len := m.length
        have : Piece.opt σ (.seg s) = (((σ.getD s.a []).drop s.lo).take s.n).map some :=
          List.ext_getElem (by simp [Piece.len] at len ⊢; omega) fun i h1 h2 => by
            have : s.lo + i < (σ.getD s.a []).length := by simp [Piece.len] at h1; omega
            simp only [Piece.opt, Piece.byte, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
            rw [List.getD_eq_getElem?_getD (l := σ.getD s.a []), List.getElem?_eq_getElem this]; rfl
        generalize (Piece.opt σ (.seg s)).length = k at *
        rw [this] at f1
        exact Mt.append (Fit.some.1 f1 ▸ m.part s.lo s.n) (h.raw e0 f2)
      · cases e
    | _ => exact junk e

theorem Named.str {E} (h : Named τ σ E) {l l' b} (e : E.str l = some l') (f : Fit (l.opt σ) b) : Mt τ l' b := by
  obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (h.raw e0 f).norm

theorem fit_bytes (l : Str) : Fit (l.opt σ) (l.bytes σ) :=
  ⟨by simp, fun i x e => by rw [Str.bytes_eq, List.getElem?_map, e]; rfl⟩

theorem Named.solid {E} (h : Named τ σ E) {l l'} (e : E.solid l = some l') : l'.below τ.length = true ∧ l.nat σ = l'.nat τ := by
  obtain ⟨e, s⟩ := Option.filter_eq_some_iff.1 e
  have := h.str e (fit_bytes l)
  exact ⟨this.below, congrArg little (this.eq s)⟩

theorem Named.strs' {E} (h : Named τ σ E) : ∀ {l v}, all E.str l = some v → Mts τ v (l.map (·.bytes σ))
  | [], _, e => by cases e; trivial
  | l :: r, _, e => by
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.str e1 (fit_bytes l), h.strs' e2⟩

def Arg.Is (τ : List Bytes) : Arg → Bytes → Prop
  | .part l, b => Mt τ l b
  | .whole a, b => a < τ.length ∧ b = τ.getD a []
  | .at l ix k n, b => ix.below τ.length = true ∧ b.length = n ∧
      ∃ c, Mt τ l c ∧ ∀ i, i < n → k * ix.nat τ + i < c.length → b[i]? = c[k * ix.nat τ + i]?

def Args (τ : List Bytes) : List Arg → List Bytes → Prop
  | [], [] => True
  | l :: r, b :: c => l.Is τ b ∧ Args τ r c
  | _, _ => False

theorem Named.arg {E} (h : Named τ σ E) {i a b} (e : E.arg i = some a) (k : i.Is σ b) : a.Is τ b := by
  match i, e, k with
  | .part l none n, e, k =>
    simp only [Names.arg, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
    obtain ⟨c, t, e0, rfl⟩ := e
    refine h.str e0 ⟨by simp [Str.opt_take, k.1, c], fun i x hx => ?_⟩
    rw [Str.opt_take, List.getElem?_take] at hx
    split at hx
    · exact k.2 i x ‹_› (by simp [Str.byte_eq, hx, shift])
    · cases hx
  | .part l (some ix) n, e, k =>
    obtain ⟨l', e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨bx, ex⟩ := h.solid e2
    have k2 := k.2
    simp only [shift, Seg.nat, ex] at k2
    show _ ∧ _ ∧ ∃ c, _ ∧ ∀ i, i < n → ix.scale * x.nat τ + i < _ → _ = c[ix.scale * x.nat τ + i]?
    generalize ix.scale * x.nat τ = o at *
    refine ⟨bx, k.1, (List.range l.len).map fun j => if o ≤ j ∧ j < o + n then b.getD (j - o) 0 else (l.byte σ j).getD 0,
      h.str e1 ⟨by simp, fun j y hy => ?_⟩, fun i hi lt => ?_⟩
    · have lj : j < l.len := by simpa using (List.getElem?_eq_some_iff.1 hy).1
      have hb : l.byte σ j = some y := by simp [Str.byte_eq, hy]
      simp only [List.getElem?_map, List.getElem?_range lj, Option.map_some, hb, Option.getD_some]
      split
      · rw [List.getD_eq_getElem?_getD, k2 (j - o) y (by omega) (by rwa [show o + (j - o) = j by omega])]; rfl
      · rfl
    · have : i < b.length := k.1 ▸ hi
      simp only [List.length_map, List.length_range] at lt
      simp [List.getElem?_range lt, hi, this]
  | .whole a, e, k =>
    obtain ⟨t, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, p, q⟩ := h.whole _ _ e0
    exact ⟨p, q ▸ k⟩

theorem Named.args {E} (h : Named τ σ E) : ∀ {ins a b}, all E.arg ins = some a → Ins σ ins b → Args τ a b
  | [], _, b, e, k => by cases e; obtain rfl : b = [] := List.length_eq_zero_iff.1 k.1.symm; trivial
  | i :: r, _, [], _, k => by cases k.1
  | i :: r, _, x :: b, e, k => by
    obtain ⟨a, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.arg e1 (k.2 0 (by simp)), h.args e2 ⟨by simpa using k.1, fun j hj => k.2 (j + 1) (by simpa using hj)⟩⟩

/-! ## Rules -/

def Ends (D : Sem N) (τ : List Bytes) (ls : List (Leaf N)) (c : Nat) (v : List Bytes) : Prop :=
  ∃ l ∈ ls, ∃ ρ, l.code = c ∧ Inv D (τ ++ ρ) l.st ∧ Mts (τ ++ ρ) l.vals v

structure Rules.Ok (R : Rules N L) (D : Sem N) (M : List Nat → Meaning) : Prop where
  call : ∀ {tag a S S' outs τ i}, R.call tag a S = some (S', outs) → Inv D τ S → Args τ a i → (M tag).pre i ∧
    ∀ o, (M tag).post i o → o.map (·.length) = (M tag).sig.outSizes → ∃ ρ, Inv D (τ ++ ρ) S' ∧ Mts (τ ++ ρ) outs o
  upTo : ∀ {S x k τ}, R.upTo S x k = true → Inv D τ S → x.below τ.length = true → x.nat τ ≤ k
  join : ∀ {S ls S' u τ c v}, R.join S ls = some (S', u) → Inv D τ S → Ends D τ ls c v → ∃ ρ, Inv D (τ ++ ρ) S' ∧ Mts (τ ++ ρ) u v
  loop : ∀ {S init S' φ l τ v}, R.enter S init = some (S', φ, l) → Inv D τ S → Mts τ init v →
    ∃ (I : List Bytes → Nat → Prop) (k : Nat), I v k ∧ ∀ w k, I w k → ∃ ρ, Inv D (τ ++ ρ) S' ∧ Mts (τ ++ ρ) φ w ∧
      ∀ S'' u ρ' w', R.again l S'' u = true → Inv D (τ ++ ρ ++ ρ') S'' → Mts (τ ++ ρ ++ ρ') u w' → ∃ k', k' < k ∧ I w' k'

structure Facts.Ok (R : Facts N) (D : Sem N) : Prop where
  below : R.below = D.below
  holds : ∀ {S n x τ b}, R.holds S n x = true → Inv D τ S → Mt τ x b → D.Sat n τ b
  decide : ∀ {S n v τ}, R.decide S n = some v → Inv D τ S → (D.Sat n τ [] ↔ v = true)

omit [DecidableEq N] in
theorem Ends.later {ls c v} (h : Ends D (τ ++ ρ) ls c v) : Ends D τ ls c v :=
  let ⟨l, m, ρ', a⟩ := h; ⟨l, m, ρ ++ ρ', by rwa [← List.append_assoc]⟩

omit [DecidableEq N] in
theorem Ends.sub {ls ls' c v} (h : Ends D τ ls c v) (k : ∀ l ∈ ls, l ∈ ls') : Ends D τ ls' c v :=
  let ⟨l, m, a⟩ := h; ⟨l, k l m, a⟩

/-! ## Joins -/

def PartIs (D : Sem N) (τ : List Bytes) : Part N → Bytes → Prop
  | .keep p, b => Mt τ [p] b
  | .fact n k w, b => b.length = k ∧ Entry.Ok D τ b ⟨.ext n, w⟩

def PartsAre (D : Sem N) (τ : List Bytes) : List (Part N) → Bytes → Prop
  | [], b => b = []
  | p :: r, b => ∃ x y, b = x ++ y ∧ PartIs D τ p x ∧ PartsAre D τ r y

def AllAre (D : Sem N) (τ : List Bytes) : List (List (Part N)) → List Bytes → Prop
  | [], [] => True
  | a :: r, b :: c => PartsAre D τ a b ∧ AllAre D τ r c
  | _, _ => False

theorem Facts.Ok.value {R : Facts N} (ok : R.Ok D) {S} (h : Inv D τ S) {c v} (e : R.value S c = some v) :
    c.Holds D τ ↔ v = true := by
  unfold Facts.value at e
  split at e
  · exact ok.decide e h
  · obtain ⟨w, e0, rfl⟩ := Option.map_eq_some_iff.1 e
    have := ok.decide e0 h
    cases w <;> simp_all [Cond.Holds]
  · exact h.known.value e

theorem wordOk_ok {R : Facts N} (ok : R.Ok D) {S} (h : Inv D (τ ++ ρ) S) {x b z} (m : Mt (τ ++ ρ) x b)
    (e : wordOk R τ.length S x (some z) = true) : b.length = 8 ∧ Zero D τ z (little b) := by
  simp only [wordOk, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, ok.below, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq,
    Option.any_eq_true] at e
  obtain ⟨⟨⟨⟨s, l⟩, bl⟩, bit⟩, same⟩ := e
  have y := h.zero m.below
  rw [m.eq s]
  refine ⟨by simp [l], bl, (Iff.trans y.2.1 ?_).trans (Cond.mono ρ bl), fun c => ?_⟩
  · rcases same with same | ⟨v, a, b⟩
    · rw [same]
    · exact (h.known.value a).trans (ok.value h b).symm
  · rcases bit with (bit | bit) | bit
    · simp [c] at bit
    · exact y.2.2 bit
    · exact Nat.le_trans (Nat.le_of_eq (h.value m.below bit)) (by decide)

theorem fits_ok {R : Facts N} (ok : R.Ok D) {S} (h : Inv D (τ ++ ρ) S) :
    ∀ {l : List (Part N)} {x b}, fits R τ.length S l x = true → Mt (τ ++ ρ) x b → PartsAre D τ l b
  | [], x, b, e, m => List.length_eq_zero_iff.1 (m.length.trans (Nat.eq_of_beq_eq_true e))
  | p :: r, x, b, e, m => by
    simp only [fits, Bool.and_eq_true, Nat.ble_eq] at e
    obtain ⟨⟨le, e1⟩, e⟩ := e
    refine ⟨_, _, (List.take_append_drop p.len b).symm, ?_, fits_ok ok h e1 (m.drop _)⟩
    have len : (b.take p.len).length = p.len := by rw [List.length_take, m.length]; omega
    have mt := (m.take p.len).norm
    split at e
    · exact Mt.junk len
    · simp only [Bool.and_eq_true, beq_iff_eq] at e
      have f := mt.fit
      rw [Part.len, e.2, Str.opt_norm, Str.opt_mono e.1] at f
      exact ⟨e.1, f⟩
    · simp only [Bool.and_eq_true, ok.below] at e
      exact ⟨len, e.1.1, (D.mono ρ _ e.1.1).1 (ok.holds e.1.2 h mt), fun z hz => wordOk_ok ok h mt (by cases hz; exact e.2)⟩

theorem allFit_ok {R : Facts N} (ok : R.Ok D) {S} (h : Inv D (τ ++ ρ) S) :
    ∀ {l x v}, allFit R τ.length S l x = true → Mts (τ ++ ρ) x v → AllAre D τ l v
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, e, m => by
    simp only [allFit, Bool.and_eq_true] at e
    exact ⟨fits_ok ok h e.1 m.1, allFit_ok ok h e.2 m.2⟩

omit [DecidableEq N] in
theorem PartsAre.mono : ∀ {l : List (Part N)} {b}, PartsAre D τ l b → ∀ ρ, PartsAre D (τ ++ ρ) l b
  | [], _, h, _ => h
  | p :: _, _, ⟨x, y, e, u, v⟩, ρ => ⟨x, y, e, by
      cases p
      · exact Mt.mono u ρ
      · exact ⟨u.1, u.2.mono ρ⟩, v.mono ρ⟩

omit [DecidableEq N] in
theorem AllAre.mono : ∀ {l : List (List (Part N))} {b}, AllAre D τ l b → ∀ ρ, AllAre D (τ ++ ρ) l b
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ρ => ⟨h.1.mono ρ, h.2.mono ρ⟩

omit [DecidableEq N] in
theorem place_ok : ∀ {l : List (Part N)} {b S τ}, Inv D τ S → PartsAre D τ l b →
    ∃ ρ, Inv D (τ ++ ρ) (placeIn l S).2 ∧ Mt (τ ++ ρ) (placeIn l S).1 b
  | [], _, _, _, h, k => by cases k; exact ⟨[], by simpa [placeIn] using h, .nil⟩
  | .keep p :: r, _, _, _, h, ⟨x, y, e, u, v⟩ => by
    obtain ⟨ρ, a, b⟩ := place_ok h v
    exact ⟨ρ, a, e ▸ (Mt.mono u ρ).append b⟩
  | .fact n k w :: r, _, S, τ, h, ⟨x, y, e, u, v⟩ => by
    obtain ⟨ρ, a, b⟩ := place_ok (h.push u.2) (v.mono [x])
    have := ((Mt.new (τ := τ) u.1).mono ρ).append b
    rw [List.append_assoc, ← h.n] at *
    exact ⟨_, a, e ▸ this⟩

omit [DecidableEq N] in
theorem places_ok : ∀ {l : List (List (Part N))} {v S τ}, Inv D τ S → AllAre D τ l v →
    ∃ ρ, Inv D (τ ++ ρ) (places l S).2 ∧ Mts (τ ++ ρ) (places l S).1 v
  | [], [], _, _, h, _ => ⟨[], by simpa [places] using h, trivial⟩
  | _ :: _, _ :: _, _, _, h, k => by
    obtain ⟨ρ, a, b⟩ := place_ok h k.1
    obtain ⟨ρ', c, d⟩ := places_ok a (k.2.mono ρ)
    have := b.norm.mono ρ'
    rw [List.append_assoc] at *
    exact ⟨_, c, this, d⟩

theorem joinBy_ok {R : Facts N} (ok : R.Ok D) {guess S ls S' u c v} (e : joinBy R guess S ls = some (S', u)) (h : Inv D τ S)
    (k : Ends D τ ls c v) : ∃ ρ, Inv D (τ ++ ρ) S' ∧ Mts (τ ++ ρ) u v := by
  unfold joinBy at e
  split at e
  · cases e
    obtain ⟨l, hl, ρ, _, a⟩ := k
    cases List.mem_singleton.1 hl; exact ⟨ρ, a⟩
  · obtain ⟨m, e1, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨l, hl, ρ, _, i, m⟩ := k
    exact places_ok h (allFit_ok ok i (h.n ▸ List.all_eq_true.1 (Option.filter_eq_some_iff.1 e1).2 l hl) m)

end PQ.Top
