import LedgerRules.ByteAdversariesLemmas
/-! Words that the code compares but never shows: they too keep apart. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Law.Exp
open LedgerRules.Criterion Classical Finset
variable {W G A : Type} [DecidableEq W] [Inhabited W] [Fintype W] [Fintype G] {a : Nat} (X : Exp W A) (e : Code W G a) (Ex : Tape A → Term → Prop) (n M N : Nat)
/-- Ex t: words compared in any run on the tape t. Below them records are typed, constants at places for words are small or the coalition's; sizes M, N. -/
def Hid (U : Finset Term) : Prop := ∀ l t p, Coded e.c l → X.grun l n t p → (∀ y, Sub (Ex t) y → e.Wt y) ∧ (∀ y, e.Wp (Ex t) y → cst y = true → X.Sm y ∨ e.Wp (· ∈ t.vis) y) ∧
  let S := Sub fun x => x ∈ t.vis ∨ Ex t x; (∀ x, S x → x ∈ U) ∧ #{x ∈ U | S x} ≤ N ∧ #{x ∈ U | S x ∧ cst x = false} ≤ M
variable {X e Ex n M N}
theorem hidden {M' N' U} (ok : X.Ok) (pre : X.Pre) (b : X.Byte e n M N) (f : X.Fit e.c U n M N) (h : X.Hid e Ex n M' N' U) :
    #{o : Om W G a U | ¬ ∃ t p, X.grun (labR U e.c e.tg o) n t p ∧ ∀ x y, Ex t x → Ex t y → labR U e.c e.tg o x = labR U e.c e.tg o y → x = y} * Fintype.card W ≤
    #{o : Om W G a U | ¬ ∃ t p, X.grun (labI U e.c o) n t p} * Fintype.card W + (M * N + M' * N') * Fintype.card (Om W G a U) := by
  let T (t : Tape A) := fun x => x ∈ t.vis ∨ Ex t x
  let Q (x y : Term) (l : Term → W) := ∃ t p, X.grun l n t p ∧ Sub (T t) x ∧ Sub (T t) y ∧ x ∉ t.vis ∧ cst x = false ∧ x ≠ y
  have c2 := pairs (G := G) (a := a) (U := U) (c := e.c) Q (M' * N')
    (fun x y l l' _ _ ⟨t, p, r, z⟩ q => let ⟨p', u, _⟩ := stop ok r fun w m => q w fun s => z.2.2.1 (s ▸ m); ⟨t, p', u, z⟩)
    (fun x y l k ⟨t, p, r, z⟩ => ⟨(h l t p k r).2.2.1 _ z.1, (h l t p k r).2.2.1 _ z.2.1, z.2.2.2⟩) fun l k => by
      by_cases ex : ∃ t p, X.grun l n t p
      · obtain ⟨t, p, r⟩ := ex; have g := (h l t p k r).2.2.2
        refine le_trans (card_le_card (t := {x ∈ U | Sub (T t) x ∧ cst x = false} ×ˢ {x ∈ U | Sub (T t) x}) ?_) (by rw [card_product]; exact Nat.mul_le_mul g.2 g.1)
        rintro ⟨x, y⟩ m; simp only [mem_filter, mem_product] at m ⊢
        obtain ⟨m, t', _, r', z⟩ := m; cases (run_uniq ok.wire r.1 r'.1).1; exact ⟨⟨m.1, z.1, z.2.2.2.1⟩, m.2, z.2.1⟩
      · rw [filter_eq_empty_iff.2 fun _ _ ⟨t, p, r, _⟩ => ex ⟨t, p, r⟩]; exact Nat.zero_le _
  have S : ∀ {l t p}, X.run l n t p → (fun x => ∃ t p, X.run l n t p ∧ Sub (T t) x) = Sub (T t) := fun r =>
    funext fun x => propext ⟨fun ⟨_, _, r', h⟩ => (run_uniq ok.wire r r').1 ▸ h, fun h => ⟨_, _, r, h⟩⟩
  obtain ⟨B, hs, hB⟩ := b.adv
  have key : ∀ l t p, Coded e.c l → X.grun l n t p → ¬ X.Coll n l → (¬ ∃ x y, Q x y l ∧ l x = l y) →
      (∀ x, Sub (T t) x → e.Wt x) ∧ (∀ x y, Sub (T t) x → Sub (T t) y → cst x = true → cst y = true → l x = l y → x = y) ∧ ∀ x y, e.Wp (T t) x → e.Wp (T t) y → l x = l y → x = y := fun l t p k r nc n2 => by
    obtain ⟨i1, i2⟩ := typed ok pre b.hon hs hB k r; obtain ⟨j1, j2, _⟩ := h l t p k r
    have wt : ∀ x, Sub (T t) x → e.Wt x := fun x u => (Code.sub_or u).elim (i1 x) (j1 x)
    have cc : ∀ x y, Sub (T t) x → Sub (T t) y → cst x = true → cst y = true → l x = l y → x = y := fun x y u v a b q => by
      rw [← (wt x u).1 a, ← (wt y v).1 b, ← k x a, ← k y b, q]
    have ws : ∀ {T x}, e.Wp T x → Sub T x := fun h => h.elim .base fun ⟨_, _, _, h, m, _⟩ => h.arg (List.mem_of_getElem? m)
    have sp : ∀ {y}, e.Wp (T t) y → e.Wp (· ∈ t.vis) y ∨ e.Wp (Ex t) y := fun v => v.elim (·.imp .inl .inl) fun ⟨g, x, j, u, z⟩ =>
      (Code.sub_or u).imp (.inr ⟨g, x, j, ·, z⟩) (.inr ⟨g, x, j, ·, z⟩)
    have one : ∀ x y, e.Wp (T t) x → e.Wp (T t) y → cst x = false → l x = l y → x = y := fun x y u v a q => byContradiction fun ne => by
      have mx : x ∈ t.vis := byContradiction fun m => n2 ⟨x, y, ⟨t, p, r, ws u, ws v, m, a, ne⟩, q⟩
      cases b : cst y
      · have my : y ∈ t.vis := byContradiction fun m => n2 ⟨y, x, ⟨t, p, r, ws v, ws u, m, b, Ne.symm ne⟩, q.symm⟩
        exact ne (apart ok pre r nc (.base (.inl mx)) (.base (.inl my)) a q fun z => by rw [b] at z; cases z)
      · rcases (sp v).elim .inr (j2 y · b) with s | s
        · exact ne (apart ok pre r nc (.base (.inl mx)) (.base (.inr s)) a q fun _ => .inl s)
        · exact ne (apart ok pre r nc (.base (.inl mx)) ((ws s).mono fun _ => .inl) a q (i2 y s))
    refine ⟨wt, cc, fun x y u v q => ?_⟩
    cases a : cst x; exact one x y u v a q
    cases b : cst y; exact (one y x v u b q.symm).symm
    exact cc x y (ws u) (ws v) a b q
  have g := ideal_real (a := a) (U := U) (c := e.c) (tg := e.tg) (fun l x => ∃ t p, X.run l n t p ∧ Sub (T t) x)
    (fun l => (∃ t p, X.grun l n t p) ∧ ¬ X.Coll n l ∧ ¬ ∃ x y, Q x y l ∧ l x = l y) (fun l => ∃ t p, X.grun l n t p ∧ ∀ x y, Ex t x → Ex t y → l x = l y → x = y)
    (fun l k ⟨⟨t, p, r⟩, nc, n2⟩ => by
      obtain ⟨i1, cc, wp⟩ := key l t p k r nc n2
      rw [S r.1]; refine ⟨(h l t p k r).2.2.1, fun _ _ h _ => h.arg, fun g x g' x' u v q => ?_⟩
      obtain ⟨a1, a2, a3⟩ := (i1 _ u).2 _ _ rfl; obtain ⟨b1, b2, b3⟩ := (i1 _ v).2 _ _ rfl
      injection q with q1 q2; simp only [List.length_map] at q1; obtain ⟨rfl, ln⟩ := e.ti _ _ _ _ a2 b2 q1
      rw [a1, b1]; congr 2; refine List.ext_getElem ln fun j h h' => ?_
      have m := List.getElem?_eq_getElem h; have m' := List.getElem?_eq_getElem h'
      have q : l x.args[j] = l x'.args[j] := by simpa [List.getD_eq_getElem?_getD, m, m'] using congrFun q2 ⟨j, Nat.lt_of_lt_of_le h (e.le _ _ a2)⟩
      cases ty : e.ty g x.args.length j
      · exact wp _ _ (.inr ⟨_, _, j, u, m, ty⟩) (.inr ⟨_, _, j, v, m', ln ▸ ty⟩) q
      · exact cc _ _ (u.arg (List.getElem_mem h)) (v.arg (List.getElem_mem h')) (a3 _ _ m ty) (b3 _ _ m' (ln ▸ ty)) q)
    fun l l' k _ ⟨⟨t, p, r⟩, nc, n2⟩ z => by
      have z : ∀ x, T t x → l' x = l x := fun x m => z x ⟨t, p, r.1, .base m⟩
      obtain ⟨q, u, _⟩ := stop ok r fun x m => z x (.inl m)
      exact ⟨(S u.1).trans (S r.1).symm, t, q, u, fun x y a b c => (key l t p k r nc n2).2.2 x y (.inl (.inr a)) (.inl (.inr b)) (by rw [← z x (.inr a), ← z y (.inr b), c])⟩
  replace g := Nat.sub_le_sub_left g (Fintype.card (Om W G a U)); rw [← card_compl, ← card_compl] at g
  rw [Nat.add_mul]; refine le_trans ?_ (Nat.add_le_add_left (Nat.add_le_add (coll_le ok f) c2) _)
  rw [← Nat.add_mul, ← Nat.add_mul]
  refine Nat.mul_le_mul_right _ (le_trans (card_le_card ?_) (le_trans g (le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))))) <;>
    intro o m <;> simp only [mem_filter, mem_univ, true_and, mem_union, mem_compl] at m ⊢
  · exact m
  · exact byContradiction fun z => m ⟨byContradiction fun y => z (.inl y), fun y => z (.inr (.inl y)), fun y => z (.inr (.inr y))⟩
#print axioms hidden
end LedgerRules.Law.Exp
