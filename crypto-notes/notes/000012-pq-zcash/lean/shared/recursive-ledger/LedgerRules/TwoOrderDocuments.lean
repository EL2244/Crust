import LedgerRules.PrivacyVocabulary
import LedgerRules.SafeKnow
/-! Documents under two orders: sorting, wire form, and options related in pairs. -/
namespace LedgerRules.Criterion.TwoOrders
open List
variable {W : Type} {lt lt' : W → W → Bool} {Q : W → Prop}
inductive F2 (R : α → β → Prop) : List α → List β → Prop
  | nil : F2 R [] []
  | cons {a b l m} : R a b → F2 R l m → F2 R (a :: l) (b :: m)
namespace F2
variable {R : α → β → Prop} {l l₁ : List α} {m m₁ : List β}
theorem len (h : F2 R l m) : m.length = l.length := by induction h <;> simp [*]
theorem app (h : F2 R l m) (g : F2 R l₁ m₁) : F2 R (l ++ l₁) (m ++ m₁) := by
  induction h with | nil => exact g | cons a _ i => exact .cons a i
theorem snoc (h : F2 R l m) {a b} (g : R a b) : F2 R (l ++ [a]) (m ++ [b]) := h.app (.cons g .nil)
theorem imp {S : α → β → Prop} (h : F2 R l m) (k : ∀ a ∈ l, ∀ b ∈ m, R a b → S a b) : F2 S l m := by
  induction h with
  | nil => exact .nil
  | cons a _ i => exact .cons (k _ (.head _) _ (.head _) a) (i fun x u y v => k x (.tail _ u) y (.tail _ v))
theorem map {S : γ → δ → Prop} {f : α → γ} {g : β → δ} (h : F2 R l m) (k : ∀ a ∈ l, ∀ b ∈ m, R a b → S (f a) (g b)) :
    F2 S (l.map f) (m.map g) := by
  replace h := h.imp k; clear k; induction h with | nil => exact .nil | cons a _ i => exact .cons a i
theorem eq {l m : List α} (h : F2 (fun a b => b = a) l m) : m = l := by induction h <;> simp [*]
theorem map_eq {f : α → γ} {g : β → γ} (h : F2 R l m) (k : ∀ a ∈ l, ∀ b ∈ m, R a b → g b = f a) : m.map g = l.map f := (h.map k).eq
theorem flat {f : α → List γ} {g : β → List γ} (h : F2 R l m) (k : ∀ a ∈ l, ∀ b ∈ m, R a b → f a ~ g b) : l.flatMap f ~ m.flatMap g := by
  replace h := h.imp k; clear k; induction h with | nil => exact .nil | cons a _ i => exact a.append i
theorem refl {R : α → α → Prop} : ∀ {l : List α}, (∀ a ∈ l, R a a) → F2 R l l
  | [], _ => .nil | _ :: _, k => .cons (k _ (.head _)) (refl fun a u => k a (.tail _ u))
theorem flip (h : F2 R l m) : F2 (fun b a => R a b) m l := by induction h with | nil => exact .nil | cons a _ i => exact .cons a i
theorem left (h : F2 R l m) {a} (u : a ∈ l) : ∃ b ∈ m, R a b := by
  induction h with
  | nil => cases u
  | cons r _ i => cases u with
    | head => exact ⟨_, .head _, r⟩
    | tail _ u => let ⟨b, v, s⟩ := i u; exact ⟨b, .tail _ v, s⟩
theorem filter {p : α → Bool} {q : β → Bool} (h : F2 R l m) (k : ∀ a b, R a b → q b = p a) : F2 R (l.filter p) (m.filter q) := by
  induction h with
  | nil => exact .nil
  | cons r _ i => rw [filter_cons, filter_cons, k _ _ r]; split; exact .cons r i; exact i
theorem zipIdx (h : F2 R l m) (k) : F2 (fun a b => R a.1 b.1 ∧ b.2 = a.2) (l.zipIdx k) (m.zipIdx k) := by
  induction h generalizing k with | nil => exact .nil | cons r _ i => exact .cons ⟨r, rfl⟩ (i _)
end F2
/-- two orders agree on the words Q -/
def Agree (Q : W → Prop) (lt lt' : W → W → Bool) : Prop := ∀ a b, Q a → Q b → lt' a b = lt a b
theorem Agree.symm (h : Agree Q lt lt') : Agree Q lt' lt := fun a b x y => (h a b x y).symm
section
variable (h : StrictTotal lt)
include h
theorem cmp_swap (a b : Doc W) : Doc.cmp lt b a = (Doc.cmp lt a b).swap := by
  induction a generalizing b <;> cases b <;> simp only [Doc.cmp, Ordering.swap_then, Int.compare_swap, Ordering.swap_lt, Ordering.swap_gt, Ordering.swap_eq, *]
  next a b =>
    have := h.2.1 a b a; have := h.1 a
    cases p : lt a b <;> cases q : lt b a <;> simp_all
theorem cmp_eq {a b : Doc W} (e : Doc.cmp lt a b = .eq) : a = b := by
  induction a generalizing b <;> cases b <;> simp only [Doc.cmp, Ordering.then_eq_eq, Int.compare_eq_eq, reduceCtorEq] at e
  · next a b => have := h.2.2 a b; cases p : lt a b <;> cases q : lt b a <;> simp_all
  · rw [e]
  · rfl
  · next i j _ _ => rw [i e.1, j e.2]
  · next i _ => rw [i e]
theorem cmp_trans {a b c : Doc W} (x : Doc.cmp lt a b = .lt) (y : Doc.cmp lt b c = .lt) : Doc.cmp lt a c = .lt := by
  induction a generalizing b c <;> cases b <;> cases c <;>
    simp only [Doc.cmp, Ordering.then_eq_lt, Int.compare_eq_lt, reduceCtorEq] at x y ⊢
  · next a b c => have := h.2.1 a b c; cases p : lt a b <;> cases q : lt b c <;> cases r : lt b a <;> cases s : lt c b <;> simp_all
  · omega
  · next i j _ _ _ _ =>
    rcases x with x | ⟨x, x'⟩ <;> rcases y with y | ⟨y, y'⟩
    · exact .inl (i x y)
    · exact .inl (cmp_eq h y ▸ x)
    · exact .inl (cmp_eq h x ▸ y)
    · exact .inr ⟨cmp_eq h y ▸ x, j x' y'⟩
  · next i _ _ => exact i x y
end
/-- in wire order -/
def Srt (lt : W → W → Bool) (f : α → Doc W) (l : List α) : Prop := l.Pairwise fun a b => (Doc.cmp lt (f a) (f b) != .gt) = true
theorem srt_sortOn (h : StrictTotal lt) (f : α → Doc W) (l : List α) : Srt lt f (Doc.sortOn lt f l) := by
  refine pairwise_mergeSort (fun a b c x y => ?_) (fun a b => ?_) l
  · cases p : Doc.cmp lt (f a) (f b) <;> cases q : Doc.cmp lt (f b) (f c) <;> simp only [p, q, reduceCtorEq, bne_self_eq_false] at x y
    · rw [cmp_trans h p q]; rfl
    · rw [← cmp_eq h q, p]; rfl
    · rw [cmp_eq h p, q]; rfl
    · rw [cmp_eq h p, q]; rfl
  · rw [cmp_swap h (f a)]; cases Doc.cmp lt (f a) (f b) <;> rfl
theorem sortOn_perm (f : α → Doc W) (l : List α) : Doc.sortOn lt f l ~ l := mergeSort_perm _ _
theorem Srt.eq (h : StrictTotal lt) {f : α → Doc W} (i : ∀ a b, f a = f b → a = b) {l l'} (p : l ~ l') (a : Srt lt f l) (b : Srt lt f l') :
    l = l' := p.eq_of_pairwise (fun x y _ _ u v => i _ _ (cmp_eq h (by
      rw [cmp_swap h (f x)] at v; cases e : Doc.cmp lt (f x) (f y) <;> simp [e] at u v ⊢))) a b
theorem cmp_congr [DecidableEq W] (g : Agree Q lt lt') : ∀ {a b : Doc W}, a.Cl Q → b.Cl Q → Doc.cmp lt' a b = Doc.cmp lt a b := by
  intro a
  induction a <;> intro b x y <;> cases b <;> simp only [Doc.cmp]
  · rw [g _ _ (cl_w.1 x) (cl_w.1 y), g _ _ (cl_w.1 y) (cl_w.1 x)]
  · next i j _ _ => rw [i (cl_cons.1 x).1 (cl_cons.1 y).1, j (cl_cons.1 x).2 (cl_cons.1 y).2]
  · next i _ => exact i x y
theorem Srt.congr [DecidableEq W] (g : Agree Q lt lt') {f : α → Doc W} {l} (c : ∀ a ∈ l, (f a).Cl Q) (a : Srt lt f l) : Srt lt' f l :=
  a.imp_of_mem fun x y u => by rw [cmp_congr g (c _ x) (c _ y)]; exact u

theorem toList_list : ∀ l : List (Doc W), (Doc.list l).toList = l | [] => rfl | _ :: l => congrArg _ (toList_list l)
theorem wire_list (lt : W → W → Bool) : ∀ l : List (Doc W), (Doc.list l).wire lt = .list (l.map (·.wire lt))
  | [] => rfl | _ :: l => congrArg _ (wire_list lt l)
theorem list_inj : ∀ {a b : List (Doc W)}, Doc.list a = Doc.list b → a = b := fun e => by
  have := congrArg Doc.toList e; rwa [toList_list, toList_list] at this
/-- equal up to order in sets: one wire form -/
theorem dp_wire (h : StrictTotal lt) {a b : Doc W} (d : DP Eq a b) : a.wire lt = b.wire lt := by
  induction d with
  | w e => rw [e] | n => rfl | nil => rfl
  | cons _ _ i j => simp only [Doc.wire, i, j]
  | set _ p i =>
    simp only [Doc.wire, i]; simp only [wire_list, toList_list]
    rw [Srt.eq h (f := id) (fun _ _ => id) (((sortOn_perm ..).trans (p.map _)).trans (sortOn_perm ..).symm) (srt_sortOn h ..) (srt_sortOn h ..)]
theorem words_list : ∀ l : List (Doc W), (Doc.list l).words = l.flatMap Doc.words
  | [] => rfl | _ :: l => congrArg _ (words_list l)
theorem words_toList : ∀ d : Doc W, d.toList.flatMap Doc.words = d.words
  | .cons _ b => congrArg _ (words_toList b) | .nil => rfl | .w _ => rfl | .n _ => rfl | .set _ => append_nil _
theorem words_wire (lt : W → W → Bool) : ∀ d : Doc W, (d.wire lt).words ~ d.words
  | .cons a b => (words_wire lt a).append (words_wire lt b) | .nil => .refl _ | .w _ => .refl _ | .n _ => .refl _
  | .set d => by
    show (Doc.list _).words ~ d.words
    rw [words_list]; exact ((sortOn_perm ..).flatMap_right _).trans (by rw [words_toList]; exact words_wire lt d)
theorem size_list : ∀ l : List (Doc W), (Doc.list l).size = (l.map fun d => max 1 d.size).sum
  | [] => rfl | _ :: l => congrArg _ (size_list l)
theorem dp_same {a b : Doc W} (d : DP Eq a b) : a.words ~ b.words ∧ a.size = b.size := by
  induction d with
  | w e => rw [e]; exact ⟨.refl _, rfl⟩ | n => exact ⟨.refl _, rfl⟩ | nil => exact ⟨.refl _, rfl⟩
  | cons _ _ i j => exact ⟨i.1.append j.1, by simp only [Doc.size, i.2, j.2]⟩
  | set _ p i =>
    refine ⟨i.1.trans ?_, i.2.trans ?_⟩
    · show (Doc.list _).words ~ (Doc.list _).words
      rw [words_list, words_list]; exact p.flatMap_right _
    · show (Doc.list _).size = (Doc.list _).size
      rw [size_list, size_list]; exact (p.map _).sum_nat
theorem dp_list {R : α → β → Prop} : ∀ {a b}, F2 (DP R) a b → DP R (.list a) (.list b)
  | _, _, .nil => .nil | _, _, .cons x y => .cons x (dp_list y)

/-- one wire form under every order -/
def WEq (a b : Doc W) : Prop := ∀ l, StrictTotal l → b.wire l = a.wire l
theorem WEq.refl (a : Doc W) : WEq a a := fun _ _ => rfl
theorem WEq.cons {a b c d : Doc W} (x : WEq a b) (y : WEq c d) : WEq (.cons a c) (.cons b d) := fun l h => by
  simp only [Doc.wire, x l h, y l h]
theorem WEq.list : ∀ {a b : List (Doc W)}, F2 WEq a b → WEq (.list a) (.list b)
  | _, _, .nil => .refl _ | _, _, .cons x y => .cons x (WEq.list y)
theorem WEq.bag {a b : List (Doc W)} (p : a ~ b) : WEq (.bag a) (.bag b) := fun l h => by
  simp only [Doc.bag, Doc.wire, wire_list, toList_list]
  rw [Srt.eq h (f := id) (fun _ _ => id) (((sortOn_perm ..).trans (p.map _)).trans (sortOn_perm ..).symm) (srt_sortOn h ..) (srt_sortOn h ..)]
theorem WEq.set {a b : Doc W} (x : WEq a b) : WEq (.set a) (.set b) := fun l h => by simp only [Doc.wire, x l h]
theorem WEq.trans {a b c : Doc W} (x : WEq a b) (y : WEq b c) : WEq a c := fun l h => (y l h).trans (x l h)

/-- both fail, or both answer and the answers are related -/
inductive OR (R : α → β → Prop) : Option α → Option β → Prop
  | none : OR R none none
  | some {a b} : R a b → OR R (some a) (some b)
namespace OR
variable {R : α → β → Prop} {S : γ → δ → Prop}
theorem bind {a b} {f : α → Option γ} {g : β → Option δ} (h : OR R a b)
    (k : ∀ x y, a = .some x → b = .some y → R x y → OR S (f x) (g y)) : OR S (a >>= f) (b >>= g) := by
  cases h with | none => exact .none | some r => exact k _ _ rfl rfl r
theorem same {a : Option α} {f : α → Option γ} {g : α → Option δ} (k : ∀ x, a = .some x → OR S (f x) (g x)) : OR S (a >>= f) (a >>= g) := by
  cases a with | none => exact .none | some x => exact k _ rfl
theorem img {a : Option α} {r : α → β} {b} (e : b = a.map r) {f : α → Option γ} {g : β → Option δ} (k : ∀ x, a = .some x → OR S (f x) (g (r x))) :
    OR S (a >>= f) (b >>= g) := by
  subst e; cases a with | none => exact .none | some x => exact k _ rfl
theorem guard {p q : Prop} [Decidable p] [Decidable q] {f : Unit → Option γ} {g : Unit → Option δ} (e : p ↔ q) (k : p → OR S (f ()) (g ())) :
    OR S (_root_.guard p >>= f) (_root_.guard q >>= g) := by
  by_cases h : p
  · simp only [_root_.guard, h, e.1 h, ite_true]; exact k h
  · simp only [_root_.guard, h, mt e.2 h, ite_false]; exact .none
theorem map {a b} {f : α → γ} {g : β → δ} (h : OR R a b) (k : ∀ x y, a = .some x → b = .some y → R x y → S (f x) (g y)) :
    OR S (a.map f) (b.map g) := by
  cases h with | none => exact .none | some r => exact .some (k _ _ rfl rfl r)
theorem imp {S : α → β → Prop} {a b} (h : OR R a b) (k : ∀ x y, a = .some x → b = .some y → R x y → S x y) : OR S a b := by
  cases h with | none => exact .none | some r => exact .some (k _ _ rfl rfl r)
theorem isSome {a b} (h : OR R a b) : b.isSome = a.isSome := by cases h <;> rfl
theorem left {a b x} (h : OR R a b) (e : a = .some x) : ∃ y, b = .some y ∧ R x y := by
  cases h with | none => cases e | some r => cases e; exact ⟨_, rfl, r⟩
theorem of {a b} (l : ∀ x, a = .some x → ∃ y, b = .some y ∧ R x y) (r : ∀ y, b = .some y → a.isSome = true) : OR R a b := by
  cases a with
  | some x => obtain ⟨y, rfl, h⟩ := l x rfl; exact .some h
  | none => cases b with | none => exact .none | some y => cases r y rfl
theorem mapM {T : ι → κ → Prop} {f : ι → Option α} {g : κ → Option β} : ∀ {l l'}, F2 T l l' →
    (∀ x ∈ l, ∀ y, T x y → OR R (f x) (g y)) → OR (F2 R) (l.mapM f) (l'.mapM g)
  | _, _, .nil, _ => .some .nil
  | _, _, .cons t r, k => by
    rw [mapM_cons, mapM_cons]
    exact (k _ (.head _) _ t).bind fun _ _ _ _ a => (mapM r fun x m => k x (.tail _ m)).bind fun _ _ _ _ b => .some (.cons a b)
theorem get {l l'} (h : F2 R l l') (i : Nat) : OR R l[i]? l'[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons a _ ih => cases i with | zero => exact .some a | succ i => exact ih i
end OR
end LedgerRules.Criterion.TwoOrders
