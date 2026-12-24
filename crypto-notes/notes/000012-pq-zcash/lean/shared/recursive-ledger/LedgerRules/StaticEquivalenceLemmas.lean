import LedgerRules.LeakEquivalence
import LedgerRules.TermOrder
/-! Static equivalence of views and equality of leaks as propositions, and the theorem that static equivalence is
    isomorphism of handle forms. Total definitions only. -/
namespace LedgerRules

/-- What a holder of a frame can compute. -/
inductive Rcp where
  | var (i : Nat) | num (k : Int) | adv (i : Nat) | H (tag : Nat) (rs : List Rcp)

mutual
/-- as symOps; a position outside the frame reads 0 -/
def Rcp.eval (φ : List Term) : Rcp → Term
  | .var i => (φ[i]?).getD (.num 0)
  | .num k => .num k
  | .adv i => .adv i
  | .H g rs => .h g (.ofList (Rcp.evalL φ rs))
def Rcp.evalL (φ : List Term) : List Rcp → List Term
  | [] => []
  | r :: rs => r.eval φ :: Rcp.evalL φ rs
end

/-- No test of equality between two computations tells the frames apart. -/
def StatEqF (φ ψ : List Term) : Prop :=
  φ.length = ψ.length ∧ ∀ r s : Rcp, r.eval φ = s.eval φ ↔ r.eval ψ = s.eval ψ

/-- The tree with its words blanked. -/
def Obs.skel (x : Obs α) : Obs Unit := x.map fun _ => ()
/-- A view as one tree. -/
def viewTree (v : List (Doc α)) : Obs α := (Doc.list v).toObs .word

/-- Some order of the sets of x has the shape of y and an equivalent frame. -/
def Obs.StaticEq (x y : Obs Term) : Prop := ∃ u, Obs.Shuf x u ∧ u.skel = y.skel ∧ StatEqF u.words y.words
def StaticEq (v v' : List (Doc Term)) : Prop := Obs.StaticEq (viewTree v) (viewTree v')
def SameLeak (a b : Doc Nat) : Prop := Obs.Iso (a.toObs .word) (b.toObs .word)
def viewWf (v : List (Doc Term)) : Bool := (v.flatMap Doc.words).all Term.wf

/-- Term.known without its shape tests; equal to it on well-formed words (kn_eq_known). -/
def Term.kn (K : List Term) : Term → Bool
  | .num _ => true | .adv _ => true | .nil => true
  | t@(.seed _) => K.contains t | t@(.coin _ _) => K.contains t
  | .cons a b => kn K a && kn K b
  | t@(.h _ a) => K.contains t || kn K a

mutual
/-- Handle form of a word: constants in clear, a hash rebuilt when its arguments are derivable, else a handle. -/
def Term.pat (φ : List Term) : Term → Obs Term
  | .num k => .tup 2 [.num k.toNat, .num (-k).toNat]
  | .adv i => .tup 3 [.num i]
  | .h g a => if a.kn φ then .tup 4 (.num g :: a.patL φ) else .word (.h g a)
  | t => .word t
def Term.patL (φ : List Term) : Term → List (Obs Term)
  | .cons a b => a.pat φ :: b.patL φ
  | _ => []
end

mutual
/-- replace each word by a marked subtree -/
def Obs.expand (p : α → Obs β) : Obs α → Obs β
  | .num n => .num n
  | .word a => .tup 0 [p a]
  | .tup t xs => .tup (t + 1) (Obs.expandL p xs)
  | .set xs => .set (Obs.expandL p xs)
def Obs.expandL (p : α → Obs β) : List (Obs α) → List (Obs β)
  | [] => []
  | x :: xs => x.expand p :: Obs.expandL p xs
end

def Obs.pat (x : Obs Term) : Obs Term := x.expand (Term.pat x.words)
def patObs (v : List (Doc Term)) : Obs Term := (viewTree v).pat

/-! ## Proofs: order, lists, trees -/

/-- The order on terms is strict and total. -/
structure LtOk : Prop where
  irrefl : ∀ a, Term.lt a a = false
  trans : ∀ a b c, Term.lt a b = true → Term.lt b c = true → Term.lt a c = true
  total : ∀ a b, Term.lt a b = false → Term.lt b a = false → a = b

theorem perm_map_inv (g : α → β) : ∀ (zs : List β) (xs : List α), (xs.map g).Perm zs → ∃ us, xs.Perm us ∧ zs = us.map g
  | [], xs, h => ⟨xs, .refl _, (List.Perm.eq_nil h).symm⟩
  | z :: zs, xs, h => by
    have hz : z ∈ xs.map g := h.symm.subset (List.mem_cons_self ..)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
    have p : (s ++ x :: t).Perm (x :: (s ++ t)) := List.perm_middle
    have q : ((s ++ t).map g).Perm zs := ((p.map g).symm.trans h).cons_inv
    obtain ⟨us, h1, h2⟩ := perm_map_inv g zs _ q
    exact ⟨x :: us, p.trans (h1.cons x), by simp [h2]⟩

inductive All2 (R : α → β → Prop) : List α → List β → Prop
  | nil : All2 R [] []
  | cons {a b l m} : R a b → All2 R l m → All2 R (a :: l) (b :: m)
theorem All2.length {R : α → β → Prop} {l m} (h : All2 R l m) : l.length = m.length := by
  induction h <;> simp [*]
theorem All2.get {R : α → β → Prop} {l m} (h : All2 R l m) : ∀ (i : Nat) a, l[i]? = some a → ∃ b, m[i]? = some b ∧ R a b := by
  induction h with
  | nil => simp
  | cons r _ ih => intro i a e; cases i with
    | zero => simp at e; subst e; exact ⟨_, by simp, r⟩
    | succ i => simpa using ih i a (by simpa using e)
theorem All2.of_get {R : α → β → Prop} : ∀ {l m}, l.length = m.length → (∀ (i : Nat) a b, l[i]? = some a → m[i]? = some b → R a b) → All2 R l m
  | [], [], _, _ => .nil
  | a :: _, b :: _, e, h => .cons (h 0 a b rfl rfl) (All2.of_get (by simpa using e) fun i x y p q => h (i + 1) x y (by simpa using p) (by simpa using q))
  | [], _ :: _, e, _ => by simp at e
  | _ :: _, [], e, _ => by simp at e
theorem All2.flip {R : α → β → Prop} {S : β → α → Prop} {l m} (h : All2 R l m) (f : ∀ a ∈ l, ∀ b, R a b → S b a) : All2 S m l := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ (by simp) _ r) (ih fun a ha => f a (by simp [ha]))
theorem All2.imp {R S : α → β → Prop} {l m} (h : All2 R l m) (f : ∀ a b, R a b → S a b) : All2 S l m := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (f _ _ r) ih

namespace Obs
theorem bindL_eq (f : α → Obs β) : ∀ l, bindL f l = l.map (bind f)
  | [] => by simp [bindL] | x :: l => by simp [bindL, bindL_eq f l]
theorem expandL_eq (f : α → Obs β) : ∀ l, expandL f l = l.map (expand f)
  | [] => by simp [expandL] | x :: l => by simp [expandL, expandL_eq f l]
theorem ShufL.perm_right {bs cs : List (Obs α)} (p : bs.Perm cs) : ∀ {as}, ShufL as bs → ∃ us, as.Perm us ∧ ShufL us cs := by
  induction p with
  | nil => intro as h; exact ⟨as, .refl _, h⟩
  | cons a _ ih => intro as h; cases h with
    | cons h1 h2 => obtain ⟨us, p, q⟩ := ih h2; exact ⟨_ :: us, p.cons _, .cons h1 q⟩
  | swap a b l => intro as h; cases h with
    | cons h1 h2 => cases h2 with
      | cons h2 h3 => exact ⟨_, .swap _ _ _, .cons h2 (.cons h1 h3)⟩
  | trans _ _ i j => intro as h; obtain ⟨us, p, q⟩ := i h; obtain ⟨vs, p', q'⟩ := j q; exact ⟨vs, p.trans p', q'⟩
mutual
theorem Shuf.refl : ∀ x : Obs α, Shuf x x
  | .num n => .num n | .word a => .word a | .tup t xs => .tup t (ShufL.refl xs) | .set xs => .set (.refl _) (ShufL.refl xs)
theorem ShufL.refl : ∀ xs : List (Obs α), ShufL xs xs
  | [] => .nil | x :: xs => .cons (Shuf.refl x) (ShufL.refl xs)
end
mutual
theorem Shuf.symm : ∀ (y : Obs α) {x}, Shuf x y → Shuf y x
  | .num _, _, h => by cases h; exact .num _
  | .word _, _, h => by cases h; exact .word _
  | .tup _ ys, _, h => by cases h with | tup _ h => exact .tup _ (ShufL.symm ys h)
  | .set ys, _, h => by
    cases h with | set p h => obtain ⟨us, p', q⟩ := (ShufL.symm ys h).perm_right p.symm; exact .set p' q
theorem ShufL.symm : ∀ (ys : List (Obs α)) {xs}, ShufL xs ys → ShufL ys xs
  | [], _, h => by cases h; exact .nil
  | y :: ys, _, h => by cases h with | cons a b => exact .cons (Shuf.symm y a) (ShufL.symm ys b)
end
mutual
theorem Shuf.trans : ∀ (z : Obs α) {x y}, Shuf x y → Shuf y z → Shuf x z
  | .num _, _, _, h, k => by cases k; exact h
  | .word _, _, _, h, k => by cases k; exact h
  | .tup _ zs, _, _, h, k => by cases k with | tup _ k => cases h with | tup _ h => exact .tup _ (ShufL.trans zs h k)
  | .set zs, _, _, h, k => by
    cases k with | set p k => cases h with | set q h =>
      obtain ⟨us, p', h'⟩ := h.perm_right p; exact .set (q.trans p') (ShufL.trans zs h' k)
theorem ShufL.trans : ∀ (zs : List (Obs α)) {xs ys}, ShufL xs ys → ShufL ys zs → ShufL xs zs
  | [], _, _, h, k => by cases k; exact h
  | z :: zs, _, _, h, k => by cases k with | cons a b => cases h with | cons c d => exact .cons (Shuf.trans z c a) (ShufL.trans zs d b)
end
mutual
theorem Shuf.bind (f : α → Obs β) : ∀ (y : Obs α) {x}, Shuf x y → Shuf (x.bind f) (y.bind f)
  | .num _, _, h => by cases h; exact Shuf.refl _
  | .word _, _, h => by cases h; exact Shuf.refl _
  | .tup _ ys, _, h => by cases h with | tup _ h => simp only [Obs.bind]; exact .tup _ (ShufL.bind f ys h)
  | .set ys, _, h => by
    cases h with | set p h => simp only [Obs.bind]; exact .set (by rw [bindL_eq, bindL_eq]; exact p.map _) (ShufL.bind f ys h)
theorem ShufL.bind (f : α → Obs β) : ∀ (ys : List (Obs α)) {xs}, ShufL xs ys → ShufL (bindL f xs) (bindL f ys)
  | [], _, h => by cases h; exact .nil
  | y :: ys, _, h => by cases h with | cons a b => simp only [bindL]; exact .cons (Shuf.bind f y a) (ShufL.bind f ys b)
end
mutual
theorem acc_eq : ∀ (x : Obs α) (acc), wordsAcc x acc = x.words ++ acc
  | .num _, _ => by simp [words, wordsAcc] | .word _, _ => by simp [words, wordsAcc]
  | .tup _ xs, acc => by simp [words, wordsAcc, accL_eq xs]
  | .set xs, acc => by simp [words, wordsAcc, accL_eq xs]
theorem accL_eq : ∀ (xs : List (Obs α)) (acc), wordsAccL xs acc = xs.flatMap words ++ acc
  | [], _ => by simp [wordsAccL]
  | x :: xs, acc => by simp [wordsAccL, acc_eq x, accL_eq xs]
end
@[simp] theorem words_num (n) : (num n : Obs α).words = [] := by simp [words, wordsAcc]
@[simp] theorem words_word (a : α) : (word a).words = [a] := by simp [words, wordsAcc]
@[simp] theorem words_tup (t) (xs : List (Obs α)) : (tup t xs).words = xs.flatMap words := by simp [words, wordsAcc, accL_eq]
@[simp] theorem words_set (xs : List (Obs α)) : (set xs).words = xs.flatMap words := by simp [words, wordsAcc, accL_eq]
mutual
theorem Shuf.words : ∀ (y : Obs α) {x}, Shuf x y → x.words.Perm y.words
  | .num _, _, h => by cases h; exact .refl _
  | .word _, _, h => by cases h; exact .refl _
  | .tup _ ys, _, h => by cases h with | tup _ h => simpa using ShufL.words ys h
  | .set ys, _, h => by cases h with | set p h => simpa using (p.flatMap_right _).trans (ShufL.words ys h)
theorem ShufL.words : ∀ (ys : List (Obs α)) {xs}, ShufL xs ys → (xs.flatMap Obs.words).Perm (ys.flatMap Obs.words)
  | [], _, h => by cases h; exact .refl _
  | y :: ys, _, h => by cases h with | cons a b => simpa using (Shuf.words y a).append (ShufL.words ys b)
end
end Obs

/-! ## Aligned trees -/
namespace Obs
mutual
/-- same ordered shape, words related by R -/
def Al (R : α → β → Prop) : Obs α → Obs β → Prop
  | .num n, y => y = .num n
  | .word a, y => ∃ b, y = .word b ∧ R a b
  | .tup t xs, y => ∃ ys, y = .tup t ys ∧ AlL R xs ys
  | .set xs, y => ∃ ys, y = .set ys ∧ AlL R xs ys
def AlL (R : α → β → Prop) : List (Obs α) → List (Obs β) → Prop
  | [], ys => ys = []
  | x :: xs, ys => ∃ y zs, ys = y :: zs ∧ Al R x y ∧ AlL R xs zs
end
abbrev blank : α → Obs Unit := fun _ => word ()
theorem skel_eq (x : Obs α) : x.skel = x.bind blank := rfl
mutual
theorem Al.out {R : α → β → Prop} : ∀ (x : Obs α) {y}, Al R x y →
    x.bind blank = y.bind blank ∧ ∀ {a b}, All2 R a b → All2 R (wordsAcc x a) (wordsAcc y b)
  | .num _, _, h => by simp only [Al] at h; subst h; exact ⟨by simp [bind], fun h => by simpa [wordsAcc] using h⟩
  | .word _, _, h => by
    simp only [Al] at h; obtain ⟨b, rfl, r⟩ := h; exact ⟨by simp [bind], fun h => by simpa [wordsAcc] using .cons r h⟩
  | .tup _ xs, _, h => by
    simp only [Al] at h; obtain ⟨ys, rfl, r⟩ := h; have := AlL.out xs r
    exact ⟨by simp [bind, this.1], fun h => by simp only [wordsAcc]; exact this.2 h⟩
  | .set xs, _, h => by
    simp only [Al] at h; obtain ⟨ys, rfl, r⟩ := h; have := AlL.out xs r
    exact ⟨by simp [bind, this.1], fun h => by simp only [wordsAcc]; exact this.2 h⟩
theorem AlL.out {R : α → β → Prop} : ∀ (xs : List (Obs α)) {ys}, AlL R xs ys →
    bindL blank xs = bindL blank ys ∧ ∀ {a b}, All2 R a b → All2 R (wordsAccL xs a) (wordsAccL ys b)
  | [], _, h => by simp only [AlL] at h; subst h; exact ⟨by simp [bindL], fun h => by simpa [wordsAccL] using h⟩
  | x :: xs, _, h => by
    simp only [AlL] at h; obtain ⟨y, zs, rfl, r, s⟩ := h; have p := Al.out x r; have q := AlL.out xs s
    exact ⟨by simp [bindL, p.1, q.1], fun h => by simp only [wordsAccL]; exact p.2 (q.2 h)⟩
end
mutual
theorem Al.intro {R : α → β → Prop} : ∀ (x : Obs α) (y : Obs β) {a b}, x.bind blank = y.bind blank →
    All2 R (wordsAcc x a) (wordsAcc y b) → Al R x y ∧ All2 R a b
  | .num _, y, _, _, e, h => by cases y <;> simp [bind] at e; subst e; exact ⟨by simp [Al], by simpa [wordsAcc] using h⟩
  | .word _, y, _, _, e, h => by
    cases y <;> simp [bind] at e
    simp only [wordsAcc] at h; cases h with | cons r h => exact ⟨by simp only [Al]; exact ⟨_, rfl, r⟩, h⟩
  | .tup _ xs, y, _, _, e, h => by
    cases y <;> simp [bind] at e
    simp only [wordsAcc] at h; have := AlL.intro xs _ e.2 h
    exact ⟨by simp only [Al]; exact ⟨_, by rw [e.1], this.1⟩, this.2⟩
  | .set xs, y, _, _, e, h => by
    cases y <;> simp [bind] at e
    simp only [wordsAcc] at h; have := AlL.intro xs _ e h
    exact ⟨by simp only [Al]; exact ⟨_, rfl, this.1⟩, this.2⟩
theorem AlL.intro {R : α → β → Prop} : ∀ (xs : List (Obs α)) (ys : List (Obs β)) {a b}, bindL blank xs = bindL blank ys →
    All2 R (wordsAccL xs a) (wordsAccL ys b) → AlL R xs ys ∧ All2 R a b
  | [], ys, _, _, e, h => by cases ys <;> simp [bindL] at e; exact ⟨by simp [AlL], by simpa [wordsAccL] using h⟩
  | x :: xs, ys, _, _, e, h => by
    cases ys <;> simp [bindL] at e
    simp only [wordsAccL] at h; have p := Al.intro x _ e.1 h; have q := AlL.intro xs _ e.2 p.2
    exact ⟨by simp only [AlL]; exact ⟨_, _, rfl, p.1, q.1⟩, q.2⟩
end
theorem al_iff {R : α → β → Prop} (x : Obs α) (y : Obs β) : Al R x y ↔ x.skel = y.skel ∧ All2 R x.words y.words :=
  ⟨fun h => ⟨(Al.out x h).1, (Al.out x h).2 .nil⟩, fun h => (Al.intro x y h.1 h.2).1⟩

mutual
theorem split (p : α → Obs γ) (q : β → Obs γ) : ∀ (y : Obs β) (x : Obs α), Shuf (x.expand p) (y.expand q) →
    ∃ u, Shuf x u ∧ Al (fun a b => Shuf (p a) (q b)) u y
  | .num n, x, h => by
    cases x <;> simp only [expand] at h <;> cases h
    exact ⟨_, .num _, by simp [Al]⟩
  | .word b, x, h => by
    cases x <;> simp only [expand] at h <;> cases h
    rename_i a h; cases h with | cons h _ => exact ⟨_, .word a, by simp only [Al]; exact ⟨_, rfl, h⟩⟩
  | .tup t ys, x, h => by
    cases x <;> simp only [expand] at h <;> cases h
    rename_i xs h; obtain ⟨us, a, b⟩ := splitL p q ys xs h
    exact ⟨_, .tup t a, by simp only [Al]; exact ⟨_, rfl, b⟩⟩
  | .set ys, x, h => by
    cases x <;> simp only [expand] at h <;> cases h
    rename_i xs zs pm h
    rw [expandL_eq] at pm
    obtain ⟨ws, p1, rfl⟩ := perm_map_inv _ _ _ pm
    rw [← expandL_eq] at h
    obtain ⟨us, a, b⟩ := splitL p q ys ws h
    exact ⟨_, .set p1 a, by simp only [Al]; exact ⟨_, rfl, b⟩⟩
theorem splitL (p : α → Obs γ) (q : β → Obs γ) : ∀ (ys : List (Obs β)) (xs : List (Obs α)), ShufL (expandL p xs) (expandL q ys) →
    ∃ us, ShufL xs us ∧ AlL (fun a b => Shuf (p a) (q b)) us ys
  | [], xs, h => by
    cases xs <;> simp only [expandL] at h <;> cases h
    exact ⟨_, .nil, by simp [AlL]⟩
  | y :: ys, xs, h => by
    cases xs <;> simp only [expandL] at h <;> cases h
    rename_i x xs a b
    obtain ⟨u, a1, a2⟩ := split p q y x a; obtain ⟨us, b1, b2⟩ := splitL p q ys xs b
    exact ⟨_, .cons a1 b1, by simp only [AlL]; exact ⟨_, _, rfl, a2, b2⟩⟩
end
mutual
theorem join (p : α → Obs γ) (q : β → Obs γ) : ∀ (u : Obs α) {x y}, Shuf x u → Al (fun a b => Shuf (p a) (q b)) u y →
    Shuf (x.expand p) (y.expand q)
  | .num _, _, _, h, k => by cases h; simp only [Al] at k; subst k; simp only [expand]; exact .num _
  | .word _, _, _, h, k => by
    cases h; simp only [Al] at k; obtain ⟨b, rfl, r⟩ := k; simp only [expand]; exact .tup _ (.cons r .nil)
  | .tup _ us, _, _, h, k => by
    cases h with | tup _ h =>
    simp only [Al] at k; obtain ⟨ys, rfl, r⟩ := k; simp only [expand]; exact .tup _ (joinL p q us h r)
  | .set us, _, _, h, k => by
    cases h with | set pm h =>
    simp only [Al] at k; obtain ⟨ys, rfl, r⟩ := k; simp only [expand]
    exact .set (by rw [expandL_eq, expandL_eq]; exact pm.map _) (joinL p q us h r)
theorem joinL (p : α → Obs γ) (q : β → Obs γ) : ∀ (us : List (Obs α)) {xs ys}, ShufL xs us → AlL (fun a b => Shuf (p a) (q b)) us ys →
    ShufL (expandL p xs) (expandL q ys)
  | [], _, _, h, k => by cases h; simp only [AlL] at k; subst k; simp only [expandL]; exact .nil
  | u :: us, _, _, h, k => by
    cases h with | cons a b =>
    simp only [AlL] at k; obtain ⟨y, zs, rfl, r, s⟩ := k; simp only [expandL]; exact .cons (join p q u a r) (joinL p q us b s)
end
mutual
theorem expand_bind (p : α → Obs β) (f : β → Obs γ) : ∀ x : Obs α, (x.expand p).bind f = x.expand fun a => (p a).bind f
  | .num _ => by simp [expand, bind] | .word _ => by simp [expand, bind, bindL]
  | .tup _ xs => by simp [expand, bind, expandL_bind p f xs] | .set xs => by simp [expand, bind, expandL_bind p f xs]
theorem expandL_bind (p : α → Obs β) (f : β → Obs γ) : ∀ xs, bindL f (expandL p xs) = expandL (fun a => (p a).bind f) xs
  | [] => by simp [expandL, bindL] | x :: xs => by simp [expandL, bindL, expand_bind p f x, expandL_bind p f xs]
end
mutual
theorem expand_words (p : α → Obs β) : ∀ x : Obs α, (x.expand p).words = x.words.flatMap fun a => (p a).words
  | .num _ => by simp [expand] | .word _ => by simp [expand]
  | .tup _ xs => by simp [expand, expandL_words p xs] | .set xs => by simp [expand, expandL_words p xs]
theorem expandL_words (p : α → Obs β) : ∀ xs, (expandL p xs).flatMap words = (xs.flatMap words).flatMap fun a => (p a).words
  | [] => by simp [expandL] | x :: xs => by simp [expandL, expand_words p x, expandL_words p xs]
end
mutual
theorem bind_back (f : α → β) (g : β → α) : ∀ x : Obs α, (∀ a ∈ x.words, g (f a) = a) →
    (x.bind fun a => word (f a)).bind (fun b => word (g b)) = x
  | .num _, _ => by simp [bind] | .word a, h => by simp [bind, h a (by simp)]
  | .tup _ xs, h => by simp only [bind]; rw [bindL_back f g xs (by simpa using h)]
  | .set xs, h => by simp only [bind]; rw [bindL_back f g xs (by simpa using h)]
theorem bindL_back (f : α → β) (g : β → α) : ∀ xs : List (Obs α), (∀ a ∈ xs.flatMap words, g (f a) = a) →
    bindL (fun b => word (g b)) (bindL (fun a => word (f a)) xs) = xs
  | [], _ => by simp [bindL]
  | x :: xs, h => by
    simp only [bindL]; rw [bind_back f g x fun a m => h a (by simp [m]), bindL_back f g xs fun a m => h a (by simp only [List.flatMap_cons, List.mem_append]; exact .inr m)]
end
end Obs
/-- a left inverse of f on a list on which f is injective -/
theorem left_inv [DecidableEq β] [Inhabited α] (f : α → β) (l : List α) (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    ∃ g : β → α, ∀ a ∈ l, g (f a) = a := by
  refine ⟨fun b => (l.find? fun a => f a = b).getD default, fun a m => ?_⟩
  cases e : l.find? fun c => decide (f c = f a) with
  | none => have := List.find?_eq_none.1 e a m; simp at this
  | some c => simp only [e, Option.getD_some]; exact h c (List.mem_of_find?_eq_some e) a m (by simpa using List.find?_some e)

/-! ## Frames -/
mutual
/-- Term.wf in the form the proofs use: arguments are proper lists of words. -/
def Term.swf : Term → Bool
  | .h _ a => a.swfL
  | .nil | .cons .. => false
  | _ => true
def Term.swfL : Term → Bool
  | .nil => true
  | .cons a b => a.swf && b.swfL
  | _ => false
end

def mkT : Nat → List Term → Term
  | 2, [.num a, .num b] => .num (a - b)
  | 3, [.num i] => .adv i.toNat
  | 4, .num g :: r => .h g.toNat (.ofList r)
  | _, _ => .nil
mutual
/-- read a handle form back as a term -/
def unpat : Obs Term → Term
  | .num n => .num n
  | .word t => t
  | .tup g xs => mkT g (unpatL xs)
  | .set _ => .nil
def unpatL : List (Obs Term) → List Term
  | [] => []
  | x :: xs => unpat x :: unpatL xs
end
theorem unpatL_eq : ∀ l, unpatL l = l.map unpat
  | [] => by simp [unpatL] | x :: l => by simp [unpatL, unpatL_eq l]
mutual
theorem unpat_shuf : ∀ (y : Obs Term) {x}, Obs.Shuf x y → unpat x = unpat y
  | .num _, _, h => by cases h; rfl
  | .word _, _, h => by cases h; rfl
  | .tup _ ys, _, h => by cases h with | tup _ h => simp only [unpat]; rw [unpatL_shuf ys h]
  | .set _, _, h => by cases h; simp only [unpat]
theorem unpatL_shuf : ∀ (ys : List (Obs Term)) {xs}, Obs.ShufL xs ys → unpatL xs = unpatL ys
  | [], _, h => by cases h; rfl
  | y :: ys, _, h => by cases h with | cons a b => simp only [unpatL]; rw [unpat_shuf y a, unpatL_shuf ys b]
end
theorem args_ofList : ∀ l, (Term.ofList l).args = l
  | [] => rfl | a :: l => by simp [Term.ofList, Term.args, args_ofList l]
theorem ofList_args : ∀ a : Term, a.swfL = true → Term.ofList a.args = a := by
  intro a; induction a <;> simp_all [Term.swfL, Term.args, Term.ofList]
theorem patL_ofList (φ) : ∀ l, (Term.ofList l).patL φ = l.map (Term.pat φ)
  | [] => by simp [Term.ofList, Term.patL] | a :: l => by simp [Term.ofList, Term.patL, patL_ofList φ l]
theorem known_ofList (φ) : ∀ l, (Term.ofList l).kn φ = l.all (Term.kn φ)
  | [] => by simp [Term.ofList, Term.kn] | a :: l => by simp [Term.ofList, Term.kn, known_ofList φ l]
theorem unpat_pat (φ) : ∀ t : Term, (t.swf = true → unpat (t.pat φ) = t) ∧ (t.swfL = true → unpatL (t.patL φ) = t.args) := by
  intro t; induction t with
  | num k => simp [Term.pat, unpat, unpatL, mkT, Term.swfL]; omega
  | cons a b i j => simp [Term.swf, Term.swfL, Term.patL, unpatL, Term.args]; intro p q; exact ⟨i.1 p, j.2 q⟩
  | h g a i =>
    simp only [Term.swf, Term.swfL, Term.pat]; refine ⟨fun w => ?_, by simp⟩
    split <;> simp [unpat, unpatL, mkT, i.2 w, ofList_args a w]
  | _ => simp [Term.pat, Term.patL, unpat, unpatL, mkT, Term.swf, Term.swfL, Term.args]
theorem known_mem {φ : List Term} {t : Term} (w : t.swf = true) (m : t ∈ φ) : t.kn φ = true := by
  cases t <;> simp_all [Term.kn, Term.swf]
theorem known_congr {φ ψ : List Term} (h : ∀ t, t ∈ φ ↔ t ∈ ψ) : ∀ t : Term, t.kn φ = t.kn ψ := by
  have c : ∀ t, φ.contains t = ψ.contains t := fun t => by rw [Bool.eq_iff_iff]; simp [h]
  intro t; induction t <;> simp only [Term.kn, *]
theorem pat_congr {φ ψ : List Term} (h : ∀ t, t ∈ φ ↔ t ∈ ψ) : ∀ t : Term, t.pat φ = t.pat ψ ∧ t.patL φ = t.patL ψ := by
  intro t; induction t <;> simp only [Term.pat, Term.patL, known_congr h, and_self, *]
theorem evalL_eq (φ) : ∀ l, Rcp.evalL φ l = l.map (Rcp.eval φ)
  | [] => by simp [Rcp.evalL] | x :: l => by simp [Rcp.evalL, evalL_eq φ l]
abbrev WfF (φ : List Term) : Prop := ∀ t ∈ φ, t.swf = true
mutual
theorem eval_known {φ} (w : WfF φ) : ∀ r : Rcp, (r.eval φ).kn φ = true
  | .var i => by
    simp only [Rcp.eval]
    cases e : φ[i]? with
    | none => simp [Term.kn]
    | some t => have m := List.mem_of_getElem? e; exact known_mem (w t m) m
  | .num _ => by simp [Rcp.eval, Term.kn] | .adv _ => by simp [Rcp.eval, Term.kn]
  | .H _ rs => by simp only [Rcp.eval, Term.kn, known_ofList, evalL_known w rs, Bool.or_true]
theorem evalL_known {φ} (w : WfF φ) : ∀ rs : List Rcp, (Rcp.evalL φ rs).all (Term.kn φ) = true
  | [] => by simp [Rcp.evalL]
  | r :: rs => by simp only [Rcp.evalL, List.all_cons, eval_known w r, evalL_known w rs, Bool.and_self]
end
/-- the handle forms match under the renaming f -/
abbrev Mt (φ ψ : List Term) (f : Term → Term) (a b : Term) : Prop := Obs.Shuf ((a.pat φ).map f) (b.pat ψ)
def sigma (φ : List Term) (f : Term → Term) (t : Term) : Term := unpat ((t.pat φ).map f)
theorem sigma_list (φ f) (l : List Term) : unpatL (Obs.bindL (fun a => .word (f a)) (l.map (Term.pat φ))) = l.map (sigma φ f) := by
  rw [unpatL_eq, Obs.bindL_eq]; simp [sigma, Obs.map]
mutual
theorem hom {φ ψ f} (w : WfF φ) (w' : WfF ψ) (A : All2 (Mt φ ψ f) φ ψ) : ∀ r : Rcp, sigma φ f (r.eval φ) = r.eval ψ
  | .var i => by
    simp only [Rcp.eval]
    cases e : φ[i]? with
    | none =>
      have : ψ[i]? = none := by rw [List.getElem?_eq_none_iff] at e ⊢; rw [← A.length]; exact e
      simp [this, sigma, Term.pat, Obs.map, Obs.bind, Obs.bindL, unpat, unpatL, mkT]
    | some t =>
      obtain ⟨b, hb, m⟩ := A.get i t e
      simp only [hb, Option.getD_some, sigma]
      rw [unpat_shuf _ m]; exact (unpat_pat ψ b).1 (w' b (List.mem_of_getElem? hb))
  | .num k => by simp [Rcp.eval, sigma, Term.pat, Obs.map, Obs.bind, Obs.bindL, unpat, unpatL, mkT]; omega
  | .adv _ => by simp [Rcp.eval, sigma, Term.pat, Obs.map, Obs.bind, Obs.bindL, unpat, unpatL, mkT]
  | .H g rs => by
    simp only [Rcp.eval, sigma, Term.pat, known_ofList, evalL_known w rs, ite_true, Obs.map, Obs.bind, Obs.bindL, unpat, unpatL,
      patL_ofList, sigma_list, homL w w' A rs, mkT, Int.toNat_natCast]
theorem homL {φ ψ f} (w : WfF φ) (w' : WfF ψ) (A : All2 (Mt φ ψ f) φ ψ) :
    ∀ rs : List Rcp, (Rcp.evalL φ rs).map (sigma φ f) = Rcp.evalL ψ rs
  | [] => by simp [Rcp.evalL]
  | r :: rs => by simp only [Rcp.evalL, List.map_cons, hom w w' A r, homL w w' A rs]
end
abbrev handles (φ : List Term) : List Term := φ.flatMap fun t => (t.pat φ).words
abbrev InjOn (f : α → β) (l : List α) : Prop := ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b

theorem statEqF_of_match {φ ψ f} (w : WfF φ) (w' : WfF ψ) (inj : InjOn f (handles φ))
    (A : All2 (Mt φ ψ f) φ ψ) : StatEqF φ ψ := by
  obtain ⟨g, hg⟩ := left_inv f _ inj
  have B : All2 (Mt ψ φ g) ψ φ := A.flip fun a m b h => by
    have k := Obs.Shuf.bind (fun b => Obs.word (g b)) _ h
    simp only [Obs.map] at k
    rw [Obs.bind_back f g _ fun c hc => hg c (List.mem_flatMap.2 ⟨a, m, hc⟩)] at k
    exact Obs.Shuf.symm _ k
  refine ⟨A.length, fun r s => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← hom w w' A r, ← hom w w' A s, e]
  · rw [← hom w' w B r, ← hom w' w B s, e]

/-- Isomorphic handle forms are statically equivalent (the direction that privacy proofs use). -/
theorem Obs.staticEq_of_iso {x y : Obs Term} (w : WfF x.words) (w' : WfF y.words) (h : Obs.Iso x.pat y.pat) :
    Obs.StaticEq x y := by
  obtain ⟨f, inj, h⟩ := h
  simp only [Obs.pat, Obs.map, Obs.expand_bind] at h
  obtain ⟨u, su, al⟩ := Obs.split _ _ y x h
  have pm := Obs.Shuf.words u su
  have e : Term.pat x.words = Term.pat u.words := funext fun t => (pat_congr (fun _ => pm.mem_iff) t).1
  rw [Obs.al_iff] at al
  refine ⟨u, su, al.1, statEqF_of_match (f := f) (fun t m => w t (pm.mem_iff.2 m)) w' ?_ ?_⟩
  · have sub : ∀ a ∈ handles u.words, a ∈ x.pat.words := fun a m => by
      rw [Obs.pat, Obs.expand_words, e]; exact (pm.flatMap_right _).mem_iff.2 m
    exact fun a m b m' => inj a (sub a m) b (sub b m')
  · rw [e] at al; exact al.2

/-! ## The converse -/
def Term.made (φ : List Term) : Term → Bool
  | .num _ | .adv _ => true
  | .h _ a => a.kn φ
  | _ => false
theorem pat_handle {φ : List Term} {t : Term} (h : t.made φ = false) : t.pat φ = .word t := by
  cases t <;> simp_all [Term.made, Term.pat]
theorem getElem?_idx {φ : List Term} {t : Term} (m : t ∈ φ) : φ[φ.idxOf t]? = some t := by
  have l := List.idxOf_lt_length_of_mem m
  rw [List.getElem?_eq_getElem l, List.getElem_idxOf]
theorem eval_idx {φ : List Term} {t : Term} (m : t ∈ φ) : (Rcp.var (φ.idxOf t)).eval φ = t := by
  simp [Rcp.eval, getElem?_idx m]
/-- known means: some recipe yields it -/
theorem complete (φ) : ∀ t : Term, (t.swf = true → t.kn φ = true → ∃ r : Rcp, r.eval φ = t) ∧
    (t.swfL = true → t.kn φ = true → ∃ rs, Rcp.evalL φ rs = t.args) := by
  intro t; induction t with
  | num k => exact ⟨fun _ _ => ⟨.num k, by simp [Rcp.eval]⟩, by simp [Term.swfL]⟩
  | adv k => exact ⟨fun _ _ => ⟨.adv k, by simp [Rcp.eval]⟩, by simp [Term.swfL]⟩
  | seed p => exact ⟨fun _ k => ⟨_, eval_idx (by simpa [Term.kn] using k)⟩, by simp [Term.swfL]⟩
  | coin p q => exact ⟨fun _ k => ⟨_, eval_idx (by simpa [Term.kn] using k)⟩, by simp [Term.swfL]⟩
  | nil => exact ⟨by simp [Term.swf], fun _ _ => ⟨[], by simp [Rcp.evalL, Term.args]⟩⟩
  | cons a b i j =>
    refine ⟨by simp [Term.swf], fun w k => ?_⟩
    simp only [Term.swfL, Term.kn, Bool.and_eq_true] at w k
    obtain ⟨r, e⟩ := i.1 w.1 k.1; obtain ⟨rs, e'⟩ := j.2 w.2 k.2
    exact ⟨r :: rs, by simp [Rcp.evalL, Term.args, e, e']⟩
  | h g a i =>
    refine ⟨fun w k => ?_, by simp [Term.swfL]⟩
    simp only [Term.swf, Term.kn, Bool.or_eq_true] at w k
    cases k with
    | inl k => exact ⟨_, eval_idx (by simpa using k)⟩
    | inr k => obtain ⟨rs, e⟩ := i.2 w k; exact ⟨.H g rs, by simp [Rcp.eval, e, ofList_args a w]⟩
theorem kn_iff {φ} (w : WfF φ) {t : Term} (wt : t.swf = true) : t.kn φ = true ↔ ∃ r : Rcp, r.eval φ = t :=
  ⟨(complete φ t).1 wt, fun ⟨r, e⟩ => e ▸ eval_known w r⟩
theorem built_complete {φ} {t : Term} (w : t.swf = true) (b : t.made φ = true) :
    ∃ q : Rcp, q.eval φ = t ∧ ∀ χ, WfF χ → (q.eval χ).made χ = true := by
  cases t with
  | num k => exact ⟨.num k, by simp [Rcp.eval], by simp [Rcp.eval, Term.made]⟩
  | adv k => exact ⟨.adv k, by simp [Rcp.eval], by simp [Rcp.eval, Term.made]⟩
  | h g a =>
    simp only [Term.swf, Term.made] at w b
    obtain ⟨rs, e⟩ := (complete φ a).2 w b
    exact ⟨.H g rs, by simp [Rcp.eval, e, ofList_args a w], fun χ c => by simp only [Rcp.eval, Term.made, known_ofList, evalL_known c rs]⟩
  | _ => simp [Term.made] at b
/-- the word at the same position of the other frame -/
def across (φ ψ : List Term) (t : Term) : Term := (Rcp.var (φ.idxOf t)).eval ψ
theorem handle_case {φ ψ} (w : WfF φ) (w' : WfF ψ) (E : StatEqF φ ψ) {t : Term} (wt : t.swf = true) (nb : t.made φ = false)
    (r : Rcp) (e : r.eval φ = t) : Mt φ ψ (across φ ψ) t (r.eval ψ) := by
  have k : t.kn φ = true := e ▸ eval_known w r
  have m : t ∈ φ := by cases t <;> simp_all [Term.made, Term.kn, Term.swf]
  have e1 : r.eval ψ = across φ ψ t := (E.2 r _).1 (e.trans (eval_idx m).symm)
  have l : φ.idxOf t < ψ.length := E.1 ▸ List.idxOf_lt_length_of_mem m
  have m' : across φ ψ t ∈ ψ := by simp [across, Rcp.eval, List.getElem?_eq_getElem l]
  have nb' : (across φ ψ t).made ψ = false := by
    cases b : (across φ ψ t).made ψ
    · rfl
    · obtain ⟨q, e2, hq⟩ := built_complete (w' _ m') b
      have := hq φ w
      rw [(E.2 q (.var (φ.idxOf t))).2 e2, eval_idx m, nb] at this; cases this
  simp only [Mt, e1, pat_handle nb, pat_handle nb', Obs.map, Obs.bind]; exact .word _
theorem transfer {φ ψ} (w : WfF φ) (w' : WfF ψ) (E : StatEqF φ ψ) : ∀ t : Term,
    (t.swf = true → ∀ r : Rcp, r.eval φ = t → Mt φ ψ (across φ ψ) t (r.eval ψ)) ∧
    (t.swfL = true → ∀ rs, Rcp.evalL φ rs = t.args →
      Obs.ShufL (Obs.bindL (fun a => .word (across φ ψ a)) (t.patL φ)) ((Rcp.evalL ψ rs).map (Term.pat ψ))) := by
  intro t; induction t with
  | num k =>
    refine ⟨fun _ r e => ?_, by simp [Term.swfL]⟩
    rw [(E.2 r (.num k)).1 (by simpa [Rcp.eval] using e)]
    simp only [Mt, Rcp.eval, Term.pat, Obs.map, Obs.bind, Obs.bindL]; exact Obs.Shuf.refl _
  | adv k =>
    refine ⟨fun _ r e => ?_, by simp [Term.swfL]⟩
    rw [(E.2 r (.adv k)).1 (by simpa [Rcp.eval] using e)]
    simp only [Mt, Rcp.eval, Term.pat, Obs.map, Obs.bind, Obs.bindL]; exact Obs.Shuf.refl _
  | seed p => exact ⟨fun wt => handle_case w w' E wt rfl, by simp [Term.swfL]⟩
  | coin p q => exact ⟨fun wt => handle_case w w' E wt rfl, by simp [Term.swfL]⟩
  | nil =>
    refine ⟨by simp [Term.swf], fun _ rs e => ?_⟩
    cases rs with
    | nil => simp only [Term.patL, Obs.bindL, Rcp.evalL, List.map_nil]; exact .nil
    | cons _ _ => simp [Rcp.evalL, Term.args] at e
  | cons a b i j =>
    refine ⟨by simp [Term.swf], fun wt rs e => ?_⟩
    simp only [Term.swfL, Bool.and_eq_true] at wt
    cases rs with
    | nil => simp [Rcp.evalL, Term.args] at e
    | cons r rs =>
      simp only [Rcp.evalL, Term.args, List.cons.injEq] at e
      simp only [Term.patL, Obs.bindL, Rcp.evalL, List.map_cons]
      exact .cons (i.1 wt.1 r e.1) (j.2 wt.2 rs e.2)
  | h g a i =>
    refine ⟨fun wt r e => ?_, by simp [Term.swfL]⟩
    cases k : a.kn φ
    · exact handle_case w w' E wt (by simpa [Term.made] using k) r e
    · simp only [Term.swf] at wt
      obtain ⟨rs, e'⟩ := (complete φ a).2 wt k
      rw [(E.2 r (.H g rs)).1 (by simp [Rcp.eval, e, e', ofList_args a wt])]
      simp only [Mt, Rcp.eval, Term.pat, k, known_ofList, evalL_known w' rs, ite_true, Obs.map, Obs.bind, Obs.bindL, patL_ofList]
      exact .tup _ (.cons (.num _) (i.2 wt rs e'))
theorem pat_words (φ) : ∀ t : Term, (t.swf = true → t.kn φ = true → ∀ a ∈ (t.pat φ).words, a ∈ φ) ∧
    (t.swfL = true → t.kn φ = true → ∀ a ∈ (t.patL φ).flatMap Obs.words, a ∈ φ) := by
  intro t; induction t with
  | cons a b i j =>
    refine ⟨by simp [Term.swf], fun w k c m => ?_⟩
    simp only [Term.swfL, Term.kn, Bool.and_eq_true, Term.patL, List.flatMap_cons, List.mem_append] at w k m
    exact m.elim (i.1 w.1 k.1 c) (j.2 w.2 k.2 c)
  | h g a i =>
    refine ⟨fun w k c m => ?_, by simp [Term.swfL]⟩
    simp only [Term.swf] at w
    cases e : a.kn φ
    · simp_all [Term.pat, Term.kn]
    · exact i.2 w e c (by simpa [Term.pat, e] using m)
  | _ => simp [Term.pat, Term.patL, Term.kn, Term.swf, Term.swfL]
theorem match_of_statEqF {φ ψ} (w : WfF φ) (w' : WfF ψ) (E : StatEqF φ ψ) :
    InjOn (across φ ψ) (handles φ) ∧ All2 (Mt φ ψ (across φ ψ)) φ ψ := by
  have sub : ∀ a ∈ handles φ, a ∈ φ := fun a m => by
    obtain ⟨t, mt, ma⟩ := List.mem_flatMap.1 m
    exact (pat_words φ t).1 (w t mt) (known_mem (w t mt) mt) a ma
  refine ⟨fun a m b m' e => ?_, All2.of_get E.1 fun i a b p q => ?_⟩
  · have := (E.2 _ _).2 e
    rwa [eval_idx (sub a m), eval_idx (sub b m')] at this
  · have := (transfer w w' E a).1 (w a (List.mem_of_getElem? p)) (.var i) (by simp [Rcp.eval, p])
    simpa [Rcp.eval, q] using this
theorem Obs.iso_of_staticEq {x y : Obs Term} (w : WfF x.words) (w' : WfF y.words) (h : Obs.StaticEq x y) :
    Obs.Iso x.pat y.pat := by
  obtain ⟨u, su, sk, E⟩ := h
  have pm := Obs.Shuf.words u su
  have e : Term.pat x.words = Term.pat u.words := funext fun t => (pat_congr (fun _ => pm.mem_iff) t).1
  obtain ⟨inj, A⟩ := match_of_statEqF (fun t m => w t (pm.mem_iff.2 m)) w' E
  refine ⟨across u.words y.words, ?_, ?_⟩
  · have sub : ∀ a ∈ x.pat.words, a ∈ handles u.words := fun a m => by
      rw [Obs.pat, Obs.expand_words, e] at m; exact (pm.flatMap_right _).mem_iff.1 m
    exact fun a m b m' => inj a (sub a m) b (sub b m')
  · simp only [Obs.pat, Obs.map, Obs.expand_bind, e]
    exact Obs.join _ _ u su ((Obs.al_iff u y).2 ⟨sk, A⟩)

/-! ## Views, equivalence relations, closure -/
theorem Doc.toObs_words : ∀ d : Doc α, (d.toObs Obs.word).words = d.words ∧ (d.items Obs.word).flatMap Obs.words = d.words := by
  intro d; induction d <;> simp_all [Doc.toObs, Doc.items, Doc.words]
theorem Doc.list_words : ∀ v : List (Doc α), (Doc.list v).words = v.flatMap Doc.words
  | [] => rfl | d :: v => by simp [Doc.list, Doc.words, Doc.list_words v]
theorem viewTree_words (v : List (Doc α)) : (viewTree v).words = v.flatMap Doc.words := by
  rw [viewTree, (Doc.toObs_words _).1, Doc.list_words]
abbrev atomOk : Term → Bool := fun | .seed _ => true | .coin _ _ => true | _ => false
theorem swf_of_built : ∀ t : Term, (Term.built atomOk false t = true → t.swf = true) ∧ (Term.built atomOk true t = true → t.swfL = true) := by
  intro t; induction t with
  | cons a b i j => simp only [Term.built, Term.swf, Term.swfL, Bool.and_eq_true]; exact ⟨id, fun h => ⟨i.1 h.1, j.2 h.2⟩⟩
  | h g a i => simp only [Term.built, Term.swf, Term.swfL, Bool.false_or]; exact ⟨i.2, id⟩
  | _ => simp [Term.built, Term.swf, Term.swfL]
theorem swf_of_wf {t : Term} (h : t.wf = true) : t.swf = true := (swf_of_built t).1 h
theorem kn_built (φ : List Term) : ∀ t : Term, (Term.built atomOk false t = true → t.kn φ = Term.built φ.contains false t) ∧
    (Term.built atomOk true t = true → t.kn φ = Term.built φ.contains true t) := by
  intro t; induction t with
  | cons a b i j => simp only [Term.built, Term.kn, Bool.and_eq_true]; exact ⟨by simp, fun h => by rw [i.1 h.1, j.2 h.2]⟩
  | h g a i => simp only [Term.built, Term.kn, Bool.false_or]; exact ⟨fun h => by rw [i.2 h], by simp⟩
  | _ => simp [Term.built, Term.kn]
theorem kn_eq_known (φ : List Term) {t : Term} (w : t.wf = true) : t.kn φ = t.known φ := (kn_built φ t).1 w
/-- On well-formed words, Term.known is: some recipe yields it. -/
theorem known_iff {φ : List Term} (w : ∀ t ∈ φ, t.wf = true) {t : Term} (wt : t.wf = true) : t.known φ = true ↔ ∃ r : Rcp, r.eval φ = t := by
  rw [← kn_eq_known φ wt]; exact kn_iff (fun t m => swf_of_wf (w t m)) (swf_of_wf wt)
theorem viewWf_wfF {v : List (Doc Term)} (h : viewWf v = true) : WfF (viewTree v).words := by
  rw [viewTree_words]; rw [viewWf, List.all_eq_true] at h; exact fun t m => swf_of_wf (h t m)
theorem zig_inj {a b : Int} (h : zig a = zig b) : a = b := by
  unfold zig at h; split at h <;> split at h <;> omega
/-- Reading a document as a tree loses nothing. -/
theorem Doc.toObs_inj : ∀ a b : Doc α, (a.toObs Obs.word = b.toObs Obs.word → a = b) ∧ (a.items Obs.word = b.items Obs.word → a = b) := by
  have ne : ∀ (c : Doc α) l, c.toObs Obs.word ≠ .tup 1 l := by intro c l; cases c <;> simp [Doc.toObs]
  have ne' : ∀ (c : Doc α) l, Obs.tup 1 l ≠ c.toObs Obs.word := fun c l h => ne c l h.symm
  intro a; induction a with
  | cons x y i j => intro b; cases b <;> simp [Doc.toObs, Doc.items, ne]; exact fun p q => ⟨(i _).1 p, (j _).2 q⟩
  | set d i => intro b; cases b <;> simp [Doc.toObs, Doc.items, ne']; exact (i _).2
  | n k => intro b; cases b <;> simp [Doc.toObs, Doc.items, ne']; exact zig_inj
  | _ => intro b; cases b <;> simp [Doc.toObs, Doc.items, ne']

/-- **Static equivalence of well-formed views is isomorphism of their handle forms.** -/
theorem staticEq_iff_iso {v v' : List (Doc Term)} (w : viewWf v = true) (w' : viewWf v' = true) :
    StaticEq v v' ↔ Obs.Iso (patObs v) (patObs v') :=
  ⟨Obs.iso_of_staticEq (viewWf_wfF w) (viewWf_wfF w'), Obs.staticEq_of_iso (viewWf_wfF w) (viewWf_wfF w')⟩

namespace Obs
mutual
theorem map_words (f : α → β) : ∀ x : Obs α, (x.bind fun a => word (f a)).words = x.words.map f
  | .num _ => by simp [bind] | .word _ => by simp [bind]
  | .tup _ xs => by simp only [bind, words_tup, mapL_words f xs] | .set xs => by simp only [bind, words_set, mapL_words f xs]
theorem mapL_words (f : α → β) : ∀ xs : List (Obs α), (bindL (fun a => word (f a)) xs).flatMap words = (xs.flatMap words).map f
  | [] => by simp [bindL]
  | x :: xs => by simp only [bindL, List.flatMap_cons, List.map_append, map_words f x, mapL_words f xs]
end
mutual
theorem bind_bind (f : α → Obs β) (g : β → Obs γ) : ∀ x : Obs α, (x.bind f).bind g = x.bind fun a => (f a).bind g
  | .num _ => by simp [bind] | .word _ => by simp [bind]
  | .tup _ xs => by simp only [bind, bindL_bind f g xs] | .set xs => by simp only [bind, bindL_bind f g xs]
theorem bindL_bind (f : α → Obs β) (g : β → Obs γ) : ∀ xs, bindL g (bindL f xs) = bindL (fun a => (f a).bind g) xs
  | [] => by simp [bindL] | x :: xs => by simp only [bindL, bind_bind f g x, bindL_bind f g xs]
end
theorem Iso.refl (x : Obs α) : Iso x x := by
  refine ⟨id, fun _ _ _ _ h => h, ?_⟩
  have := bind_back id id x fun _ _ => rfl
  rw [bind_bind] at this; simp only [bind] at this
  simp only [map]; rw [show (x.bind fun a => word (id a)) = x from this]; exact Shuf.refl x
theorem Iso.symm [DecidableEq β] [Inhabited α] {x : Obs α} {y : Obs β} (h : Iso x y) : Iso y x := by
  obtain ⟨f, inj, s⟩ := h
  obtain ⟨g, hg⟩ := left_inv f _ inj
  have pm := Shuf.words y s
  simp only [map, map_words] at pm
  refine ⟨g, fun a m b m' e => ?_, ?_⟩
  · obtain ⟨a', ma, rfl⟩ := List.mem_map.1 (pm.mem_iff.2 m)
    obtain ⟨b', mb, rfl⟩ := List.mem_map.1 (pm.mem_iff.2 m')
    rw [hg _ ma, hg _ mb] at e; rw [e]
  · have k := Shuf.bind (fun b => word (g b)) _ s
    simp only [map] at k; rw [bind_back f g x hg] at k
    exact Shuf.symm _ k
theorem Iso.trans {x : Obs α} {y : Obs β} {z : Obs γ} (h : Iso x y) (k : Iso y z) : Iso x z := by
  obtain ⟨f, inj, s⟩ := h; obtain ⟨g, inj', s'⟩ := k
  have pm := Shuf.words y s
  simp only [map, map_words] at pm
  have mem : ∀ a ∈ x.words, f a ∈ y.words := fun a m => pm.mem_iff.1 (List.mem_map.2 ⟨a, m, rfl⟩)
  refine ⟨fun a => g (f a), fun a m b m' e => inj a m b m' (inj' _ (mem a m) _ (mem b m') e), ?_⟩
  have k := Shuf.bind (fun b => word (g b)) _ s
  simp only [map, bind_bind, bind] at k
  exact Shuf.trans z k s'
end Obs
theorem SameLeak.refl (a : Doc Nat) : SameLeak a a := Obs.Iso.refl _
theorem SameLeak.symm {a b : Doc Nat} (h : SameLeak a b) : SameLeak b a := Obs.Iso.symm h
theorem SameLeak.trans {a b c : Doc Nat} (h : SameLeak a b) (k : SameLeak b c) : SameLeak a c := Obs.Iso.trans h k
theorem StaticEq.refl (v : List (Doc Term)) : StaticEq v v := ⟨_, Obs.Shuf.refl _, rfl, rfl, fun _ _ => Iff.rfl⟩
theorem StaticEq.symm {v v'} (w : viewWf v = true) (w' : viewWf v' = true) (h : StaticEq v v') : StaticEq v' v :=
  (staticEq_iff_iso w' w).2 ((staticEq_iff_iso w w').1 h).symm
theorem StaticEq.trans {a b c} (wa : viewWf a = true) (wb : viewWf b = true) (wc : viewWf c = true)
    (h : StaticEq a b) (k : StaticEq b c) : StaticEq a c :=
  (staticEq_iff_iso wa wc).2 (((staticEq_iff_iso wa wb).1 h).trans ((staticEq_iff_iso wb wc).1 k))

theorem built_ofList (ok) : ∀ l, Term.built ok true (Term.ofList l) = l.all (Term.built ok false)
  | [] => by simp [Term.ofList, Term.built] | a :: l => by simp [Term.ofList, Term.built, built_ofList ok l]
/-- Hashing keeps words well formed. -/
theorem wf_H (lt g) {l : List Term} (w : ∀ t ∈ l, t.wf = true) : ((symOps lt).H g l).wf = true := by
  simp only [symOps, Term.wf, Term.built, built_ofList, Bool.false_or, List.all_eq_true]; exact w
theorem wf_num (lt k) : ((symOps lt).num k).wf = true := by simp [symOps, Term.wf, Term.built]

/-! ## With the order of the game syntax -/
theorem ltOk : LtOk := ⟨Term.slt_irrefl, Term.slt_trans, Term.slt_total⟩

end LedgerRules
