import Faest.Proof.TreeAnc
/-! Counting tuples of leaves whose root paths cover few nodes: a lower bound by recursion over the
top of the tree. -/
namespace Faest
namespace Padm
open Ctx

def nsum {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + nsum l f

theorem nsum_mono {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    nsum l f ≤ nsum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem nsum_const {α : Type} (l : List α) (c : Nat) : nsum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [nsum]
  | cons a l ih => simp [nsum, ih, Nat.succ_mul]; omega

theorem nsum_add {α : Type} (l : List α) (f g : α → Nat) :
    nsum l (fun a => f a + g a) = nsum l f + nsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [nsum, ih]; omega

/-- Sum over all tuples with one entry from each list. -/
def sumT {α : Type} : List (List α) → (List α → Nat) → Nat
  | [], f => f []
  | c :: cs, f => nsum c fun x => sumT cs fun xs => f (x :: xs)

theorem sumT_mono {α : Type} (cs : List (List α)) {f g : List α → Nat} (h : ∀ xs, f xs ≤ g xs) :
    sumT cs f ≤ sumT cs g := by
  induction cs generalizing f g with
  | nil => exact h _
  | cons c cs ih => exact nsum_mono fun x _ => ih fun xs => h _

theorem sumT_add {α : Type} (cs : List (List α)) (f g : List α → Nat) :
    sumT cs (fun xs => f xs + g xs) = sumT cs f + sumT cs g := by
  induction cs generalizing f g with
  | nil => rfl
  | cons c cs ih => simp only [sumT, ih, nsum_add]

theorem sumT_zero {α : Type} (cs : List (List α)) : sumT cs (fun _ => 0) = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [sumT, ih, nsum_const]; rfl

theorem sumT_nsum {α β : Type} (cs : List (List α)) (l : List β) (f : β → List α → Nat) :
    sumT cs (fun xs => nsum l fun b => f b xs) = nsum l fun b => sumT cs (f b) := by
  induction l with
  | nil => exact sumT_zero cs
  | cons b l ih => simp only [nsum, sumT_add, ih]

/-- Sum over all ways to send each of `n` items left or right. -/
def bsum : Nat → (Nat → Nat → Nat) → Nat
  | 0, f => f 0 0
  | n + 1, f => bsum n (fun x y => f (x + 1) y) + bsum n (fun x y => f x (y + 1))

theorem bsum_add (n : Nat) (f g : Nat → Nat → Nat) :
    bsum n (fun x y => f x y + g x y) = bsum n f + bsum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [bsum, ih]; exact Nat.add_add_add_comm ..

theorem bsum_mul (n k : Nat) (f : Nat → Nat → Nat) : bsum n (fun x y => k * f x y) = k * bsum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [bsum, ih, Nat.mul_add]

theorem bsum_congr (n : Nat) {f g : Nat → Nat → Nat} (h : ∀ x y, x + y = n → f x y = g x y) :
    bsum n f = bsum n g := by
  induction n generalizing f g with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    simp only [bsum]
    rw [ih fun x y e => h (x + 1) y (by omega), ih fun x y e => h x (y + 1) (by omega)]

/-- The top of the tree, cut at cells. A cell holds at least `ma` (`mb`) leaves at relative depth
`dd` for each block of the first (second) kind. -/
inductive Sh where
  | cell (ma mb dd : Nat)
  | node (cap : Nat) (l r : Sh)
  deriving DecidableEq

abbrev El := Nat × Nat

def inSh : Sh → Nat → El → Bool
  | .cell _ _ dd, α, x => (x.2 + 1) / 2 ^ dd == α + 1
  | .node _ l r, α, x => inSh l (2 * α + 1) x || inSh r (2 * α + 2) x

def path : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x :: path n ((x - 1) / 2)

def cover : Sh → Nat → List El → List Nat
  | _, _, [] => []
  | .cell _ _ dd, α, xs => α :: xs.flatMap fun x => path dd x.2
  | .node _ l r, α, xs => α :: (cover l (2 * α + 1) (xs.filter (inSh l (2 * α + 1))) ++
      cover r (2 * α + 2) (xs.filter (inSh r (2 * α + 2))))

/-- The lower bound, as a functional of `φ`. -/
def LB : Sh → Nat → Nat → (Nat → Nat) → Nat
  | .cell ma mb dd, a, b, φ => if a + b = 0 then φ 0 else ma ^ a * mb ^ b * φ (1 + (a + b) * dd)
  | .node cap l r, a, b, φ => if a + b = 0 then φ 0 else if cap < a + b then 0 else
      bsum a fun x x' => bsum b fun y y' => LB l x y fun c => LB r x' y' fun c' => φ (1 + c + c')

theorem parent_div (x dd : Nat) (h : 0 < x) : ((x - 1) / 2 + 1) / 2 ^ dd = (x + 1) / 2 ^ (dd + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; congr 1; omega

theorem cell_anc (dd α x : Nat) (h : (x + 1) / 2 ^ dd = α + 1) : isAnc α x = true := by
  induction dd generalizing x with
  | zero => simp at h; subst h; exact isAnc_refl _
  | succ dd ih =>
    have hx : 0 < x := by
      rcases x with _ | x
      · rw [Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))] at h; omega
      · omega
    exact isAnc_trans (ih _ (by rw [parent_div x dd hx, h])) (isAnc_parent_self x)

theorem cell_path (dd α x β : Nat) (h : (x + 1) / 2 ^ dd = α + 1) (h1 : isAnc α β = true)
    (h2 : isAnc β x = true) : β = α ∨ β ∈ path dd x := by
  induction dd generalizing x with
  | zero => simp at h; subst h; have := isAnc_le h1; have := isAnc_le h2; omega
  | succ dd ih =>
    rcases (isAnc_iff β x).1 h2 with rfl | ⟨hlt, h3⟩
    · simp [path]
    · rcases ih _ (by rw [parent_div x dd (by omega), h]) h3 with e | e
      · exact .inl e
      · exact .inr (List.mem_cons_of_mem _ e)

theorem inSh_anc (s : Sh) (α x) (h : inSh s α x = true) : isAnc α x.2 = true := by
  induction s generalizing α with
  | cell ma mb dd => exact cell_anc dd α _ (by simpa [inSh] using h)
  | node cap l r ihl ihr =>
    simp only [inSh, Bool.or_eq_true] at h
    rcases h with h | h
    · exact isAnc_trans (by simpa using isAnc_parent_self (2 * α + 1)) (ihl _ h)
    · refine isAnc_trans ?_ (ihr _ h)
      have := isAnc_parent_self (2 * α + 2)
      rwa [show (2 * α + 2 - 1) / 2 = α by omega] at this

theorem anc_total {a b x : Nat} (ha : isAnc a x = true) (hb : isAnc b x = true) :
    isAnc a b = true ∨ isAnc b a = true := by
  induction x using Nat.strongRecOn with
  | _ x ih =>
    rcases (isAnc_iff a x).1 ha with rfl | ⟨h1, h2⟩
    · exact .inr hb
    · rcases (isAnc_iff b x).1 hb with rfl | ⟨h3, h4⟩
      · exact .inl ha
      · exact ih _ (by omega) h2 h4

theorem anc_disj {α x : Nat} (h1 : isAnc (2 * α + 1) x = true) (h2 : isAnc (2 * α + 2) x = true) :
    False := by
  rcases anc_total h1 h2 with h | h
  · rcases (isAnc_iff _ _).1 h with e | ⟨_, h⟩
    · omega
    · have := isAnc_le h; omega
  · have := isAnc_le h; omega

theorem anc_step {α β c x : Nat} (hc : (c - 1) / 2 = α) (h1 : isAnc α β = true) (h2 : isAnc β x = true)
    (h3 : isAnc c x = true) (hne : β ≠ α) : isAnc c β = true := by
  rcases anc_total h2 h3 with h | h
  · rcases (isAnc_iff _ _).1 h with e | ⟨_, h⟩
    · subst e; exact isAnc_refl _
    · rw [hc] at h; have := isAnc_le h; have := isAnc_le h1; omega
  · exact h

theorem mem_cover (s : Sh) (α : Nat) (xs : List El) {x β} (hx : x ∈ xs) (hin : inSh s α x = true)
    (h1 : isAnc α β = true) (h2 : isAnc β x.2 = true) : β ∈ cover s α xs := by
  induction s generalizing α xs with
  | cell ma mb dd =>
    obtain _ | ⟨y, ys⟩ := xs
    · cases hx
    · rcases cell_path dd α _ β (by simpa [inSh] using hin) h1 h2 with e | e
      · simp [cover, e]
      · exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, e⟩)
  | node cap l r ihl ihr =>
    obtain _ | ⟨y, ys⟩ := xs
    · cases hx
    · by_cases e : β = α
      · simp [cover, e]
      · simp only [inSh, Bool.or_eq_true] at hin
        refine List.mem_cons_of_mem _ (List.mem_append.2 ?_)
        rcases hin with h | h
        · exact .inl (ihl _ _ (List.mem_filter.2 ⟨hx, h⟩) h
            (anc_step (by omega) h1 h2 (inSh_anc _ _ _ h) e))
        · exact .inr (ihr _ _ (List.mem_filter.2 ⟨hx, h⟩) h
            (anc_step (by omega) h1 h2 (inSh_anc _ _ _ h) e))

/-! ### The recursion is a lower bound -/

abbrev Blk := Bool × List El
def cA (B : List Blk) : Nat := B.countP (·.1)
def cB (B : List Blk) : Nat := B.countP (!·.1)
def res (p : El → Bool) (B : List Blk) : List (List El) := B.map (·.2.filter p)

theorem nsum_split (c : List El) (L R : El → Bool) (hd : ∀ x, L x = true → R x = true → False)
    (g : El → Nat) : nsum (c.filter fun x => L x || R x) g = nsum (c.filter L) g + nsum (c.filter R) g := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    have := hd x
    cases hL : L x <;> cases hR : R x <;> simp_all [nsum] <;> omega

theorem split_le (ok : Blk → Prop) (L R : El → Bool) (hd : ∀ x, L x = true → R x = true → False)
    (B : List Blk) (hB : ∀ b ∈ B, ok b) (G : Nat → Nat → Nat → Nat → Nat) (F : List El → List El → Nat)
    (hG : ∀ B1 B2, (∀ b ∈ B1, ok b) → (∀ b ∈ B2, ok b) →
      G (cA B1) (cB B1) (cA B2) (cB B2) ≤ sumT (res L B1) fun xs => sumT (res R B2) fun ys => F xs ys) :
    (bsum (cA B) fun x x' => bsum (cB B) fun y y' => G x y x' y') ≤
      sumT (res (fun x => L x || R x) B) fun zs => F (zs.filter L) (zs.filter R) := by
  induction B generalizing G F with
  | nil => exact hG [] [] (by simp) (by simp)
  | cons b B ih =>
    have hb := hB b (by simp)
    have hB' : ∀ b ∈ B, ok b := fun x hx => hB x (by simp [hx])
    have cons (B1 : List Blk) (h : ∀ b ∈ B1, ok b) : ∀ x ∈ b :: B1, ok x := by
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact hb; exact h x hx
    have h1 := ih hB' (fun x y x' y' => G (x + b.1.toNat) (y + (!b.1).toNat) x' y')
      (fun xs ys => nsum (b.2.filter L) fun x => F (x :: xs) ys) fun B1 B2 h1 h2 => by
        have := hG (b :: B1) B2 (cons B1 h1) h2
        simp only [sumT_nsum]
        refine Nat.le_trans (Nat.le_of_eq ?_) this
        cases hb : b.1 <;> simp [cA, cB, hb]
    have h2 := ih hB' (fun x y x' y' => G x y (x' + b.1.toNat) (y' + (!b.1).toNat))
      (fun xs ys => nsum (b.2.filter R) fun x => F xs (x :: ys)) fun B1 B2 h1 h2 => by
        have := hG B1 (b :: B2) h1 (cons B2 h2)
        refine Nat.le_trans (Nat.le_trans (Nat.le_of_eq ?_) this) (Nat.le_of_eq ?_)
        · cases hb : b.1 <;> simp [cA, cB, hb]
        · simp only [sumT_nsum]; simp only [res, List.map_cons, sumT, sumT_nsum]
    simp only [sumT_nsum] at h1 h2
    show _ ≤ nsum (b.2.filter fun x => L x || R x) _
    rw [nsum_split _ L R hd]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.add_le_add ?_ ?_))
    · cases hb : b.1 <;> simp [cA, cB, hb, bsum, bsum_add]
    · refine nsum_mono fun x hx => sumT_mono _ fun xs => Nat.le_of_eq ?_
      have hL := (List.mem_filter.1 hx).2
      have hR : R x = false := by cases h : R x; rfl; exact (hd x hL h).elim
      simp [hL, hR]
    · refine nsum_mono fun x hx => sumT_mono _ fun xs => Nat.le_of_eq ?_
      have hR := (List.mem_filter.1 hx).2
      have hL : L x = false := by cases h : L x; rfl; exact (hd x h hR).elim
      simp [hL, hR]

/-- Every cell holds enough candidates of block `b`. -/
def Valid : Sh → Nat → Blk → Prop
  | .cell ma mb dd, α, b => (if b.1 then ma else mb) ≤ (b.2.filter (inSh (.cell ma mb dd) α)).length
  | .node _ l r, α, b => Valid l (2 * α + 1) b ∧ Valid r (2 * α + 2) b

theorem length_path (n x : Nat) : (path n x).length = n := by
  induction n generalizing x <;> simp [path, *]

theorem cell_le (ma mb : Nat) (p : El → Bool) (B : List Blk)
    (h : ∀ b ∈ B, (if b.1 then ma else mb) ≤ (b.2.filter p).length) (ψ : Nat → Nat) :
    ma ^ cA B * mb ^ cB B * ψ (cA B + cB B) ≤ sumT (res p B) fun xs => ψ xs.length := by
  induction B generalizing ψ with
  | nil => simp [cA, cB, res, sumT]
  | cons b B ih =>
    have h1 := ih (fun x hx => h x (by simp [hx])) fun n => ψ (n + 1)
    have h2 := h b (by simp)
    show _ ≤ nsum _ fun _ => sumT (res p B) fun xs => ψ (xs.length + 1)
    rw [nsum_const]
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul h2 h1)
    cases hb : b.1 <;> simp [cA, cB, hb, Nat.pow_succ] <;> grind

theorem cAB (B : List Blk) : cA B + cB B = B.length := by
  induction B with
  | nil => rfl
  | cons b B ih => cases hb : b.1 <;> simp [cA, cB, hb] at * <;> omega

theorem LB_le (s : Sh) (α : Nat) (B : List Blk) (hB : ∀ b ∈ B, Valid s α b) (φ : Nat → Nat) :
    LB s (cA B) (cB B) φ ≤ sumT (res (inSh s α) B) fun xs => φ (cover s α xs).length := by
  induction s generalizing α B φ with
  | cell ma mb dd =>
    obtain _ | ⟨b, B⟩ := B
    · simp [LB, cA, cB, res, sumT, cover]
    · have := cell_le ma mb _ _ hB fun n => φ (1 + n * dd)
      rw [LB, ite_eq_right (by rw [cAB]; simp)]
      refine Nat.le_trans this (nsum_mono fun x _ => sumT_mono _ fun xs => Nat.le_of_eq ?_)
      congr 1
      simp only [cover, List.length_cons, List.length_flatMap, length_path, List.map_const',
        List.sum_replicate_nat]
      grind
  | node cap l r ihl ihr =>
    obtain _ | ⟨b, B⟩ := B
    · simp [LB, cA, cB, res, sumT, cover]
    · have := split_le (Valid (.node cap l r) α) (inSh l (2 * α + 1)) (inSh r (2 * α + 2))
        (fun x h1 h2 => anc_disj (inSh_anc _ _ _ h1) (inSh_anc _ _ _ h2)) _ hB
        (fun x y x' y' => LB l x y fun c => LB r x' y' fun c' => φ (1 + c + c'))
        (fun xs ys => φ (1 + (cover l (2 * α + 1) xs).length + (cover r (2 * α + 2) ys).length))
        fun B1 B2 h1 h2 => Nat.le_trans (ihl _ B1 (fun b hb => (h1 b hb).1) _)
          (sumT_mono _ fun xs => ihr _ B2 (fun b hb => (h2 b hb).2) _)
      rw [LB, ite_eq_right (by rw [cAB]; simp)]
      split; · exact Nat.zero_le _
      refine Nat.le_trans this (nsum_mono fun x _ => sumT_mono _ fun xs => Nat.le_of_eq ?_)
      simp only [cover, List.length_cons, List.length_append]
      congr 1; omega

end Padm
end Faest
