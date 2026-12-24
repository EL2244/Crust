/-! Append-only trees with empty subtree = z: root, paths, frontier, path upkeep. -/
namespace LedgerRules.AppendTrees
variable {W : Type} (nd : W → W → W) (z : W)

def root : Nat → List W → W
  | _, [] => z
  | 0, x :: _ => x
  | d+1, x :: r => nd (root d ((x :: r).take (2^d))) (root d ((x :: r).drop (2^d)))

/-- one level up -/
def up : List W → List W
  | [] => []
  | [a] => [nd a z]
  | a :: b :: r => nd a b :: up r

abbrev Path (W : Type) := List (Bool × W)
def step (c : W) (s : Bool × W) : W := if s.1 then nd s.2 c else nd c s.2
def climb (x : W) (p : Path W) : W := p.foldl (step nd) x
def idx : Path W → Nat
  | [] => 0
  | s :: r => s.1.toNat + 2 * idx r
def sib (i : Nat) : Nat := if i % 2 = 1 then i - 1 else i + 1
/-- the path of leaf i, bottom first -/
def path : Nat → List W → Nat → Path W
  | 0, _, _ => []
  | d+1, xs, i => (i % 2 == 1, xs.getD (sib i) z) :: path d (up nd z xs) (i / 2)

@[simp] theorem root_nil (d) : root nd z d [] = z := by cases d <;> rfl
@[simp] theorem root_zero (xs) : root nd z 0 xs = xs.getD 0 z := by cases xs <;> rfl
theorem root_succ (d) {xs : List W} (h : xs ≠ []) :
    root nd z (d+1) xs = nd (root nd z d (xs.take (2^d))) (root nd z d (xs.drop (2^d))) := by
  cases xs with | nil => exact (h rfl).elim | cons a r => rfl
@[simp] theorem up_length (xs : List W) : (up nd z xs).length = (xs.length + 1) / 2 := by
  fun_induction up nd z xs <;> simp_all <;> omega
theorem up_take (n) (xs : List W) : up nd z (xs.take (2*n)) = (up nd z xs).take n := by
  induction n generalizing xs with
  | zero => simp [up]
  | succ n ih =>
    match xs with
    | [] => simp [up]
    | [a] => simp [up, Nat.mul_add]
    | a :: b :: r => simp [up, Nat.mul_add, ih]
theorem up_drop (n) (xs : List W) : up nd z (xs.drop (2*n)) = (up nd z xs).drop n := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    match xs with
    | [] => simp [up]
    | [a] => simp [up, Nat.mul_add]
    | a :: b :: r => simp [up, Nat.mul_add, ih]
theorem root_up (d) (xs : List W) : root nd z (d+1) xs = root nd z d (up nd z xs) := by
  induction d generalizing xs with
  | zero => match xs with
    | [] => rfl
    | [a] => rfl
    | a :: b :: r => rfl
  | succ d ih =>
    by_cases h : xs = []
    · subst h; simp [up]
    · have h' : up nd z xs ≠ [] := by
        intro e; have := congrArg List.length e
        have := List.length_pos_iff.2 h; simp at *; omega
      rw [root_succ _ _ _ h, root_succ _ _ _ h', ih, ih, Nat.pow_succ, Nat.mul_comm, up_take, up_drop]
theorem up_getD (xs : List W) (j) (h : 2*j < xs.length) :
    (up nd z xs).getD j z = nd (xs.getD (2*j) z) (xs.getD (2*j+1) z) := by
  induction j generalizing xs with
  | zero => match xs, h with
    | [a], _ => rfl
    | a :: b :: r, _ => rfl
  | succ j ih => match xs, h with
    | [a], h => simp at h
    | a :: b :: r, h =>
      have := ih r (by simp at h; omega)
      simpa [up, Nat.mul_add] using this
theorem step_getD (xs : List W) (i) (h : i / 2 * 2 < xs.length) :
    step nd (xs.getD i z) (i % 2 == 1, xs.getD (sib i) z) = (up nd z xs).getD (i/2) z := by
  rw [up_getD _ _ _ _ (by omega)]
  unfold step sib
  by_cases c : i % 2 = 1
  · have a : 2 * (i/2) = i - 1 := by omega
    have b : i - 1 + 1 = i := by omega
    simp [c, a, b]
  · have a : 2 * (i/2) = i := by omega
    simp [c, a]
@[simp] theorem path_length (d xs i) : (path nd z d xs i).length = d := by
  induction d generalizing xs i <;> simp [path, *]
theorem idx_path (d xs i) (h : i < 2^d) : idx (path nd z d xs i) = i := by
  induction d generalizing xs i with
  | zero => simp [path, idx]; omega
  | succ d ih =>
    simp only [path, idx]; rw [ih _ _ (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with c | c <;> simp [c] <;> omega
theorem idx_lt (p : Path W) : idx p < 2 ^ p.length := by
  induction p with
  | nil => simp [idx]
  | cons s r ih => simp only [idx, List.length_cons]; cases s.1 <;> simp <;> omega
/-- completeness: a filed leaf climbs to the root -/
theorem climb_path (d xs i) (h : i < xs.length) (hd : i < 2^d) :
    climb nd (xs.getD i z) (path nd z d xs i) = root nd z d xs := by
  induction d generalizing xs i with
  | zero => have : i = 0 := by omega
            simp [path, climb, this]
  | succ d ih =>
    rw [root_up, ← ih _ (i/2) (by simp; omega) (by omega), ← step_getD _ _ _ _ (by omega)]; rfl
theorem climb_append (x) (p q : Path W) : climb nd x (p ++ q) = climb nd (climb nd x p) q := by
  simp [climb]
theorem idx_append (p q : Path W) : idx (p ++ q) = idx p + 2 ^ p.length * idx q := by
  induction p with
  | nil => simp [idx]
  | cons s r ih => simp only [List.cons_append, idx, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
                   rw [Nat.mul_comm (2^r.length) 2, Nat.mul_assoc]; omega

/-! Frontier: a binary counter, bottom first. -/
abbrev Fr (W : Type) := List (Option W)
def push : Fr W → W → Fr W
  | [], x => [some x]
  | none :: r, x => some x :: r
  | some y :: r, x => none :: push r (nd y x)
def carry (f : Option W) (c : Option W) : Option W :=
  match f with
  | none => c.map (nd · z)
  | some y => some (nd y (c.getD z))
def froot : Nat → Fr W → Option W → W
  | 0, f, c => (c <|> f.head?.join).getD z
  | d+1, f, c => froot d f.tail (carry nd z f.head?.join c)
def fr (xs : List W) : Fr W := xs.foldl (push nd) []
/-- full pairs, and the odd one out -/
def upF : List W → List W
  | a :: b :: r => nd a b :: upF r
  | _ => []
def odd : List W → Option W
  | [] => none
  | [a] => some a
  | _ :: _ :: r => odd r
theorem foldl_push (xs : List W) (r : Fr W) :
    xs.foldl (push nd) (none :: r) = odd xs :: (upF nd xs).foldl (push nd) r := by
  fun_induction upF nd xs generalizing r with
  | case1 a b t ih => simp [push, odd, ih]
  | case2 xs h => match xs, h with
    | [], _ => rfl
    | [a], _ => rfl
    | a :: b :: t, h => exact (h _ _ _ rfl).elim
theorem fr_split (xs : List W) : (fr nd xs).head?.join = odd xs ∧ (fr nd xs).tail = fr nd (upF nd xs) := by
  match xs with
  | [] => simp [fr, odd, upF]
  | [a] => simp [fr, odd, upF, push]
  | a :: b :: t => simp [fr, odd, upF, push, foldl_push]
theorem up_carry (xs : List W) (c : Option W) :
    up nd z (xs ++ c.toList) = upF nd xs ++ (carry nd z (odd xs) c).toList := by
  fun_induction upF nd xs with
  | case1 a b t ih => simp [up, odd, ih]
  | case2 xs h => match xs, h with
    | [], _ => cases c <;> rfl
    | [a], _ => cases c <;> rfl
    | a :: b :: t, h => exact (h _ _ _ rfl).elim
theorem froot_carry (d) (xs : List W) (c) (h : (xs ++ c.toList).length ≤ 2^d) :
    froot nd z d (fr nd xs) c = root nd z d (xs ++ c.toList) := by
  induction d generalizing xs c with
  | zero =>
    simp only [froot, (fr_split nd xs).1]
    match xs, c, h with
    | [], none, _ => rfl
    | [], some _, _ => rfl
    | [_], none, _ => rfl
    | [_], some _, h => simp at h
    | _ :: _ :: _, _, h => simp at h
  | succ d ih =>
    simp only [froot, fr_split nd xs]
    rw [root_up, up_carry, ih]
    rw [← up_carry, up_length]; omega
/-- the frontier gives the root -/
theorem froot_fr (d) (xs : List W) (h : xs.length ≤ 2^d) : froot nd z d (fr nd xs) none = root nd z d xs := by
  simpa using froot_carry nd z d xs none (by simpa using h)
theorem fr_snoc (xs : List W) (y) : fr nd (xs ++ [y]) = push nd (fr nd xs) y := by simp [fr]
theorem upF_length (xs : List W) : (upF nd xs).length = xs.length / 2 := by
  fun_induction upF nd xs with
  | case1 a b t ih => simp [ih]; omega
  | case2 xs h => match xs, h with
    | [], _ => simp
    | [a], _ => simp
    | a :: b :: t, h => exact (h _ _ _ rfl).elim
/-- a frontier holds at most d words below 2^d leaves -/
theorem fr_length (d) (xs : List W) (h : xs.length < 2^d) : (fr nd xs).length ≤ d := by
  induction d generalizing xs with
  | zero => have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [this, fr]
  | succ d ih =>
    have := ih (upF nd xs) (by rw [upF_length]; omega)
    rw [← (fr_split nd xs).2] at this; simp at this; omega

/-! Soundness, with the finder explicit: the calls of one climb against the calls of the tree. -/
def arg (c : W) (s : Bool × W) : W × W := if s.1 then (s.2, c) else (c, s.2)
def calls : W → Path W → List (W × W)
  | _, [] => []
  | c, s :: r => arg c s :: calls (step nd c s) r
def pairs : List W → List (W × W)
  | [] => []
  | [a] => [(a, z)]
  | a :: b :: r => (a, b) :: pairs r
def tcalls : Nat → List W → List (W × W)
  | 0, _ => []
  | d+1, xs => pairs z xs ++ tcalls d (up nd z xs)
/-- a collision between A and B, or a preimage of z in A -/
def Bad (A B : List (W × W)) : Prop :=
  ∃ u ∈ A, nd u.1 u.2 = z ∨ ∃ v ∈ B, u ≠ v ∧ nd u.1 u.2 = nd v.1 v.2
theorem Bad.mono {nd : W → W → W} {z : W} {A B A' B'} (h : Bad nd z A B) (a : A ⊆ A') (b : B ⊆ B') : Bad nd z A' B' :=
  let ⟨u, hu, h⟩ := h; ⟨u, a hu, h.imp id fun ⟨v, hv, e⟩ => ⟨v, b hv, e⟩⟩
theorem step_arg (c s) : step nd c s = nd (arg c s).1 (arg c s).2 := by unfold step arg; split <;> rfl
theorem pairs_mem (xs : List W) (j) (h : 2*j < xs.length) : (xs.getD (2*j) z, xs.getD (2*j+1) z) ∈ pairs z xs := by
  induction j generalizing xs with
  | zero => match xs, h with
    | [a], _ => simp [pairs]
    | a :: b :: r, _ => simp [pairs]
  | succ j ih => match xs, h with
    | [a], h => simp at h
    | a :: b :: r, h =>
      have := ih r (by simp at h; omega)
      simp only [pairs, Nat.mul_add]; exact List.mem_cons_of_mem _ (by simpa using this)
/-- a climb that reaches the root is the path of the leaf at its index, or its calls and the tree's calls hold a collision or a preimage of z -/
theorem climb_sound (d xs x) (p : Path W) (hl : p.length = d) (h : climb nd x p = root nd z d xs) :
    (x = xs.getD (idx p) z ∧ p = path nd z d xs (idx p)) ∨ Bad nd z (calls nd x p) (tcalls nd z d xs) := by
  induction p generalizing d xs x with
  | nil => subst hl; left; simpa [climb, idx, path] using h
  | cons s r ih =>
    subst hl
    rw [List.length_cons, root_up] at h
    rcases ih _ (up nd z xs) (step nd x s) rfl h with ⟨e, pe⟩ | b
    · by_cases c : 2 * idx r < xs.length
      · rw [up_getD _ _ _ _ c, step_arg] at e
        by_cases q : arg x s = (xs.getD (2 * idx r) z, xs.getD (2 * idx r + 1) z)
        · left
          obtain ⟨b, y⟩ := s
          cases b
          · have h1 : 2 * idx r / 2 = idx r := by omega
            simp [arg] at q; simp [idx, path, sib, h1, ← pe, q]
          · have h1 : (1 + 2 * idx r) / 2 = idx r := by omega
            have h2 : 1 + 2 * idx r = 2 * idx r + 1 := by omega
            simp [arg] at q; simp only [idx, path, sib, Bool.toNat_true, h1, ← pe, List.length_cons]
            simp [h2, q]
        · exact .inr ⟨_, .head _, .inr ⟨_, List.mem_append_left _ (pairs_mem z xs _ c), q, e⟩⟩
      · refine .inr ⟨_, .head _, .inl ?_⟩
        rw [← step_arg nd, e, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    · exact .inr (b.mono (List.subset_cons_self _ _) (List.subset_append_right _ _))
theorem climb_mem {d xs x} {p : Path W} (hl : p.length = d) (h : climb nd x p = root nd z d xs) (hx : x ≠ z) :
    xs[idx p]? = some x ∨ Bad nd z (calls nd x p) (tcalls nd z d xs) := by
  refine (climb_sound nd z d xs x p hl h).imp (fun ⟨e, _⟩ => ?_) id
  rw [List.getD_eq_getElem?_getD] at e
  cases q : xs[idx p]? with
  | none => simp [q] at e; exact (hx e).elim
  | some y => simp [q] at e; rw [e]

/-! Two tiers: blocks of at most 2^dI leaves under a tree of block roots. -/
def root2 (dH dI : Nat) (bs : List (List W)) : W := root nd z dH (bs.map (root nd z dI))
/-- the lower part reads one block, the upper part reads block roots only -/
def path2 (dH dI : Nat) (bs : List (List W)) (h i : Nat) : Path W :=
  path nd z dI (bs.getD h []) i ++ path nd z dH (bs.map (root nd z dI)) h
theorem climb_path2 (dH dI) (bs : List (List W)) (h i) (hh : h < bs.length) (hi : i < (bs.getD h []).length)
    (cH : h < 2^dH) (cI : i < 2^dI) :
    climb nd ((bs.getD h []).getD i z) (path2 nd z dH dI bs h i) = root2 nd z dH dI bs := by
  rw [path2, climb_append, climb_path _ _ _ _ _ hi cI, root2, ← climb_path nd z dH _ h (by simpa) cH]
  congr 1; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hh]
theorem idx_path2 (dH dI) (bs : List (List W)) (h i) (cH : h < 2^dH) (cI : i < 2^dI) :
    idx (path2 nd z dH dI bs h i) = i + 2^dI * h := by
  rw [path2, idx_append, idx_path _ _ _ _ _ cI, idx_path _ _ _ _ _ cH, path_length]

/-! Upkeep: a new leaf at position n changes one sibling of the path of i < n; it is read from the frontier. -/
def upd : Path W → Fr W → W → Nat → Nat → Path W
  | [], _, _, _, _ => []
  | s :: p, f, c, i, n =>
    if i / 2 = n / 2 then (s.1, c) :: p
    else s :: upd p f.tail ((carry nd z f.head?.join (some c)).getD z) (i / 2) (n / 2)
/-- the path of a new leaf is the frontier it is pushed on -/
def fresh : Nat → Fr W → Path W
  | 0, _ => []
  | d+1, f => (f.head?.join.isSome, f.head?.join.getD z) :: fresh d f.tail
theorem odd_eq (xs : List W) : odd xs = if xs.length % 2 = 1 then xs[xs.length - 1]? else none := by
  fun_induction odd xs with
  | case1 => simp
  | case2 a => simp
  | case3 a b r ih =>
    have e : (r.length + 1 + 1) % 2 = r.length % 2 := by omega
    simp only [ih, List.length_cons, e]
    split
    · obtain ⟨k, hk⟩ : ∃ k, r.length = k + 1 := ⟨r.length - 1, by omega⟩
      simp [hk]
    · rfl
theorem up_snoc (xs : List W) (y) :
    up nd z (xs ++ [y]) = upF nd xs ++ [(carry nd z (odd xs) (some y)).getD z] := by
  have := up_carry nd z xs (some y)
  cases h : odd xs <;> simpa [h, carry] using this
theorem getD_snoc (xs : List W) (c : Option W) (j) (h : j ≠ xs.length) : (xs ++ c.toList).getD j z = xs.getD j z := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases q : j < xs.length
  · rw [List.getElem?_append_left q]
  · rw [List.getElem?_eq_none (l := xs) (by omega), List.getElem?_eq_none]
    cases c <;> simp <;> omega
theorem sib_ne (i) : sib i ≠ i := by unfold sib; split <;> omega
theorem sib_half (i) : sib i / 2 = i / 2 := by unfold sib; split <;> omega
theorem fresh_path (d) (xs : List W) (c : Option W) :
    path nd z d (xs ++ c.toList) xs.length = fresh z d (fr nd xs) := by
  induction d generalizing xs c with
  | zero => rfl
  | succ d ih =>
    simp only [path, fresh, fr_split nd xs]
    rw [up_carry, ← upF_length nd, ih, getD_snoc _ _ _ _ (sib_ne _), odd_eq]
    unfold sib
    by_cases q : xs.length % 2 = 1
    · have : xs.length - 1 < xs.length := by omega
      simp [q, List.getElem?_eq_getElem this]
    · simp [q]
theorem upd_carry (d) (xs : List W) (c : Option W) (y i) (h : i < xs.length) :
    upd nd z (path nd z d (xs ++ c.toList) i) (fr nd xs) y i xs.length = path nd z d (xs ++ [y]) i := by
  induction d generalizing xs c y i with
  | zero => rfl
  | succ d ih =>
    simp only [path, upd, fr_split nd xs]
    rw [up_carry, up_snoc]
    split
    · next q =>
      have e : sib i = xs.length := by unfold sib; split <;> omega
      have := fresh_path nd z d (upF nd xs)
      rw [q, ← upF_length nd, this, e, ← this (some ((carry nd z (odd xs) (some y)).getD z))]; simp
    · next q =>
      have e : sib i ≠ xs.length := fun e => q (by rw [← e, sib_half])
      rw [← upF_length nd, ih _ _ _ _ (by rw [upF_length]; omega), getD_snoc _ _ _ _ e, ← getD_snoc z xs (some y) _ e]; rfl
/-- upkeep: path, frontier and the new leaf give the new path -/
theorem upd_path (d) (xs : List W) (y i) (h : i < xs.length) :
    upd nd z (path nd z d xs i) (fr nd xs) y i xs.length = path nd z d (xs ++ [y]) i := by
  simpa using upd_carry nd z d xs none y i h
/-- a light wallet's state (path, frontier, count) after a list of new leaves -/
def follow (i : Nat) (s : Path W × Fr W × Nat) (y : W) : Path W × Fr W × Nat :=
  (upd nd z s.1 s.2.1 y i s.2.2, push nd s.2.1 y, s.2.2 + 1)
theorem follow_path (d) (xs ys : List W) (i) (h : i < xs.length) :
    ys.foldl (follow nd z i) (path nd z d xs i, fr nd xs, xs.length) =
      (path nd z d (xs ++ ys) i, fr nd (xs ++ ys), (xs ++ ys).length) := by
  induction ys generalizing xs with
  | nil => simp
  | cons y r ih =>
    have := ih (xs ++ [y]) (by simp; omega)
    simp only [List.foldl_cons, follow, upd_path _ _ _ _ _ _ h, ← fr_snoc]
    simpa using this

/-! Join: the last leaf and its path, checked against the root, give the frontier. -/
def unfresh : Nat → Path W → Fr W
  | _, [] => []
  | n, s :: r => if n = 0 then [] else (if s.1 then some s.2 else none) :: unfresh (n / 2) r
theorem fr_cons (xs : List W) (h : xs ≠ []) : fr nd xs = odd xs :: fr nd (upF nd xs) := by
  match xs, h with
  | [a], _ => rfl
  | a :: b :: t, _ => simp [fr, odd, upF, push, foldl_push]
theorem unfresh_fresh (d) (xs : List W) (h : xs.length < 2^d) : unfresh xs.length (fresh z d (fr nd xs)) = fr nd xs := by
  induction d generalizing xs with
  | zero => have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst this; rfl
  | succ d ih =>
    by_cases q : xs = []
    · subst q; rfl
    · have : xs.length ≠ 0 := by simpa using q
      simp only [fresh, unfresh, fr_split nd xs, this, ite_false]
      rw [← upF_length nd, ih _ (by rw [upF_length]; omega), fr_cons nd xs q]
      cases odd xs <;> rfl
theorem join_sound (d) (xs : List W) (y y') (p : Path W) (hl : p.length = d) (hi : idx p = xs.length)
    (h : climb nd y' p = root nd z d (xs ++ [y])) :
    push nd (unfresh xs.length p) y' = fr nd (xs ++ [y]) ∨ Bad nd z (calls nd y' p) (tcalls nd z d (xs ++ [y])) := by
  refine (climb_sound nd z d _ _ p hl h).imp (fun ⟨e, pe⟩ => ?_) id
  have := fresh_path nd z d xs (some y)
  rw [hi] at e pe
  rw [pe, show [y] = (some y).toList from rfl, this, unfresh_fresh _ _ _ _ (by rw [← hi, ← hl]; exact idx_lt p), e]
  simp [fr_snoc]
end LedgerRules.AppendTrees
